"""Directed tests for documented hardware behaviour outside the sound unit that no test ROM on
disk pins (audit of the console, cartridge and boot state). Expected values are what the cited
document says a DMG-B or CPU CGB-C does; `expectedFailure` marks a gap in ratboy.

Sources:
    PD      Pan Docs, https://gbdev.io/pandocs/
    TCAGBD  AntonioND, The Cycle-Accurate Game Boy Docs,
            https://github.com/AntonioND/giibiiadvance/blob/master/docs/TCAGBD.pdf
    mooneye https://github.com/Gekkio/mooneye-test-suite (misc/boot_hwio-C, measured on CGB)

Runs without a boot ROM unless a test says otherwise.

Where a document disagrees with a hardware test ROM, the ROM wins and nothing is pinned here:
Pan Docs says a CGB does not tick TIMA when the timer is disabled, but Gambatte's tima/*stop*
tests (CPU CGB C) and mooneye acceptance/timer/rapid_toggle say it does, as ratboy does.
"""
import os
import re
import tempfile
import unittest

from harness import REQUIRE_ROMS, header_checksum, missing, need, need_ratboy, ratboy, rom

DONE = "\n ld b,b\nhang: jr hang\n"
WRAM = 0xC000


class Probe(unittest.TestCase):
    def setUp(self):
        need_ratboy(self)

    def run_image(self, image, args, peeks):
        with tempfile.TemporaryDirectory(prefix="ratboy_") as tmp:
            path = os.path.join(tmp, "t.gb")
            with open(path, "wb") as f:
                f.write(image)
            options = [x for a in peeks for x in ("--peek", "%x" % a)]
            res = ratboy("run", path, "--mooneye", *args, *options)
        got = {int(a, 16): int(b, 16) for a, b in re.findall(r"peek (\w+): (\w+)", res.stdout)}
        self.assertEqual(len(got), len(set(peeks)), (res.returncode, res.stdout, res.stderr))
        return res.stdout, [got[a] for a in peeks]

    def probe(self, source, count, model, frames=120, **options):
        """Runs `source` and returns the `count` bytes it left at $C000."""
        image = rom(source + DONE, **options)
        return self.run_image(image, ["--model", model, "--frames", str(frames)],
                              [WRAM + i for i in range(count)])[1]


def patched(image, at, data):
    """`image` with `data` at `at` and the header checksum made right again."""
    out = bytearray(image)
    out[at:at + len(data)] = data
    out[0x14D] = header_checksum(out)
    return bytes(out)


# --- Serial ----------------------------------------------------------------

class Serial(Probe):
    # PD "Serial
    # Data Transfer", "Internal Clock": "In Non-CGB Mode the Game Boy supplies an internal clock
    # of 8192Hz only" (and SC bit 1 "always reads 1 in Non-CGB Mode").
    def test_no_fast_clock_in_compatibility_mode(self):
        # 200 M-cycles is past a fast transfer (32) and short of a normal one (about 1024).
        source = """
 ld a,$83
 ldh ($02),a
 ld a,50
wait: dec a
 jr nz,wait
 ldh a,($02)
 ld ($c000),a
"""
        self.assertEqual(self.probe(source, 1, "cgb")[0] & 0x80, 0x80)


# --- CGB palette RAM -------------------------------------------------------

class Palettes(Probe):
    # PD "Palettes",
    # "FF69 - BGPD": "This register behaves normally in Non-CGB Mode, however auto-increment is
    # disabled."
    def test_no_index_auto_increment_in_compatibility_mode(self):
        source = """
 ld a,$80
 ldh ($68),a
 xor a
 ldh ($69),a
 ldh ($69),a
 ldh a,($68)
 ld ($c000),a
"""
        self.assertEqual(self.probe(source, 1, "cgb"), [0xC0])


# --- VRAM DMA --------------------------------------------------------------

class VramDma(Probe):
    # TCAGBD 9.6.3: "Selecting an address in the range E000h-FFFFh will read addresses from
    # A000h-BFFFh (SRAM)." PD "VRAM DMA" says this range is untested there.
    def test_source_e000_reads_cartridge_ram(self):
        source = """
 ld a,$0a
 ld ($0000),a
 ld a,$5a
 ld ($a000),a
 ld a,$a5
 ld ($c000),a
vblank: ldh a,($44)
 cp 144
 jr nz,vblank
 xor a
 ldh ($40),a
 ld a,$e0
 ldh ($51),a
 xor a
 ldh ($52),a
 ldh ($53),a
 ldh ($54),a
 ldh ($55),a
 ld a,($8000)
 ld ($c000),a
"""
        self.assertEqual(self.probe(source, 1, "cgb", cgb=0x80, cart_type=0x1A, ram_code=2), [0x5A])


# --- MBC3 clock latch ------------------------------------------------------

class Mbc3(Probe):
    # PD "MBC3", "Latch Clock
    # Data" and TCAGBD (MBC3): the latch takes place on writing $00 and then $01.
    def test_latch_needs_zero_then_one(self):
        source = """
 ld a,$0a
 ld ($0000),a
 ld a,$08
 ld ($4000),a
 xor a
 ld ($6000),a
 inc a
 ld ($6000),a
 ld a,($a000)
 ld ($c000),a
 ld d,3
outer: ld bc,0
inner: dec bc
 ld a,b
 or c
 jr nz,inner
 dec d
 jr nz,outer
 ld a,$01
 ld ($6000),a
 ld a,($a000)
 ld ($c001),a
"""
        before, after = self.probe(source, 2, "dmg", cart_type=0x10, ram_code=3, frames=200)
        self.assertEqual(after, before)


# --- State the boot ROM leaves, for a start without one --------------------

class PostBoot(Probe):
    def test_dmg_flags_with_a_header_checksum(self):
        image = rom("push af\n pop bc\n ld a,c\n ld ($c000),a" + DONE)
        self.assertNotEqual(image[0x14D], 0)
        got = self.run_image(image, ["--model", "dmg", "--frames", "4"], [WRAM])[1]
        self.assertEqual(got, [0xB0])

    # GAP: crates/gb/src/power.rt post_boot_regs sets F = $B0 whatever the header. PD "Power Up
    # Sequence", CPU registers: "If the header checksum is $00, then the carry and half-carry
    # flags are clear".
    @unittest.expectedFailure
    def test_dmg_flags_with_header_checksum_zero(self):
        source = "ld sp,$d000\n push af\n pop bc\n ld a,c\n ld ($c000),a"
        image = rom(source + DONE)
        # The mask ROM version byte is free: choose it so that the checksum is 0.
        image = patched(image, 0x14C, bytes([(image[0x14C] + image[0x14D]) & 0xFF]))
        self.assertEqual(image[0x14D], 0)
        got = self.run_image(image, ["--model", "dmg", "--frames", "4"], [WRAM])[1]
        self.assertEqual(got, [0x80])

    # GAP: crates/gb/src/power.rt post_boot_regs gives B = $00 for every DMG cartridge on a CGB.
    # PD "Power Up Sequence": with the old licensee code $01, B is the sum of the 16 title bytes.
    @unittest.expectedFailure
    def test_compatibility_b_is_the_title_sum_for_licensee_01(self):
        image = patched(rom("ld a,b\n ld ($c000),a" + DONE, title=b"RATBOY"), 0x14B, b"\x01")
        got = self.run_image(image, ["--model", "cgb", "--frames", "4"], [WRAM])[1]
        self.assertEqual(got, [sum(image[0x134:0x144]) & 0xFF])

    # GAP: crates/gb/src/power.rt post_boot leaves VRAM at the power-on fill. PD "Power Up
    # Sequence": the boot ROM unpacks the header logo ($0104-$0133) into VRAM tiles (each nibble
    # doubled into a byte, each row written twice, low bit plane only; checked against a run of
    # the DMG boot ROM).
    @unittest.expectedFailure
    def test_header_logo_is_in_vram(self):
        source = """
vblank: ldh a,($44)
 cp 144
 jr nz,vblank
 xor a
 ldh ($40),a
 ld hl,$8010
 ld de,$c000
 ld c,8
copy: ld a,(hl+)
 ld (de),a
 inc de
 dec c
 jr nz,copy
"""
        image = patched(rom(source + DONE), 0x104, b"\x3c")
        got = self.run_image(image, ["--model", "dmg", "--frames", "10"],
                             [WRAM + i for i in range(8)])[1]
        self.assertEqual(got, [0x0F, 0, 0x0F, 0, 0xF0, 0, 0xF0, 0])

    # GAP: the built-in power-on data leaves $FF46 = $FF. PD "Power Up Sequence", hardware
    # registers: DMA = $00 on CGB (a run of the CGB boot ROM with r717's data agrees).
    @unittest.expectedFailure
    def test_cgb_dma_register_reads_00(self):
        self.assertEqual(self.probe("ldh a,($46)\n ld ($c000),a", 1, "cgb", cgb=0x80), [0x00])

    # GAP: crates/gb/src/power.rt post_boot leaves both P1 select lines low in compatibility
    # mode. mooneye misc/boot_hwio-C: $FF00 = $FF (that ROM passes ratboy only with a boot ROM).
    @unittest.expectedFailure
    def test_compatibility_joyp_reads_ff(self):
        self.assertEqual(self.probe("ldh a,($00)\n ld ($c000),a", 1, "cgb"), [0xFF])

    # GAP: crates/gb/src/power.rt post_boot sets SC bit 0 on every CGB. mooneye misc/boot_hwio-C
    # and PD (CGB in DMG mode): SC = $7E.
    @unittest.expectedFailure
    def test_compatibility_sc_reads_7e(self):
        self.assertEqual(self.probe("ldh a,($02)\n ld ($c000),a", 1, "cgb"), [0x7E])


# A title whose byte sum is one the boot ROM's table gives its own palettes.
PALETTE_SUM = 0x88
# White background tile map of colour 1 under BGP $E4: the picture is the colour the boot ROM
# chose for background palette 0, entry 1.
PALETTE_PICTURE = """
vblank: ldh a,($44)
 cp 144
 jr nz,vblank
 xor a
 ldh ($40),a
 ld hl,$8000
 ld b,8
tile: ld a,$ff
 ld (hl+),a
 xor a
 ld (hl+),a
 dec b
 jr nz,tile
 ld hl,$9800
 ld bc,$0400
map: xor a
 ld (hl+),a
 dec bc
 ld a,b
 or c
 jr nz,map
 ld a,$e4
 ldh ($47),a
 ld a,$91
 ldh ($40),a
forever: jr forever
"""


class CompatibilityPalette(unittest.TestCase):
    """PD "Power Up Sequence", "Compatibility palettes": a licensee-01 DMG cartridge gets the
    palettes its title sum selects. Compared with a run through the CGB boot ROM."""

    def picture_hash(self, image, *args):
        with tempfile.TemporaryDirectory(prefix="ratboy_") as tmp:
            path = os.path.join(tmp, "t.gb")
            with open(path, "wb") as f:
                f.write(image)
            res = ratboy("run", path, "--model", "cgb", "--frames", "600", "--hash", *args)
        self.assertEqual(res.returncode, 0, res.stderr)
        return re.search(r"frame-hash: (\w+)", res.stdout)[1]

    # GAP: crates/gb/src/power.rt post_boot always writes palette ID 0.
    @unittest.expectedFailure
    def test_palette_follows_the_title_sum(self):
        need_ratboy(self)
        boot = os.path.join(os.environ.get("RATBOY_GAMES", "/games"), "cgb_boot.bin")
        if not os.path.exists(boot):
            if REQUIRE_ROMS:
                missing(self, "no " + boot)
            self.skipTest("no " + boot)
        # The logo the boot ROM checks comes from a fetched test ROM, never from this file.
        donor = need(self, "game-boy-test-roms", "mooneye-test-suite", "acceptance",
                     "boot_regs-dmgABC.gb")
        with open(donor, "rb") as f:
            logo = f.read()[0x104:0x134]
        title = bytearray(b"ZZ".ljust(16, b"\0"))
        title[2] = (PALETTE_SUM - sum(title)) & 0x7F
        title[3] = (PALETTE_SUM - sum(title)) & 0xFF
        image = patched(rom(PALETTE_PICTURE), 0x134, bytes(title))
        image = patched(image, 0x14B, b"\x01")
        image = patched(image, 0x104, logo)
        self.assertEqual(sum(image[0x134:0x144]) & 0xFF, PALETTE_SUM)
        self.assertEqual(self.picture_hash(image), self.picture_hash(image, "--boot", boot))


if __name__ == "__main__":
    unittest.main()
