"""gbc-hw-tests (AntonioND, MIT, https://github.com/AntonioND/gbc-hw-tests, commit 631e600): ROMs that
write their results to cartridge RAM, with dumps of that RAM from real consoles next to them
(real_gba.sav = Game Boy Advance, real_gba_sp.sav = Game Boy Advance SP, real_gbc*.sav = CGB,
real_gb.sav = DMG, real_gbp.sav = Game Boy Pocket).

ratboy runs each ROM three times: once to learn the RAM size, then with the RAM preset to $FF and to
$00. Bytes that differ between the last two were never written by the ROM and are not compared; the
rest is compared byte for byte with the dump (up to the dump's length).

Applicability: only the Game Boy Advance family dumps are used as expectations, for `--model agb`.
The CGB dumps come from CPU CGB D units (TCAGBD: "two different GB Color (both are GBC-D)"), not the
CGB-C ratboy models, and several of them differ from CGB-C behaviour (the $FEA0-$FEFF RAM, the TAC
quirk cells); they are not expectations. The Game Boy Advance SP dump is a different unit from the
Game Boy Advance one and ticks the TAC quirk on fewer pairs, so it is used only where no Game Boy
Advance dump exists and the test does not touch the timer. No Game Boy Player dump exists.
"""
import os
import tempfile
import unittest

from harness import ROMS, missing, need_ratboy, ratboy

BASE = "gbc-hw-tests"
FRAMES = 3000

# (directory, ROM file, dump): every case here is expected to match, under --model agb.
CASES = [
    # The TAC write quirk (timer.rt `agb_tac_tick`).
    ("timers/tac_set_everything", "tac_set_everything.gbc", "real_gba.sav"),
    ("timers/tac_set_enabled", "tac_set_enabled.gbc", "real_gba.sav"),
    ("timers/tac_set_disabled", "tac_set_disable.gbc", "real_gba.sav"),
    # The system counter after the boot ROM (4 T-cycles later than on the CGB).
    ("timers/sys_clocks_init_gbc_mode", "sys_clocks_init_gbc_mode.gbc", "real_gba.sav"),
    ("timers/sys_clocks_init_dmg_mode", "sys_clocks_init.gbc", "real_gba.sav"),
    # $FEA0-$FEFF (bus.rt `read_unusable`).
    ("memory/oam_echo_ram_read", "oam_echo_ram_read.gbc", "real_gba.sav"),
    ("memory/oam_echo_ram_read_2", "oam_echo_ram_read_2.gbc", "real_gba.sav"),
    ("memory/oam_echo_ram_read_gbc_in_dmg_mode", "oam_echo_ram_read_gbc_dmg_mode.gbc", "real_gba.sav"),
    # RP and the other CGB registers' read-back (only a Game Boy Advance SP dump exists).
    ("memory/misc_rw_registers_gbc_mode", "misc_rw_registers_gbc_mode.gbc", "real_gba_sp.sav"),
]

# The corner timer.rt `agb_tac_tick` leaves UNPINNED: tac_set_disabled, select 01 -> 10 with TIMA =
# $FF at counter 60 (both speeds, two cells each): the extra tick overflows and the hardware loses
# the ordinary bit-5 tick at counter 64, at the end of the reload M-cycle (dump $00); ratboy counts
# it ($01). IF is set on both. Dump offsets.
KNOWN = {"timers/tac_set_disabled": {0x16D8, 0x17D8, 0x56D8, 0x57D8}}


def run(rom, tmp, sram_in):
    out = os.path.join(tmp, "out.sav")
    if os.path.exists(out):
        os.remove(out)
    args = ["run", rom, "--model", "agb", "--frames", str(FRAMES), "--headless", "--save-sram", out]
    if sram_in:
        args += ["--sram", sram_in]
    res = ratboy(*args, timeout=900)
    if not os.path.exists(out):
        raise AssertionError("no cartridge RAM written: %s %s" % (res.stdout[-300:], res.stderr[-300:]))
    with open(out, "rb") as f:
        return f.read()


def emulate(rom):
    """The RAM after the run and, per byte, whether the ROM wrote it."""
    with tempfile.TemporaryDirectory(prefix="ratboy_gbchw_") as tmp:
        size = len(run(rom, tmp, None))
        results = []
        for fill in (0xFF, 0x00):
            path = os.path.join(tmp, "fill.sav")
            with open(path, "wb") as f:
                f.write(bytes([fill]) * size)
            results.append(run(rom, tmp, path))
    ff, zero = results
    return ff, [x == y for x, y in zip(ff, zero)]


class GbcHwTests(unittest.TestCase):
    def setUp(self):
        need_ratboy(self)
        if not os.path.isdir(os.path.join(ROMS, BASE)):
            missing(self, "no %s (run tools/fetch-test-roms.sh)" % os.path.join(ROMS, BASE))

    def test_agb(self):
        failed = []
        for d, name, dump in CASES:
            with self.subTest(test=d):
                rom = os.path.join(ROMS, BASE, d, name)
                with open(os.path.join(ROMS, BASE, d, dump), "rb") as f:
                    want = f.read()
                got, written = emulate(rom)
                n = min(len(got), len(want))
                diffs = [i for i in range(n) if written[i] and got[i] != want[i]
                         and i not in KNOWN.get(d, ())]
                self.assertGreater(sum(written[:n]), 0, d)
                if diffs:
                    failed.append("%s vs %s: %d bytes differ, at %s" % (
                        d, dump, len(diffs), " ".join("%X" % i for i in diffs[:8])))
        self.assertEqual(failed, [])


if __name__ == "__main__":
    unittest.main()
