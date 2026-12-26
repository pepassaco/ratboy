"""Directed tests for the Game Boy Advance family console (`--model agb`: a Game Boy Advance, Game Boy
Advance SP or Game Boy Player running GB/GBC software), where its CGB core differs from the CPU
CGB-C. Expected values are what the cited source says such a console does; each test also runs the
same program on the CGB where that shows the difference.

Sources:
    PD      Pan Docs, https://gbdev.io/pandocs/
    TCAGBD  AntonioND, The Cycle-Accurate Game Boy Docs,
            https://github.com/AntonioND/giibiiadvance/blob/master/docs/TCAGBD.pdf
    HWT     AntonioND, gbc-hw-tests, https://github.com/AntonioND/gbc-hw-tests (cartridge RAM dumps
            measured on real units: real_gba.sav = Game Boy Advance, real_gba_sp.sav = Game Boy
            Advance SP, real_gbc.sav = CGB)
    SS      SameSuite, https://github.com/LIJI32/SameSuite

Runs without a boot ROM.
"""
import os
import re
import tempfile
import unittest

from harness import need_ratboy, ratboy, rom

DONE = "\n ld b,b\nhang: jr hang\n"
WRAM = 0xC000

# Waits for VBlank and turns the LCD off, so that OAM and $FEA0-$FEFF are never blocked.
LCD_OFF = """
wait_vbl: ldh a,($44)
 cp 144
 jr nz,wait_vbl
 xor a
 ldh ($40),a
"""


class Probe(unittest.TestCase):
    def setUp(self):
        need_ratboy(self)

    def probe(self, source, count, model, frames=60):
        """Runs `source` on a CGB-mode cartridge and returns the `count` bytes it left at $C000."""
        image = rom(source + DONE, cgb=0x80)
        peeks = [WRAM + i for i in range(count)]
        with tempfile.TemporaryDirectory(prefix="ratboy_") as tmp:
            path = os.path.join(tmp, "t.gb")
            with open(path, "wb") as f:
                f.write(image)
            options = [x for a in peeks for x in ("--peek", "%x" % a)]
            res = ratboy("run", path, "--mooneye", "--model", model, "--frames", str(frames),
                         *options)
        got = {int(a, 16): int(b, 16) for a, b in re.findall(r"peek (\w+): (\w+)", res.stdout)}
        self.assertEqual(len(got), count, (res.returncode, res.stdout, res.stderr))
        return [got[a] for a in peeks]


# --- $FEA0-$FEFF -------------------------------------------------------------

class Unusable(Probe):
    # PD "Memory Map", "FEA0-FEFF range": "On CGB revision E, AGB, AGS, and GBP, it returns the high
    # nibble of the lower address byte twice, e.g. FFAx returns $AA, FFBx returns $BB". HWT
    # memory/oam_echo_ram_read: the pattern written to $FEA0-$FEFF reads back on the CGB, while the
    # Game Boy Advance and Game Boy Advance SP dumps read $AA.. $FF there (writes are ignored).
    SOURCE = LCD_OFF + """
 ld a,$55
 ld ($fea0),a
 ld a,$44
 ld ($feb8),a
 ld a,$66
 ld ($fec3),a
 ld a,($fea0)
 ld ($c000),a
 ld a,($feb8)
 ld ($c001),a
 ld a,($fec3)
 ld ($c002),a
 ld a,($fed7)
 ld ($c003),a
 ld a,($feef)
 ld ($c004),a
 ld a,($feff)
 ld ($c005),a
"""

    def test_reads_high_nibble_twice_and_ignores_writes(self):
        self.assertEqual(self.probe(self.SOURCE, 6, "agb"), [0xAA, 0xBB, 0xCC, 0xDD, 0xEE, 0xFF])

    def test_cgb_c_stores_writes(self):
        # The CGB-C's RAM there, with address bits 3 and 4 ignored ($FEB8 aliases $FEA0).
        got = self.probe(self.SOURCE, 3, "cgb")
        self.assertEqual(got, [0x44, 0x44, 0x66])


# --- RP ($FF56) --------------------------------------------------------------

class Infrared(Probe):
    # PD "CGB Registers", "FF56 - RP": "the GBA does not include an infra-red port", so the read
    # data bit (bit 1) always reads 1. HWT memory/misc_rw_registers_gbc_mode, Game Boy Advance SP
    # dump: writing $00-$FF reads back (value & $C1) | $3E, bit 1 set for every value (the CGB
    # dump reads bit 1 = 0 after writes of $80-$BF).
    VALUES = [0x00, 0x01, 0x02, 0x3D, 0x40, 0x41, 0x80, 0x81, 0x82, 0xBD, 0xBF, 0xC0, 0xC1, 0xFF]

    def test_read_data_bit_always_reads_1(self):
        source = ""
        for i, v in enumerate(self.VALUES):
            source += " ld a,$%02x\n ldh ($56),a\n ldh a,($56)\n ld ($%04x),a\n" % (v, WRAM + i)
        got = self.probe(source, len(self.VALUES), "agb")
        self.assertEqual(got, [(v & 0xC1) | 0x3E for v in self.VALUES])


# --- Wave RAM while channel 3 plays ----------------------------------------

class WaveRam(Probe):
    # PD "Audio Registers", wave RAM: accessing it while channel 3 is active, "On AGB, reads return
    # $FF, and writes are ignored" (source: SS apu/channel_3/channel_3_wave_ram_locked_write.asm,
    # "Except on AGB, where the write is simply ignored"). PD NR30: turning the DAC off turns the
    # channel off. Wave RAM is filled with $00, $11, .. $FF, channel 3 is started (frequency 2047),
    # every wave RAM byte is read and then written with $34 while it plays, then it is stopped and
    # wave RAM read again.
    def source(self):
        out = " ld a,$80\n ldh ($26),a\n"
        for i in range(16):
            out += " ld a,$%02x\n ldh ($%02x),a\n" % (i * 0x11, 0x30 + i)
        out += " ld a,$80\n ldh ($1a),a\n ld a,$ff\n ldh ($1d),a\n ld a,$87\n ldh ($1e),a\n"
        for i in range(16):
            out += " ldh a,($%02x)\n ld ($%04x),a\n" % (0x30 + i, WRAM + i)
        out += " ld a,$34\n"
        for i in range(16):
            out += " ldh ($%02x),a\n" % (0x30 + i)
        out += " ldh a,($26)\n ld ($%04x),a\n xor a\n ldh ($1a),a\n" % (WRAM + 16)
        for i in range(16):
            out += " ldh a,($%02x)\n ld ($%04x),a\n" % (0x30 + i, WRAM + 17 + i)
        return out

    def test_locked_while_channel_3_plays(self):
        got = self.probe(self.source(), 33, "agb")
        self.assertEqual(got[0:16], [0xFF] * 16)
        self.assertEqual(got[16] & 0x84, 0x84)  # NR52: channel 3 still on
        self.assertEqual(got[17:33], [i * 0x11 for i in range(16)])

    def test_cgb_c_reaches_the_byte_channel_3_reads(self):
        # On the CGB the reads see wave RAM and the writes land in it (at the byte channel 3 reads).
        got = self.probe(self.source(), 33, "cgb")
        self.assertNotEqual(got[0:16], [0xFF] * 16)
        self.assertIn(0x34, got[17:33])


# --- TAC writes --------------------------------------------------------------

def tac_rows(first, enable, second, rows=16):
    """For each row: TIMA = 0, TAC = `first`, DIV reset, TAC = `enable` (if not None), `row` NOPs,
    then TAC = `second` and TIMA is read into $C000 + row. Each row reaches the last write one
    M-cycle (4 counter clocks) later than the row before, so 16 rows cover 64 counter values."""
    out = ""
    for i in range(rows):
        out += " xor a\n ldh ($05),a\n ld a,$%02x\n ldh ($07),a\n ldh ($04),a\n" % first
        if enable is not None:
            out += " ld a,$%02x\n ldh ($07),a\n" % enable
        out += " nop\n" * i
        out += " ld a,$%02x\n ldh ($07),a\n ldh a,($05)\n ld ($%04x),a\n" % (second, WRAM + i)
        out += " ld a,$%02x\n ldh ($07),a\n" % first
    return out


class TacWrite(Probe):
    # HWT timers/tac_set_everything, tac_set_enabled, tac_set_disabled against the Game Boy Advance
    # dump (real_gba.sav), fitted over every cell (timer.rt `agb_tac_tick`; tests/test_gbchw.py runs
    # the ROMs): with o and n the counter bits the old and the new select pick (select 00: bit 9,
    # 01: bit 3, 10: bit 5, 11: bit 7), a write that enables the timer ticks TIMA exactly once iff
    # o && !n, or from select 01 to 10 iff o && !(n && bit 9), whether or not the timer was on
    # before. The CGB ticks only through the ordinary falling edge of a timer that was on (o && !n).
    # PD "Timer obscure behaviour": colour models vary. Each test runs the same rows on both
    # consoles and compares TIMA (`extra` = AGB - CGB).
    def extra(self, first, enable, second):
        source = tac_rows(first, enable, second)
        agb = self.probe(source, 16, "agb")
        cgb = self.probe(source, 16, "cgb")
        return [a - c for a, c in zip(agb, cgb)], cgb

    def assert_runs(self, extra, period, ones):
        """`extra` is 0 or 1, periodic with `period` rows, one run of `ones` 1s per period."""
        self.assertEqual(sorted(set(extra)), [0, 1], extra)
        for i in range(16 - period):
            self.assertEqual(extra[i], extra[i + period], extra)
        self.assertEqual(sum(extra[:period]), ones, extra)
        cycle = extra[:period]
        starts = [i for i in range(period) if cycle[i] == 1 and cycle[i - 1] == 0]
        self.assertEqual(len(starts), 1, extra)

    def test_disabled_to_enabled_16_to_1024_clocks(self):
        # Select 01 -> 00 (TAC $01 -> $04): ticks when bit 3 was 1 (bit 9 is 0 here). GBA dump:
        # 96 of 96 such cells; CGB dump: 0 of 96.
        extra, cgb = self.extra(0x01, None, 0x04)
        self.assertEqual(cgb, [0] * 16)
        self.assert_runs(extra, 4, 2)

    def test_disabled_to_enabled_16_to_64_clocks(self):
        # Select 01 -> 10 (TAC $01 -> $06): ticks when bit 3 was 1, whatever bit 5 (bit 9 is 0).
        # (In the later rows bit 5 falls before TIMA is read, an ordinary tick on both consoles.)
        extra, _ = self.extra(0x01, None, 0x06)
        self.assert_runs(extra, 4, 2)

    def test_enabled_16_to_64_clocks_ticks_once_more(self):
        # Timer on, select 01 -> 10 (TAC $05 -> $06): no ordinary falling edge (bit 5 is the new
        # input, and is 1), but the Game Boy Advance ticks when bits 3 and 5 are both 1 and bit 9 is
        # 0: counter values 40-47 and 56-63 of every 64, rows r, r+1, r+4, r+5 of the 16.
        extra, _ = self.extra(0x01, 0x05, 0x06)
        ones = [i for i in range(16) if extra[i] == 1]
        self.assertEqual(sum(extra), 4, extra)
        self.assertTrue(any(sorted(ones) == sorted((r + k) % 16 for k in (0, 1, 4, 5))
                            for r in range(16)), extra)

    def test_enabled_falling_edge_ticks_once(self):
        # Timer on, select 01 -> 00 (TAC $05 -> $04): the ordinary falling edge ticks when bit 3
        # was 1, on both consoles, and the Game Boy Advance adds nothing (r717 ticks twice).
        extra, cgb = self.extra(0x01, 0x05, 0x04)
        self.assertEqual(extra, [0] * 16)
        self.assertNotEqual(cgb, [cgb[0]] * 16)

    def test_disabling_write_is_the_same(self):
        # A write that turns the timer off (TAC $05 -> $00) behaves as on the CGB.
        extra, _ = self.extra(0x01, 0x05, 0x00)
        self.assertEqual(extra, [0] * 16)


if __name__ == "__main__":
    unittest.main()
