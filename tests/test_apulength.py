"""The length counters across an NR52 power cycle, measured through the console.

Channel 2 is triggered with its length counter enabled and the program counts until NR52 shows it
off: 4096 M-cycles per length clock, 24 per poll.

- Written while the APU is off: a DMG takes the write and keeps it, a CGB ignores it. blargg
  dmg_sound/08 and 11 ("While powered off, writes to NR41 are NOT ignored") and cgb_sound agree.
- Loaded before power-off: a DMG's length counters are not touched by power, so the channel still
  stops after the 34 clocks loaded; a CGB's counter ends full (64). Sources: Pan Docs, "Audio
  Registers", NR52 (registers are cleared and read-only, "... and the length timers (in AUD*LEN)
  on monochrome models" excepted); gbdev wiki, "Gameboy sound hardware", Power Control
  (DMG-03/05/06, MGB-01: "Preserved and can be written while off"). All four counters, the wave
  channel's 8-bit one included; the duty bits are cleared with the registers.
  Gambatte-Speedrun r717 refills them on the DMG too (docs/oracle.md, known differences).
  No test ROM decides it: blargg 08 and 11 load their lengths with the APU already off (08's
  fill_apu_regs writes 0 over $FF10-$FF2F, NR52 included).
"""
import math
import unittest

from harness import fields, need_ratboy, rom, run_rom

LOAD = "ld a,$de\n ldh ($16),a\n"          # 64 - $1E = 34 length clocks
OFF = "xor a\n ldh ($26),a\n"
ON = "ld a,$80\n ldh ($26),a\n"


# NRx1, (register, value) that powers the DAC, value written to NRx1, NRx4, then the length
# clocks after a power cycle on (DMG, CGB).
CHANNELS = {
    1: (0x11, (0x12, 0xF0), 0xDE, 0x14, (34, 64)),
    2: (0x16, (0x17, 0xF0), 0xDE, 0x19, (34, 64)),
    3: (0x1B, (0x1A, 0x80), 0xC0, 0x1E, (64, 256)),
    4: (0x20, (0x21, 0xF0), 0x1E, 0x23, (34, 64)),
}


def program(body, channel=2, dac=(0x17, 0xF0), trigger=0x19):
    # Another pulse channel runs out its length first, then 2,560 M-cycles pass: the next sequencer
    # step clocks the lengths, so the trigger below takes no extra length clock, whatever the phase
    # at $0100.
    length, envelope, control, bit = (0x16, 0x17, 0x19, 2) if channel == 1 else (0x11, 0x12, 0x14, 1)
    return rom("""
      ld a,$80
      ldh ($26),a
      %s
      ld a,$f0
      ldh ($%02x),a
      ld a,$3e
      ldh ($%02x),a
      ld a,$c0
      ldh ($%02x),a
    sync:
      ldh a,($26)
      and %d
      jr nz,sync
      ld bc,320
    half:
      dec bc
      ld a,b
      or c
      jr nz,half
      ld a,$%02x
      ldh ($%02x),a
      ld a,$c0
      ldh ($%02x),a
      ld de,0
    wait:
      ldh a,($26)
      and %d
      jr z,done
      inc de
      nop
      nop
      nop
      nop
      nop
      nop
      nop
      nop
      nop
      nop
      nop
      nop
      jr wait
    done:
      ld a,d
      ldh ($80),a
      ld a,e
      ldh ($81),a
    spin:
      jr spin
    """ % (body, envelope, length, control, bit, dac[1], dac[0], trigger, 1 << (channel - 1)))


class LengthAcrossPower(unittest.TestCase):
    def setUp(self):
        need_ratboy(self)

    def clocks(self, model, body, *channel):
        done = run_rom(program(body, *channel), "--model", model, "--frames", "90",
                       "--peek", "ff80", "--peek", "ff81")
        out = fields(done.stdout)
        polls = int(out["peek ff80"], 16) * 256 + int(out["peek ff81"], 16)
        # The first clock comes after part of a period, so round up.
        return math.ceil(polls * 24 / 4096)

    def test_loaded_and_left_on(self):
        for model in ("dmg", "cgb"):
            self.assertEqual(self.clocks(model, LOAD), 34)

    def test_written_while_off(self):
        self.assertEqual(self.clocks("dmg", OFF + LOAD + ON), 34)
        self.assertEqual(self.clocks("cgb", OFF + LOAD + ON), 64)

    def test_loaded_before_power_off(self):
        self.assertEqual(self.clocks("dmg", LOAD + OFF + ON), 34)
        self.assertEqual(self.clocks("cgb", LOAD + OFF + ON), 64)

    def test_every_counter_survives_on_dmg(self):
        """Each channel: load its length, power off and on, trigger with the length enabled."""
        for channel, (length, dac, value, trigger, clocks) in CHANNELS.items():
            load = "ld a,$%02x\n ldh ($%02x),a\n" % (value, length)
            for model, expected in (("dmg", clocks[0]), ("cgb", clocks[1])):
                got = self.clocks(model, load + OFF + ON, channel, dac, trigger)
                self.assertEqual(got, expected, (channel, model))


if __name__ == "__main__":
    unittest.main()
