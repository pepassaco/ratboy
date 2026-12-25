"""Directed tests of documented sound-unit behaviour that no test ROM on disk decides.

Sources: Pan Docs (https://gbdev.io/pandocs/Audio_Registers.html, Audio_details.html,
Timer_and_Divider_Registers.html) and the gbdev wiki page "Gameboy sound hardware"
(https://gbdev.gg8.se/wiki/articles/Gameboy_sound_hardware, blargg's measurements).

A test marked `expectedFailure` documents an open gap: it states what hardware does and ratboy does
not yet do. Remove the mark with the fix.

Lengths are measured by polling NR52: 4096 M-cycles per length clock, 12 per poll.
"""
import hashlib
import math
import os
import tempfile
import unittest

from harness import fields, need_ratboy, ratboy, rom, run_rom

FRAME_TICKS = 140448


def wr(reg, value):
    return "ld a,$%02x\n ldh ($%02x),a\n" % (value, reg)


ON = wr(0x26, 0x80)
OFF = wr(0x26, 0x00)

# Waits for a length clock (channel 1, two clocks long), so that the frame sequencer's next step is
# one that does not clock the lengths.
SYNC = (wr(0x12, 0xF0) + wr(0x11, 0x3E) + wr(0x14, 0xC0) + """
    sync:
      ldh a,($26)
      and 1
      jr nz,sync
""")

# Counts polls until channel 2 turns off, into $FF80/$FF81.
MEASURE = """
      ld de,0
    wait:
      ldh a,($26)
      and 2
      jr z,done
      inc de
      jr wait
    done:
      ld a,d
      ldh ($80),a
      ld a,e
      ldh ($81),a
"""

END = "spin:\n jr spin\n"

# 2,560 M-cycles: after SYNC, past the sequencer step that does not clock the lengths, so that the
# next step does and a trigger takes no extra length clock.
HALF = """
      ld bc,320
    half:
      dec bc
      ld a,b
      or c
      jr nz,half
"""


def peeks(done, *addresses):
    out = fields(done.stdout)
    return [int(out["peek %04x" % a], 16) for a in addresses]


def length_clocks(high, low):
    # The first clock comes after part of a period, so round up.
    return math.ceil((high * 256 + low) * 12 / 4096)


class HardwareCase(unittest.TestCase):
    def setUp(self):
        need_ratboy(self)

    def run_peek(self, image, model, addresses, frames=60, extra=()):
        args = ["--model", model, "--frames", str(frames), *extra]
        for address in addresses:
            args += ["--peek", "%04x" % address]
        done = run_rom(image, *args)
        self.assertEqual(done.returncode, 0, done.stderr)
        return peeks(done, *addresses)


class LengthZeroOnCgbPowerOn(HardwareCase):
    """gbdev wiki, "Differences", "Length counters and power off": "Always zero at power on
    (CGB-02, CGB-04, CGB-05)". A counter of zero and a full one (64) behave alike at a trigger, but
    not under the extra length clock: enabling a zero counter does nothing, enabling a full one
    takes a step off it.
    """

    def clocks(self, model, cycle_power):
        # Ten rising edges of the length enable, each an extra clock; then trigger and enable.
        body = (ON + wr(0x16, 0x1E)            # 34 length clocks
                + (OFF + ON if cycle_power else "")
                + wr(0x17, 0xF0) + SYNC
                + (wr(0x19, 0x40) + wr(0x19, 0x00)) * 10
                + wr(0x19, 0xC0) + MEASURE + END)
        high, low = self.run_peek(rom(body), model, (0xFF80, 0xFF81))
        return length_clocks(high, low)

    def test_method(self):
        """Without a power cycle: 34, less ten, less the one at the trigger."""
        for model in ("dmg", "cgb"):
            self.assertEqual(self.clocks(model, False), 23)

    def test_dmg_keeps_the_counter(self):
        self.assertEqual(self.clocks("dmg", True), 23)

    def test_cgb_counter_is_zero(self):
        self.assertEqual(self.clocks("cgb", True), 63)


def press_a_movie(image, model, frame, frames):
    return ("rbm 1\nmodel %s\nboot_rom no\nrom_sha256 %s\nstart power-on\nlength %d\ni %d 01\n"
            % (model, hashlib.sha256(image).hexdigest(), frames * FRAME_TICKS, frame * FRAME_TICKS))


class FrameSequencerInStop(HardwareCase):
    """Pan Docs, "Timer and Divider Registers", DIV: reset by `stop`, "and only begins ticking again
    once stop mode ends". The frame sequencer is clocked by DIV (Pan Docs, "Audio Details",
    DIV-APU), so no length counter moves in STOP mode.
    """

    def clocks(self, model, stop):
        # SYNC and HALF: the trigger takes no extra length clock, whatever the phase at $0100.
        body = (ON + SYNC + HALF + wr(0x17, 0xF0) + wr(0x16, 0x36)       # 10 length clocks
                + wr(0x19, 0xC0) + wr(0x00, 0x10)          # select the buttons
                + ("stop\n" if stop else "")
                + MEASURE + wr(0x82, 0x5A) + END)
        image = rom(body)
        with tempfile.TemporaryDirectory(prefix="ratboy_") as tmp:
            path = os.path.join(tmp, "t.gb")
            movie = os.path.join(tmp, "t.rbm")
            with open(path, "wb") as f:
                f.write(image)
            with open(movie, "w", newline="\n") as f:
                f.write(press_a_movie(image, model, 30, 60))
            done = ratboy("run", path, "--model", model, "--movie", movie, "--frames", "60",
                          "--peek", "ff80", "--peek", "ff81", "--peek", "ff82")
        self.assertEqual(done.returncode, 0, done.stderr)
        high, low, finished = peeks(done, 0xFF80, 0xFF81, 0xFF82)
        self.assertEqual(finished, 0x5A, "the program did not get past STOP")
        return length_clocks(high, low)

    def test_method(self):
        for model in ("dmg", "cgb"):
            self.assertEqual(self.clocks(model, False), 10)

    def test_length_frozen_in_stop(self):
        for model in ("dmg", "cgb"):
            # The DIV reset at STOP may itself clock the sequencer once.
            self.assertIn(self.clocks(model, True), (9, 10))


class SilentAtHandover(HardwareCase):
    """The CGB boot ROM's chime is over long before it hands over: channel 1 is still on (NR52 =
    $F1, Pan Docs "Power Up Sequence") but its envelope ($F3) has run down to volume 0, so PCM12
    reads 0. ratboy run with a real boot ROM does show 0; its state for running without one
    triggers the channel afresh, at volume 15.
    """

    def test_channel_1_volume_is_zero_after_boot(self):
        body = """
          ld b,0
          ld de,4000
        next:
          ldh a,($76)
          and 15
          or b
          ld b,a
          dec de
          ld a,d
          or e
          jr nz,next
          ld a,b
          ldh ($80),a
          ldh a,($26)
          ldh ($81),a
        """ + END
        self.assertEqual(self.run_peek(rom(body, cgb=0x80), "cgb", (0xFF80, 0xFF81)), [0, 0xF1])


class Pins(HardwareCase):
    """Documented behaviour ratboy already has and no applicable test ROM shows."""

    # The largest digital output seen in one channel's nibble over several periods.
    def peak(self, setup, port, shift):
        body = (ON + setup + """
          ld b,0
          ld de,2000
        next:
          ldh a,($%02x)
          %s
          and 15
          cp b
          jr c,keep
          ld b,a
        keep:
          dec de
          ld a,d
          or e
          jr nz,next
          ld a,b
          ldh ($80),a
        """ % (port, "swap a" if shift else "nop") + END)
        return self.run_peek(rom(body, cgb=0x80), "cgb", (0xFF80,))[0]

    def test_nr12_increase_mode_writes_step_the_volume(self):
        """"Zombie mode": writing $08 to a channel in increase mode with period 0 adds one, on every
        model tested (gbdev wiki, "Obscure Behavior"; Pan Docs, "Audio Details")."""
        start = wr(0x12, 0x58) + wr(0x13, 0x00) + wr(0x14, 0x87)
        for writes in (0, 3, 12):
            self.assertEqual(self.peak(start + wr(0x12, 0x08) * writes, 0x76, False),
                             (5 + writes) & 15)

    def test_nr12_writes_in_decrease_mode_and_on_direction_change(self):
        """gbdev wiki, "Obscure Behavior" (CGB-02/04), Pan Docs, "Audio Details": +1 if the old
        period was 0 and the envelope still updates, else +2 in decrease mode; then 16 - volume if
        the direction changes. (old NR12, written NR12, volume) from a start volume of 5."""
        for old, new, volume in ((0x50, 0x50, 6), (0x57, 0x57, 7), (0x58, 0x50, 10),
                                 (0x57, 0x5F, 9)):
            start = wr(0x12, old) + wr(0x13, 0x00) + wr(0x14, 0x87)
            self.assertEqual(self.peak(start + wr(0x12, new), 0x76, False), volume,
                             "NR12 $%02x then $%02x" % (old, new))

    def test_rewriting_nr43_does_not_clock_the_noise_register(self):
        """On the DMG-CPU B die the shift counter is a ripple counter that only APU power resets, and
        the LFSR is clocked by the multiplexer NR43 bits 4-7 select from it
        (https://github.com/msinger/dmg-sim, dmg_cpu_b.sv: demo, dose..esep, eryf/etyr/feme): a
        write clocks it only if it raises the multiplexer's output. Shortly after power-on the
        counter's bit 13 is still 0, so rewriting the same value gives no clock."""
        nr43 = 0xDF                             # shift 13, 7-bit, divisor 7: one clock per 0.2 s
        body = (OFF + ON + wr(0x21, 0xF0) + wr(0x22, nr43) + wr(0x23, 0x80)
                + "ld b,0\n ld c,20\n next:\n"
                + wr(0x22, nr43)
                + "ldh a,($77)\n or b\n ld b,a\n dec c\n jr nz,next\n ld a,b\n ldh ($80),a\n" + END)
        self.assertEqual(self.run_peek(rom(body, cgb=0x80), "cgb", (0xFF80,))[0] >> 4, 0)

    def test_noise_shift_14_and_15_give_no_clocks(self):
        """gbdev wiki, "Obscure Behavior"; Pan Docs, NR43. The register stays all ones: silent."""
        def noise(nr43):
            return wr(0x21, 0xF0) + wr(0x22, nr43) + wr(0x23, 0x80)

        self.assertEqual(self.peak(noise(0x00), 0x77, True), 15)
        for shift in (14, 15):
            self.assertEqual(self.peak(noise(shift << 4), 0x77, True), 0)


if __name__ == "__main__":
    unittest.main()
