"""Differential test of the Lean model of the sound unit (lean/RatboyModel/Apu/) against the Rattle
code (crates/apu), through tools/apucheck.

Random operation streams are piped into both executables; their traces must be the same bytes.
Every line holds the whole saved state, PCM12/34, the levels and the reads of $FF10-$FF3F.

    APUCHECK       the Rattle tool (default: build/apucheck, or on Windows the one in WSL,
                   ~/rb/work/build/$RATBOY_OUT/apucheck)
    LEAN_APUCHECK  the Lean executable (default lean/.lake/build/bin/ratboy-apu-check)
    RATBOY_DIFF_CASES  cases per stream (default 3000)

The test is skipped if either executable is missing (the sandbox has no Lean), and fails instead
with RATBOY_REQUIRE_ROMS.
"""
import os
import random
import struct
import unittest

from harness import missing
from test_timercheck import compare, lean_command, tool_command

CASES = int(os.environ.get("RATBOY_DIFF_CASES", "3000"))

NR52 = 0x26


def write(lo, value):
    return bytes((0, lo, value))


def length(code, n):
    return struct.pack("<BI", code, n)


def freq_byte(rng):
    """Low frequency byte, mostly high (short periods, many generator events)."""
    return rng.choice((0xFF, 0xFE, 0xF0, 0xC0, rng.randrange(256)))


def register_value(rng, lo):
    """A value for register $FF00+lo, biased towards what starts channels and makes events near."""
    if lo in (0x11, 0x16, 0x20):                       # NRx1: duty and length
        return (rng.randrange(4) << 6) | rng.choice((0x3F, 0x3F, 0x3E, 0x3D, rng.randrange(64)))
    if lo == 0x1B:                                     # NR31
        return rng.choice((0xFF, 0xFF, 0xFE, rng.randrange(256)))
    if lo in (0x12, 0x17, 0x21):                       # NRx2
        return rng.choice((0xF0, 0xF1, 0x09, 0x08, 0x00, 0x17, 0xA9, rng.randrange(256)))
    if lo in (0x14, 0x19, 0x1E, 0x23):                 # NRx4: trigger, length enable
        return (rng.choice((0x80, 0x80, 0)) | rng.choice((0x40, 0))
                | rng.choice((7, 7, 6, rng.randrange(8))) | rng.choice((0, 0, 0x38)))
    if lo in (0x13, 0x18, 0x1D):
        return freq_byte(rng)
    if lo == 0x10:                                     # NR10
        return rng.choice((0x11, 0x19, 0x21, 0x00, 0x08, 0x70, 0x0F, rng.randrange(256)))
    if lo == 0x1A:
        return rng.choice((0x80, 0x80, 0x00, rng.randrange(256)))
    if lo == 0x22:                                     # NR43
        return rng.choice((0x00, 0x08, 0x01, 0x10, 0xE0, 0xF0, rng.randrange(256)))
    return rng.randrange(256)


def operation(rng):
    pick = rng.randrange(100)
    if pick < 40:
        lo = rng.randrange(0x10, 0x26)
        return write(lo, register_value(rng, lo))
    if pick < 43:
        return write(rng.randrange(0x30, 0x40), rng.randrange(256))        # wave RAM
    if pick < 45:
        return write(NR52, rng.choice((0x80, 0x80, 0x80, 0x00, rng.randrange(256))))
    if pick < 46:
        return write(rng.choice((0x0F, 0x15, 0x1F, 0x27, 0x2F, 0x40)), rng.randrange(256))
    if pick < 63:
        n = rng.choice((rng.randrange(1, 9), rng.randrange(1, 9), rng.randrange(1, 80),
                        rng.randrange(1, 2000)))
        return length(1, n)
    if pick < 82:
        n = rng.choice((rng.randrange(1, 9), rng.randrange(1, 300), rng.randrange(1, 20000),
                        rng.randrange(1, 70000), 16384 * rng.randrange(1, 5) - rng.randrange(8),
                        rng.randrange(1, 400000)))
        if rng.randrange(500) == 0:
            n = rng.randrange(1, 4000000)
        return length(2, n)
    if pick < 85:
        return bytes((3,))
    if pick < 87:
        return bytes((4, rng.randrange(2)))
    if pick < 92:
        addr = rng.choice((rng.randrange(0xFF10, 0xFF40), rng.randrange(0x10000), 0xFF26))
        return struct.pack("<BH", 5, addr)
    if pick < 94:
        at = rng.choice((0xFFFF, rng.randrange(200)))
        keep = rng.choice((0xFFFF, 0xFFFF, rng.randrange(200)))
        return struct.pack("<BHBH", 6, at, rng.choice((0, 1, 2, rng.randrange(256))), keep)
    # A channel set up whole and triggered.
    ch = rng.randrange(4)
    regs = ((0x10, 0x11, 0x12, 0x13, 0x14), (0x16, 0x17, 0x18, 0x19),
            (0x1A, 0x1B, 0x1C, 0x1D, 0x1E), (0x20, 0x21, 0x22, 0x23))[ch]
    out = b""
    for lo in regs:
        value = register_value(rng, lo)
        if lo in (0x14, 0x19, 0x1E, 0x23):
            value |= 0x80
        if lo in (0x12, 0x17, 0x21):
            value |= rng.choice((0x80, 0xF0, 0))
        if lo == 0x1A:
            value = 0x80
        out += write(lo, value)
    return out


def apu_stream(rng, cases):
    out = bytearray(b"APU0")
    for _ in range(cases):
        out += bytes((rng.choice((0, 0, 0, 1, 2)), rng.randrange(6)))
        out += bytes(rng.randrange(256) for _ in range(16))
        ops = [write(NR52, 0x80)] if rng.random() < 0.85 else []
        for _ in range(rng.randrange(15, 80)):
            ops.append(operation(rng))
        # A whole-channel setup is several operations; count what was written.
        sizes = {0: 3, 1: 5, 2: 5, 3: 1, 4: 2, 5: 3, 6: 6}
        flat = b"".join(ops)
        count, at = 0, 0
        while at < len(flat):
            at += sizes[flat[at]]
            count += 1
        out += struct.pack("<H", count) + flat
    return bytes(out)


class ApuDifferential(unittest.TestCase):
    def setUp(self):
        self.tool = tool_command("apucheck")
        self.lean = lean_command("LEAN_APUCHECK", "ratboy-apu-check")
        if not self.tool or not self.lean:
            missing(self, "apucheck or the Lean checker is not built")

    def test_operations(self):
        data = apu_stream(random.Random(3), CASES)
        lines = compare(self, self.tool, self.lean, data)
        self.assertGreater(lines, CASES * 15)


if __name__ == "__main__":
    unittest.main()
