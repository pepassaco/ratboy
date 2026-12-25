"""Differential test of the Lean model of the console glue (lean/RatboyModel/Gb/{Bus,Serial,
Joypad,Power}.lean) against crates/gb, through tools/consolecheck.

Random bus reads and writes, joypad and serial activity, power cycles and hard resets go through
the real crates/gb; the Lean model replays them and must print the same results and state hashes.
The PPU and APU are not modelled: what they would answer is taken from the Rattle run. The DMA and HDMA
functions are the model's own (Gb/Dma.lean, Gb/Hdma.lean).

    CONSOLECHECK       the Rattle tool (default as for timercheck)
    LEAN_CONSOLECHECK  the Lean executable (default lean/.lake/build/bin/ratboy-console-check)
    RATBOY_DIFF_CASES    cases (default 3000)
    RATBOY_DIFF_TIMEOUT  seconds per checker run (default 900)

The test is skipped if either executable is missing (the sandbox has no Lean), and fails instead
with RATBOY_REQUIRE_ROMS set.
"""
import os
import random
import struct
import subprocess
import unittest

from test_timercheck import CASES, lean_command, tool_command

CART_TYPES = (0x00, 0x09, 0x03, 0x06, 0x10, 0x13, 0x1B, 0x1E, 0x1A, 0xFF, 0xFE, 0x0D)
ADDRESSES = (0xFF00, 0xFF01, 0xFF02, 0xFF04, 0xFF05, 0xFF06, 0xFF07, 0xFF0F, 0xFF40, 0xFF41,
             0xFF46, 0xFF47, 0xFF4C, 0xFF4D, 0xFF4F, 0xFF50, 0xFF51, 0xFF55, 0xFF56, 0xFF68,
             0xFF69, 0xFF6A, 0xFF6B, 0xFF6C, 0xFF70, 0xFF72, 0xFF73, 0xFF74, 0xFF75, 0xFF76,
             0xFF77, 0xFFFF)


def address(rng):
    pick = rng.randrange(12)
    if pick < 4:
        return rng.choice(ADDRESSES)
    if pick == 4:
        return rng.randrange(0xFF00, 0x10000)
    if pick == 5:
        return rng.randrange(0xFE00, 0xFF00)
    if pick == 6:
        return rng.randrange(0xC000, 0xFE00)
    if pick == 7:
        return rng.choice((0x0000, 0x2000, 0x3000, 0x4000, 0x6000)) + rng.randrange(0x1000)
    if pick == 8:
        return rng.randrange(0xA000, 0xC000)
    if pick == 9:
        return rng.choice((0x0000, 0x0080, 0x00FF, 0x0100, 0x01FF, 0x0200, 0x08FF, 0x0900))
    return rng.randrange(0x10000)


def value(rng, addr):
    if addr == 0xFF02:
        return rng.choice((0x80, 0x81, 0x83, 0x01, 0x00, rng.randrange(256)))
    if addr < 0x2000:
        return rng.choice((0x0A, 0x00, rng.randrange(256)))
    if addr in (0xFF4C, 0xFF50):
        return rng.choice((0x00, 0x01, 0x04, 0x80, 0x11, rng.randrange(256)))
    return rng.randrange(256)


def op(code, addr, v):
    return struct.pack("<BHB", code, addr, v)


def serial_scene(rng):
    """An internal-clock transfer, some of it, then a DIV write at and around the half period."""
    fast = rng.random() < 0.3
    half = 4 if fast else 128
    ticks = rng.randrange(8) * 2 * half + rng.choice((0, half - 1, half, half + 1))
    return [op(0, 0xFF04, 0), op(0, 0xFF02, 0x83 if fast else 0x81), op(4, max(ticks, 1), 0),
            op(0, 0xFF04, 0), op(4, rng.choice((half, 3 * half, 16 * half)), 0), op(1, 0xFF02, 0),
            op(1, 0xFF01, 0), op(1, 0xFF0F, 0)]


def hdma_scene(rng):
    """HBlank or general DMA started with the LCD off or on, then the LCD switched."""
    start = rng.choice((0x80, 0x80, 0x00)) | rng.randrange(0x80)
    return [op(0, 0xFF40, rng.choice((0x00, 0x00, 0x91))), op(0, 0xFF51, rng.randrange(256)),
            op(0, 0xFF53, rng.randrange(256)), op(0, 0xFF55, start), op(1, 0xFF55, 0),
            op(0, 0xFF40, 0x91), op(1, 0xFF55, 0),
            op(0, 0xFF55, rng.choice((0x00, 0x80, rng.randrange(256)))), op(1, 0xFF55, 0)]


def operation(rng):
    code = rng.choice((0,) * 10 + (1,) * 8 + (2, 2, 3, 3, 4, 4, 5, 6, 7, 8, 9, 9, 10, 10, 11, 12, 12))
    a = address(rng)
    v = value(rng, a)
    if code == 4:
        a = rng.choice((1, 16, 120, 127, 128, 129, 512, 3840, 4096, 4200, rng.randrange(1, 700)))
    elif code == 7:
        v = rng.choice((1, 2, 3, 31, 32, 33, 255))
    elif code == 9:
        a = rng.randrange(0x10000) if rng.random() < 0.5 else rng.choice((0, 0x0101, 0x1F1F))
        v = rng.randrange(256)
    elif code == 12:
        a = rng.randrange(162) | (rng.choice((0x00, 0x80, 0xC0, 0xD0, 0xE0, rng.randrange(256))) << 8)
        v = rng.randrange(256)
    elif code in (3, 5):
        v = rng.randrange(256)
    elif code == 0 and a == 0xFF50 and rng.random() < 0.7:
        v = 0x00
    return op(code, a, v)


def console_case(rng):
    counter = rng.choice((8, 0, 0xFFFF, 0x1FF0, rng.randrange(0x10000)))
    head = struct.pack("<BHBBBBBHB", rng.randrange(2), counter, rng.choice(CART_TYPES),
                       rng.randrange(6), rng.choice((0x00, 0x80, 0xC0)), rng.randrange(256),
                       rng.randrange(256), rng.choice((0, 0, 0x100, 0x800)), rng.randrange(256))
    ops = []
    if rng.random() < 0.3:  # the boot ROM's way into DMG compatibility mode
        ops += [op(0, 0xFF4C, 0x04), op(0, 0xFF50, 0x01), op(1, 0xFF6C, 0), op(1, 0xFF6B, 0)]
    count = rng.randrange(40, 160)
    while len(ops) < count:
        pick = rng.random()
        if pick < 0.03:
            ops += serial_scene(rng)
        elif pick < 0.05:
            ops += hdma_scene(rng)
        else:
            ops.append(operation(rng))
    return head + struct.pack("<H", len(ops)), ops


def run(command, data):
    limit = int(os.environ.get("RATBOY_DIFF_TIMEOUT", "900"))
    done = subprocess.run(command, input=data, capture_output=True, timeout=limit)
    if done.returncode != 0:
        raise AssertionError((command, done.returncode, done.stderr[-2000:]))
    return done.stdout.decode("ascii").split("\n")[:-1]


def same(rattle, model):
    """Equal lines, where the Rattle side's "routes" may be ambiguous."""
    a, b = rattle.split(" "), model.split(" ")
    if len(a) != len(b):
        return False
    for x, y in zip(a, b):
        if x == y:
            continue
        # two characters, PPU then APU: X = either, O = changed some other way (not the write)
        if len(x) == 2 and len(y) == 2 and set(x) <= set("WNXO") and set(y) <= set("WN"):
            if all(p == q or p == "X" or (p == "O" and q == "N") for p, q in zip(x, y)):
                continue
        return False
    return True


class ConsoleDifferential(unittest.TestCase):
    def setUp(self):
        self.tool = tool_command("consolecheck")
        self.lean = lean_command("LEAN_CONSOLECHECK", "ratboy-console-check")
        if not self.tool or not self.lean:
            missing = "consolecheck or the Lean checker is not built"
            if os.environ.get("RATBOY_REQUIRE_ROMS"):
                self.fail(missing)
            self.skipTest(missing)

    def test_bus_power_joypad_serial(self):
        rng = random.Random(3)
        cases = [console_case(rng) for _ in range(CASES)]
        real = run(self.tool, b"CON0" + b"".join(h + b"".join(ops) for h, ops in cases))
        replay = bytearray(b"CON1")
        expected = []
        line = 0
        refused = 0
        for head, ops in cases:
            replay += head
            if real[line] == "refused":
                refused += 1
                expected.append(real[line])
                line += 1
                replay += b"".join(op + bytes(12) for op in ops)
                continue
            expected.append(real[line].split("|", 1)[1])
            line += 1
            for op in ops:
                oracle, rest = real[line].split("|", 1)
                line += 1
                replay += op + bytes(int(x) for x in oracle.split())
                expected.append(rest)
        self.assertEqual(line, len(real))
        model = run(self.lean, bytes(replay))
        for i, (a, b) in enumerate(zip(expected, model)):
            if not same(a, b):
                self.fail("line %d differs: rattle %r, lean %r" % (i, a, b))
        self.assertEqual(len(expected), len(model))
        self.assertLess(refused * 10, CASES + 10)


if __name__ == "__main__":
    unittest.main()
