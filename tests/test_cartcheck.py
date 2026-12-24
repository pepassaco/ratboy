"""Differential test of the Lean cartridge model (lean/RatboyModel/Cart) against crates/cart,
through tools/cartcheck.

Random images of every board (and a few the loader refuses) and random bus, clock, power and save
file operations are piped into both executables; their traces must be the same bytes.

    CARTCHECK       the Rattle tool (default as TIMERCHECK in test_timercheck.py)
    LEAN_CARTCHECK  the Lean executable (default lean/.lake/build/bin/ratboy-cart-check)
    RATBOY_DIFF_CASES  cases (default 3000)

The test is skipped if either executable is missing (the sandbox has no Lean).
"""
import collections
import random
import struct
import unittest

from test_timercheck import CASES, compare, lean_command, tool_command

BANK = 0x4000
KINDS = (0x00, 0x08, 0x09, 0x01, 0x02, 0x03, 0x03, 0x05, 0x06, 0x0B, 0x0C, 0x0D,
         0x0F, 0x10, 0x10, 0x11, 0x12, 0x13, 0x19, 0x1A, 0x1B, 0x1C, 0x1D, 0x1E,
         0xFE, 0xFE, 0xFF, 0x20)
NAMES = {0x00: "plain", 0x08: "plain", 0x09: "plain", 0x01: "mbc1", 0x02: "mbc1", 0x03: "mbc1",
         0x05: "mbc2", 0x06: "mbc2", 0x0B: "mmm01", 0x0C: "mmm01", 0x0D: "mmm01",
         0x0F: "mbc3", 0x10: "mbc3", 0x11: "mbc3", 0x12: "mbc3", 0x13: "mbc3",
         0x19: "mbc5", 0x1A: "mbc5", 0x1B: "mbc5", 0x1C: "mbc5", 0x1D: "mbc5", 0x1E: "mbc5",
         0xFE: "huc3", 0xFF: "huc1"}
SECOND = 32768
DAY = 86400 * SECOND


def header(patches, base, kind, ram_code):
    patches[base + 0x104] = 0x11            # any bytes will do for the two headers to match
    patches[base + 0x133] = 0x22
    patches[base + 0x147] = kind
    patches[base + 0x149] = ram_code
    patches[base + 0x14D] = (-(kind + ram_code) - 25) & 0xFF


def image(rng, kind):
    """(length, {offset: byte}) of a cartridge image."""
    banks = rng.choice((2, 2, 2, 4, 4, 8, 8, 16, 32, 32, 64))
    if rng.random() < 0.02:
        banks = rng.choice((128, 256, 512))
    length = banks * BANK
    if rng.random() < 0.05:                 # not a power of two: the loader pads
        length -= rng.randrange(1, BANK)
    if rng.random() < 0.01:
        length = rng.choice((0x100, 0x14F, 0x150, 512 * BANK + 1))
    patches = {}
    for b in range(min(length // BANK, 512)):
        patches[b * BANK] = b & 0xFF
        patches[b * BANK + 1] = b >> 8
    ram_code = rng.choice((0, 1, 2, 3, 3, 3, 4, 5, 6))
    if length < 0x150:
        return length, {k: v for k, v in patches.items() if k < length}
    header(patches, 0, kind, ram_code)
    if length >= 32 * BANK and kind in (1, 2, 3) and rng.random() < 0.5:
        header(patches, 16 * BANK, kind, ram_code)          # the multicart wiring
    if 0x0B <= kind <= 0x0D and length == banks * BANK and banks > 2 and rng.random() < 0.6:
        header(patches, length - 2 * BANK, kind, ram_code)  # the menu at the end
        if rng.random() < 0.5:
            header(patches, 0, 0x01, ram_code)
    return length, {k: v for k, v in patches.items() if k < length}


def ram_address(rng):
    return 0xA000 + rng.choice((0, 0, 1, 2, 0x1FF, 0x200, 0x1FFF, rng.randrange(0x2000)))


def ticks(rng):
    return rng.choice((
        rng.randrange(100), SECOND - rng.randrange(4), 59 * SECOND, 60 * SECOND - 1,
        3600 * SECOND - 1, DAY - 1, 255 * DAY + DAY - 1, 511 * DAY + DAY - 1,
        rng.randrange(1 << 30), rng.randrange(1 << 48), (1 << 64) - 1 - rng.randrange(100)))


def clock_bytes(rng):
    n = rng.choice((0, 3, 4, 5, 8, 9, 12, 21, 22, 23, 268, rng.randrange(300)))
    return bytes(rng.randrange(256) for _ in range(n))


class Ops:
    def __init__(self):
        self.body = bytearray()
        self.count = 0

    def add(self, code, payload=b""):
        self.body.append(code)
        self.body += payload
        self.count += 1

    def write(self, addr, value):
        self.add(0, struct.pack("<HB", addr, value))

    def read(self, addr):
        self.add(1, struct.pack("<H", addr))


def operation(rng, ops, board):
    pick = rng.randrange(24)
    value = rng.choice((0x0A, 0x0A, 0, 1, 2, 3, 4, 8, 9, 0x0C, 0x0B, 0x0E, 0x40, 0x80, 0xFF,
                        rng.randrange(256), rng.randrange(256)))
    if pick < 5:
        ops.write(rng.randrange(0x8000), value)
    elif pick == 5:
        ops.write(rng.randrange(0x2000), rng.choice((0x0A, 0x0A, value)))
    elif pick < 8:
        ops.write(ram_address(rng), rng.randrange(256))
    elif pick < 11:
        ops.read(ram_address(rng))
    elif pick == 11:
        ops.read(rng.randrange(0x10000))
    elif pick == 12:
        ops.add(2, struct.pack("<H", rng.choice((1, 2, 3, 4, 100, rng.randrange(400)))))
    elif pick == 13:
        ops.add(3, struct.pack("<Q", ticks(rng)))
    elif pick == 14 and rng.random() < 0.4:
        ops.add(4)
    elif pick == 15:
        if rng.random() < 0.5:
            ops.add(5, struct.pack("<HB", rng.choice((0, 5, 512, 0x2000, 0x8000, 0xFFFF)),
                                   rng.randrange(256)))
        elif rng.random() < 0.5:
            data = clock_bytes(rng)
            ops.add(6, struct.pack("<H", len(data)) + data)
        else:
            data = clock_bytes(rng)[:rng.choice((3, 4, 8))]
            ops.add(7, struct.pack("<QH", rng.getrandbits(rng.choice((32, 64))), len(data)) + data)
    elif pick == 16:
        code = rng.choice((8, 9, 10))
        ops.add(code, struct.pack("<Q", rng.getrandbits(32)) if code == 8 else b"")
    elif board == "mbc3":
        ops.write(0x0000, 0x0A)
        ops.write(0x4000, rng.choice((8, 9, 10, 11, 12, rng.randrange(16))))
        if pick < 20:                       # set a register, often just below a carry
            ops.write(0xA000, rng.choice((59, 23, 63, 31, 0xFF, 0x01, 0x40, 0xC1,
                                          rng.randrange(256))))
        ops.write(0x6000, rng.randrange(2))
        ops.read(ram_address(rng))
    elif board == "huc3":
        ops.write(0x0000, 0x0B)
        command = rng.choice((1, 3, 3, 4, 5, 6))
        argument = rng.choice((0, 1, 2, rng.randrange(16)))
        ops.write(0xA000, (command << 4) | argument)
        ops.write(0x0000, 0x0D)
        ops.write(0xA000, rng.choice((0xFE, 0xFE, rng.randrange(256))))
        ops.write(0x0000, rng.choice((0x0C, 0x0C, 0x0A, 0x00, 0x0E)))
        ops.read(ram_address(rng))
    else:
        ops.write(rng.choice((0x2000, 0x3000, 0x4000, 0x6000)), value)
        ops.read(rng.choice((0x0000, 0x0001, 0x4000, 0x4001)))
    if rng.random() < 0.1:
        ops.add(11)


def stream(rng, cases):
    out = bytearray(b"CRT0")
    boards = collections.Counter()
    for _ in range(cases):
        kind = rng.choice(KINDS)
        board = NAMES.get(kind, "unknown")
        boards[board] += 1
        length, patches = image(rng, kind)
        ops = Ops()
        for _ in range(rng.randrange(20, 120)):
            operation(rng, ops, board)
        ops.add(11)
        ops.add(10)
        ops.add(9)
        out += struct.pack("<IH", length, len(patches))
        for offset, value in sorted(patches.items()):
            out += struct.pack("<IB", offset, value)
        out += struct.pack("<HI", ops.count, len(ops.body)) + ops.body
    return bytes(out), boards


class CartDifferential(unittest.TestCase):
    def test_cartridge_operations(self):
        tool = tool_command("cartcheck")
        lean = lean_command("LEAN_CARTCHECK", "ratboy-cart-check")
        if not tool or not lean:
            self.skipTest("cartcheck or the Lean checker is not built")
        data, boards = stream(random.Random(3), CASES)
        for board in set(NAMES.values()):
            self.assertGreater(boards[board], 0, board)
        lines = compare(self, tool, lean, data)
        self.assertGreater(lines, CASES * 20)


if __name__ == "__main__":
    unittest.main()
