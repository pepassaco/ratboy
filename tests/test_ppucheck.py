"""Differential test of the Lean model of the display unit (lean/RatboyModel/Ppu/) against the Rattle
code (crates/ppu), through tools/ppucheck.

Random operation streams, and streams captured from test-ROM runs of the console (`ppucapture`,
tools/ppucheck/src/capture.rt), are piped into both executables; their traces must be the same
bytes. Every line holds the operation's result, the interrupt and HBlank-DMA signals, the next
event time, hashes of the saved state, the key and the frame, the pixel count and the PPU
registers (tools/ppucheck/src/main.rt has the formats).

    PPUCHECK       the Rattle tool (default: build/ppucheck, or on Windows the one in WSL,
                   ~/rb/work/build/$RATBOY_OUT/ppucheck)
    PPUCAPTURE     the capture tool (the same places)
    LEAN_PPUCHECK  the Lean executable (default lean/.lake/build/bin/ratboy-ppu-check)
    RATBOY_DIFF_CASES  random cases (default 3000)
    RATBOY_ROMS    the test ROMs (default F:\\ratboy-roms on Windows, /roms elsewhere)

The tests are skipped if an executable is missing (the sandbox has no Lean); the capture test also
if a ROM is missing, unless RATBOY_REQUIRE_ROMS is set (then it fails). Captured streams are
written to a temporary directory and never kept: they hold bytes of the ROMs.
"""
import os
import random
import struct
import subprocess
import tempfile
import unittest

from harness import missing
from test_timercheck import compare, lean_command, tool_command

CASES = int(os.environ.get("RATBOY_DIFF_CASES", "3000"))

LCDC, STAT, SCY, SCX, LY, LYC, DMA, BGP, OBP0, OBP1, WY, WX = range(0xFF40, 0xFF4C)
VBK, BCPS, BCPD, OCPS, OCPD, OPRI = 0xFF4F, 0xFF68, 0xFF69, 0xFF6A, 0xFF6B, 0xFF6C


def write(addr, v):
    return struct.pack("<BHB", 0, addr, v & 0xFF)


def op16(code, n):
    return struct.pack("<BH", code, n)


def op8(code, b):
    return bytes((code, b & 0xFF))


def dots_run(rng):
    """A run of dots: mostly short, sometimes a line or more, rarely a frame or two."""
    pick = rng.randrange(100)
    if pick < 45:
        n = rng.randrange(1, 21)
    elif pick < 80:
        n = rng.randrange(1, 457)
    elif pick < 96:
        n = rng.choice((456, 912, rng.randrange(457, 5000), 456 * rng.randrange(2, 12) - rng.randrange(8)))
    else:
        n = rng.choice((17556, 35112, rng.randrange(5000, 65536)))
    return op16(rng.choice((1, 1, 1, 25, 25, 2)), n)


def lcdc_value(rng):
    if rng.random() < 0.08:
        return rng.randrange(0x80)                               # LCD off
    return 0x80 | rng.choice((0x11, 0x13, 0x33, 0x63, 0x73, 0x17, 0x01, 0x53, 0x7F,
                              rng.randrange(0x80), rng.randrange(0x80)))


def register_write(rng, cgb):
    reg = rng.choice((LCDC, LCDC, STAT, STAT, SCY, SCX, SCX, LYC, LYC, BGP, OBP0, OBP1, WY, WX, WX,
                      LY, DMA) + ((VBK, BCPS, BCPD, BCPD, OCPS, OCPD, OPRI) if cgb else ()))
    if reg == LCDC:
        v = lcdc_value(rng)
    elif reg == STAT:
        v = rng.choice((0x08, 0x10, 0x20, 0x40, 0x48, 0x28, 0x78, 0x00, rng.randrange(256)))
    elif reg == LYC:
        v = rng.choice((0, 1, 2, 143, 144, 152, 153, rng.randrange(154), rng.randrange(154), rng.randrange(256)))
    elif reg == SCX:
        v = rng.choice((0, 1, 2, 3, 4, 5, 6, 7, rng.randrange(256)))
    elif reg == WX:
        v = rng.choice((0, 1, 6, 7, 8, 80, 159, 165, 166, 167, rng.randrange(256)))
    elif reg == WY:
        v = rng.choice((0, 1, 50, 143, 144, rng.randrange(256)))
    elif reg in (BCPS, OCPS):
        v = rng.choice((0x80, 0x80 | rng.randrange(64), rng.randrange(256)))
    else:
        v = rng.randrange(256)
    return write(reg, v)


def vram_write(rng):
    addr = rng.choice((rng.randrange(0x8000, 0x9000), rng.randrange(0x9800, 0x9C00),
                       rng.randrange(0x9C00, 0xA000), rng.randrange(0x8000, 0xA000)))
    return write(addr, rng.randrange(256))


def sprite(rng, index):
    """An OAM entry, mostly on screen, as four writes."""
    y = rng.choice((rng.randrange(16, 160), rng.randrange(256), 16, 0))
    x = rng.choice((rng.randrange(0, 169), 0, 1, 8, 160, 167, 168, rng.randrange(256)))
    base = 0xFE00 + 4 * index
    tile = rng.choice((0, 1, 2, 3, 0x10, 0x11, rng.randrange(256)))   # 0-3, 0x10-0x11: drawn (setup)
    return [write(base, y), write(base + 1, x), write(base + 2, tile),
            write(base + 3, rng.choice((0, 0x80, 0x20, 0x40, 0x10, 0x08, rng.randrange(256))))]


def setup(rng, cgb):
    """VRAM, OAM and palettes written with the LCD off, then the LCD on."""
    ops = []
    for _ in range(rng.randrange(4, 24)):
        ops.append(vram_write(rng))
    # Tiles 0-3 (and 0x10-0x11 for 8x16 objects) drawn with both bit planes, so that object and
    # background pixels of every colour number come out.
    for tile in rng.sample((0, 1, 2, 3, 0x10, 0x11), rng.randrange(1, 4)):
        for i in range(16):
            ops.append(write(0x8000 + 16 * tile + i, rng.choice((0xFF, 0x0F, 0xF0, 0xAA, rng.randrange(256)))))
    ops.append(write(OBP0, rng.choice((0xE4, 0x1B, 0xD2, rng.randrange(256)))))
    ops.append(write(OBP1, rng.choice((0xE4, 0x1B, 0x2D, rng.randrange(256)))))
    if cgb and rng.random() < 0.5:
        ops.append(write(OCPS, 0x80))
        for _ in range(rng.randrange(2, 16)):
            ops.append(write(OCPD, rng.randrange(256)))
    for _ in range(rng.randrange(0, 6)):
        ops += sprite(rng, rng.randrange(40))
    ops.append(write(BGP, rng.choice((0xE4, 0x1B, rng.randrange(256)))))
    if cgb and rng.random() < 0.5:
        ops.append(write(BCPS, 0x80))
        for _ in range(rng.randrange(2, 10)):
            ops.append(write(BCPD, rng.randrange(256)))
    ops.append(write(LCDC, 0x80 | rng.choice((0x03, 0x13, 0x17, 0x33, rng.randrange(0x80)))))
    return ops


def oam_dma(rng):
    ops = [op8(6, 1)]
    for _ in range(rng.randrange(1, 12)):
        ops.append(bytes((7, rng.randrange(160), rng.randrange(256))))
        ops.append(op16(rng.choice((1, 25)), rng.choice((2, 4, 4, 8))))
    if rng.random() < 0.8:
        ops.append(op8(6, 0))
    return ops


def query(rng):
    code = rng.choice((16, 16, 17, 18, 19, 20, 21, 3, 3, 4))
    if code in (3, 4):
        addr = rng.choice((STAT, STAT, LY, LY, LCDC, LYC, BCPD, OCPD, VBK, rng.randrange(0xFF40, 0xFF70),
                           rng.randrange(0x8000, 0xA000), rng.randrange(0xFE00, 0xFF00)))
        return op16(code, addr)
    return bytes((code,))


def operation(rng, cgb, speed):
    pick = rng.randrange(100)
    if pick < 26:
        return [dots_run(rng)]
    if pick < 44:
        return [register_write(rng, cgb)]
    if pick < 52:
        return [vram_write(rng)]
    if pick < 57:
        return sprite(rng, rng.randrange(40))[: rng.randrange(1, 5)]
    if pick < 70:
        return [query(rng)]
    if pick < 72:
        return [op8(5, rng.randrange(2))]                                   # set_render
    if pick < 74:
        return oam_dma(rng)
    if pick < 76:
        return [bytes((7, rng.randrange(256), rng.randrange(256)))]          # dma_write
    if pick < 78:
        return [struct.pack("<BHB", 8, rng.randrange(0x10000), rng.randrange(256))]
    if pick < 80 and speed:
        # A speed switch, then the CPU's pause (a console never switches twice without dots in
        # between; two switches in a row can make `lcd::speed_change` subtract below zero).
        return [op8(10, rng.randrange(2)), op16(1, rng.choice((16, 100, rng.randrange(16, 9000))))]
    if pick < 83:
        return [op8(11, rng.randrange(2))]                                  # halt
    if pick < 86:
        return [bytes((rng.choice((12, 12, 13)),))]                         # HBlank DMA
    if pick < 88:
        return [struct.pack("<BHB", 14, rng.randrange(0xFE00, 0xFF00), rng.randrange(3))]
    if pick < 90:
        return [op8(15, rng.choice((1, 2, 2, 3)))]                          # sync_ahead
    if pick < 93:
        at = rng.choice((0xFFFF, 0xFFFF, 0xFFFF, rng.randrange(0x5000), rng.randrange(8)))
        keep = rng.choice((0xFFFF, 0xFFFF, 0xFFFF, 0xFFFF, rng.randrange(0x5000)))
        return [struct.pack("<BHBH", 24, at, rng.choice((0, 1, 2, 0xFF, rng.randrange(256))), keep)]
    if pick < 94:
        return [bytes([22] + [rng.randrange(256) for _ in range(128)])]
    if pick < 95:
        return [bytes([23] + [rng.randrange(256) for _ in range(96)])]
    if pick < 96 and cgb:
        return [op8(9, rng.randrange(2))]                                   # set_compat
    return [rng.choice((op16(25, rng.randrange(1, 200)), bytes((16,))))]


def ppu_case(rng, verbose=False):
    cgb = rng.random() < 0.55
    kind = 0 if rng.random() < 0.4 else 1
    compat = 1 if (cgb and kind == 1 and rng.random() < 0.2) else 0
    ops = []
    if kind == 0:
        if cgb and rng.random() < 0.15:
            ops.append(op8(9, 1))
        if rng.random() < 0.9:
            ops += setup(rng, cgb)
            if rng.random() < 0.4:
                ops.append(op16(rng.choice((1, 25, 2)), rng.choice((456 * rng.randrange(1, 40), 17556))))
    target = len(ops) + rng.randrange(8, 40)
    # A speed switch back to normal speed before the PPU's clock `now` has moved (power-on, LCD
    # never on) makes `lcd::speed_change` subtract below zero (lcd.rt `now0 - dsu(p)`): only after
    # the post-boot state, which no console reaches without its LCD having run.
    speed = cgb and kind == 1
    while len(ops) < target:
        ops += operation(rng, cgb, speed)
    header = struct.pack("<BBBBHBH", kind, int(cgb), compat, rng.randrange(154), rng.randrange(456),
                         int(verbose), len(ops))
    return header + b"".join(ops)


def ppu_stream(rng, cases):
    return b"PPU0" + b"".join(ppu_case(rng) for _ in range(cases))


def rom_dir():
    given = os.environ.get("RATBOY_ROMS")
    if given:
        return given
    return "F:\\ratboy-roms" if os.name == "nt" else "/roms"


# (path under the ROM directory, model): mealybug-tearoom mode-3 register changes, Gambatte
# hwtests (STAT/LY/interrupt timing, window, sprites, HDMA, speed switch), the acid2 pictures.
ROMS = [
    ("game-boy-test-roms/mealybug-tearoom-tests/ppu/m3_bgp_change.gb", "cgb"),
    ("game-boy-test-roms/mealybug-tearoom-tests/ppu/m3_scx_low_3_bits.gb", "dmg"),
    ("game-boy-test-roms/mealybug-tearoom-tests/ppu/m3_lcdc_win_en_change_multiple_wx.gb", "dmg"),
    ("game-boy-test-roms/mealybug-tearoom-tests/ppu/m3_wx_4_change_sprites.gb", "cgb"),
    ("game-boy-test-roms/mealybug-tearoom-tests/ppu/m3_lcdc_obj_size_change_scx.gb", "cgb"),
    ("game-boy-test-roms/mealybug-tearoom-tests/ppu/m3_lcdc_tile_sel_change.gb", "cgb"),
    ("game-boy-test-roms/mealybug-tearoom-tests/ppu/m2_win_en_toggle.gb", "dmg"),
    ("game-boy-test-roms/dmg-acid2/dmg-acid2.gb", "dmg"),
    ("game-boy-test-roms/cgb-acid2/cgb-acid2.gbc", "cgb"),
    ("game-boy-test-roms/gambatte/m0int_m0irq/m0int_m0irq_2_dmg08_cgb04c_out2.gbc", "cgb"),
    ("game-boy-test-roms/gambatte/lycint_lycirq/lycint_lycirq_2_dmg08_cgb04c_out3.gbc", "dmg"),
    ("game-boy-test-roms/gambatte/window/on_screen/wxA6_3.gbc", "dmg"),
    ("game-boy-test-roms/gambatte/sprites/10spritesPrLine_10xposA6_m0irq_2_dmg08_cgb04c_out2.gbc", "dmg"),
    ("game-boy-test-roms/gambatte/dma/hdma_cycles_2_cgb04c_out0.gbc", "cgb"),
    ("game-boy-test-roms/gambatte/speedchange/key1_set_unset_dmg08_outFF_cgb04c_out7E.gbc", "cgb"),
]


def to_tool_path(path):
    """The capture tool runs in WSL on Windows: F:\\x -> /mnt/f/x."""
    if os.name == "nt" and len(path) > 2 and path[1] == ":":
        return "/mnt/" + path[0].lower() + path[2:].replace("\\", "/")
    return path


def capture(tool, rom, model, frames):
    """The captured stream of `rom`, or None (capture failed)."""
    command = tool + [model, str(frames), to_tool_path(rom)] if tool[0] != "wsl" else \
        tool[:-1] + [tool[-1] + " " + " ".join((model, str(frames), "'%s'" % to_tool_path(rom)))]
    done = subprocess.run(command, capture_output=True, timeout=600)
    if done.returncode != 0:
        return None, done.stderr.decode("ascii", "replace")
    return done.stdout, done.stderr.decode("ascii", "replace")


class PpuDifferential(unittest.TestCase):
    def setUp(self):
        self.tool = tool_command("ppucheck")
        self.lean = lean_command("LEAN_PPUCHECK", "ratboy-ppu-check")
        if not self.tool or not self.lean:
            self.skipTest("ppucheck or the Lean checker is not built")

    def test_operations(self):
        data = ppu_stream(random.Random(5), CASES)
        lines = compare(self, self.tool, self.lean, data)
        self.assertGreater(lines, CASES * 8)

    def test_verbose(self):
        """A few cases with the whole saved state on every line."""
        rng = random.Random(6)
        data = b"PPU0" + b"".join(ppu_case(rng, verbose=True) for _ in range(20))
        compare(self, self.tool, self.lean, data)

    def test_rom_traces(self):
        capture_tool = tool_command("ppucapture")
        if not capture_tool:
            self.skipTest("ppucapture is not built")
        roms = [(os.path.join(rom_dir(), *path.split("/")), model) for path, model in ROMS]
        for path, _ in roms:
            if not os.path.isfile(path):
                missing(self, "no " + path + " (run tools/fetch-test-roms.sh)")
        total = 0
        with tempfile.TemporaryDirectory() as tmp:
            for path, model in roms:
                stream, log = capture(capture_tool, path, model, 8)
                self.assertIsNotNone(stream, (path, log))
                with open(os.path.join(tmp, os.path.basename(path) + ".ppu"), "wb") as f:
                    f.write(stream)
                total += compare(self, self.tool, self.lean, stream)
        self.assertGreater(total, 1000)


if __name__ == "__main__":
    unittest.main()
