"""Differential test of the Lean model of OAM DMA, HDMA/GDMA, HALT, STOP and the speed switch
(lean/RatboyModel/Gb/{ClockState,Dma,Hdma,Speed,ClockBus,Clock}.lean) against the Rattle code.

Random programs run on the real console in tools/dmacheck, which writes for every M-cycle what
the PPU and joypad did and a hash of the console's state; ratboy-dma-check replays them on the
model and requires the same state after every M-cycle and the same memories at the end.

    DMACHECK         the Rattle tool (default: build/dmacheck, or on Windows the one in WSL,
                     ~/rb/work/build/$RATBOY_OUT/dmacheck)
    LEAN_DMACHECK    the Lean executable (default lean/.lake/build/bin/ratboy-dma-check)
    RATBOY_DIFF_CASES  number of programs (default 3000)
    DMACHECK_VERBOSE   1: trace the whole state, so a failure names the fields that differ

The test is skipped if either executable is missing (the sandbox has no Lean).
"""
import os
import random
import struct
import subprocess
import tempfile
import unittest

from test_timercheck import lean_command, tool_command

CASES = int(os.environ.get("RATBOY_DIFF_CASES", "3000"))
VERBOSE = int(os.environ.get("DMACHECK_VERBOSE", "0"))


def ldh_set(reg, value):
    return bytes((0x3E, value & 0xFF, 0xE0, reg))           # LD A,n; LDH (n),A


def ld_store(addr, value):
    return bytes((0x3E, value & 0xFF, 0xEA, addr & 0xFF, addr >> 8))


def ld_load(addr):
    return bytes((0xFA, addr & 0xFF, addr >> 8))


class Gen:
    def __init__(self, rng, cgb, lcd, compat):
        self.rng, self.cgb, self.lcd, self.compat = rng, cgb, lcd, compat

    def address(self):
        """An address whose reads and writes the model has (no VRAM or OAM with the LCD on)."""
        r = self.rng
        areas = [(0x0000, 0x8000), (0xA000, 0xC000), (0xC000, 0xFE00), (0xC000, 0xE000),
                 (0xFF80, 0xFFFF)]
        if not self.lcd:
            areas += [(0x8000, 0xA000), (0xFE00, 0xFEA0), (0xFEA0, 0xFF00), (0xFE00, 0xFF00)]
        lo, hi = r.choice(areas)
        return r.randrange(lo, hi)

    def safe_address(self):
        """For writes: not the stack or the HRAM routine."""
        while True:
            a = self.address()
            if not (0xDF00 <= a < 0xE000 or 0xFF80 <= a < 0xFFC0 or 0xFFF0 <= a < 0xFFFF):
                return a

    def source_page(self):
        r = self.rng
        pages = [r.randrange(0x00, 0x80), r.randrange(0xA0, 0xC0), r.randrange(0xC0, 0xE0),
                 r.randrange(0xE0, 0x100)]
        pages.append(r.randrange(0x80, 0xA0))
        return r.choice(pages)

    def hdma_setup(self):
        r = self.rng
        src = r.choice((r.randrange(0, 0x8000), r.randrange(0xA000, 0xE000), r.randrange(0, 0x10000),
                        0xFFF0, 0xFDF0, 0x9FF0))
        dst = r.choice((r.randrange(0x8000, 0xA000), r.randrange(0, 0x10000), 0xFFF0, 0xFFC0, 0xFF00))
        code = ldh_set(0x51, src >> 8) + ldh_set(0x52, src)
        code += ldh_set(0x53, dst >> 8) + ldh_set(0x54, dst)
        return code

    def hdma_go(self):
        r = self.rng
        length = r.choice((0, 0, 1, 1, 2, 3, r.randrange(8), r.randrange(128)))
        return ldh_set(0x55, length | (0x80 if r.random() < 0.6 else 0))

    def interrupt_setup(self):
        r = self.rng
        ie = r.choice((4, 4, 5, 0x14, 4 | r.randrange(32), 4 | r.randrange(32), r.randrange(32)))
        return (ldh_set(0x06, r.choice((0xF0, 0xFC, 0xFE, r.randrange(256)))) +
                ldh_set(0x07, r.choice((4, 5, 5, 5, 6, 7))) + ldh_set(0xFF, ie))

    def halt(self):
        return b"\x76" + self.rng.choice((b"\x3c", b"\x04", b"\x00", b"\x0c"))

    def stop(self):
        r = self.rng
        code = b""
        if r.random() < 0.8:
            code += ldh_set(0x4D, 1 if r.random() < 0.85 else 0)
        if r.random() < 0.5:
            code += ldh_set(0x0F, r.choice((0, 0, 4, 0x1F)))
        return code + b"\x10\x00"

    def small_op(self):
        """One operation that neither waits nor jumps."""
        r = self.rng
        pick = r.randrange(16)
        if pick == 0:
            return ld_load(self.address())
        if pick == 1:
            return ld_store(self.safe_address(), r.randrange(256))
        if pick == 2:
            return ldh_set(0x0F, r.randrange(32))
        if pick == 3:
            return ldh_set(0xFF, r.choice((4, 0x14, 4 | r.randrange(32), r.randrange(32))))
        if pick == 4:
            return self.hdma_setup()
        if pick == 5:
            return self.hdma_go()
        if pick == 6:
            return bytes((0xF0, r.choice((0x04, 0x05, 0x07, 0x0F, 0x46, 0x4D, 0x55, 0x70))))
        if pick == 7:
            return ldh_set(0x70, r.randrange(8))
        if pick == 8:
            return ldh_set(0x4F, r.randrange(2))
        if pick == 9:
            return ldh_set(0x00, r.choice((0x00, 0x10, 0x20, 0x30)))
        if pick == 10:
            return rng_bytes(r, (b"\xfb", b"\xf3"))
        if pick == 11:
            return ldh_set(r.randrange(0xC0, 0xF0), r.randrange(256))
        if pick == 12:
            return ldh_set(r.choice((0x04, 0x05)), r.randrange(256))
        if pick == 13 and self.lcd:
            return r.choice((ldh_set(0x40, 0x11), ldh_set(0x40, 0x91), ldh_set(0x40, 0x91),
                             ldh_set(0x41, r.choice((0x00, 0x08, 0x40)))))
        return b"\x00" * r.randrange(1, 5)

    def hram_routine(self):
        """Code run from HRAM, where OAM DMA conflicts do not reach the fetches: starts a DMA and
        does things while it runs."""
        r = self.rng
        # Interrupts off while the DMA runs: a vector fetched from the DMA's bus would send the
        # CPU to random bytes. The same holds for the RET, so the delay outlasts the transfer.
        code = bytearray(b"\xf3")                           # DI
        code += ldh_set(0x46, self.source_page())
        for _ in range(r.randrange(0, 5)):
            pick = r.randrange(10)
            if pick == 0:
                code += ldh_set(0x46, self.source_page())     # restart
            elif pick == 1 and r.random() < 0.5:
                code += self.halt()
            elif pick == 2 and r.random() < 0.3:
                code += self.stop()
            elif pick == 3:
                code += self.hdma_go()
            elif pick == 4:
                code += ld_load(r.choice((r.randrange(0x0000, 0xFE00), self.address())))
            elif pick == 5:
                code += ld_store(self.safe_address(), r.randrange(256))
            else:
                code += self.small_op().replace(b"\xfb", b"\xf3")
            if len(code) > 40:
                break
        # LD B,n; DEC B; JR NZ,-3
        code += bytes((0x06, r.choice((41, 45, 60)), 0x05, 0x20, 0xFD))
        code += r.choice((b"\xc9", b"\xc9", b"\xd9"))           # RET or RETI
        return bytes(code[:63]) if len(code) <= 63 else bytes(code[:4]) + b"\x06\x40\x05\x20\xfd\xc9"

    def program(self):
        r = self.rng
        rom = bytearray(r.getrandbits(8) for _ in range(0x8000))
        # NOPs below the entry point: a program gone astray there (a corrupted return address)
        # comes back to $0100 instead of running random bytes into registers the model lacks.
        rom[0:0x100] = bytes(0x100)
        rom[0x38] = 0xC9
        for vector in (0x40, 0x48, 0x50, 0x58, 0x60):
            body = r.choice((b"\xd9", b"\xd9", b"\x3c\xd9", b"\xf0\x55\xd9", b"\xe0\x0f\xd9",
                             b"\x3c\xe0\x05\xd9", b"\xf0\x0f\xd9", b"\xc9"))
            rom[vector:vector + len(body)] = body
        rom[0x100:0x104] = b"\x00\xc3\x50\x01"               # NOP; JP $0150
        rom[0x143] = 0x00 if self.compat else 0x80
        rom[0x147] = 0x09                                    # ROM + RAM + battery
        rom[0x148] = 0
        rom[0x149] = 0x02

        routine = self.hram_routine()
        code = bytearray()
        if not self.lcd:
            code += ldh_set(0x40, 0x00)
        # copy the routine to $FF80: LD HL,src; LD C,$80; LD B,n; loop: LD A,(HL+); LDH (C),A; INC C; DEC B; JR NZ
        source = 0x0800
        rom[source:source + len(routine)] = routine
        code += bytes((0x21, source & 0xFF, source >> 8, 0x0E, 0x80, 0x06, len(routine)))
        code += b"\x2a\xe2\x0c\x05\x20\xfa"
        if r.random() < 0.8:
            code += self.interrupt_setup()
        if r.random() < 0.7:
            code += self.hdma_setup()
        if r.random() < 0.5:
            code += b"\xfb"
        for _ in range(r.randrange(8, 60)):
            pick = r.randrange(20)
            if pick < 3:
                code += b"\xcd\x80\xff"                       # CALL $FF80
            elif pick == 3:
                code += self.halt() if r.random() < 0.3 else ldh_set(0x07, 5) + self.halt()
            elif pick == 4:
                code += self.interrupt_setup() + self.halt()
            elif pick == 5:
                code += self.stop()
            elif pick in (6, 10, 11):
                code += self.hdma_setup() + self.hdma_go()
            elif pick == 7:
                code += self.hdma_go() + self.halt()
            elif pick == 8 and self.cgb:
                code += self.hdma_go() + self.stop()
            elif pick == 9:
                code += ldh_set(0x55, 0x80 | r.randrange(4)) + rng_bytes(r, (b"\x00" * 3, self.halt(), self.stop()))
            else:
                code += self.small_op()
        code += b"\xc3\x50\x01"                              # JP $0150
        rom[0x150:0x150 + len(code)] = code
        return bytes(rom[:max(0x150 + len(code), source + len(routine))])


def rng_bytes(r, choices):
    return r.choice(choices)


def buttons(rng, cycles):
    changes, at = [], rng.randrange(1, 200)
    while at < cycles and len(changes) < 4000:
        changes.append((at, rng.choice((0, 0, 0, 1 << rng.randrange(8), rng.randrange(256)))))
        at += rng.choice((1, 5, 30, 100, 400, rng.randrange(1, 1500)))
    return changes


def cases(seed, count):
    rng = random.Random(seed)
    out = bytearray(b"DMA1")
    for i in range(count):
        cgb = rng.random() < 0.75
        lcd = rng.random() < 0.4
        compat = cgb and rng.random() < 0.05
        cycles = 40000 if rng.random() < 0.01 else rng.choice((400, 800, 1200, 2000))
        rom = Gen(rng, cgb, lcd, compat).program()
        changes = buttons(rng, cycles)
        out += struct.pack("<BBBIH", cgb, lcd, VERBOSE, cycles, len(changes))
        for at, held in changes:
            out += struct.pack("<IB", at, held)
        out += struct.pack("<H", len(rom)) + rom
    return bytes(out)


class DmaDifferential(unittest.TestCase):
    def setUp(self):
        self.tool = tool_command("dmacheck")
        self.lean = lean_command("LEAN_DMACHECK", "ratboy-dma-check")
        if not self.tool or not self.lean:
            self.skipTest("dmacheck or the Lean checker is not built")

    def test_dma_and_pause(self):
        totals = {}
        for seed, first in enumerate(range(0, CASES, 500)):
            count = min(500, CASES - first)
            with tempfile.TemporaryFile() as trace:
                done = subprocess.run(self.tool, input=cases(seed, count), stdout=trace,
                                      stderr=subprocess.PIPE, timeout=600)
                self.assertEqual(done.returncode, 0, done.stderr[-2000:])
                trace.seek(0)
                model = subprocess.run(self.lean, stdin=trace, capture_output=True, timeout=1200)
            self.assertEqual(model.returncode, 0, ("seed %d" % seed, model.stdout[-4000:], model.stderr[-2000:]))
            words = model.stdout.decode("ascii").split()
            for name, value in zip(words[::2], words[1::2]):
                totals[name] = totals.get(name, 0) + int(value)
        print("\ndmacheck:", " ".join("%s %d" % item for item in totals.items()))
        self.assertEqual(totals["cases"], CASES)
        for name in ("oam_dma_bytes", "hdma_bytes", "services", "halted", "paused", "stop_mode", "switches"):
            self.assertGreater(totals[name], CASES // 100, name)


if __name__ == "__main__":
    unittest.main()
