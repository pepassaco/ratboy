#!/usr/bin/env python3
"""Random differential testing of the quick engine against the reference engine.

Each seed gives one synthetic program aimed at the places where crates/quick takes shortcuts
(docs/quick.md): HALT/STOP with and without IME, OAM DMA run from HRAM, HBlank and general DMA,
the CGB speed switch, the LCD switched off and on, STAT/LYC, IF/IE, the timer near overflow,
serial, VRAM/OAM in every mode, MBC and RTC accesses, button and power changes. `ratboy run`
and `ratboy run --reference` must agree on the state hash, registers, serial output, exit status
and (with a picture) the frame hash, at several run lengths.

    quickfuzz.py [--ratboy PATH] [--games DIR] [-n N] [--seed S] [-j JOBS] [--out DIR]
                 [--no-minimise] [--show SEED]

`--games` holds dmg_boot.bin / cgb_boot.bin: with it some programs start through the boot ROM.
A mismatch is shrunk (blocks of the program removed while it still differs) and written to
`--out`: the ROM, the source, the movie and the command line. Exit status 1 if any differ.
"""
import argparse
import hashlib
import os
import random
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(ROOT, "tests"))
from harness import assemble, header_checksum, rom  # noqa: E402

FRAME = 140448

# IO registers the generic writes and reads pick from (FF46 and FF55 have their own blocks).
IO_W = [0x00, 0x01, 0x02, 0x04, 0x05, 0x06, 0x07, 0x0F, 0xFF, 0x0F, 0xFF, 0x40, 0x41, 0x41, 0x42,
        0x43, 0x44, 0x45, 0x45, 0x47, 0x48, 0x49, 0x4A, 0x4B, 0x4C, 0x4D, 0x4F, 0x50, 0x51, 0x52,
        0x53, 0x54, 0x56, 0x68, 0x69, 0x6A, 0x6B, 0x6C, 0x70, 0x72, 0x73, 0x74, 0x75, 0x76, 0x77,
        0x10, 0x11, 0x12, 0x13, 0x14, 0x16, 0x19, 0x1A, 0x1E, 0x21, 0x23, 0x24, 0x25, 0x26, 0x30,
        0x15, 0x17, 0x18, 0x1B, 0x1C, 0x1D, 0x20, 0x22, 0x22, 0x31]
IO_R = IO_W + [0x44, 0x44, 0x41, 0x0F, 0x0F, 0x04, 0x05, 0x55, 0x55, 0x76, 0x77, 0x03, 0x08, 0x46]


def h(v):
    return "$%02x" % (v & 0xFF)


def hw(v):
    return "$%04x" % (v & 0xFFFF)


class Gen:
    def __init__(self, seed, focus=None):
        self.focus = focus
        self.r = random.Random(seed)
        self.seed = seed
        self.n = 0
        r = self.r
        self.model = r.choice(["dmg", "cgb", "cgb"])
        self.cgb_flag = r.choice([0x80, 0xC0, 0x80, 0x00]) if self.model == "cgb" else r.choice([0x00, 0x80])
        self.cart = r.choice([0x00, 0x1B, 0x1B, 0x10, 0x10, 0x03, 0x06, 0xFF, 0xFE, 0x0D, 0x13])
        self.banks = 2 if self.cart == 0 else 8
        self.ram_code = 0 if self.cart in (0, 6) else r.choice([2, 3])
        self.movie = r.random() < 0.2
        self.boot = r.random() < 0.04
        if focus == "ds":
            self.model, self.cgb_flag, self.boot, self.movie = "cgb", 0x80, False, False

    def label(self):
        self.n += 1
        return "g%d" % self.n

    # --- blocks of the main program: each a list of lines, run at the top level -----------

    def value(self, addr):
        r = self.r
        if addr == 0x40:
            return r.choice([0x91, 0x93, 0x97, 0xB3, 0xF3, 0xE7, 0x11, 0x00, 0x80, 0xD3, r.randrange(256) | 0x80])
        if addr == 0x41:
            return r.choice([0x00, 0x08, 0x10, 0x20, 0x40, 0x48, 0x60, 0x78, r.randrange(256)])
        if addr in (0x45, 0x4A):
            return r.choice([0, 1, 2, r.randrange(154), 143, 144, 153])
        if addr == 0x4B:
            return r.choice([0, 7, 166, 167, r.randrange(176)])
        if addr == 0x07:
            return r.choice([0, 4, 5, 5, 6, 7, 1])
        if addr == 0x05:
            return r.choice([0xFF, 0xFE, 0xFD, 0xF0, r.randrange(256)])
        if addr == 0x06:
            # A small reload value: TMA near $FF floods the program with timer interrupts.
            return r.choice([0x00, 0x80, 0xC0, 0xE0, r.randrange(0xF0), r.choice([0xFE, 0xFF, 0xF8])])
        if addr in (0x0F, 0xFF):
            return r.choice([0, 1, 2, 4, 8, 0x10, 0x1F, 0x05, 0x03, r.randrange(32)])
        if addr == 0x00:
            return r.choice([0x10, 0x20, 0x30, 0x00])
        if addr == 0x02:
            return r.choice([0x81, 0x83, 0x80, 0x01, 0x00])
        return r.randrange(256)

    def b_io_write(self):
        a = self.r.choice(IO_W)
        return ["ld a,%s" % h(self.value(a)), "ld (%s),a" % hw(0xFF00 + a)]

    def b_io_read(self):
        out = []
        for _ in range(self.r.randrange(1, 4)):
            a = self.r.choice(IO_R + [0xFF])
            out += ["ldh a,(%s)" % h(a), "call log"]
        return out

    def b_delay(self):
        r = self.r
        k = r.random()
        if k < 0.45:
            return ["nop"] * r.randrange(1, 9)
        lab = self.label()
        if k < 0.85:
            return ["ld b,%d" % r.randrange(1, 256), lab + ": dec b", "jr nz," + lab]
        return ["ld de,%s" % hw(r.randrange(1, 0x900)), lab + ": dec de", "ld a,d", "or e", "jr nz," + lab]

    def b_wait_ly(self):
        lab, end = self.label(), self.label()
        r = self.r
        if r.random() < 0.6:
            reg, test = 0x44, ["cp %d" % r.choice([0, 1, 143, 144, 153, r.randrange(154)])]
        else:
            reg, test = 0x41, ["and $03", "cp %d" % r.randrange(4)]
        return ["ld de,$0900", lab + ": ldh a,(%s)" % h(reg)] + test + [
            "jr z," + end, "dec de", "ld a,d", "or e", "jr nz," + lab, end + ": nop"]

    def wake_setup(self):
        """IE with at least one source that will come."""
        r = self.r
        kind = r.choice(["timer", "timer", "vblank", "stat", "serial", "mix"])
        mask = {"timer": 0x04, "vblank": 0x01, "stat": 0x02, "serial": 0x0C, "mix": r.randrange(1, 16) | 4}[kind]
        out = []
        if mask & 4:
            out += ["ld a,%s" % h(r.choice([5, 5, 6, 7, 4])), "ldh ($07),a"]
            if r.random() < 0.6:
                out += ["ld a,%s" % h(r.choice([0xFF, 0xFE, 0xF8, 0xC0])), "ldh ($05),a"]
        if mask == 0x02 or (mask & 2 and r.random() < 0.6):
            out += ["ld a,%s" % h(r.choice([0x08, 0x10, 0x20, 0x40, 0x48, 0x28])), "ldh ($41),a",
                    "ld a,%d" % r.randrange(154), "ldh ($45),a"]
        if mask in (0x01, 0x02):
            out += ["ldh a,($40)", "or $80", "ldh ($40),a"]
        if mask & 8:
            out += ["ld a,$81", "ldh ($02),a"]
        return out + ["ld a,%s" % h(mask), "ld ($ffff),a"]

    def halt_tail(self):
        return self.r.choice([["nop"], ["inc a"], ["ld a,$14"], ["inc b"], ["ldh a,($44)"], ["ldh a,($0f)"],
                              ["di"], ["ei", "nop"], ["halt", "nop"], [], ["ldh a,($41)"], ["ldh a,($04)"],
                              ["ld ($c010),a"], ["ld a,($d000)"], ["dec (hl)"]])

    def b_halt(self):
        r = self.r
        out = self.wake_setup()
        if r.random() < 0.7:
            out += ["xor a", "ldh ($0f),a"]
        if r.random() < 0.25:
            out += ["ld a,%s" % h(r.randrange(32)), "ldh ($0f),a"]
        out += [r.choice(["di", "ei", "di", "nop"])]
        out += ["nop"] * r.choice([0, 0, 1, 2, 3, 5])
        out += ["halt"] + self.halt_tail() + ["call log", "ldh a,($44)", "call log", "ldh a,($05)", "call log"]
        if r.random() < 0.3:
            out += ["halt", "nop", "ldh a,($04)", "call log"]
        return out

    def b_speed(self):
        r = self.r
        if self.model != "cgb" or not self.cgb_flag & 0x80:
            return self.b_stop() if r.random() < 0.3 else self.b_halt()
        out = []
        if r.random() < 0.5:
            out += self.wake_setup()
            if r.random() < 0.5:
                out += ["ld a,%s" % h(r.randrange(32)), "ldh ($0f),a"]
            else:
                out += ["xor a", "ldh ($0f),a"]
        out += [r.choice(["di", "di", "ei", "nop"])]
        if r.random() < 0.35:
            out += self.hdma_setup(r.choice([0x80, 0x81, 0x83, 0x9F, 0x00]))
        if r.random() < 0.3:
            out += self.b_wait_ly()
        out += ["nop"] * r.choice([0, 0, 1, 2, 3])
        out += ["ld a,$30", "ldh ($00),a", "ld a,$01", "ldh ($4d),a", "db $10,%s" % h(r.choice([0, 0, 0x3C, 0x04]))]
        out += r.choice([[], ["ldh a,($04)"], ["ldh a,($44)"], ["ldh a,($55)"], ["ldh a,($05)"], ["ldh a,($4d)"]])
        out += ["call log"]
        return out

    def b_stop(self):
        r = self.r
        # STOP mode: only a selected button ends it, so without a movie this hangs the program
        # (a legitimate state to compare, but it ends the coverage).
        if not self.movie and r.random() < 0.93:
            return self.b_halt()
        return self.wake_setup() + ["ld a,%s" % h(r.choice([0x10, 0x20, 0x00])), "ldh ($00),a",
                                    r.choice(["di", "ei", "nop"]), "db $10,$00", "ldh a,($04)", "call log",
                                    "ldh a,($05)", "call log", "ldh a,($44)", "call log"]

    def hdma_setup(self, ff55):
        r = self.r
        src = r.choice([0xC000, 0xC300, 0xD000, 0x0000, 0x4000, 0xA000, 0x8000, 0xE000, 0xFF80])
        dst = r.choice([0x8000, 0x8800, 0x9800, 0x9FF0, 0xFFF0, r.randrange(0x8000, 0xA000) & 0xFFF0])
        return ["ld a,%s" % h(src >> 8), "ldh ($51),a", "ld a,%s" % h(src), "ldh ($52),a",
                "ld a,%s" % h(dst >> 8), "ldh ($53),a", "ld a,%s" % h(dst), "ldh ($54),a",
                "ld a,%s" % h(ff55), "ldh ($55),a"]

    def b_hdma(self):
        r = self.r
        if self.model != "cgb":
            return self.b_dma()
        out = self.hdma_setup(r.choice([0x80, 0x81, 0x82, 0x87, 0x9F, 0xFF, 0x00, 0x01, 0x07]))
        for _ in range(r.randrange(0, 4)):
            k = r.random()
            if k < 0.3:
                out += self.b_halt()
            elif k < 0.4:
                out += self.b_speed()
            elif k < 0.5:
                out += self.b_lcd()
            elif k < 0.65:
                out += self.b_dma()
            elif k < 0.75:
                out += ["ld a,%s" % h(r.choice([0x00, 0x7F, 0x80, 0x81])), "ldh ($55),a"]
            elif k < 0.85:
                out += ["ldh a,($55)", "call log"]
            else:
                out += self.b_delay()
        return out

    def dma_source(self):
        r = self.r
        return r.choice([0xC3, 0xC3, 0xC3, 0x01, 0x3F, 0x40, 0x80, 0x98, 0xA0, 0xD0, 0xE0, 0xFE, 0xFF,
                         r.randrange(256)])

    def b_dma(self):
        r = self.r
        out = []
        if r.random() < 0.5:
            out += self.wake_setup()
        if r.random() < 0.92:
            out += ["di"]
        if r.random() < 0.3:
            out += self.b_wait_ly()
        out += ["ld a,%s" % h(self.dma_source()), "call hr%d" % r.randrange(3)]
        if r.random() < 0.3:
            out += ["ld a,%s" % h(self.dma_source()), "call hr%d" % r.randrange(3)]
        if r.random() < 0.4:
            out += ["ld a,($%04x)" % (0xFE00 + r.randrange(160)), "call log"]
        return out

    def b_mem(self):
        r = self.r
        out = []
        for _ in range(r.randrange(1, 5)):
            area = r.choice(["vram", "oam", "cart", "echo", "fea0", "hram", "wram"])
            a = {"vram": 0x8000 + r.randrange(0x2000), "oam": 0xFE00 + r.randrange(160),
                 "cart": 0xA000 + r.choice([r.randrange(0x2000), 0, 1]), "echo": 0xE800 + r.randrange(0x1500),
                 "fea0": 0xFEA0 + r.randrange(96), "hram": 0xFFF8 + r.randrange(7),
                 "wram": 0xD000 + r.randrange(0x1000)}[area]
            if r.random() < 0.5:
                out += ["ld a,($%04x)" % a, "call log"]
            else:
                out += ["ld a,%s" % h(r.randrange(256)), "ld ($%04x),a" % a]
        if r.random() < 0.4:
            a = r.choice([0x8000, 0x9800, 0x9FFE, 0xFDFE, 0xFE00, 0xFE50, 0xC100, 0xDFFE, 0xFFF9])
            lab = self.label()
            body = r.choice([["ld (hl+),a"], ["ld a,(hl+)"], ["inc (hl)", "inc hl"], ["ld a,(hl-)"],
                             ["ld (hl),a", "inc l"], ["set 3,(hl)", "inc hl"], ["swap (hl)", "dec hl"]])
            out += ["ld hl,$%04x" % a, "ld c,%d" % r.randrange(1, 60), lab + ": nop"] + body + [
                "dec c", "jr nz," + lab]
        return out

    def b_cart(self):
        r = self.r
        out = []
        for _ in range(r.randrange(1, 6)):
            k = r.random()
            if k < 0.45:
                a = r.choice([0x0000, 0x1FFF, 0x2000, 0x2100, 0x3000, 0x4000, 0x5000, 0x6000, 0x7000])
                v = r.choice([0x00, 0x01, 0x0A, 0x0B, 0x0C, 0x0D, 0x0E, 0x08, 0x09, 0x03, 0x02, 0x07, 0x40])
                out += ["ld a,%s" % h(v), "ld ($%04x),a" % a]
            elif k < 0.75:
                out += ["ld a,($%04x)" % r.choice([0xA000, 0xA001, 0xA1FF, 0xBFFF, 0x4000, 0x7FFF, 0x0150]),
                        "call log"]
            elif k < 0.9:
                out += ["ld a,%s" % h(r.randrange(256)), "ld ($%04x),a" % r.choice([0xA000, 0xA001, 0xA008, 0xBFFF])]
            else:
                out += ["ld a,$00", "ld ($6000),a", "ld a,$01", "ld ($6000),a"]
        return out

    def b_timer(self):
        r = self.r
        out = ["ld a,%s" % h(r.choice([0xFF, 0xFE, 0xFD, 0xFF])), "ldh ($05),a",
               "ld a,%s" % h(r.choice([4, 5, 6, 7])), "ldh ($07),a"]
        for _ in range(r.randrange(1, 7)):
            out += r.choice([["ldh ($04),a"], ["ld a,$00", "ldh ($07),a"], ["ld a,$05", "ldh ($07),a"],
                             ["ld a,$ff", "ldh ($05),a"], ["ld a,$80", "ldh ($06),a"], ["nop"], ["nop", "nop", "nop"],
                             ["ldh a,($05)", "call log"], ["ldh a,($0f)", "call log"], ["ldh a,($04)", "call log"],
                             ["xor a", "ldh ($0f),a"], ["ld a,$04", "ld ($ffff),a", "ei"], ["di"]])
        return out

    def b_serial(self):
        r = self.r
        out = ["ld a,%s" % h(r.randrange(256)), "ldh ($01),a", "ld a,%s" % h(r.choice([0x81, 0x83, 0x81, 0x80])),
               "ldh ($02),a"]
        if r.random() < 0.6:
            out += self.b_delay()
        if r.random() < 0.3:
            out += ["ldh ($04),a"]
        out += ["ldh a,($02)", "call log", "ldh a,($01)", "call log", "ldh a,($0f)", "call log"]
        return out

    def b_lcd(self):
        r = self.r
        if r.random() < 0.5:
            return ["ldh a,($40)", "xor $80", "ldh ($40),a"]
        return ["ld a,%s" % h(self.value(0x40)), "ldh ($40),a"] + (self.b_delay() if r.random() < 0.5 else [])

    def b_stack(self):
        r = self.r
        if r.random() < 0.5:
            sp = r.choice([0xFE20, 0xFEA0, 0xFF00, 0xFDFF, 0xFE01, 0x0000, 0xFF10, 0xFF46, 0x9FFF, 0xA002, 0xD001])
            out = ["di"] if r.random() < 0.5 else []
            out += ["ld sp,$%04x" % sp]
            for _ in range(r.randrange(1, 4)):
                out += r.choice([["push bc"], ["pop bc"], ["push af"], ["inc sp"], ["dec sp"], ["push de", "pop hl"]])
            return out + ["ld sp,$c7f0"]
        a = r.choice([0xFE00, 0xFE9F, 0xFDFF, 0xFEFF])
        return ["ld de,$%04x" % a, r.choice(["inc de", "dec de", "ld a,(de)", "ld (de),a"]), "ld hl,$%04x" % a,
                r.choice(["inc hl", "ld a,(hl+)", "ld a,(hl-)", "ld (hl+),a"])]

    def b_soup(self):
        r = self.r
        out = ["ld hl,$%04x" % r.choice([0xC400, 0xD400, 0xFFF8, 0x0150])]
        regs = ["a", "b", "c", "d", "e"]
        for _ in range(r.randrange(3, 30)):
            k = r.randrange(12)
            if k == 0:
                out.append("%s a,%s" % (r.choice(["add", "adc", "sub", "sbc", "and", "xor", "or", "cp"]),
                                        r.choice(regs + ["(hl)", "$7f"])))
            elif k == 1:
                out.append("%s %s" % (r.choice(["inc", "dec"]), r.choice(regs + ["(hl)", "bc", "de"])))
            elif k == 2:
                out.append("ld %s,%s" % (r.choice(regs), r.choice(regs + ["(hl)"])))
            elif k == 3:
                out.append("%s %s" % (r.choice(["rlc", "rr", "sla", "srl", "swap"]), r.choice(regs + ["(hl)"])))
            elif k == 4:
                out.append(r.choice(["daa", "cpl", "scf", "ccf", "rla", "rrca"]))
            elif k == 5:
                out += ["push %s" % r.choice(["bc", "de", "af"]), "pop %s" % r.choice(["bc", "de", "af"])]
            elif k == 6:
                out.append(r.choice(["ld ($c600),sp", "ld a,($ffff)", "add sp,3\nadd sp,-3", "ld a,($4000)"]))
            elif k == 7:
                out.append(r.choice(["ei", "di", "ei"]))
            elif k == 8:
                out.append("ld (hl),%s" % r.choice(regs))
            elif k == 9:
                out += ["call sub%d" % r.randrange(2)]
            else:
                out.append("bit %d,%s" % (r.randrange(8), r.choice(regs + ["(hl)"])))
        out += ["call log"]
        return [x for line in out for x in line.split("\n")]

    def b_wramcode(self):
        r = self.r
        out = []
        if self.model == "cgb" and r.random() < 0.5:
            out += ["ld a,%d" % r.randrange(8), "ldh ($70),a"]
        base = r.choice([0xDC00, 0xC600, 0xFFF8])
        # ld a,(hl) / inc a / ldh ($0f),a ... then ret
        code = []
        for _ in range(r.randrange(1, 6)):
            code += r.choice([[0x3C], [0x00], [0x04], [0xF0, 0x44], [0xF0, 0x0F], [0x76, 0x00] if base != 0xFFF8 else [0x00],
                              [0xE0, 0x0F], [0xFB], [0xF3], [0xF0, 0x41]])
        code = code[:10 if base != 0xFFF8 else 6] + [0xC9]
        for i, b in enumerate(code):
            out += ["ld a,%s" % h(b), "ld ($%04x),a" % (base + i)]
        if 0x76 in code:
            out += self.wake_setup()
        out += ["call $%04x" % base, "call log"]
        return out

    def b_sound(self):
        """Sound channels playing, with sweep, length and envelope clocks, and reads of them."""
        r = self.r
        out = ["ld a,$80", "ldh ($26),a", "ld a,$ff", "ldh ($25),a", "ld a,$77", "ldh ($24),a"]
        chans = [(0x10, [r.randrange(128), r.randrange(256), 0xF0 | r.randrange(8), r.randrange(256),
                         r.choice([0x80, 0xC0]) | r.randrange(8)]),
                 (0x16, [r.randrange(256), 0xF3, r.randrange(256), r.choice([0x80, 0xC0]) | r.randrange(8)]),
                 (0x1A, [0x80, r.randrange(256), 0x20, r.randrange(256), r.choice([0x80, 0xC0]) | 7]),
                 (0x20, [r.randrange(64), 0xF1, r.randrange(256), r.choice([0x80, 0xC0])])]
        for base, values in r.sample(chans, r.randrange(1, 5)):
            for i, v in enumerate(values):
                out += ["ld a,%s" % h(v), "ldh (%s),a" % h(base + i)]
        if r.random() < 0.5:
            out += self.b_delay()
        for _ in range(r.randrange(0, 4)):
            out += ["ldh a,(%s)" % h(r.choice([0x26, 0x76, 0x77, 0x30, 0x1D])), "call log"]
        if r.random() < 0.35:
            out += self.b_stop() if r.random() < 0.6 else self.b_speed()
            out += ["ldh a,($26)", "call log", "ldh a,($76)", "call log"]
        return out

    def b_apureg(self):
        """Length counters and the noise channel: NRx1/NRx4 with length on, NR43 writes while it
        plays, and NR52 and PCM12/34 read after delays."""
        r = self.r
        out = ["ld a,$80", "ldh ($26),a"]
        for _ in range(r.randrange(2, 9)):
            out += r.choice([
                ["ld a,$f0", "ldh ($12),a", "ld a,%s" % h(r.choice([0x3F, 0x3E, r.randrange(256)])), "ldh ($11),a",
                 "ld a,%s" % h(r.choice([0xC0, 0xC7, 0x40])), "ldh ($14),a"],
                ["ld a,$f0", "ldh ($21),a", "ld a,%s" % h(r.choice([0x3F, 0x3E, r.randrange(64)])), "ldh ($20),a",
                 "ld a,%s" % h(r.choice([0xC0, 0x80, 0x40])), "ldh ($23),a"],
                ["ld a,%s" % h(r.randrange(256)), "ldh ($22),a"],
                ["ld a,$80", "ldh ($1a),a", "ld a,%s" % h(r.choice([0xFF, 0xFE, r.randrange(256)])), "ldh ($1b),a",
                 "ld a,%s" % h(r.choice([0xC7, 0x47])), "ldh ($1e),a"],
                self.b_delay(), self.b_delay(),
                ["ldh a,($26)", "call log"], ["ldh a,($77)", "call log"], ["ldh a,($76)", "call log"],
                ["ldh a,($30)", "call log"], ["ldh a,($04)", "call log"], ["ldh ($04),a"], ["halt", "nop"],
            ])
        return out

    def b_iocode(self):
        """Code run from the I/O range, with a HALT there: NR51 holds the HALT and NR52 is the
        opcode after it, or the code is in wave RAM. A wake-up then fetches from the sound unit
        (on a DMG in the waking M-cycle itself)."""
        r = self.r
        back = self.label()
        out = ["ld a,$80", "ldh ($26),a", "xor a", "ldh ($1a),a"]
        nr51 = r.random() < 0.6
        code = [0xC9] if nr51 else [0x76, r.choice([0x00, 0x3C, 0x04, 0xF0]), 0x44, 0xC9]
        for i, b in enumerate(code):
            out += ["ld a,%s" % h(b), "ldh (%s),a" % h(0x30 + i)]
        if nr51:
            out += ["ld a,$76", "ldh ($25),a"]
        out += self.wake_setup()
        out += ["ld a,$f0", "ldh ($12),a", "ld a,$3f", "ldh ($11),a",
                "ld a,%s" % h(r.choice([0xC0, 0xC0, 0x80])), "ldh ($14),a"]
        if r.random() < 0.7:
            out += self.b_delay()
        if not nr51 and r.random() < 0.1:
            out += ["ld a,$80", "ldh ($1a),a", "ld a,$87", "ldh ($1e),a"]
        out += [r.choice(["di", "di", "nop"]), "xor a", "ldh ($0f),a", "ld bc,%s" % back, "push bc", "push bc",
                "jp %s" % ("$ff25" if nr51 else "$ff30"), back + ": ld sp,$c7f0", "call log"]
        return out

    BLOCKS = [("apureg", 5), ("iocode", 4), ("sound", 5), ("io_write", 10), ("io_read", 7), ("delay", 7), ("halt", 12), ("speed", 6), ("stop", 2),
              ("hdma", 9), ("dma", 10), ("mem", 6), ("cart", 4), ("timer", 6), ("serial", 3), ("lcd", 4),
              ("stack", 3), ("soup", 5), ("wait_ly", 6), ("wramcode", 2)]

    def b_phase(self):
        """Moves the PPU's phase against the CPU: reads at odd offsets, mid-line writes, LCD off
        and on, STAT sources and speed switches."""
        r = self.r
        out = []
        for _ in range(r.randrange(2, 8)):
            out += r.choice([
                ["nop"] * r.randrange(1, 6), ["ldh a,($41)", "call log"], ["ldh a,($44)", "call log"],
                ["ldh a,($0f)", "call log"], ["ld a,%s" % h(r.randrange(256)), "ldh ($43),a"],
                ["ld a,%s" % h(r.choice([0x08, 0x48, 0x28, 0x78, 0x00])), "ldh ($41),a"],
                ["ldh a,($40)", "xor $80", "ldh ($40),a"], ["ldh a,($40)", "or $80", "ldh ($40),a"],
                ["ldh a,($40)", "xor $22", "ldh ($40),a"], ["ld a,%d" % r.randrange(154), "ldh ($4a),a"],
                ["ld a,%d" % r.randrange(168), "ldh ($4b),a"], ["ld a,%d" % r.randrange(154), "ldh ($45),a"],
                ["ld a,$01", "ldh ($4d),a", "db $10,$00"], ["ld a,$80", "ldh ($55),a"],
                ["ldh a,($55)", "call log"], ["xor a", "ldh ($0f),a", "ld a,$02", "ld ($ffff),a", "halt", "nop"],
                ["ld a,($8000)", "call log"], ["ld a,($fe00)", "call log"], ["ldh a,($69)", "call log"]])
        return out

    DS_BLOCKS = [("phase", 30), ("wait_ly", 8), ("delay", 5), ("speed", 6), ("hdma", 6), ("halt", 4),
                 ("lcd", 3), ("io_read", 3), ("dma", 1)]

    def block(self):
        table = self.DS_BLOCKS if self.focus == "ds" else self.BLOCKS
        names = [n for n, _ in table]
        weights = [w for _, w in table]
        return getattr(self, "b_" + self.r.choices(names, weights)[0])()

    # --- HRAM routines (run with OAM DMA going) ------------------------------------------

    def hram_line(self):
        r = self.r
        return r.choice([
            ["nop"], ["inc b"], ["ldh a,($44)", "ldh ($f8),a"], ["ldh a,($41)", "ldh ($f9),a"],
            ["ldh a,($0f)", "ldh ($fa),a"], ["ldh a,($05)", "ldh ($fb),a"], ["ldh ($04),a"], ["xor a", "ldh ($0f),a"],
            ["ld a,$05", "ldh ($07),a", "ld a,$04", "ld ($ffff),a", "halt", "nop"], ["halt"], ["ei"], ["di"], ["ld a,$04", "ld ($ffff),a"], ["ld a,$01", "ld ($ffff),a"],
            ["ld a,$05", "ldh ($07),a"], ["ld a,$fe", "ldh ($05),a"], ["ldh a,($40)", "xor $80", "ldh ($40),a"],
            ["ld a,$c3", "ldh ($46),a"], ["ldh ($46),a"], ["ld a,($fe00)", "ldh ($fc),a"], ["ld ($fe10),a"],
            ["ld a,($8000)", "ldh ($fd),a"], ["ld ($8001),a"], ["ld a,($c301)", "ldh ($fe),a"], ["ld ($c302),a"],
            ["ld a,($a000)", "ldh ($f8),a"], ["ld a,($0150)", "ldh ($fe),a"], ["ld a,$01", "ldh ($4d),a", "db $10,$00"],
            ["ld a,$80", "ldh ($55),a"], ["ld a,$00", "ldh ($55),a"], ["ld a,$08", "ldh ($41),a"],
            ["ld a,$02", "ld ($ffff),a"], ["ld a,$01", "ldh ($4f),a"], ["ld a,$02", "ldh ($70),a"],
        ])

    def hram_routine(self, budget):
        r = self.r
        body = []
        size = 0
        pre = ["di"] if r.random() < 0.9 else []
        start = pre + ["ldh ($46),a"]
        tail = ["ld a,$%02x" % (r.choice([0x29, 0x30, 0x28, 0x2a]) if r.random() < 0.93 else r.choice([0x10, 0x27, 0x26, 0x01])), "dec a", "jr nz,-3", "ret"]
        for _ in range(r.randrange(0, 7)):
            line = self.hram_line()
            if "db $10,$00" in line and not (self.model == "cgb" and self.cgb_flag & 0x80):
                continue
            if line in (["halt"], ["ei"]) and r.random() < 0.7:
                continue
            text = "\n".join(line)
            n = len(assemble(text.replace("jr nz,-3", "nop"), 0xFF80)[0])
            if size + n > budget:
                break
            size += n
            body += line
        return start, body, tail


def hram_bytes(parts):
    lines = parts[0] + parts[1]
    code = assemble("\n".join(lines), 0xFF80)[0]
    tail = assemble(parts[2][0] + "\ndec a", 0xFF80)[0]
    return code + tail + bytes([0x20, 0xFD, 0xC9])


class Program:
    """A generated case: everything the ROM is built from, so blocks can be removed."""

    def __init__(self, seed, focus=None):
        g = Gen(seed, focus)
        r = g.r
        self.seed, self.model, self.cgb_flag, self.cart = seed, g.model, g.cgb_flag, g.cart
        self.banks, self.ram_code, self.boot = g.banks, g.ram_code, g.boot
        self.bank_data = {k: bytes(r.randrange(256) for _ in range(64)) for k in range(1, self.banks)}
        self.init = []
        self.init.append(["ld a,%s" % h(r.randrange(0xE0)), "ldh ($06),a", "ld a,%s" % h(r.choice([4, 5, 6, 7, 0])),
                          "ldh ($07),a"])
        self.init.append(["ld a,%s" % h(g.value(0x40) | 0x80), "ldh ($40),a"])
        self.init.append(["ld a,%s" % h(g.value(0x41)), "ldh ($41),a", "ld a,%s" % h(g.value(0x45)), "ldh ($45),a"])
        self.init.append(["ld a,%s" % h(g.value(0x4A)), "ldh ($4a),a", "ld a,%s" % h(g.value(0x4B)), "ldh ($4b),a"])
        self.init.append(["ld a,%s" % h(r.randrange(32)), "ld ($ffff),a"])
        if r.random() < 0.6:
            self.init.append(["ld a,$0a", "ld ($0000),a"])
        if r.random() < 0.5:
            self.init.append([r.choice(["ei", "di"])])
        self.main = [g.block() for _ in range(r.randrange(2, 16))]
        if focus == "ds":
            self.init.append(["ld a,$01", "ldh ($4d),a", "db $10,$00"])
        self.hram = []
        for i in range(3):
            self.hram.append(g.hram_routine(24))
        # Interrupt handlers: what each logs and does; `ret` leaves IME off.
        self.isr = []
        for i in range(5):
            body = []
            for _ in range(r.randrange(0, 3)):
                body.append(r.choice([
                    ["ldh a,($45)", "add a,$07", "ldh ($45),a"], ["ld a,$c3", "call hr0"], ["ldh a,($0f)", "call log"],
                    ["ldh a,($41)", "call log"], ["ld a,$fe", "ldh ($05),a"], ["xor a", "ldh ($0f),a"],
                    ["ld a,%s" % h(r.randrange(32)), "ldh ($0f),a"], ["ldh a,($40)", "xor $80", "ldh ($40),a"],
                    ["ldh a,($05)", "call log"], ["ldh a,($44)", "call log"], ["nop"],
                    ["ldh a,($40)", "xor $02", "ldh ($40),a"], ["ld a,$81", "ldh ($02),a"], *([["ei"]] if r.random() < 0.15 else []),
                    ["ld a,%s" % h(r.randrange(256)), "ldh ($43),a"], ["ld a,$80", "ldh ($55),a"],
                    ["ld a,($fe00)", "call log"], ["ldh a,($55)", "call log"], ["ldh a,($04)", "call log"],
                ]))
            self.isr.append((body, r.choice(["reti", "reti", "reti", "ret"])))
        self.events = []
        self.lengths = sorted({int(r.choice([r.uniform(0.02, 2), r.uniform(2, 12), r.uniform(12, 50)]) * FRAME)
                               for _ in range(2)})
        if g.boot:
            self.lengths = [int(r.uniform(200, 420) * FRAME)]
        if g.movie:
            t, end = 0, max(self.lengths)
            while len(self.events) < 120:
                t += int(r.choice([r.uniform(1, 2000), r.uniform(2000, 3 * FRAME), r.uniform(2000, FRAME)]))
                if t >= end:
                    break
                if r.random() < 0.05:
                    self.events.append("p %d 0" % t)
                    t += r.randrange(1, 5000)
                    if t >= end:
                        break
                    self.events.append("p %d 1" % t)
                else:
                    self.events.append("i %d %02x" % (t, r.choice([0, 0, 1, 2, 4, 8, 16, 32, 64, 128, r.randrange(256)])))

    def source(self):
        hrams = [hram_bytes(p) for p in self.hram]
        out = ["ld sp,$c7f0", "xor a", "ld ($c000),a", "ld ($c002),a", "ld a,$c8", "ld ($c001),a"]
        # HRAM routines to $FF80, 40 bytes apart.
        for i, code in enumerate(hrams):
            out += ["ld hl,$%04x" % (0xFF80 + 40 * i), "ld de,hrom%d" % i, "ld b,%d" % len(code),
                    "cp%d: ld a,(de)" % i, "ld (hl+),a", "inc de", "dec b", "jr nz,cp%d" % i]
        # Sprite table at $C300 and some tiles, with the LCD off.
        out += ["ld hl,$c300", "ld b,160", "ld a,$10", "oi: ld (hl+),a", "add a,$0b", "dec b", "jr nz,oi",
                "xor a", "ldh ($40),a", "ld hl,$8000", "ld bc,$0400", "vi: ld a,l", "xor h", "ld (hl+),a",
                "dec bc", "ld a,b", "or c", "jr nz,vi", "ld hl,$c300", "ld de,$fe00", "ld b,160", "so: ld a,(hl+)", "ld (de),a",
                "inc de", "dec b", "jr nz,so", "ld a,$93", "ldh ($40),a"]
        for block in self.init:
            out += block
        out.append("mainloop: ld sp,$c7f0")
        for block in self.main:
            out += block
        out += ["jp mainloop",
                "log: push hl", "push af", "ld hl,$c000", "ld a,(hl+)", "ld h,(hl)", "ld l,a", "pop af",
                "ld (hl+),a", "push af", "ld a,h", "and $07", "or $c8", "ld h,a", "ld a,l", "ld ($c000),a",
                "ld a,h", "ld ($c001),a", "ld a,($c002)", "rlca", "ld h,a", "pop af", "push af", "add a,h",
                "ld ($c002),a", "pop af", "pop hl", "ret",
                "sub0: inc b", "ret z", "dec c", "ret", "sub1: push bc", "pop de", "ret nc", "rst $38", "ret"]
        for i, (body, end) in enumerate(self.isr):
            out += ["isr%d: push af" % i, "push hl", "ld a,$%02x" % (0xE0 + i), "call log", "ldh a,($44)", "call log",
                    "ldh a,($05)", "call log"]
            for block in body:
                out += block
            out += ["pop hl", "pop af", end]
        # `call hrN` reaches HRAM.
        text = "\n".join(out)
        for i in range(3):
            text = text.replace("call hr%d\n" % i, "call $%04x\n" % (0xFF80 + 40 * i))
        for i, code in enumerate(hrams):
            text += "\nhrom%d: db %s" % (i, ",".join(h(b) for b in code))
        return text

    def image(self, logo=None):
        source = self.source()
        labels = assemble(source, 0x150)[1]
        vectors = {0x40 + 8 * i: "jp $%04x" % labels["isr%d" % i] for i in range(5)}
        vectors[0x38] = "ret"
        banks = {k: v for k, v in self.bank_data.items()}
        image = bytearray(rom(source, cart_type=self.cart, rom_banks=self.banks, ram_code=self.ram_code,
                              cgb=self.cgb_flag, vectors=vectors, banks=banks))
        if logo:
            image[0x104:0x134] = logo
            image[0x14D] = header_checksum(image)
            total = (sum(image) - image[0x14E] - image[0x14F]) & 0xFFFF
            image[0x14E], image[0x14F] = total >> 8, total & 0xFF
        return bytes(image)


class Runner:
    def __init__(self, ratboy, games=None, focus=None):
        self.focus = focus
        self.ratboy = ratboy
        self.games = games
        self.logo = {}
        if games:
            path = os.path.join(games, "dmg_boot.bin")
            if os.path.isfile(path):
                with open(path, "rb") as f:
                    self.logo = f.read()[0xA8:0xD8]

    def files(self, p, tmp):
        """Writes the case's files; returns the fixed arguments."""
        boot = p.boot and self.games and self.logo
        image = p.image(self.logo if boot else None)
        path = os.path.join(tmp, "t.gb")
        with open(path, "wb") as f:
            f.write(image)
        args = [path, "--model", p.model]
        if boot:
            args += ["--boot", os.path.join(self.games, p.model + "_boot.bin")]
        if p.events:
            movie = os.path.join(tmp, "t.rbm")
            with open(movie, "w", newline="\n") as f:
                f.write("rbm 1\nmodel %s\nboot_rom %s\nrom_sha256 %s\nstart power-on\nlength %d\n%s\n"
                        % (p.model, "yes" if boot else "no", hashlib.sha256(image).hexdigest(),
                           max(p.lengths) + 1, "\n".join(p.events)))
            args += ["--movie", movie]
        return args

    def one(self, args, extra):
        dump = None
        if "DUMP" in extra:
            dump = os.path.join(os.path.dirname(args[0]), "dump.txt")
            extra = [dump if x == "DUMP" else x for x in extra]
            if os.path.exists(dump):
                os.remove(dump)
        try:
            res = subprocess.run([self.ratboy, "run", *args, *extra], capture_output=True, text=True,
                                 errors="replace", timeout=20 if dump else 900)
        except subprocess.TimeoutExpired:
            return "timeout"
        text = "exit %d\n%s%s" % (res.returncode, res.stdout, res.stderr)
        if dump and os.path.exists(dump):
            with open(dump, errors="replace") as f:
                text += f.read()
        return text

    def compare(self, p, variants=None, first=True):
        """The variants (run arguments) under which the two engines differ, with both outputs."""
        if variants is None:
            variants = []
            lengths = p.lengths
            if self.focus == "ds":
                rs = random.Random(p.seed + 1)
                lengths = [int(rs.uniform(0.02, 30) * FRAME) for _ in range(5)]
            for t in lengths:
                base = ["--ticks", str(t), "--state-hash", "--regs", "--serial-out"]
                variants += [base, base + ["--hash"]]
            # A stop in the middle of an instruction, and a dump sampled at an odd period (which
            # stops the quick engine at instruction boundaries all along the run).
            rr = random.Random(p.seed)
            t = max(p.lengths)
            variants.append(["--ticks", str(t), "--cycles", str(rr.randrange(1, max(2, t // 8))),
                             "--state-hash", "--regs", "--hash"])
            variants.append(["--ticks", str(min(t, 12 * FRAME)), "--dump", "DUMP", "--dump-every",
                             str(rr.choice([35117, 140448, 70001])), "--state-hash"])
        bad = []
        with tempfile.TemporaryDirectory(prefix="qfuzz_") as tmp:
            args = self.files(p, tmp)
            for v in variants:
                a = self.one(args, v + ["--reference"])
                b = self.one(args, v)
                if a != b:
                    bad.append((v, a, b))
                    if first:
                        break
        return bad


def removals(p):
    """Every list in the program that blocks can be taken from."""
    lists = [p.main, p.init, p.events]
    lists += [body for body, _ in p.isr]
    lists += [parts[1] for parts in p.hram]
    lists += [parts[0] for parts in p.hram]
    return lists


def flatten_blocks(p):
    """Turns the main blocks into single lines where labels allow (for finer shrinking)."""
    out = []
    for block in p.main:
        if any(":" in line or line.startswith("j") for line in block):
            out.append(block)
        else:
            out += [[line] for line in block]
    p.main[:] = out


def minimise(runner, p, variant):
    def differs():
        try:
            return bool(runner.compare(p, [variant]))
        except Exception:
            return False

    for stage in (0, 1):
        if stage == 1:
            flatten_blocks(p)
        changed = True
        while changed:
            changed = False
            for items in removals(p):
                size = max(len(items) // 2, 1)
                while size >= 1:
                    i = 0
                    while i < len(items):
                        saved = items[:]
                        del items[i:i + size]
                        if differs():
                            changed = True
                        else:
                            items[:] = saved
                            i += size
                    size //= 2
    return p


def signature(out):
    return " ".join(line for line in out.splitlines() if line.startswith(("state-hash", "frame-hash", "hash", "exit")))


def save(runner, p, variant, outputs, folder, minimised):
    os.makedirs(folder, exist_ok=True)
    args = runner.files(p, folder)
    with open(os.path.join(folder, "source.asm"), "w") as f:
        f.write(p.source() + "\n")
    with open(os.path.join(folder, "info.txt"), "w") as f:
        f.write("seed %d model %s cgb_flag %02x cart %02x boot %s minimised %s\n" % (
            p.seed, p.model, p.cgb_flag, p.cart, p.boot, minimised))
        f.write("ratboy run %s %s [--reference]\n" % (" ".join(args), " ".join(variant)))
        f.write("main blocks: %r\ninit: %r\nisr: %r\nhram: %r\nevents: %r\n" % (p.main, p.init, p.isr, p.hram, p.events))
        f.write("--- reference\n%s\n--- quick\n%s\n" % outputs)


def check_seed(runner, seed, out, shrink):
    p = Program(seed, runner.focus)
    try:
        bad = runner.compare(p)
    except Exception as e:  # a generator bug: report, do not stop the run
        return seed, "generator error: %r" % e
    if not bad:
        return seed, None
    variant, a, b = bad[0]
    text = "differs with %s\n reference: %s\n quick:     %s" % (" ".join(variant), signature(a), signature(b))
    if out:
        folder = os.path.join(out, "seed%d" % seed)
        save(runner, p, variant, (a, b), folder, False)
        if shrink:
            minimise(runner, p, variant)
            again = runner.compare(p, [variant])
            if again:
                save(runner, p, variant, (again[0][1], again[0][2]), folder + "-min", True)
        text += "\n saved " + folder
    return seed, text


def fuzz(runner, seeds, jobs, out=None, shrink=True, progress=False):
    """Runs the seeds; returns [(seed, description)] of those that differ or fail."""
    failures = []
    done = 0
    with ThreadPoolExecutor(jobs) as pool:
        for seed, text in pool.map(lambda s: check_seed(runner, s, out, shrink), seeds):
            done += 1
            if text:
                failures.append((seed, text))
                print("seed %d: %s" % (seed, text), flush=True)
            if progress and done % 200 == 0:
                print("%d/%d done, %d differ" % (done, len(seeds), len(failures)), flush=True)
    return failures


def main():
    a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    a.add_argument("--ratboy", default=os.environ.get("RATBOY") or os.path.join(ROOT, "build", "ratboy"))
    a.add_argument("--games", default=os.environ.get("RATBOY_GAMES"))
    a.add_argument("-n", type=int, default=200)
    a.add_argument("--seed", type=int, default=0)
    a.add_argument("-j", type=int, default=os.cpu_count() or 4)
    a.add_argument("--out", default=None)
    a.add_argument("--no-minimise", action="store_true")
    a.add_argument("--show", type=int, help="print one seed's source and stop")
    a.add_argument("--focus", choices=["ds"], help="ds: CGB double speed and the PPU's phase")
    o = a.parse_args()
    if o.show is not None:
        print(Program(o.show, o.focus).source())
        return 0
    failures = fuzz(Runner(o.ratboy, o.games, o.focus), range(o.seed, o.seed + o.n), o.j, o.out, not o.no_minimise, True)
    print("quickfuzz: %d/%d programs identical" % (o.n - len(failures), o.n))
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
