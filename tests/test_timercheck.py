"""Differential test of the Lean model of the timer and IE/IF (lean/RatboyModel/Timer.lean,
Gb/Irq.lean) against the Rattle code, through tools/timercheck.

Random operation streams and random programs are piped into both executables; their traces must
be the same bytes.

    TIMERCHECK       the Rattle tool (default: build/timercheck, or on Windows the one in WSL,
                     ~/rb/work/build/$RATBOY_OUT/timercheck)
    LEAN_TIMERCHECK  the Lean executable (default lean/.lake/build/bin/ratboy-timer-check)
    RATBOY_DIFF_CASES  cases per stream (default 3000)

The test is skipped if either executable is missing (the sandbox has no Lean).
"""
import os
import random
import shutil
import struct
import subprocess
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CASES = int(os.environ.get("RATBOY_DIFF_CASES", "3000"))


def tool_command(name):
    """The command that runs the Rattle tool `name`, or None."""
    given = os.environ.get(name.upper())
    if given:
        return [given] if os.path.isfile(given) else None
    local = os.path.join(ROOT, "build", name)
    if os.path.isfile(local) and os.name != "nt":
        return [local]
    if os.name == "nt" and shutil.which("wsl"):
        out = os.environ.get("RATBOY_OUT", "")
        if not all(c.isalnum() or c in "-_" for c in out):
            return None
        path = '"$HOME/rb/work/build/%s/%s"' % (out, name)
        if subprocess.run(["wsl", "-e", "bash", "-c", "test -x " + path]).returncode == 0:
            return ["wsl", "-e", "bash", "-c", "exec " + path]
    return None


def lean_command(env, name):
    path = os.environ.get(env) or os.path.join(
        ROOT, "lean", ".lake", "build", "bin", name + (".exe" if os.name == "nt" else ""))
    return [path] if os.path.isfile(path) else None


def compare(case, tool, lean, data):
    """Runs both on `data`; returns the number of trace lines, or fails at the first that differs."""
    outputs = []
    for command in (tool, lean):
        done = subprocess.run(command, input=data, capture_output=True, timeout=600)
        case.assertEqual(done.returncode, 0, (command, done.stderr[-2000:]))
        outputs.append(done.stdout.decode("ascii").split("\n"))
    rattle, model = outputs
    for i, (a, b) in enumerate(zip(rattle, model)):
        if a != b:
            case.fail("line %d differs: rattle %r, lean %r" % (i, a, b))
    case.assertEqual(len(rattle), len(model))
    return len(rattle) - 1


def near_edge(rng):
    """A counter value, mostly just below a carry out of one of the bits the timer watches."""
    if rng.random() < 0.3:
        return rng.randrange(0x10000)
    step = rng.choice((8, 16, 64, 256, 1024, 4096, 8192, 16384))
    return (rng.randrange(1, 0x10000 // step + 1) * step - rng.randrange(0, 12)) & 0xFFFF


def near_overflow(rng):
    return rng.choice((0xFF, 0xFF, 0xFE, rng.randrange(256)))


def timer_stream(rng, cases):
    out = bytearray(b"TIM0")
    for _ in range(cases):
        tac = rng.choice((4, 5, 5, 5, 6, 7, rng.randrange(8)))
        count = rng.randrange(20, 120)
        out += struct.pack("<HBBBH", near_edge(rng), near_overflow(rng), near_overflow(rng), tac, count)
        for _ in range(count):
            code = rng.choice((0, 0, 0, 0, 0, 1, 2, 3, 4, 4, 5, 6, 7))
            a, b = rng.randrange(256), rng.randrange(256)
            if code == 0:
                b = rng.choice((1, 1, 2, 3, 4, 5, 8, 17, 64, b))
            elif code in (5, 6):
                b = near_overflow(rng)
            elif code == 7:
                a, b = struct.pack("<H", near_edge(rng))
            out += bytes((code, a, b))
    return bytes(out)


def program(rng):
    """A ROM image from address 0: interrupt handlers and a loop of timer and IE/IF accesses.

    Every HALT is followed by a one-byte instruction: the HALT bug would otherwise run an operand
    byte as an opcode, and so reach registers the cut-down console of the model does not have."""
    rom = bytearray(0x150)
    rom[0x38] = 0xC9                                        # RET
    for vector in (0x40, 0x48, 0x50, 0x58, 0x60):
        body = rng.choice((b"\xd9", b"\xf0\x05\xd9", b"\xf0\x0f\xd9", b"\x3c\xe0\x05\xd9",
                           b"\x3c\xe0\x07\xd9", b"\xe0\x04\xd9"))
        rom[vector:vector + len(body)] = body
    rom[0x100:0x104] = b"\x00\xc3\x50\x01"                  # NOP; JP $0150

    def set_reg(reg, value):
        return bytes((0x3E, value, 0xE0, reg))              # LD A,n; LDH (n),A

    code = bytearray()
    code += set_reg(0x07, rng.choice((4, 5, 5, 6, 7))) + set_reg(0xFF, rng.randrange(32))
    code += set_reg(0x06, near_overflow(rng)) + set_reg(0x05, near_overflow(rng)) + b"\xfb"
    for _ in range(rng.randrange(10, 80)):
        pick = rng.randrange(14)
        if pick == 0:
            code += set_reg(0x07, rng.randrange(8))
        elif pick == 1:
            code += set_reg(0x05, near_overflow(rng))
        elif pick == 2:
            code += set_reg(0x06, near_overflow(rng))
        elif pick == 3:
            code += set_reg(0x0F, rng.randrange(256))
        elif pick == 4:
            code += set_reg(0xFF, rng.randrange(256))
        elif pick == 5:
            code += bytes((0xE0, rng.choice((0x04, 0x05, 0x06, 0x07, 0x0F))))
        elif pick == 6:
            code += bytes((0xF0, rng.choice((0x04, 0x05, 0x06, 0x07, 0x0F, 0xFF))))
        elif pick == 7:
            code += rng.choice((b"\xfb", b"\xfb", b"\xf3"))
        elif pick == 8:
            code += set_reg(0x07, 5) + set_reg(0xFF, 4) + b"\x76\x3c"   # HALT until the timer
        elif pick == 9:
            code += b"\x76\x3c"                          # HALT; INC A (the HALT bug repeats it)
        else:
            code += b"\x00" * rng.randrange(1, 4)
    code += b"\xc3\x50\x01"                                 # JP $0150
    return bytes(rom) + bytes(code)


def console_stream(rng, cases, cycles):
    out = bytearray(b"TIM1")
    for _ in range(cases):
        rom = program(rng)
        out += struct.pack("<BHHH", rng.randrange(2), near_edge(rng), cycles, len(rom)) + rom
    return bytes(out)


class TimerDifferential(unittest.TestCase):
    def setUp(self):
        self.tool = tool_command("timercheck")
        self.lean = lean_command("LEAN_TIMERCHECK", "ratboy-timer-check")
        if not self.tool or not self.lean:
            self.skipTest("timercheck or the Lean checker is not built")

    def test_timer_operations(self):
        data = timer_stream(random.Random(1), CASES)
        lines = compare(self, self.tool, self.lean, data)
        self.assertGreater(lines, CASES * 10)

    def test_console_interrupt_dispatch(self):
        data = console_stream(random.Random(2), CASES, 600)
        lines = compare(self, self.tool, self.lean, data)
        self.assertEqual(lines, CASES * 600)


if __name__ == "__main__":
    unittest.main()
