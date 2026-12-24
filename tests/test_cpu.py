"""The SM83 core alone against SingleStepTests sm83 bus traces, one test per
opcode table, plus interrupt, HALT and EI scenarios, through tools/cpucheck.

RATBOY_CPU_CASES is the number of cases per opcode (default 100, or "all").
"""
import json
import os
import struct
import subprocess
import unittest

CPUCHECK = os.environ.get("CPUCHECK", "build/cpucheck")
ROMS = os.environ.get("RATBOY_ROMS") or next(
    (p for p in ("F:/ratboy-roms", "/mnt/f/ratboy-roms", "/f/ratboy-roms")
     if os.path.isdir(p)), "roms")
REQUIRE_ROMS = bool(os.environ.get("RATBOY_REQUIRE_ROMS"))

# The opcodes that hang the CPU; the traces have no files for them.
ILLEGAL = (0xD3, 0xDB, 0xDD, 0xE3, 0xE4, 0xEB, 0xEC, 0xED, 0xF4, 0xFC, 0xFD)


def _case_limit():
    raw = os.environ.get("RATBOY_CPU_CASES", "100").strip().lower()
    return None if raw == "all" else int(raw)


def _kind(flags):
    """Read, write or internal, from the trace's three pin characters."""
    if flags[2] != "m":
        return 2
    return 1 if flags[1] == "w" else 0


def _state(s):
    return struct.pack("<HH10B", s["pc"], s["sp"], s["a"], s["b"], s["c"],
                       s["d"], s["e"], s["f"], s["h"], s["l"], s.get("ime", 0),
                       s.get("ei", 0))


def _cells(ram):
    out = bytearray(struct.pack("<H", len(ram)))
    for addr, value in ram:
        out += struct.pack("<HB", addr, value)
    return out


def _encode(opcode, case):
    name = case["name"].encode("ascii", "replace")[:255]
    out = bytearray((opcode, len(name)))
    out += name
    out += _state(case["initial"])
    out += _state(case["final"])
    out += _cells(case["initial"]["ram"])
    out += _cells(case["final"]["ram"])
    out += struct.pack("<H", len(case["cycles"]))
    for addr, data, flags in case["cycles"]:
        out += struct.pack("<HBB", addr or 0, data or 0, _kind(flags))
    return out


class SingleStepTests(unittest.TestCase):
    def _run(self, names):
        directory = os.path.join(ROMS, "sm83", "v1")
        if not os.path.isdir(directory):
            if REQUIRE_ROMS:
                self.fail("missing " + directory)
            self.skipTest("no " + directory + " (run tools/fetch-test-roms.sh)")
        if not (os.path.exists(CPUCHECK) or os.path.exists(CPUCHECK + ".exe")):
            self.skipTest("cpucheck is not built: " + CPUCHECK)
        limit = _case_limit()
        stream = bytearray(b"SM83")
        for opcode, name in names:
            with open(os.path.join(directory, name), encoding="utf-8") as f:
                for case in json.load(f)[:limit]:
                    stream += _encode(opcode, case)
        res = subprocess.run([CPUCHECK], input=bytes(stream),
                             capture_output=True, timeout=600)
        self.assertEqual(res.returncode, 0,
                         (res.stdout + res.stderr).decode(errors="replace"))

    def _plain(self, lo, hi):
        self._run([(op, "%02x.json" % op) for op in range(lo, hi)
                   if op != 0xCB and op not in ILLEGAL])

    def _cb(self, lo, hi):
        self._run([(0xCB, "cb %02x.json" % op) for op in range(lo, hi)])

    def test_opcodes_00_3f(self):
        self._plain(0x00, 0x40)

    def test_opcodes_40_7f(self):
        self._plain(0x40, 0x80)

    def test_opcodes_80_bf(self):
        self._plain(0x80, 0xC0)

    def test_opcodes_c0_ff(self):
        self._plain(0xC0, 0x100)

    def test_cb_shifts(self):
        self._cb(0x00, 0x40)

    def test_cb_bit(self):
        self._cb(0x40, 0x80)

    def test_cb_res_set(self):
        self._cb(0x80, 0x100)


def _rd(addr, data):
    return (addr, data, "r-m")


def _wr(addr, data):
    return (addr, data, "-wm")


IDLE = (0, 0, "---")
# An internal cycle in which the VBlank request arrives.
IDLE_RAISE = (0, 0, "---", 0x80)
IF, IE = 0xFF0F, 0xFFFF


def _dispatch(pc, sp=0xD000):
    """The five cycles of a dispatch from `pc`."""
    return [_rd(pc, 0), IDLE, IDLE, _wr(sp - 1, pc >> 8), _wr(sp - 2, pc & 0xFF)]


class InterruptTests(unittest.TestCase):
    """Each scenario: program bytes at $0100, then the expected cycles and the
    expected registers afterwards. See docs/semantics-cpu.md."""

    def _scenario(self, code, cycles, final, pc=0x0100, sp=0xD000, ime=0,
                  ie=1, iflag=1, final_if=None):
        if not (os.path.exists(CPUCHECK) or os.path.exists(CPUCHECK + ".exe")):
            self.skipTest("cpucheck is not built: " + CPUCHECK)
        regs = dict.fromkeys("abcdefhl", 0)
        ram = [(pc + i, b) for i, b in enumerate(code)] + [(IE, ie), (IF, iflag)]
        initial = dict(regs, pc=pc, sp=sp, ime=ime, ram=ram)
        want_ram = [] if final_if is None else [(IF, final_if)]
        last = dict(regs, ram=want_ram, **final)
        out = bytearray((0, 0))
        out += _state(initial) + _state(last) + _cells(ram) + _cells(want_ram)
        out += struct.pack("<H", len(cycles))
        for cycle in cycles:
            raised = cycle[3] if len(cycle) > 3 else 0
            out += struct.pack("<HBB", cycle[0], cycle[1],
                               _kind(cycle[2]) | raised)
        res = subprocess.run([CPUCHECK], input=b"SCEN" + bytes(out),
                             capture_output=True, timeout=60)
        self.assertEqual(res.returncode, 0,
                         (res.stdout + res.stderr).decode(errors="replace"))

    def test_dispatch_is_five_cycles(self):
        cycles = _dispatch(0x0100) + [_rd(0x0040, 0)]
        self._scenario([0], cycles, dict(pc=0x0041, sp=0xCFFE), ime=1,
                       final_if=0)

    def test_priority(self):
        cycles = _dispatch(0x0100)
        self._scenario([0], cycles, dict(pc=0x0048, sp=0xCFFE), ime=1,
                       ie=0x1F, iflag=0x16, final_if=0x14)

    def test_ei_takes_effect_one_instruction_late(self):
        cycles = [_rd(0x100, 0xFB), _rd(0x101, 0)] + _dispatch(0x0102)
        self._scenario([0xFB, 0x00, 0x00], cycles, dict(pc=0x40, sp=0xCFFE),
                       final_if=0)

    def test_di_after_ei_blocks(self):
        cycles = [_rd(0x100, 0xFB), _rd(0x101, 0xF3), _rd(0x102, 0),
                  _rd(0x103, 0)]
        self._scenario([0xFB, 0xF3, 0, 0], cycles, dict(pc=0x104, sp=0xD000),
                       final_if=1)

    def test_reti_enables_at_once(self):
        # RETI pops $0000, then the interrupt is taken before anything there.
        cycles = [_rd(0x100, 0xD9), _rd(0xD000, 0), _rd(0xD001, 0), IDLE]
        cycles += _dispatch(0x0000, 0xD002)
        self._scenario([0xD9], cycles, dict(pc=0x40, sp=0xD000), final_if=0)

    def test_halt_bug(self):
        # INC A after HALT runs twice. (A is checked through the final state.)
        cycles = [_rd(0x100, 0x76), IDLE, _rd(0x101, 0x04), _rd(0x101, 0x04)]
        self._scenario([0x76, 0x04], cycles,
                       dict(pc=0x102, sp=0xD000, b=2), final_if=1)

    def test_ei_halt_returns_to_halt(self):
        cycles = [_rd(0x100, 0xFB), _rd(0x101, 0x76), IDLE]
        cycles += _dispatch(0x0101)
        cycles[3] = _rd(0x101, 0x76)
        self._scenario([0xFB, 0x76], cycles, dict(pc=0x40, sp=0xCFFE),
                       final_if=0)

    def test_halt_wake_without_ime(self):
        cycles = [_rd(0x100, 0x76), IDLE, IDLE, IDLE_RAISE, _rd(0x101, 0)]
        self._scenario([0x76, 0], cycles, dict(pc=0x102, sp=0xD000), iflag=0,
                       final_if=1)

    def test_halt_wake_with_ime(self):
        cycles = [_rd(0x100, 0x76), IDLE, IDLE_RAISE] + _dispatch(0x0101)
        self._scenario([0x76, 0], cycles, dict(pc=0x40, sp=0xCFFE), ime=1,
                       iflag=0, final_if=0)

    def test_ie_push_high_byte_cancels(self):
        # SP=0: the high byte lands in IE and disables the interrupt.
        cycles = [_rd(0x200, 0), IDLE, IDLE, _wr(0xFFFF, 2), _wr(0xFFFE, 0)]
        self._scenario([0], cycles, dict(pc=0, sp=0xFFFE), pc=0x200, sp=0,
                       ime=1, final_if=1)

    def test_ie_push_low_byte_is_too_late(self):
        cycles = [_rd(0x200, 0), IDLE, IDLE, _wr(0x0000, 2), _wr(0xFFFF, 0)]
        self._scenario([0], cycles, dict(pc=0x40, sp=0xFFFF), pc=0x200, sp=1,
                       ime=1, final_if=0)

    def test_illegal_opcode_locks(self):
        cycles = [_rd(0x100, 0xD3), IDLE, IDLE, IDLE]
        self._scenario([0xD3], cycles, dict(pc=0x101, sp=0xD000),
                       iflag=1, final_if=1)


if __name__ == "__main__":
    unittest.main()
