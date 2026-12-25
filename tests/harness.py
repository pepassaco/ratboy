"""Shared helpers: where the executable and the fetched ROMs are, how to run
them, and a tiny SM83 assembler / ROM builder for tests that need no outside file.

    RATBOY               the emulator (default build/ratboy)
    RATBOY_ROMS          what tools/fetch-test-roms.sh filled
    RATBOY_REQUIRE_ROMS  missing files or executable fail instead of skipping
"""
import os
import re
import subprocess
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
RATBOY = os.environ.get("RATBOY") or os.path.join(ROOT, "build", "ratboy")
ROMS = os.environ.get("RATBOY_ROMS") or next(
    (p for p in ("/roms", "F:/ratboy-roms", "/mnt/f/ratboy-roms", "/f/ratboy-roms")
     if os.path.isdir(p)), os.path.join(ROOT, "roms"))
REQUIRE_ROMS = bool(os.environ.get("RATBOY_REQUIRE_ROMS"))


def missing(case, reason):
    if REQUIRE_ROMS:
        case.fail(reason)
    case.skipTest(reason)


def need_ratboy(case):
    if not (os.path.isfile(RATBOY) or os.path.isfile(RATBOY + ".exe")):
        missing(case, "no executable at " + RATBOY + " (set RATBOY)")


def need(case, *parts):
    path = os.path.join(ROMS, *parts)
    if not os.path.exists(path):
        missing(case, "no " + path + " (run tools/fetch-test-roms.sh)")
    return path


def ratboy(*args, timeout=300):
    """Runs the executable; returns the completed process (text mode)."""
    return subprocess.run([RATBOY, *map(str, args)], capture_output=True, text=True,
                          errors="replace", timeout=timeout)


def fields(stdout):
    """The `name: value` lines of `ratboy run`; repeated names keep the last."""
    out = {}
    for line in stdout.splitlines():
        name, sep, value = line.partition(": ")
        if sep:
            out[name] = value
    return out


def regs(stdout):
    """{'A': int, .., 'SP': int, 'PC': int} from the `regs:` line."""
    return {k: int(v, 16) for k, v in re.findall(r"(\w+)=([0-9a-fA-F]+)", fields(stdout)["regs"])}


def run_rom(rom, *args, **options):
    """`ratboy run` on a ROM given as bytes."""
    with tempfile.TemporaryDirectory(prefix="ratboy_") as tmp:
        path = os.path.join(tmp, "t.gb")
        with open(path, "wb") as f:
            f.write(rom)
        return ratboy("run", path, *args, **options)


# --- Assembler -------------------------------------------------------------

R8 = ["b", "c", "d", "e", "h", "l", "(hl)", "a"]
R16 = ["bc", "de", "hl", "sp"]
R16S = ["bc", "de", "hl", "af"]
CC = ["nz", "z", "nc", "c"]
ALU = ["add", "adc", "sub", "sbc", "and", "xor", "or", "cp"]
SHIFTS = ["rlc", "rrc", "rl", "rr", "sla", "sra", "swap", "srl"]
SIMPLE = {"nop": 0x00, "rlca": 0x07, "rrca": 0x0F, "rla": 0x17, "rra": 0x1F, "daa": 0x27,
          "cpl": 0x2F, "scf": 0x37, "ccf": 0x3F, "halt": 0x76, "ret": 0xC9, "reti": 0xD9,
          "di": 0xF3, "ei": 0xFB}
INDIRECT = {"(bc)": 0x02, "(de)": 0x12, "(hl+)": 0x22, "(hl-)": 0x32}


class AsmError(Exception):
    pass


def _value(text, labels):
    total = 0
    for sign, term in re.findall(r"([+-]?)\s*([^+\-\s]+)", text):
        if term.startswith("$"):
            n = int(term[1:], 16)
        elif term.startswith("%"):
            n = int(term[1:], 2)
        elif term.isdigit() or term.startswith("0x"):
            n = int(term, 0)
        elif term in labels:
            n = labels[term]
        else:
            raise AsmError("unknown symbol " + term)
        total += -n if sign == "-" else n
    return total


def _encode(op, args, pc, labels):
    """The bytes of one instruction; unknown labels must already be in `labels`."""
    def byte(x):
        v = _value(x, labels)
        if not -128 <= v <= 255:
            raise AsmError("not a byte: " + x)
        return v & 0xFF

    def word(x):
        v = _value(x, labels) & 0xFFFF
        return [v & 0xFF, v >> 8]

    def rel(x):
        v = _value(x, labels) - (pc + 2)
        if not -128 <= v <= 127:
            raise AsmError("jr out of range: " + x)
        return v & 0xFF

    a = [x.lower() if x.lower() in R8 + R16 + R16S + CC + list(INDIRECT) else x for x in args]
    a = [x.replace(" ", "") for x in a]
    n = len(a)
    if n == 0 and op in SIMPLE:
        return [SIMPLE[op]]
    if op == "stop":
        return [0x10, 0x00]
    if op == "db":
        return [byte(x) for x in a]
    if op == "dw":
        return [b for x in a for b in word(x)]
    if op in SHIFTS and n == 1:
        return [0xCB, SHIFTS.index(op) * 8 + R8.index(a[0])]
    if op in ("bit", "res", "set"):
        base = {"bit": 0x40, "res": 0x80, "set": 0xC0}[op]
        return [0xCB, base + _value(a[0], labels) * 8 + R8.index(a[1])]
    if op == "add" and n == 2 and a[0] == "hl":
        return [0x09 + 16 * R16.index(a[1])]
    if op == "add" and n == 2 and a[0] == "sp":
        return [0xE8, byte(a[1])]
    if op in ALU:
        src = a[-1]
        if src in R8:
            return [0x80 + ALU.index(op) * 8 + R8.index(src)]
        return [0xC6 + ALU.index(op) * 8, byte(src)]
    if op in ("inc", "dec"):
        d = op == "dec"
        if a[0] in R8:
            return [0x04 + d + 8 * R8.index(a[0])]
        return [(0x0B if d else 0x03) + 16 * R16.index(a[0])]
    if op in ("push", "pop"):
        return [(0xC5 if op == "push" else 0xC1) + 16 * R16S.index(a[0])]
    if op == "rst":
        return [0xC7 + _value(a[0], labels)]
    if op == "jp":
        if a == ["hl"]:
            return [0xE9]
        if n == 2:
            return [0xC2 + 8 * CC.index(a[0]), *word(a[1])]
        return [0xC3, *word(a[0])]
    if op == "jr":
        if n == 2:
            return [0x20 + 8 * CC.index(a[0]), rel(a[1])]
        return [0x18, rel(a[0])]
    if op == "call":
        if n == 2:
            return [0xC4 + 8 * CC.index(a[0]), *word(a[1])]
        return [0xCD, *word(a[0])]
    if op == "ret" and n == 1:
        return [0xC0 + 8 * CC.index(a[0])]
    if op == "ldh":
        dst, src = a
        if src == "a":
            return [0xE2] if dst == "(c)" else [0xE0, _value(dst[1:-1], labels) & 0xFF]
        return [0xF2] if src == "(c)" else [0xF0, _value(src[1:-1], labels) & 0xFF]
    if op == "ld":
        dst, src = a
        if dst in R8 and src in R8:
            if dst == src == "(hl)":
                raise AsmError("ld (hl),(hl)")
            return [0x40 + 8 * R8.index(dst) + R8.index(src)]
        if dst == "a" and src in INDIRECT:
            return [INDIRECT[src] + 8]
        if src == "a" and dst in INDIRECT:
            return [INDIRECT[dst]]
        if (dst, src) == ("sp", "hl"):
            return [0xF9]
        if dst == "hl" and src.lower().startswith("sp"):
            return [0xF8, byte(src[2:] or "0")]
        if dst in R16:
            return [0x01 + 16 * R16.index(dst), *word(src)]
        if src == "sp":
            return [0x08, *word(dst[1:-1])]
        if dst == "(c)":
            return [0xE2]
        if src == "(c)":
            return [0xF2]
        if dst.startswith("(") and src == "a":
            return [0xEA, *word(dst[1:-1])]
        if src.startswith("(") and dst == "a":
            return [0xFA, *word(src[1:-1])]
        if dst in R8:
            return [0x06 + 8 * R8.index(dst), byte(src)]
    raise AsmError("cannot assemble %s %s" % (op, ",".join(args)))


class _Zero(dict):
    """Labels of the first pass: any name is the current address."""

    def __init__(self, pc, known):
        super().__init__(known)
        self.pc = pc

    def __contains__(self, key):
        return True

    def __missing__(self, key):
        return self.pc


def assemble(source, origin=0x150):
    """`source`: one instruction or `label:` per line, `;` comments. Returns
    (bytes, labels). `ld (nn),a`, `ldh ($44),a`, `jr nz,label`, `db`, `dw`."""
    lines = []
    for raw in source.splitlines():
        line = raw.split(";")[0].strip()
        match = re.match(r"^(\w+):\s*(.*)$", line)
        if match:
            lines.append((match[1], None, None))
            line = match[2]
        if line:
            op, _, rest = line.partition(" ")
            lines.append((None, op.lower(), [x.strip() for x in rest.split(",") if x.strip()]))
    labels = {}
    pc = origin
    for label, op, args in lines:
        if label:
            labels[label] = pc
        else:
            pc += len(_encode(op, args, pc, _Zero(pc, labels)))
    out = bytearray()
    for label, op, args in lines:
        if not label:
            out += bytes(_encode(op, args, origin + len(out), labels))
    return bytes(out), labels


# --- ROM images ------------------------------------------------------------

def header_checksum(rom):
    x = 0
    for b in rom[0x134:0x14D]:
        x = (x - b - 1) & 0xFF
    return x


def rom(source="", cart_type=0, rom_banks=2, ram_code=0, cgb=0x00, title=b"RATBOY",
        vectors=None, banks=None):
    """A ROM image: `source` assembled at $0150, entered from $0100.

    `vectors` maps an address below $0100 to source placed there; `banks` maps a
    bank number to bytes placed at its start. `cgb` is header byte $0143. No
    Nintendo logo is included, so these images do not pass a real boot ROM.
    """
    size = 0x4000 * rom_banks
    image = bytearray(size)
    for number, data in (banks or {}).items():
        image[number * 0x4000:number * 0x4000 + len(data)] = data
    for address, text in (vectors or {}).items():
        code = assemble(text, address)[0]
        image[address:address + len(code)] = code
    code = assemble(source, 0x150)[0]
    image[0x150:0x150 + len(code)] = code
    image[0x100:0x104] = bytes([0x00, 0xC3, 0x50, 0x01])
    image[0x134:0x134 + len(title[:11])] = title[:11]
    image[0x143] = cgb
    image[0x147] = cart_type
    image[0x148] = max(rom_banks.bit_length() - 2, 0)
    image[0x149] = ram_code
    image[0x14D] = header_checksum(image)
    total = (sum(image) - image[0x14E] - image[0x14F]) & 0xFFFF
    image[0x14E], image[0x14F] = total >> 8, total & 0xFF
    return bytes(image)


# Source fragments. SERIAL sends the byte in A over the link port and waits.
SERIAL = """
send: ldh ($01),a
      ld a,$81
      ldh ($02),a
send_wait: ldh a,($02)
      bit 7,a
      jr nz,send_wait
      ret
"""
# The mooneye exit: Fibonacci registers, then LD B,B.
MOONEYE_PASS = "ld b,3\nld c,5\nld d,8\nld e,13\nld h,21\nld l,34\nld b,b\nhang: jr hang\n"
