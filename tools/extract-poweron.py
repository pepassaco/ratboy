#!/usr/bin/env python3
"""Build a ratboy power-on file (`ratboy run --poweron FILE`) from a local Gambatte-Speedrun r717
checkout, without copying its GPL tables into this repository.

    python3 -I tools/extract-poweron.py F:/ratboy-ref/gsr-r717 cgb F:/ratboy-ref/poweron-r717-cgb.bin
    python3 -I tools/extract-poweron.py F:/ratboy-ref/gsr-r717 dmg F:/ratboy-ref/poweron-r717-dmg.bin

The output layout is documented in crates/gb/src/init.rt (WRAM $8000, VRAM $4000, $FE00-$FEFF,
$FF00-$FFFF, CGB BG palettes $40, CGB OBJ palettes $40). The algorithmic parts (stripes, bank
copies, which VRAM bytes the logo table fills, DIV = LCDC = LY = 0, BG palettes $7FFF) follow
docs/nondeterminism.md; only the data tables are read from `libgambatte/src/initstate.cpp`.
Write the output outside the repository (AGENTS.md: no GPL data, no power-on dumps in the repo).
"""
import os
import re
import sys


def array(src, name):
    """The integer values of the C array called `name`."""
    m = re.search(r"\b" + re.escape(name) + r"\s*\[[^\]]*\]\s*=\s*\{(.*?)\};", src, re.S)
    if not m:
        sys.exit("no array %s in initstate.cpp" % name)
    body = re.sub(r"//.*", "", m.group(1))
    return [int(v, 0) for v in re.findall(r"0x[0-9A-Fa-f]+|\b\d+\b", body)]


def wram(src, model):
    w = bytearray(0x8000)
    if model == "cgb":
        for a in range(0x1000):
            col = a & 0xF
            w[a] = (0xFF if col < 8 else 0) if a < 0x800 else (0 if col < 8 else 0xFF)
            if a >= 0xE00 and col == 2:
                w[a] = 0xFF
            if a >= 0xE00 and col == 10:
                w[a] = 0
        for bank in range(1, 8):
            w[bank * 0x1000:(bank + 1) * 0x1000] = bytes(0x1000) if bank == 2 else w[0:0x1000]
        diff = array(src, "cgbWramDumpDiff")
    else:
        # DMG: read the stripe pattern from the source's own loop is not needed: the documented
        # 256-byte stripes, inverted in the second 2 KiB, bank 1 a copy (docs/nondeterminism.md).
        for a in range(0x1000):
            w[a] = 0xFF if (((a >> 8) & 1) == 1) != (a >= 0x800) else 0
        w[0x1000:0x2000] = w[0:0x1000]
        diff = array(src, "dmgWramDumpDiff")
    for i in range(0, len(diff) - 1, 2):
        w[diff[i]] = diff[i + 1]
    return w


def vram(src, model):
    v = bytearray(0x4000)
    logo = array(src, "even_numbered_8010_to_81a0_dump")
    for i, b in enumerate(logo):
        v[0x10 + 2 * i] = b
    if model == "dmg":
        n = 1
        for a in range(0x1904, 0x1910):
            v[a] = n
            n += 1
        v[0x1910] = 0x19
        for a in range(0x1924, 0x1930):
            v[a] = n
            n += 1
    return v


def oam_io(src, model):
    fe = bytearray(0x100)
    ff = bytearray(0x100)
    body = re.search(r"setInitial%sIoamhram\(unsigned char ioamhram\[\]\)\s*\{(.*?)\n\}" %
                     ("Cgb" if model == "cgb" else "Dmg"), src, re.S).group(1)
    if model == "cgb":
        fe[0xA0:0x100] = bytes(array(body, "feaxDump"))
    else:
        fe[0:0xA0] = bytes(array(body, "oamDump"))
    ff[:] = bytes(array(body, "ffxxDump"))
    ff[0x04] = 0
    ff[0x40] = 0
    ff[0x44] = 0
    return fe, ff


def main():
    if len(sys.argv) != 4 or sys.argv[2] not in ("cgb", "dmg"):
        sys.exit(__doc__)
    root, model, out = sys.argv[1], sys.argv[2], sys.argv[3]
    repo = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    if os.path.abspath(out).startswith(repo + os.sep):
        sys.exit("refusing to write GPL-derived data inside the repository")
    src = open(os.path.join(root, "libgambatte", "src", "initstate.cpp"), encoding="latin-1").read()
    fe, ff = oam_io(src, model)
    bg = bytes([0xFF, 0x7F] * 32)
    obj = bytes(array(src, "cgbObjpDump"))
    if model == "dmg":
        obj = bytes(0x40)
    data = bytes(wram(src, model)) + bytes(vram(src, model)) + bytes(fe) + bytes(ff) + bg + obj
    assert len(data) == 0xC280
    with open(out, "wb") as f:
        f.write(data)
    print("wrote %s (%d bytes)" % (out, len(data)))


if __name__ == "__main__":
    main()
