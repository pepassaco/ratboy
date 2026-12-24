"""The naming convention of Gambatte's hwtests (test/testrunner.cpp in
gambatte-core and in gambatte-speedrun r717,
F:\\ratboy-ref\\gsr-r717; described here, not copied). Given a ROM name without extension:

    ..dmg08_cgb04c_out<X>   both consoles expect <X>
    ..dmg08_out<X>          DMG expects <X>; a later cgb04c_out<Y> gives the CGB's
    ..cgb04c_out<Y>, _out   otherwise any "_out" is a CGB expectation only
    ..xout..                not "_out": no expectation from that marker
    <X> = "audio0"/"audio1" the last frame is silent / makes sound
    <X> = hex digits        the screen's top row starts with these digits, drawn
                            as 8x8 glyphs from x = 0, black on white
A picture <name>_dmg08_cgb04c.png (both), <name>_cgb04c.png or <name>_dmg08.png
next to the ROM is compared as well, in Gambatte's CGB colours.
"""
import re

# Rows 1-7 of each 8x8 glyph 0..F that the ROMs draw (row 0 is blank); bit 7 is
# the leftmost pixel. tests/test_gambatte.py checks them against the ROMs.
GLYPHS = [bytes.fromhex(h) for h in (
    "7f41414141417f", "08080808080808", "7f01017f40407f", "7f01013f01017f",
    "4141417f010101", "7f40407e01017e", "7f40407f41417f", "7f010204081010",
    "3e41413e41413e", "7f41417f01017f", "0822417f414141", "7e41417e41417e",
    "3e41404040413e", "7e41414141417e", "7f40407f40407f", "7f40407f404040")]


def expectations(stem):
    """{'dmg': text or None, 'cgb': text or None}; text is hex or audio0/1."""
    def after(marker):
        rest = stem[stem.index(marker) + len(marker):]
        match = re.match(r"audio[01]|[0-9A-Fa-f]+", rest)
        return match[0] if match else None

    out = {"dmg": None, "cgb": None}
    if "dmg08_cgb04c_out" in stem:
        out["dmg"] = out["cgb"] = after("dmg08_cgb04c_out")
    elif "dmg08_out" in stem:
        out["dmg"] = after("dmg08_out")
        if "cgb04c_out" in stem:
            out["cgb"] = after("cgb04c_out")
    elif "_out" in stem:
        out["cgb"] = after("_out")
    return out


def shows(pixels, digits):
    """Whether the top row of a 160x144 picture reads `digits`."""
    for i, digit in enumerate(digits[:20]):
        glyph = b"\0" + GLYPHS[int(digit, 16)]
        for y in range(8):
            for x in range(8):
                p = pixels[y * 160 + i * 8 + x]
                got = (p[0] & 0xF8, p[1] & 0xF8, p[2] & 0xF8)
                if got != ((0, 0, 0) if glyph[y] >> (7 - x) & 1 else (0xF8, 0xF8, 0xF8)):
                    return False
    return True


def to_gambatte(pixels):
    """Our CGB picture (5-bit channels widened) in Gambatte's colour formula."""
    out = []
    for p in pixels:
        r, g, b = p[0] >> 3, p[1] >> 3, p[2] >> 3
        out.append(((r * 13 + g * 2 + b) >> 1, (g * 3 + b) << 1, (r * 3 + g * 2 + b * 11) >> 1))
    return out
