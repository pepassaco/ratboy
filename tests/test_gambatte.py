"""Gambatte's hwtests: results measured on hardware, encoded in the file names."""
import os
import unittest

from gambatte import GLYPHS, expectations, shows, to_gambatte
from harness import fields, need
from pngread import read_png
from suite import COLLECTION, GAMES, PROFILE, Suite, emulate, make, shot, walk

# Gambatte runs 15 frames after the boot ROM; one more because our first
# run_frame after the post-boot state may be a partial one.
FRAMES = 16

# With the boot ROMs (RATBOY_GAMES, default /games: cgb_boot.bin, dmg_boot.bin, and r717's
# power-on data poweron-r717-{cgb,dmg}.bin), run as r717's testrunner / the oracle's hwtest do:
# (186 + 15) frames' worth of time on CGB, (334 + 15) on DMG, then the last completed frame.
FRAME_TICKS = 140448


def run_args(model):
    boot = os.path.join(GAMES, model + "_boot.bin")
    if not os.path.exists(boot):
        return ["--frames", FRAMES]
    args = ["--boot", boot, "--ticks", ((186 if model == "cgb" else 334) + 15) * FRAME_TICKS]
    poweron = os.path.join(GAMES, "poweron-r717-%s.bin" % model)
    if os.path.exists(poweron):
        args += ["--poweron", poweron]
    return args


def text_case(expected):
    def run(case):
        if expected.startswith("audio"):
            res = emulate(case, *run_args(case.model), "--audio-silence")
            heard = fields(res.stdout)["audio"]
            return heard == ("constant" if expected == "audio0" else "varying")
        return shows(shot(case, *run_args(case.model))[1], expected)
    return run


def png_case(png):
    def run(case):
        pixels = shot(case, *run_args(case.model))[1]
        if case.model == "cgb":
            pixels = to_gambatte(pixels)
        want = read_png(png)[2]
        return all((a[i] ^ b[i]) & 0xF8 == 0 for a, b in zip(pixels, want) for i in range(3))
    return run


class Gambatte(Suite):
    name = "gambatte"

    def cases(self):
        out = []
        for rel in walk("gambatte"):
            stem = rel.rsplit(".", 1)[0]
            for model, expected in expectations(os.path.basename(stem)).items():
                if expected is not None:
                    out.append(make(rel, model, text_case(expected)))
            base = os.path.join(COLLECTION, stem)
            both = base + "_dmg08_cgb04c.png"
            for model, tail in (("dmg", "_dmg08.png"), ("cgb", "_cgb04c.png")):
                png = both if os.path.exists(both) else base + tail
                if os.path.exists(png):
                    out.append(make(rel, model, png_case(png), ":png"))
        return out

    def test_gambatte(self):
        self.check()


class Convention(unittest.TestCase):
    def test_names(self):
        for stem, want in (
            ("a_dmg08_cgb04c_out3", ("3", "3")), ("a_dmg08_out1_cgb04c_outE0", ("1", "E0")),
            ("a_cgb04c_out2", (None, "2")), ("a_dmg08_out6_cgb_xoutblank", ("6", None)),
            ("a_xout0", (None, None)), ("a_dmg08_cgb04c_outaudio1", ("audio1", "audio1")),
        ):
            got = expectations(stem)
            self.assertEqual((got["dmg"], got["cgb"]), want, stem)

    def test_glyphs_are_in_the_roms(self):
        folder = need(self, "game-boy-test-roms", "gambatte", "sprites")
        name = sorted(n for n in os.listdir(folder) if "_out" in n)[0]
        with open(os.path.join(folder, name), "rb") as f:
            data = f.read()
        for digit, rows in enumerate(GLYPHS[:4]):
            # 2bpp tile data with both planes equal, after the blank first row.
            tile = bytes(b for row in rows for b in (row, row))
            self.assertIn(tile, data, "glyph %X" % digit)


if __name__ == "__main__":
    unittest.main()
