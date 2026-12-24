"""Screenshot suites (acid2, mealybug-tearoom, AGE and small ones) and
GBMicrotest's HRAM verdict."""
import glob
import os
import re
import unittest

from harness import fields
from suite import COLLECTION, Suite, emulate, make, mooneye, screenshot, walk


def pngs_of(rel, pattern):
    """The pictures beside `rel` whose names match `pattern` after its stem."""
    stem = rel.rsplit(".", 1)[0]
    folder = os.path.dirname(stem)
    out = []
    for path in sorted(glob.glob(os.path.join(COLLECTION, folder, "*.png"))):
        name = os.path.basename(path)
        if re.fullmatch(re.escape(os.path.basename(stem)) + pattern, name):
            out.append(folder + "/" + name)
    return out


class Acid(Suite):
    name = "acid2"

    def cases(self):
        out = [make("dmg-acid2/dmg-acid2.gb", m,
                    screenshot(60, "dmg-acid2/dmg-acid2-%s.png" % m, breakpoint=True)) for m in ("dmg", "cgb")]
        out.append(make("cgb-acid2/cgb-acid2.gbc", "cgb",
                        screenshot(60, "cgb-acid2/cgb-acid2.png", breakpoint=True)))
        out.append(make("cgb-acid-hell/cgb-acid-hell.gbc", "cgb",
                        screenshot(60, "cgb-acid-hell/cgb-acid-hell.png", breakpoint=True)))
        return out

    def test_acid2(self):
        self.check()


class Mealybug(Suite):
    name = "mealybug"

    def cases(self):
        out = []
        for rel in walk("mealybug-tearoom-tests/ppu"):
            # DMG: the "blob" DMG-CPU. CGB: revision C, else D.
            for model, pattern in (("dmg", r"_dmg_blob\.png"), ("cgb", r"_cgb_c\.png")):
                pngs = pngs_of(rel, pattern) or (model == "cgb" and pngs_of(rel, r"_cgb_d\.png"))
                if pngs:
                    out.append(make(rel, model, screenshot(120, *pngs, breakpoint=True)))
        return out

    def test_mealybug(self):
        self.check()


class Age(Suite):
    name = "age"

    def cases(self):
        out = []
        for rel in walk("age-test-roms"):
            name = os.path.basename(rel)[:-3]
            pictures = pngs_of(rel, r"-(dmg|cgb|ncm)[A-Z]+\.png")
            tags = [p.rsplit("-", 1)[1] for p in pictures] or name.split("-")
            for model, keys in (("dmg", ("dmg",)), ("cgb", ("cgb", "ncm"))):
                if not any(t.startswith(keys) for t in tags):
                    continue
                mine = [p for p in pictures if p.rsplit("-", 1)[1].startswith(keys)]
                run = screenshot(600, *mine, breakpoint=True) if mine else mooneye(600)
                out.append(make(rel, model, run))
        return out

    def test_age(self):
        self.check()


class Misc(Suite):
    """Screenshot after a fixed time (the collection's how-to files)."""
    name = "screens-misc"
    TABLE = (
        ("bully/bully.gb", "cgb", "bully/bully.png", 60),
        ("strikethrough/strikethrough.gb", "dmg", "strikethrough/strikethrough-dmg.png", 60),
        ("strikethrough/strikethrough.gb", "cgb", "strikethrough/strikethrough-cgb.png", 60),
        ("mbc3-tester/mbc3-tester.gb", "dmg", "mbc3-tester/mbc3-tester-dmg.png", 60),
        ("mbc3-tester/mbc3-tester.gb", "cgb", "mbc3-tester/mbc3-tester-cgb.png", 60),
        ("little-things-gb/firstwhite.gb", "dmg", "little-things-gb/firstwhite-dmg-cgb.png", 30),
        ("little-things-gb/firstwhite.gb", "cgb", "little-things-gb/firstwhite-dmg-cgb.png", 30),
        ("turtle-tests/window_y_trigger/window_y_trigger.gb", "dmg",
         "turtle-tests/window_y_trigger/window_y_trigger.png", 60),
        ("turtle-tests/window_y_trigger_wx_offscreen/window_y_trigger_wx_offscreen.gb", "dmg",
         "turtle-tests/window_y_trigger_wx_offscreen/window_y_trigger_wx_offscreen.png", 60),
    )

    def cases(self):
        return [make(rel, model, screenshot(frames, png)) for rel, model, png, frames in self.TABLE]

    def test_misc(self):
        self.check()


def microtest(case):
    """$FF82 is 01 when GBMicrotest passed, FF when it failed."""
    frames = 30 if "is_if_set_during_ime0" in case.rom else 2
    res = emulate(case, "--frames", frames, "--peek", "ff82")
    return fields(res.stdout)["peek ff82"] == "01"


class Microtest(Suite):
    name = "gbmicrotest"

    def cases(self):
        return [make(rel, "dmg", microtest) for rel in walk("gbmicrotest")]

    def test_gbmicrotest(self):
        self.check()


if __name__ == "__main__":
    unittest.main()
