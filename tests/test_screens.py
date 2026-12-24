"""Screenshot suites (acid2, mealybug-tearoom, AGE and small ones) and
GBMicrotest's HRAM verdict."""
import glob
import os
import re
import unittest

from harness import fields
from suite import COLLECTION, Suite, make, mooneye, run_frames, screenshot, walk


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
            # DMG: revision B where it has its own picture, else the "blob" (the only DMG one).
            # CGB: revision C (a case with only a D picture is n/a in applicability.txt).
            for model, first, other in (("dmg", "dmg_b", "dmg_blob"), ("cgb", "cgb_c", "cgb_d")):
                pngs = pngs_of(rel, "_%s\\.png" % first) or pngs_of(rel, "_%s\\.png" % other)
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
                # CGB: only the pictures of revision C, when there is one (ncmE is not ncmBC).
                if model == "cgb":
                    mine = [p for p in mine if "C" in p.rsplit("-", 1)[1]] or mine
                # DMG: OAM zeroed, as for the microtests below.
                on = model != "dmg"
                run = screenshot(600, *mine, breakpoint=True, poweron=on) if mine else mooneye(600, poweron=on)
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

    # Documented exception: the mbc3-tester CGB reference has the green #7BFF4A, which the CGB boot
    # ROM's compatibility palettes do not contain; its how-to names #7BFF31. Compared as #7BFF31.
    RECOLOR = {"mbc3-tester/mbc3-tester-cgb.png": {(0x7B, 0xFF, 0x4A): (0x7B, 0xFF, 0x31)}}

    def cases(self):
        return [make(rel, model, screenshot(frames, png, recolor=self.RECOLOR.get(png)))
                for rel, model, png, frames in self.TABLE]

    def test_misc(self):
        self.check()


def microtest(case):
    """$FF82 is 01 when GBMicrotest passed, FF when it failed."""
    frames = 30 if "is_if_set_during_ime0" in case.rom else 2
    # Power-on OAM is nondeterministic hardware; the default data's visible junk sprites disturb
    # these ROMs (which set only a few entries), so they start zeroed.
    res = run_frames(case, frames, "--peek", "ff82", poweron=False)
    return fields(res.stdout)["peek ff82"] == "01"


class Microtest(Suite):
    name = "gbmicrotest"

    def cases(self):
        return [make(rel, "dmg", microtest) for rel in walk("gbmicrotest")]

    def test_gbmicrotest(self):
        self.check()


if __name__ == "__main__":
    unittest.main()
