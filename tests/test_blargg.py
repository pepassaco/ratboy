"""blargg's gb-test-roms. Verdict, in this order: the $A000 result signature,
the serial text, the reference screenshot (see docs/test-roms.md)."""
import os
import unittest

from harness import fields
from suite import COLLECTION, Suite, frame_args, make, same_picture, shot, walk

# folder -> (models, emulated seconds), from the collection's how-to.
TIMES = {
    "cgb_sound": (("cgb",), 37), "cpu_instrs": (("dmg", "cgb"), 55), "dmg_sound": (("dmg",), 36),
    "halt_bug": (("dmg", "cgb"), 2), "instr_timing": (("dmg", "cgb"), 2),
    "interrupt_time": (("cgb",), 3), "mem_timing": (("dmg", "cgb"), 4),
    "mem_timing-2": (("dmg", "cgb"), 5), "oam_bug": (("dmg",), 22),
}
SIGNATURE = ["de", "b0", "61"]


def reference(rel, model):
    """The screenshot for a main ROM: <name>-<model>.png or <name>-dmg-cgb.png."""
    folder = os.path.dirname(rel)
    for tail in ("-%s.png" % model, "-dmg-cgb.png"):
        stem = os.path.basename(rel)[:-3]
        # mem_timing-2's picture is called mem_timing-...
        for name in (stem + tail, stem.replace("-2", "") + tail):
            path = os.path.join(COLLECTION, folder, name)
            if os.path.exists(path):
                return path
    return None


def verdict(seconds, png):
    def run(case):
        peeks = [x for a in ("a000", "a001", "a002", "a003") for x in ("--peek", a)]
        res, pixels = shot(case, *frame_args(case, int(seconds * 59.73) + 1), "--serial-out", *peeks)
        out = fields(res.stdout)
        a000 = [out.get("peek a00%d" % i) for i in range(4)]
        if a000[1:] == SIGNATURE and a000[0] != "80":
            return a000[0] == "00"
        serial = out.get("serial", "")
        if "Failed" in serial:
            return False
        if "Passed" in serial:
            return True
        return bool(png) and same_picture(pixels, png)
    return run


class Blargg(Suite):
    name = "blargg"

    def cases(self):
        out = []
        for rel in walk("blargg"):
            top = rel.split("/")[1].removesuffix(".gb")
            models, seconds = TIMES[top]
            for model in models:
                out.append(make(rel, model, verdict(seconds, reference(rel, model))))
        return out

    def test_blargg(self):
        self.check()


if __name__ == "__main__":
    unittest.main()
