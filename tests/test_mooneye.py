"""mooneye-test-suite (Gekkio) and SameSuite (LIJI32): the LD B,B breakpoint.
The wilbertpol fork ends on opcode $ED and is not run."""
import os
import re
import unittest

from suite import Suite, make, mooneye, screenshot, walk

# 120 emulated seconds is mooneye's own limit; its tests end far sooner.
FRAMES = 1200


def models(rel):
    """By the name suffix (mooneye README "Test naming"). Targets: DMG-ABC and CGB."""
    stem = os.path.basename(rel).rsplit(".", 1)[0]
    suffix = stem.rsplit("-", 1)[1] if "-" in stem else ""
    # ratboy is a CGB-C and a DMG-B: tests for other consoles (AGB included) do not apply.
    if suffix in ("dmg0", "mgb", "sgb", "sgb2", "S", "A", "cgb0"):
        return ()
    if suffix in ("dmgABC", "dmgABCmgb", "GS", "G"):
        return ("dmg",)
    if suffix in ("C", "cgb", "cgbABCDE"):
        return ("cgb",)
    return ("dmg", "cgb")


class Mooneye(Suite):
    name = "mooneye"

    def cases(self):
        out = []
        for rel in walk("mooneye-test-suite"):
            part = rel.split("/")[1]
            if part in ("madness", "utils"):
                continue
            for model in models(rel):
                if part == "manual-only":
                    png = re.sub(r"\.gb$", "-%s.png" % model, rel)
                    out.append(make(rel, model, screenshot(60, png, breakpoint=True)))
                else:
                    out.append(make(rel, model, mooneye(FRAMES)))
        return out

    def test_mooneye(self):
        self.check()


class SameSuite(Suite):
    name = "samesuite"

    def cases(self):
        out = []
        for rel in walk("same-suite"):
            if "/sgb/" in rel or re.search(r"-cgb0\.gb$", rel):
                continue
            out.append(make(rel, "cgb", mooneye(FRAMES)))
        return out

    def test_samesuite(self):
        self.check()


if __name__ == "__main__":
    unittest.main()
