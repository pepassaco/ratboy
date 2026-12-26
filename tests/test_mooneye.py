"""mooneye-test-suite (Gekkio) and SameSuite (LIJI32): the LD B,B breakpoint.
The wilbertpol fork ends on opcode $ED and is not run."""
import os
import re
import unittest

from suite import Suite, make, mooneye, screenshot, walk

# 120 emulated seconds is mooneye's own limit; its tests end far sooner.
FRAMES = 1200


def models(rel):
    """By the name suffix (mooneye README "Test naming": A = AGB and AGS, C = CGB, AGB and AGS).
    Which of these apply to a DMG-B, a CGB-C and the Game Boy Advance family is
    tests/applicability.txt's business."""
    stem = os.path.basename(rel).rsplit(".", 1)[0]
    suffix = stem.rsplit("-", 1)[1] if "-" in stem else ""
    if suffix in ("dmg0", "dmgABC", "dmgABCmgb", "mgb", "sgb", "sgb2", "S", "GS", "G"):
        return ("dmg",)
    if suffix == "A":
        return ("agb",)
    if suffix == "C":
        return ("cgb", "agb")
    if suffix in ("cgb", "cgb0", "cgbABCDE"):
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
            out.append(make(rel, "cgb", mooneye(FRAMES)))
            # apu/README: DMG-B passes these two too (the others need the CGB's PCM registers).
            if rel in ("same-suite/apu/div_write_trigger.gb", "same-suite/apu/div_write_trigger_10.gb"):
                out.append(make(rel, "dmg", mooneye(FRAMES)))
        return out

    def test_samesuite(self):
        self.check()


if __name__ == "__main__":
    unittest.main()
