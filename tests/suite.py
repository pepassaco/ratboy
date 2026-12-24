"""Running a list of ROM cases and ratcheting the result.

tests/expected/<suite>.txt is the sorted list of case ids that pass; every other
case is expected to fail. A run fails when a listed case fails or has vanished
(regression), and when an unlisted case passes (record it, so that it cannot be
lost again).

    RATBOY_UPDATE=1      add the newly passing cases to the lists
    RATBOY_UPDATE=force  rewrite the lists with what passes now (drops lines)
    RATBOY_FILTER=text   only the cases whose id contains text (no ratchet edits
                         other than adding)
    RATBOY_JOBS=n        emulator processes at a time within one suite

Each run also writes what passed to RATBOY_RESULTS/<suite>.txt (default
/work/results when /work exists, as in tools/build.sh's sandbox, where the tree
is read-only): copy those over tests/expected/ to ratchet.
"""
import collections
import os
import tempfile
import traceback
import unittest
from concurrent.futures import ThreadPoolExecutor

from harness import ROOT, ROMS, fields, missing, need_ratboy, ratboy
from pngread import read_png

# id is "<path under game-boy-test-roms>:<model>"; run(case) -> bool.
Case = collections.namedtuple("Case", "id rom model run")

COLLECTION = os.path.join(ROMS, "game-boy-test-roms")
RESULTS = os.environ.get("RATBOY_RESULTS") or (os.path.isdir("/work") and "/work/results")
JOBS = int(os.environ.get("RATBOY_JOBS") or min(8, os.cpu_count() or 1))


def walk(folder):
    """Every ROM under COLLECTION/folder, as sorted relative paths with `/`."""
    out = []
    for top, _, names in os.walk(os.path.join(COLLECTION, folder)):
        for name in names:
            if name.endswith((".gb", ".gbc")):
                out.append(os.path.relpath(os.path.join(top, name), COLLECTION).replace(os.sep, "/"))
    return sorted(out)


def path_of(rel):
    return os.path.join(COLLECTION, *rel.split("/"))


def make(rel, model, run, tag=""):
    return Case("%s:%s%s" % (rel, model, tag), rel, model, run)


def emulate(case, *args):
    return ratboy("run", path_of(case.rom), "--model", case.model, *args)


def shot(case, *args):
    """Runs and returns (completed process, pixels of the last frame)."""
    with tempfile.TemporaryDirectory(prefix="ratboy_") as tmp:
        png = os.path.join(tmp, "f.png")
        res = emulate(case, *args, "--png", png)
        if res.returncode not in (0, 3):
            raise RuntimeError("exit %d: %s" % (res.returncode, res.stderr[-500:]))
        return res, read_png(png)[2]


def same_picture(pixels, png):
    """Exact, ignoring the low 3 bits of each channel (reference shots differ
    only there in how they widen 5-bit colour)."""
    want = read_png(png)[2]
    return len(want) == len(pixels) and all(
        (a[0] ^ b[0]) & 0xF8 == 0 and (a[1] ^ b[1]) & 0xF8 == 0 and (a[2] ^ b[2]) & 0xF8 == 0
        for a, b in zip(pixels, want))


def mooneye(frames):
    """The LD B,B breakpoint with B,C,D,E,H,L = 3,5,8,13,21,34."""
    def run(case):
        res = emulate(case, "--mooneye", "--frames", frames)
        if res.returncode not in (0, 3):
            raise RuntimeError("exit %d: %s" % (res.returncode, res.stderr[-500:]))
        return fields(res.stdout).get("mooneye") == "pass"
    return run


def screenshot(frames, *pngs, breakpoint=False):
    """Passes when the last frame equals any of the reference pictures."""
    def run(case):
        args = ["--frames", frames] + (["--mooneye"] if breakpoint else [])
        pixels = shot(case, *args)[1]
        return any(same_picture(pixels, path_of(p)) for p in pngs)
    return run


def _attempt(case):
    try:
        return bool(case.run(case)), ""
    except Exception:
        return False, traceback.format_exc(limit=2)


def write_ids(folder, name, ids):
    os.makedirs(folder, exist_ok=True)
    with open(os.path.join(folder, name + ".txt"), "w", encoding="utf-8", newline="\n") as f:
        f.write("".join(i + "\n" for i in sorted(ids)))


class Suite(unittest.TestCase):
    """Subclasses set `name` and `cases()`."""
    name = None

    def cases(self):
        raise NotImplementedError

    def check(self):
        need_ratboy(self)
        if not os.path.isdir(COLLECTION):
            missing(self, "no " + COLLECTION + " (run tools/fetch-test-roms.sh)")
        only = os.environ.get("RATBOY_FILTER", "")
        cases = [c for c in self.cases() if only in c.id]
        if not cases:
            if only:
                self.skipTest("RATBOY_FILTER matches nothing here")
            self.fail("no case found for " + self.name)
        self.assertEqual(len({c.id for c in cases}), len(cases), "duplicate case id")
        path = os.path.join(ROOT, "tests", "expected", self.name + ".txt")
        listed = set()
        if os.path.exists(path):
            with open(path, encoding="utf-8") as f:
                listed = {line for line in f.read().split("\n") if line}
        with ThreadPoolExecutor(JOBS) as pool:
            results = list(pool.map(_attempt, cases))
        passed = {c.id for c, (ok, _) in zip(cases, results) if ok}
        errors = {c.id: e for c, (_, e) in zip(cases, results) if e}
        ran = {c.id for c in cases}
        lost = sorted(i for i in listed - passed if i in ran or not only)
        new = sorted(passed - listed)
        print("\n%s: %d/%d pass" % (self.name, len(passed), len(cases)))
        if RESULTS and not only:
            write_ids(RESULTS, self.name, passed)
        update = os.environ.get("RATBOY_UPDATE", "")
        if update:
            keep = passed | ((listed - ran) if only else set()) if update == "force" else passed | listed
            write_ids(os.path.dirname(path), self.name, keep)
            new = []
            if update == "force":
                lost = []
        text = []
        if lost:
            text.append("REGRESSED (%d):\n  %s" % (len(lost), "\n  ".join(lost[:40])))
            text += [errors[i] for i in lost[:3] if i in errors]
        if new:
            text.append("NEWLY PASSING (%d), record with RATBOY_UPDATE=1:\n  %s" % (len(new), "\n  ".join(new[:40])))
        # An emulator that only errors (crash, bad flag) must not look like "all expected to fail".
        if len(errors) == len(cases):
            text.append("every case raised; first:\n" + next(iter(errors.values())))
        if text:
            self.fail("\n".join(text))
