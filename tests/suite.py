"""Running a list of ROM cases and comparing the result with the expected list.

ratboy has one behaviour per console (a CPU CGB-C, a DMG-B, the Game Boy Advance family), so there
is one profile: each test ROM's own
CGB-C / DMG-B expectation is the hardware result. tests/applicability.txt says which cases have
such an expectation; the others (written for another console or revision, or with
no verdict) are not run. The boot ROMs run when they are available
(RATBOY_GAMES), as on a real console; otherwise the machine starts in the post-boot state.
tests/expected/<suite>.txt is the ratchet: every unlisted case is expected to fail; a run fails
on a listed case that fails or has vanished, and on an unlisted one that passes.

    RATBOY_GAMES=dir     cgb_boot.bin, dmg_boot.bin, poweron-r717-{cgb,dmg}.bin (default /games)
    RATBOY_RESULTS=dir   each run writes what passed to dir/<suite>.txt (default /work/results
                         when /work exists, as in tools/build.sh's sandbox)
    RATBOY_UPDATE=1      add the newly passing cases to the list
    RATBOY_UPDATE=force  rewrite the list with what passes now (drops lines)
    RATBOY_FILTER=text   only the cases whose id contains text
    RATBOY_JOBS=n        emulator processes at a time within one suite
"""
import collections
import fnmatch
import functools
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
GAMES = os.environ.get("RATBOY_GAMES", "/games")
# One behaviour: "boot" when the boot ROMs are there, "post-boot" otherwise (for messages only).
PROFILE = "boot" if os.path.exists(os.path.join(GAMES, "cgb_boot.bin")) else "post-boot"
# Frames the boot ROM may take before the hand-over is given up on.
BOOT_LIMIT = 600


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
    """`ratboy run` with exactly these options."""
    return ratboy("run", path_of(case.rom), "--model", case.model, *args)


def boot_args(model, poweron=True):
    """The options that start the console through its boot ROM; [] is the post-boot state
    (no boot ROM for this model). Without `poweron`, RAM and OAM start zeroed. The Game Boy
    Advance family (agb) runs the CGB boot ROM image with the CGB's power-on data."""
    if model == "agb":
        model = "cgb"
    boot = os.path.join(GAMES, model + "_boot.bin")
    if not os.path.exists(boot):
        return []
    args = ["--boot", boot]
    data = os.path.join(GAMES, "poweron-r717-%s.bin" % model)
    if poweron and os.path.exists(data):
        args += ["--poweron", data]
    return args


@functools.lru_cache(maxsize=None)
def handover(rom, model, poweron=True):
    """The frame count at which the boot ROM jumps to the cartridge ($0100)."""
    case = Case("", rom, model, None)
    res = emulate(case, *boot_args(model, poweron), "--until-pc", "0100", "--frames", BOOT_LIMIT, "--regs")
    out = fields(res.stdout)
    if res.returncode != 0 or "PC=0100" not in out.get("regs", ""):
        raise RuntimeError("the boot ROM did not hand over: " + (res.stderr[-500:] or res.stdout[-500:]))
    return int(out["frames"])


def frame_args(case, frames, poweron=True):
    """Options for running `frames` frames of the cartridge: the boot ROM's own
    frames are added, so counts start at the hand-over."""
    boot = boot_args(case.model, poweron)
    if not boot:
        return ["--frames", frames]
    return boot + ["--frames", handover(case.rom, case.model, poweron) + frames]


def run_frames(case, frames, *args, poweron=True):
    return emulate(case, *frame_args(case, frames, poweron), *args)


def shot(case, *args):
    """Runs and returns (completed process, pixels of the last frame)."""
    with tempfile.TemporaryDirectory(prefix="ratboy_") as tmp:
        png = os.path.join(tmp, "f.png")
        res = emulate(case, *args, "--png", png)
        if res.returncode not in (0, 3):
            raise RuntimeError("exit %d: %s" % (res.returncode, res.stderr[-500:]))
        return res, read_png(png)[2]


def same_picture(pixels, png, recolor=None):
    """Exact, ignoring the low 3 bits of each channel (reference shots differ
    only there in how they widen 5-bit colour). `recolor` replaces colours of a
    reference picture that is known to be wrong."""
    want = read_png(png)[2]
    if recolor:
        want = [recolor.get(tuple(p[:3]), p) for p in want]
    return len(want) == len(pixels) and all(
        (a[0] ^ b[0]) & 0xF8 == 0 and (a[1] ^ b[1]) & 0xF8 == 0 and (a[2] ^ b[2]) & 0xF8 == 0
        for a, b in zip(pixels, want))


def mooneye(frames, poweron=True):
    """The LD B,B breakpoint with B,C,D,E,H,L = 3,5,8,13,21,34."""
    def run(case):
        res = run_frames(case, frames, "--mooneye", poweron=poweron)
        if res.returncode not in (0, 3):
            raise RuntimeError("exit %d: %s" % (res.returncode, res.stderr[-500:]))
        return fields(res.stdout).get("mooneye") == "pass"
    return run


def screenshot(frames, *pngs, breakpoint=False, poweron=True, recolor=None):
    """Passes when the last frame equals any of the reference pictures."""
    def run(case):
        stop = ["--mooneye"] if breakpoint else []
        pixels = shot(case, *frame_args(case, frames, poweron), *stop)[1]
        return any(same_picture(pixels, path_of(p), recolor) for p in pngs)
    return run


def _attempt(case):
    try:
        return bool(case.run(case)), ""
    except Exception:
        return False, traceback.format_exc(limit=2)


@functools.lru_cache(maxsize=None)
def applicability_rules():
    """tests/applicability.txt: (glob on case ids, "applies" or "n/a: reason") in file order."""
    with open(os.path.join(ROOT, "tests", "applicability.txt"), encoding="utf-8") as f:
        return tuple(tuple(line.split("\t", 1)) for line in f.read().split("\n") if line and line[0] != "#")


def applicability(case_id):
    """What the last matching rule says; "applies" when none matches."""
    verdict = "applies"
    for pattern, says in applicability_rules():
        if fnmatch.fnmatchcase(case_id, pattern):
            verdict = says
    return verdict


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
        known = len(cases)
        cases = [c for c in cases if applicability(c.id) == "applies"]
        if not cases:
            self.skipTest("no applicable case")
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
        print("\n%s [%s]: %d/%d pass (%d of %d applicable)"
              % (self.name, PROFILE, len(passed), len(cases), len(cases), known))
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
            title = "NEWLY PASSING (%d), record with RATBOY_UPDATE=1:"
            text.append(title % len(new) + "\n  " + "\n  ".join(new[:40]))
        # An emulator that only errors (crash, bad flag) must not look like "all expected to fail".
        if len(errors) == len(cases):
            text.append("every case raised; first:\n" + next(iter(errors.values())))
        if text:
            self.fail("\n".join(text))
