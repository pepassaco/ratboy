"""The quick engine (crates/quick, docs/quick.md), which `ratboy run` uses, against the reference
engine `Gb::cycle` (`ratboy run --reference`, a hidden flag): both must write the same dump (docs/interfaces.md "Oracle dump format"), registers, serial output, frame
hash, state hash (`Gb::key`) and exit status, on synthetic ROMs that stress what quick leaves behind
(interrupts, halts, the timer, serial, OAM DMA, LCD switching, banking, the speed switch) and on a
sample of the test ROMs the suites run.

    RATBOY_QUICK_ALL=1     every case of every suite, not a sample (slow)
    RATBOY_QUICK_SAMPLE=n  one case in n (default 6)
    RATBOY_QUICK_FRAMES=n  frames per test ROM (default 60)
    RATBOY_FILTER=text     only the suite cases whose id contains text (all of them)
    RATBOY_QUICK_GAME="ROM ARGS.."  also a game (with its run arguments, e.g. --boot FILE
                           --movie FILE), optional
"""
import hashlib
import os
import sys
import tempfile
import unittest
import zlib
from concurrent.futures import ThreadPoolExecutor

from harness import RATBOY, ROOT, SERIAL, missing, need_ratboy, ratboy, rom
import suite

SAMPLE = int(os.environ.get("RATBOY_QUICK_SAMPLE") or 6)
ALL = bool(os.environ.get("RATBOY_QUICK_ALL"))
FRAMES = int(os.environ.get("RATBOY_QUICK_FRAMES") or 60)
JOBS = min(suite.JOBS, 6)
OUTPUTS = ["--regs", "--serial-out", "--hash", "--state-hash"]


def both(path, *args):
    """Runs `path` with --reference and without (each also headless); returns a list of
    (what, reference output, quick output) that differ."""
    diffs = []
    with tempfile.TemporaryDirectory(prefix="ratboy_q_") as tmp:
        for headless in (False, True):
            results = []
            for quick in (False, True):
                dump = os.path.join(tmp, "%d%d.txt" % (headless, quick))
                extra = ["--dump", dump] + (["--headless"] if headless else []) + ([] if quick else ["--reference"])
                res = ratboy("run", path, *args, *extra, timeout=900)
                text = ""
                if os.path.exists(dump):
                    with open(dump, encoding="utf-8", errors="replace") as f:
                        text = f.read()
                results.append((res.returncode, res.stdout, text))
            (c_code, c_out, c_dump), (q_code, q_out, q_dump) = results
            tag = "headless " if headless else ""
            if c_code != q_code or c_out != q_out:
                diffs.append((tag + "stdout", "exit %d\n%s" % (c_code, c_out), "exit %d\n%s" % (q_code, q_out)))
            if c_dump != q_dump:
                diffs.append((tag + "dump", first_difference(c_dump, q_dump), ""))
    return diffs


def first_difference(a, b):
    la, lb = a.splitlines(), b.splitlines()
    for i in range(max(len(la), len(lb))):
        x = la[i] if i < len(la) else "<none>"
        y = lb[i] if i < len(lb) else "<none>"
        if x != y:
            return "line %d\n reference: %s\n quick: %s" % (i + 1, x, y)
    return "(same lines)"


def both_rom(image, *args):
    with tempfile.TemporaryDirectory(prefix="ratboy_q_") as tmp:
        path = os.path.join(tmp, "t.gb")
        with open(path, "wb") as f:
            f.write(image)
        return both(path, *args)


def report(diffs):
    return "\n".join("%s:\n%s\n%s" % d for d in diffs)


# A picture with sprites over several lines, for programs that look at what the pixel pipeline
# reads of OAM: CGB OBJ palettes black on white, 40 solid sprites on lines 64-79 (OAM, and a copy
# at $C300 as a DMA source), sprites on.
SPRITES = (
    "ld sp,$c7f0\ndi\nwv: ldh a,($44)\ncp 144\njr nz,wv\nxor a\nldh ($40),a\n"
    "ld a,$80\nldh ($6a),a\nld b,64\npa: xor a\nldh ($6b),a\ndec b\njr nz,pa\n"
    "ld a,$80\nldh ($68),a\nld b,64\npb: ld a,$ff\nldh ($69),a\ndec b\njr nz,pb\n"
    "ld hl,$8000\nld bc,$0300\nvf: ld a,$ff\nld (hl+),a\ndec bc\nld a,b\nor c\njr nz,vf\n"
    "ld hl,$c300\nld b,40\nld c,8\nof: ld a,80\nld (hl+),a\nld a,c\nld (hl+),a\nadd a,4\nld c,a\n"
    "ld a,b\nld (hl+),a\nxor a\nld (hl+),a\ndec b\njr nz,of\n"
    "ld hl,$c300\nld de,$fe00\nld b,160\noc: ld a,(hl+)\nld (de),a\ninc de\ndec b\njr nz,oc\n"
    "ld a,$93\nldh ($40),a\n")
# Each frame: an OAM DMA started at line 66 after a delay that steps through 1..64 loops, then
# `enter` (HALT or a speed switch, run from ROM with the DMA going) somewhere in the sprite scan.
SCAN_SWEEP = (
    SPRITES + "ld a,$04\nld ($ffff),a\nld a,$05\nldh ($07),a\nld c,{c}\n"
    "ml: ldh a,($44)\ncp 66\njr nz,ml\nld a,$e0\nldh ($05),a\nld b,c\n{nops}ld a,$c3\nldh ($46),a\n"
    "dl: dec b\njr nz,dl\n{enter}ld a,$40\ndw: dec a\njr nz,dw\nld a,c\nand 63\nld c,a\ninc c\njr ml")


# Synthetic programs: (name, source, vectors, rom options, models).
PUSH_INC = "push af\npush hl\nld hl,{0}\ninc (hl)\npop hl\npop af\nreti"
PROGRAMS = [
    ("timer_halt",
     "ld a,$05\nldh ($07),a\nld a,$f0\nldh ($06),a\nld a,$04\nld ($ffff),a\nei\n"
     "loop: halt\nnop\nld a,($c000)\nld ($c002),a\njr loop",
     {0x50: PUSH_INC.format("$c000")}, {}, ("dmg", "cgb")),
    ("stat_lyc_halt",
     "ld a,$40\nldh ($41),a\nld a,$10\nldh ($45),a\nld a,$03\nld ($ffff),a\nei\nloop: halt\njr loop",
     {0x48: "push af\nldh a,($45)\nadd a,$07\nldh ($45),a\npop af\nreti",
      0x40: PUSH_INC.format("$c001")}, {}, ("dmg", "cgb")),
    ("busy_ime0_pending",
     "ld a,$1f\nld ($ffff),a\nld a,$28\nldh ($41),a\nld a,$05\nldh ($07),a\ndi\n"
     "loop: ld hl,$c100\nld b,0\nl2: ld a,(hl)\nadd a,b\nld (hl+),a\ndec b\njr nz,l2\n"
     "ldh a,($0f)\nld ($c000),a\nldh a,($44)\nld ($c001),a\nldh a,($41)\nld ($c002),a\njr loop",
     {}, {}, ("dmg", "cgb")),
    ("halt_bug_ime0",
     "ld a,$01\nld ($ffff),a\ndi\nld b,0\nloop: halt\ninc b\nld a,b\nld ($c000),a\n"
     "ldh a,($0f)\nand $fe\nldh ($0f),a\njr loop",
     {}, {}, ("dmg", "cgb")),
    ("vblank_work",
     "ld a,$01\nld ($ffff),a\nei\nloop: ld hl,$c200\nld c,$40\nw: ld a,(hl)\ninc a\nld (hl+),a\n"
     "dec c\njr nz,w\nhalt\njr loop",
     {0x40: "push af\nld a,$c2\nldh ($46),a\nld a,$28\nwait: dec a\njr nz,wait\npop af\nreti"},
     {}, ("dmg", "cgb")),
    ("serial_irq",
     "ld a,$08\nld ($ffff),a\nei\nld a,$55\nloop: call send\ninc a\njr loop\n" + SERIAL,
     {0x58: PUSH_INC.format("$c003")}, {}, ("dmg", "cgb")),
    ("dma_div_lcd",
     "loop: ld a,$c0\nldh ($46),a\nld b,40\nw: dec b\njr nz,w\nldh ($04),a\nldh a,($04)\n"
     "ld ($c000),a\nldh a,($40)\nxor $80\nldh ($40),a\nld a,($c010)\ninc a\nld ($c010),a\n"
     "ld b,a\nwait: dec b\njr nz,wait\njr loop",
     {}, {}, ("dmg", "cgb")),
    ("timer_writes",
     "ld a,$04\nld ($ffff),a\nei\nld c,0\nloop: ld a,c\nand $07\nldh ($07),a\nld a,c\nldh ($05),a\n"
     "ldh ($06),a\ninc c\nld b,c\nw: dec b\njr nz,w\nldh a,($05)\nld ($c004),a\njr loop",
     {0x50: PUSH_INC.format("$c000")}, {}, ("dmg", "cgb")),
    ("mbc5_banks",
     "ld a,$0a\nld ($0000),a\nloop: ld a,($c000)\ninc a\nand $07\nld ($c000),a\nld ($2000),a\n"
     "ld a,($4000)\nld ($a000),a\nld b,a\nld a,($a000)\nld ($c001),a\njr loop",
     {}, {"cart_type": 0x1B, "rom_banks": 8, "ram_code": 2,
          "banks": {k: bytes([k * 17]) for k in range(1, 8)}}, ("dmg", "cgb")),
    ("speed_switch",
     "ld a,$04\nld ($ffff),a\nld a,$05\nldh ($07),a\nei\nloop: ld a,$01\nldh ($4d),a\ndb $10,$00\n"
     "ld a,($c000)\nld b,a\nw: dec b\njr nz,w\nhalt\njr loop",
     {0x50: PUSH_INC.format("$c000")}, {"cgb": 0x80}, ("cgb",)),
    ("wram_banks_hram",
     "ld c,1\nloop: ld a,c\nldh ($70),a\nld ($d000),a\nld a,($d001)\nldh ($90),a\ninc c\n"
     "ld a,c\nand $07\nld c,a\nldh a,($90)\nld ($c000),a\njr loop",
     {}, {"cgb": 0x80}, ("cgb",)),
    # A HALT whose check falls in HBlank with HBlank DMA enabled leaves `hdma.halt_snapshot` set;
    # a later HALT, with HDMA done, must reset it (quick once skipped `hdma::halt_check` there,
    # and the stale snapshot raised a spurious HDMA request at the wake-up). Found by lean-qproof.
    ("hdma_halt_snapshot",
     "ld a,$c0\nldh ($51),a\nxor a\nldh ($52),a\nld a,$80\nldh ($53),a\nxor a\nldh ($54),a\n"
     "ld a,$08\nldh ($41),a\nld a,$02\nld ($ffff),a\ndi\nxor a\nldh ($0f),a\nld a,$81\n"
     "ldh ($55),a\nhalt\nnop\nhalt\nnop\nld b,0\nw: dec b\njr nz,w\nxor a\nldh ($41),a\n"
     "ld a,$01\nld ($ffff),a\nxor a\nldh ($0f),a\nloop: halt\nnop\nxor a\nldh ($0f),a\n"
     "ld a,($c000)\ninc a\nld ($c000),a\njr loop",
     {}, {"cgb": 0x80}, ("cgb",)),
    # The same stale snapshot, with the later HALT run in HRAM during an OAM DMA (quick's
    # `dma_cycle` once skipped `hdma::halt_check` too). Found by lean-qproof.
    ("dma_halt_snapshot",
     "ld a,$c0\nldh ($51),a\nxor a\nldh ($52),a\nld a,$80\nldh ($53),a\nxor a\nldh ($54),a\n"
     "ld a,$08\nldh ($41),a\nld a,$02\nld ($ffff),a\ndi\nxor a\nldh ($0f),a\nld a,$81\n"
     "ldh ($55),a\nhalt\nnop\nhalt\nnop\nld b,0\nw: dec b\njr nz,w\nxor a\nldh ($41),a\n"
     "ld hl,$ff80\nld de,routine\nld b,11\ncp: ld a,(de)\nld (hl+),a\ninc de\ndec b\njr nz,cp\n"
     "ld a,$01\nld ($ffff),a\nxor a\nldh ($0f),a\nloop: call $ff80\nxor a\nldh ($0f),a\n"
     "ld a,($c000)\ninc a\nld ($c000),a\njr loop\n"
     "routine: db $3e,$c1,$e0,$46,$00,$00,$00,$00,$76,$00,$c9",
     {}, {"cgb": 0x80}, ("cgb",)),
    # A DMG CPU halted with PC in the I/O registers wakes early (clock.rt `dmg_early_wake`) and reads
    # its opcode in that same M-cycle: here NR52, after channel 1's length has run out during the
    # HALT (quick once read it without catching the APU up). Code runs at $FF25 (NR51 = HALT).
    ("early_wake_apu",
     "di\nld sp,$cff0\nld a,$80\nldh ($26),a\nld a,$76\nldh ($25),a\nld a,$08\nldh ($41),a\n"
     "ld a,$02\nld ($ffff),a\nloop: ld sp,$cff0\nld a,$f0\nldh ($12),a\nld a,$3f\nldh ($11),a\n"
     "ld a,$c0\nldh ($14),a\nld a,($c000)\ninc a\nld ($c000),a\nld b,a\nd1: ld c,3\nd2: dec c\n"
     "jr nz,d2\ndec b\njr nz,d1\nld hl,cont\nxor a\nldh ($0f),a\njp $ff25\n"
     "cont: push af\npop de\nld a,($c001)\nld l,a\nld h,$c1\nld (hl),d\ninc l\nld (hl),e\ninc l\n"
     "ld a,l\nld ($c001),a\njp loop",
     {0x38: "jp hl"}, {}, ("dmg",)),
    # The halt flag the sprite scan reads during OAM DMA changes at the end of an M-cycle, after
    # that M-cycle's dots (quick once set it before running them, when HALT or a speed switch in
    # ROM went behind with the DMA running). Found by quickfuzz's sweeps.
    ("dma_scan_halt",
     SCAN_SWEEP.format(c=1, nops="nop\nnop\n", enter="xor a\nldh ($0f),a\nhalt\nnop\n"),
     {}, {"cgb": 0x80}, ("cgb",)),
    ("dma_scan_wake",
     SCAN_SWEEP.format(c=1, nops="nop\n", enter="ld a,$04\nldh ($0f),a\nxor a\nldh ($0f),a\nhalt\nnop\n"),
     {}, {"cgb": 0x80}, ("cgb",)),
    ("dma_scan_speed",
     SCAN_SWEEP.format(c=1, nops="nop\nnop\nnop\n", enter="xor a\nldh ($0f),a\nld a,$01\nldh ($4d),a\ndb $10,$00\n"),
     {}, {"cgb": 0x80}, ("cgb",)),
    # A DMA frozen by a speed switch's pause, run on from HRAM: the pipeline's object fetch reads
    # OAM at the byte the DMA would be at by its time, ahead of what is written, so quick may not
    # step the DMA with the PPU behind when a picture is wanted (`dma_cycle` once did; the picture
    # differed, the state did not). Found by quickfuzz (tools/fuzz/quickfuzz.py, seed 3341).
    ("dma_frozen_speed",
     "ld sp,$c7f0\nwv: ldh a,($44)\ncp 144\njr nz,wv\nxor a\nldh ($40),a\n"
     "ld hl,$ff80\nld de,routines\nld b,22\ncp: ld a,(de)\nld (hl+),a\ninc de\ndec b\njr nz,cp\n"
     "ld hl,$8000\nld bc,$0400\nvi: ld a,l\nxor h\nld (hl+),a\ndec bc\nld a,b\nor c\njr nz,vi\n"
     "ld hl,$fe00\nld b,160\nld a,$10\noi: ld (hl+),a\nadd a,$0b\ndec b\njr nz,oi\n"
     "ld a,$93\nldh ($40),a\nld a,$04\nld ($ffff),a\n"
     "loop: ld a,$04\nldh ($0f),a\nld a,$0c\ncall $ff88\nld a,$80\ncall $ff80\njr loop\n"
     "routines: db $e0,$46,$3e,$30,$3d,$20,$fd,$c9,$e0,$46,$3e,$01,$e0,$4d,$10,$00,$3e,$2a,$3d,$20,$fd,$c9",
     {}, {"cgb": 0x80}, ("cgb",)),
    # An interrupt dispatched while OAM DMA runs, with code and stack in HRAM: the dispatch's
    # fifth M-cycle acknowledges, so `dma_cycle` must leave it (`runnable`: step < 4). The DMA
    # source is all $D9 (RETI), which is what a DMG fetches from the vector during the transfer.
    ("dma_irq_hram",
     "ld sp,$fffe\nld hl,$ff80\nld de,routine\nld b,23\ncp: ld a,(de)\nld (hl+),a\ninc de\ndec b\njr nz,cp\n"
     "ld hl,$c000\nld b,160\nld a,$d9\nfl: ld (hl+),a\ndec b\njr nz,fl\n"
     "ld a,$04\nld ($ffff),a\nloop: xor a\nldh ($0f),a\nei\ncall $ff80\ndi\nldh a,($0f)\nld ($c100),a\njr loop\n"
     "routine: db $3e,$c0,$e0,$46,$06,$04,$05,$20,$fd,$3e,$04,$e0,$0f,$00,$00,$00,$00,$06,$30,$05,$20,$fd,$c9",
     {0x50: "push af\nldh a,($f0)\ninc a\nldh ($f0),a\npop af\nreti"}, {}, ("dmg", "cgb")),
]


class QuickSynthetic(unittest.TestCase):
    def setUp(self):
        need_ratboy(self)

    def test_programs(self):
        jobs = []
        for name, source, vectors, options, models in PROGRAMS:
            image = rom(source, vectors=vectors, **options)
            for model in models:
                args = ("--model", model, "--ticks", str(40 * 140448), "--dump-every", "4389", *OUTPUTS)
                jobs.append(("%s:%s" % (name, model), image, args))
        with ThreadPoolExecutor(JOBS) as pool:
            results = list(pool.map(lambda j: (j[0], both_rom(j[1], *j[2])), jobs))
        bad = [(name, d) for name, d in results if d]
        self.assertEqual(bad, [], "\n".join("%s\n%s" % (n, report(d)) for n, d in bad))


def suite_cases():
    """(id, rom path, model, extra args) for every case of the ROM suites (or a sample)."""
    import test_blargg
    import test_gambatte
    import test_mooneye
    import test_screens
    out = []
    for module in (test_blargg, test_gambatte, test_mooneye, test_screens):
        for name in dir(module):
            cls = getattr(module, name)
            if isinstance(cls, type) and issubclass(cls, suite.Suite) and cls is not suite.Suite and cls.name:
                try:
                    cases = cls("check").cases()
                except Exception:
                    continue
                mooneye = cls.name in ("mooneye", "samesuite")
                for c in cases:
                    extra = ["--mooneye"] if mooneye else []
                    out.append((cls.name + "/" + c.id, suite.path_of(c.rom), c.model, extra))
    seen = set()
    unique = []
    for case in out:
        key = (case[1], case[2], tuple(case[3]))
        if key not in seen:
            seen.add(key)
            unique.append(case)
    only = os.environ.get("RATBOY_FILTER", "")
    if only:
        return [c for c in unique if only in c[0]]
    if ALL:
        return unique
    # Always: the AGE speed-switch ROMs (a STOP's pause once left the PPU's halt flag differing
    # from `cycle`'s in the state key, with the same output).
    return [c for c in unique if zlib.crc32(c[0].encode()) % SAMPLE == 0 or ALWAYS in c[1]] + always_extra(unique)


ALWAYS = "/age-test-roms/speed-switch/"


def always_extra(cases):
    """The ROMs under ALWAYS that no suite runs (CGB), as cases."""
    have = set(c[1] for c in cases)
    out = []
    top = suite.path_of("age-test-roms/speed-switch")
    for folder, _, files in sorted(os.walk(top)):
        for f in sorted(files):
            path = os.path.join(folder, f)
            if f.endswith(".gb") and path not in have:
                out.append(("age/" + os.path.relpath(path, top), path, "cgb", []))
    return out


class QuickSuites(unittest.TestCase):
    def setUp(self):
        need_ratboy(self)
        if not os.path.isdir(suite.COLLECTION):
            missing(self, "no " + suite.COLLECTION + " (run tools/fetch-test-roms.sh)")

    def test_suite_roms(self):
        cases = suite_cases()
        self.assertTrue(cases, "no suite case found")

        def one(case):
            ident, path, model, extra = case
            args = ("--model", model, "--frames", str(FRAMES), *extra, *OUTPUTS)
            return ident, both(path, *args)

        with ThreadPoolExecutor(JOBS) as pool:
            results = list(pool.map(one, cases))
        bad = [(i, d) for i, d in results if d]
        print("\nquick: %d/%d suite ROMs identical" % (len(cases) - len(bad), len(cases)))
        self.assertEqual(bad, [], "\n".join("%s\n%s" % (i, report(d)) for i, d in bad[:20]))


class QuickFuzz(unittest.TestCase):
    """Random programs (tools/fuzz/quickfuzz.py) under both engines: seeds RATBOY_FUZZ_SEED (0)
    to RATBOY_FUZZ_SEED + RATBOY_FUZZ_N (20). The tool run on its own also shrinks a mismatch."""

    def setUp(self):
        need_ratboy(self)

    def test_random_programs(self):
        sys.path.insert(0, os.path.join(ROOT, "tools", "fuzz"))
        import quickfuzz
        first = int(os.environ.get("RATBOY_FUZZ_SEED") or 0)
        count = int(os.environ.get("RATBOY_FUZZ_N") or 20)
        runner = quickfuzz.Runner(RATBOY, suite.GAMES)
        bad = quickfuzz.fuzz(runner, range(first, first + count), JOBS)
        self.assertEqual(bad, [], "\n".join("seed %d: %s" % b for b in bad))


class QuickGame(unittest.TestCase):
    def test_game_movie(self):
        spec = os.environ.get("RATBOY_QUICK_GAME")
        if not spec:
            missing(self, "RATBOY_QUICK_GAME not set (\"<rom> --boot <boot> --movie <rbm> --frames N\")")
        need_ratboy(self)
        game, *args = spec.split()
        diffs = both(game, *args, *OUTPUTS)
        self.assertEqual(diffs, [], report(diffs))


class QuickStopSound(unittest.TestCase):
    """STOP mode (KEY1 not armed) with a sound playing, ended by a button press: the sound unit
    stands still in STOP mode (clock.rt `dot`), which the quick engine has to owe it correctly."""

    def setUp(self):
        need_ratboy(self)

    def test_stop_with_sound(self):
        source = ("ld a,$80\nldh ($26),a\nld a,$77\nldh ($24),a\nld a,$ff\nldh ($25),a\n"
                  "ld a,$36\nldh ($16),a\nld a,$f0\nldh ($17),a\nld a,$c0\nldh ($19),a\n"
                  "ld a,$10\nldh ($00),a\nstop\nnop\nldh a,($26)\nld ($c000),a\n"
                  "loop: ldh a,($26)\nld ($c001),a\njr loop")
        image = rom(source)
        frame = 70224 * 2
        bad = []
        for model in ("dmg", "cgb"):
            with tempfile.TemporaryDirectory(prefix="ratboy_q_") as tmp:
                movie = os.path.join(tmp, "t.rbm")
                with open(movie, "w", newline="\n") as f:
                    f.write("rbm 1\nmodel %s\nboot_rom no\nrom_sha256 %s\nstart power-on\n"
                            "length %d\ni %d 01\n"
                            % (model, hashlib.sha256(image).hexdigest(), 40 * frame, 10 * frame + 12345))
                d = both_rom(image, "--model", model, "--movie", movie, "--frames", "40",
                             "--dump-every", "4389", *OUTPUTS)
            if d:
                bad.append((model, report(d)))
        self.assertEqual(bad, [], str(bad))


if __name__ == "__main__":
    unittest.main()
