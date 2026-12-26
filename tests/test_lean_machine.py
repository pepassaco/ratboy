"""Whole-machine differential test: the Lean model of the console (`Ratboy.Machine.cycle`,
lean/RatboyModel/Machine.lean, run by the Lean executable `ratboy-machine`) against the Rattle
emulator (`ratboy run --reference`, which is `Gb::cycle`), on whole test ROMs and on a prefix of a
game movie. Both write the oracle dump format (docs/interfaces.md, "Oracle dump format"): CPU
registers and FNV-1a hashes of WRAM, HRAM, VRAM, OAM, the IO registers, cartridge RAM, the CGB
palettes and the last completed frame at every sample, and the end state. The two files must be
equal byte for byte.

    RATBOY_OUT                which build of `ratboy` to use (WSL ~/rb/work/build/$RATBOY_OUT/ratboy)
    RATBOY                    or the Rattle executable itself (a path that runs here)
    LEAN_MACHINE              the Lean executable (default lean/.lake/build/bin/ratboy-machine)
    RATBOY_LEAN_MACHINE_TICKS ticks per ROM (default 1404480 = 10 frames)
    RATBOY_LEAN_MACHINE_EVERY sample period in ticks (default 70224 = half a frame)
    RATBOY_LEAN_MACHINE_ALL   1: the larger ROM list
    RATBOY_LEAN_MACHINE_MOVIE "ROM BOOT POWERON MOVIE TICKS" (WSL paths): also the movie prefix
                              (default: the target game's movie in ~/rb/work/data, if present)
    RATBOY_REQUIRE_ROMS       missing ROMs or executables fail instead of skipping

Runs on Windows (the Lean executable) with the Rattle build in WSL. The sandbox has no Lean.
"""
import hashlib
import os
import shutil
import subprocess
import tempfile
import unittest

from harness import REQUIRE_ROMS, ROOT, ROMS, assemble, rom as make_rom

TICKS = int(os.environ.get("RATBOY_LEAN_MACHINE_TICKS", "1404480"))
EVERY = int(os.environ.get("RATBOY_LEAN_MACHINE_EVERY", "70224"))
ALL = os.environ.get("RATBOY_LEAN_MACHINE_ALL") == "1"

SUITES = "game-boy-test-roms"

# (path under the suites, model). One of each kind: CPU, timer, interrupts, OAM DMA, PPU timing,
# HDMA, speed switch, sound, every console.
SAMPLE = [
    ("blargg/cpu_instrs/individual/06-ld r,r.gb", "cgb"),
    ("blargg/instr_timing/instr_timing.gb", "dmg"),
    ("mooneye-test-suite/acceptance/timer/tim00.gb", "dmg"),
    ("mooneye-test-suite/acceptance/intr_timing.gb", "cgb"),
    ("mooneye-test-suite/acceptance/oam_dma_timing.gb", "dmg"),
    ("mooneye-test-suite/acceptance/ppu/intr_2_0_timing.gb", "dmg"),
    ("gambatte/div/start_inc_1_cgb04c_out1E.gbc", "cgb"),
    ("gambatte/dma/dma_dst_wrap_1_cgb04c_out1.gbc", "cgb"),
    ("mooneye-test-suite/misc/boot_div-A.gb", "agb"),
]
MORE = [
    ("blargg/cpu_instrs/individual/01-special.gb", "cgb"),
    ("blargg/mem_timing/mem_timing.gb", "cgb"),
    ("blargg/halt_bug.gb", "cgb"),
    ("mooneye-test-suite/acceptance/timer/tima_reload.gb", "dmg"),
    ("mooneye-test-suite/acceptance/ei_sequence.gb", "dmg"),
    ("mooneye-test-suite/acceptance/halt_ime1_timing.gb", "cgb"),
    ("mooneye-test-suite/acceptance/oam_dma_restart.gb", "cgb"),
    ("mooneye-test-suite/acceptance/ppu/stat_lyc_onoff.gb", "dmg"),
    ("mooneye-test-suite/acceptance/ppu/intr_2_mode0_timing_sprites.gb", "cgb"),
    ("gambatte/div/start_inc_1_dmg08_outAB.gb", "dmg"),
    ("gambatte/dma/dma_hiram_read_cgb04c_out7.gbc", "cgb"),
    ("cgb-acid2/cgb-acid2.gbc", "cgb"),
    ("dmg-acid2/dmg-acid2.gb", "dmg"),
]


def missing(case, reason):
    if REQUIRE_ROMS:
        case.fail(reason)
    case.skipTest(reason)


def lean_command():
    path = os.environ.get("LEAN_MACHINE") or os.path.join(
        ROOT, "lean", ".lake", "build", "bin", "ratboy-machine" + (".exe" if os.name == "nt" else ""))
    return path if os.path.isfile(path) else None


def wsl_path(path):
    """A Windows path as WSL sees it (F:\\x -> /mnt/f/x)."""
    p = os.path.abspath(path).replace("\\", "/")
    if len(p) > 1 and p[1] == ":":
        return "/mnt/" + p[0].lower() + p[2:]
    return p


def rattle_command():
    """The command prefix that runs the Rattle `ratboy`, and how paths are given to it."""
    given = os.environ.get("RATBOY")
    if given and os.path.isfile(given):
        return [given], lambda p: p
    if os.name == "nt" and shutil.which("wsl"):
        out = os.environ.get("RATBOY_OUT", "")
        if not out or not all(c.isalnum() or c in "-_" for c in out):
            return None, None
        exe = "$HOME/rb/work/build/%s/ratboy" % out
        if subprocess.run(["wsl", "-e", "bash", "-c", 'test -x "%s"' % exe]).returncode == 0:
            return ["wsl", "-e", "bash", "-c", 'exec nice -n 19 "%s" "$@"' % exe, "ratboy"], wsl_path
    return None, None


def first_difference(a, b):
    for i, (x, y) in enumerate(zip(a, b)):
        if x != y:
            fx, fy = x.split(), y.split()
            fields = [fx[j] for j in range(0, min(len(fx), len(fy)) - 1, 2) if fx[j:j + 2] != fy[j:j + 2]]
            return "line %d (%s) differs in %s:\n  rattle %s\n  lean   %s" % (
                i + 1, fx[0] + " " + fx[1] if len(fx) > 1 else "", fields, x, y)
    if len(a) != len(b):
        return "rattle wrote %d lines, lean %d" % (len(a), len(b))
    return None


class LeanMachine(unittest.TestCase):
    def setUp(self):
        self.lean = lean_command()
        if self.lean is None:
            missing(self, "no Lean executable ratboy-machine (cd lean && lake build ratboy-machine)")
        self.rattle, self.path = rattle_command()
        if self.rattle is None:
            missing(self, "no Rattle ratboy (set RATBOY_OUT or RATBOY)")

    def compare(self, rom_win, args_rattle, args_lean, label, timeout=7200):
        with tempfile.TemporaryDirectory() as tmp:
            mine = os.path.join(tmp, "lean.txt")
            theirs = os.path.join(tmp, "rattle.txt")
            done = subprocess.run([self.lean, rom_win, *args_lean, "--dump", mine],
                                  capture_output=True, text=True, timeout=timeout)
            self.assertEqual(done.returncode, 0, (label, done.stderr[-2000:]))
            done = subprocess.run(self.rattle + args_rattle + ["--dump", self.path(theirs)],
                                  capture_output=True, text=True, timeout=timeout)
            self.assertEqual(done.returncode, 0, (label, done.stderr[-2000:]))
            with open(theirs) as f:
                a = f.read().split("\n")
            with open(mine) as f:
                b = f.read().split("\n")
        diff = first_difference(a, b)
        self.assertIsNone(diff, "%s: %s" % (label, diff))
        return len(a) - 1

    def roms(self, picture):
        roms = SAMPLE + (MORE if ALL else [])
        for rel, model in roms:
            with self.subTest(rom=rel):
                rom = os.path.join(ROMS, SUITES, *rel.split("/"))
                if not os.path.isfile(rom):
                    missing(self, "no " + rom)
                common = ["--model", model, "--ticks", str(TICKS), "--dump-every", str(EVERY)]
                if not picture:
                    common.append("--headless")
                lines = self.compare(rom, ["run", self.path(rom), "--reference"] + common, common, rel)
                self.assertGreater(lines, TICKS // EVERY)

    def test_roms(self):
        """Every field but the picture (`--headless`: the frame field is `-`)."""
        self.roms(False)

    def test_roms_picture(self):
        """The same with the last completed frame's hash."""
        self.roms(True)

    def test_power_cycle_picture(self):
        """A movie with power cycles (one with an off time of some frames, one instant), with
        pictures: after a cut no frame from before it may come back. Synthetic ROM, boot ROM and
        movie: the boot ROM waits with the LCD off, then shows a plain non-blank background."""
        frame = 140448
        length = 27 * frame
        for model, size, palette in (
                ("cgb", 0x900, "ld a,$80\nldh ($68),a\nld a,$1f\nldh ($69),a\nxor a\nldh ($69),a\n"),
                ("dmg", 0x100, "ld a,$ff\nldh ($47),a\n")):
            with self.subTest(model=model), tempfile.TemporaryDirectory() as tmp:
                boot = bytearray(size)
                code = assemble("ld sp,$fffe\nld bc,$1800\nd: dec bc\nld a,b\nor c\njr nz,d\n"
                                + palette + "ld a,$91\nldh ($40),a\nhang: jr hang", 0)[0]
                boot[:len(code)] = code
                image = make_rom("hang: jr hang", cgb=0x80 if model == "cgb" else 0)
                movie = ("rbm 1\nmodel %s\nboot_rom yes\nrom_sha256 %s\nstart power-on\nlength %d\n"
                         "p %d 0\np %d 1\np %d 0\np %d 1\n"
                         % (model, hashlib.sha256(image).hexdigest(), length,
                            10 * frame, 13 * frame + 1000, 20 * frame, 20 * frame))
                paths = {n: os.path.join(tmp, n) for n in ("t.gb", "b.bin", "m.rbm")}
                for name, data in (("t.gb", image), ("b.bin", bytes(boot)), ("m.rbm", movie.encode())):
                    with open(paths[name], "wb") as f:
                        f.write(data)
                common = ["--model", model, "--ticks", str(length), "--dump-every", str(frame // 4)]
                self.compare(paths["t.gb"],
                             ["run", self.path(paths["t.gb"]), "--reference", "--boot",
                              self.path(paths["b.bin"]), "--movie", self.path(paths["m.rbm"])] + common,
                             ["--boot", paths["b.bin"], "--movie", paths["m.rbm"]] + common,
                             "power cycle " + model, timeout=600)

    def test_movie(self):
        spec = os.environ.get("RATBOY_LEAN_MACHINE_MOVIE")
        if spec:
            rom, boot, poweron, movie, ticks = spec.split()
        else:
            data = "~/rb/work/data"
            rom, boot, poweron, movie, ticks = (data + "/yellow.gb", data + "/cgb_boot.bin",
                                                data + "/poweron-r717-cgb.bin", data + "/sr.rbm",
                                                str(TICKS))
        home = subprocess.run(["wsl", "-e", "bash", "-c", "echo $HOME"], capture_output=True,
                              text=True).stdout.strip() if os.name == "nt" else os.path.expanduser("~")
        files = [p.replace("~", home) for p in (rom, boot, poweron, movie)]
        if os.name == "nt":
            distro = subprocess.run(["wsl", "-e", "bash", "-c", "echo $WSL_DISTRO_NAME"],
                                    capture_output=True, text=True).stdout.strip()
            win = ["\\\\wsl.localhost\\" + distro + p.replace("/", "\\") for p in files]
        else:
            win = files
        if not all(os.path.isfile(p) for p in win):
            missing(self, "movie files not found: " + " ".join(files))
        rom_w, boot_w, pon_w, movie_w = win
        rom_l, boot_l, pon_l, movie_l = files
        common = ["--model", "cgb", "--ticks", ticks, "--dump-every", str(EVERY), "--headless"]
        self.compare(rom_w,
                     ["run", rom_l, "--reference", "--boot", boot_l, "--poweron", pon_l,
                      "--movie", movie_l] + common,
                     ["--boot", boot_w, "--poweron", pon_w, "--movie", movie_w] + common,
                     "movie")


if __name__ == "__main__":
    unittest.main()
