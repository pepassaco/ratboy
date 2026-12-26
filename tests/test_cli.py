"""The command line of docs/interfaces.md, on synthetic ROMs."""
import hashlib
import os
import tempfile
import unittest

from harness import MOONEYE_PASS, SERIAL, assemble, fields, need_ratboy, ratboy, regs, rom, run_rom
from pngread import read_png


class Cli(unittest.TestCase):
    def setUp(self):
        need_ratboy(self)

    def run_ok(self, image, *args):
        res = run_rom(image, *args)
        self.assertEqual(res.returncode, 0, res.stderr)
        return res.stdout

    def test_registers_and_peek(self):
        image = rom("ld a,$42\nld ($c000),a\nld bc,$1234\nhang: jr hang")
        for model in ("dmg", "cgb"):
            out = self.run_ok(image, "--model", model, "--frames", "2", "--regs", "--peek", "c000")
            self.assertEqual(fields(out)["peek c000"], "42")
            self.assertEqual((regs(out)["B"], regs(out)["C"]), (0x12, 0x34))
            self.assertEqual(int(fields(out)["frames"]), 2)

    def test_frames_ends_without_a_frame_boundary(self):
        # LCD on, LCD off, for ever: no VBlank and no 70224 dots with the LCD off. A frame then ends
        # after 2^24 M-cycles, as Gb::run_frame does.
        image = rom("again: ld a,$91\nldh ($40),a\nxor a\nldh ($40),a\njr again")
        for engine in ([], ["--reference"]):
            res = run_rom(image, "--frames", "3", *engine, timeout=600)
            self.assertEqual(res.returncode, 0, res.stderr)
            out = fields(res.stdout)
            self.assertEqual(int(out["frames"]), 3)
            self.assertGreaterEqual(int(out["cycles"]), 3 << 24)
            self.assertLess(int(out["cycles"]), (3 << 24) + 100)

    def test_serial(self):
        image = rom("ld a,$4f\ncall send\nld a,$4b\ncall send\nhang: jr hang\n" + SERIAL)
        out = self.run_ok(image, "--frames", "10", "--serial-out")
        self.assertIn("OK", fields(out)["serial"])

    def test_mooneye(self):
        res = run_rom(rom(MOONEYE_PASS), "--mooneye", "--frames", "10")
        self.assertEqual((res.returncode, fields(res.stdout).get("mooneye")), (0, "pass"), res.stderr)
        res = run_rom(rom("ld b,9\nld b,b\nhang: jr hang"), "--mooneye", "--frames", "10")
        self.assertEqual((res.returncode, fields(res.stdout).get("mooneye")), (3, "fail"), res.stderr)

    def test_png(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "f.png")
            self.run_ok(rom("hang: jr hang"), "--model", "dmg", "--frames", "3", "--png", path)
            width, height, pixels = read_png(path)
        self.assertEqual((width, height, len(pixels)), (160, 144, 160 * 144))

    def test_audio_silence(self):
        out = self.run_ok(rom("xor a\nldh ($26),a\nhang: jr hang"), "--frames", "3", "--audio-silence")
        self.assertEqual(fields(out).get("audio"), "constant")

    def test_dump_ends_after_illegal_opcode(self):
        # An illegal opcode locks the CPU for good: no instruction boundary comes again, and every
        # M-cycle counts as one (as for HALT), so the samples go on and the run ends.
        image = rom("ld a,1\ndb $d3")
        for engine in ([], ["--reference"]):
            with tempfile.TemporaryDirectory() as tmp:
                path = os.path.join(tmp, "d.txt")
                res = run_rom(image, "--ticks", "1000000", "--dump", path, "--dump-every", "100000",
                              *engine, timeout=60)
                self.assertEqual(res.returncode, 0, res.stderr)
                with open(path) as f:
                    lines = f.read().splitlines()
            self.assertEqual([line.split()[0] for line in lines], ["f"] * 10 + ["end"])
            self.assertEqual([line.split()[1] for line in lines[:-1]], [str(k) for k in range(1, 11)])
            for k, line in enumerate(lines[:-1], 1):
                words = line.split()
                self.assertEqual(len(words), 34, line)
                self.assertIn(int(words[3]) - k * 100000, range(0, 8), line)

    def test_movie_power_cycle_after_illegal_opcode(self):
        # A movie's events still apply to a locked CPU: a power cycle starts the program again,
        # which sends its byte a second time.
        image = rom("ld a,$41\ncall send\ndb $d3\n" + SERIAL)
        with tempfile.TemporaryDirectory() as tmp:
            movie = os.path.join(tmp, "m.rbm")
            with open(movie, "w", newline="\n") as f:
                f.write("rbm 1\nmodel dmg\nboot_rom no\nrom_sha256 %s\nstart power-on\nlength 2000000\n"
                        "p 1000000 0\np 1000001 1\n" % hashlib.sha256(image).hexdigest())
            for engine in ([], ["--reference"]):
                res = run_rom(image, "--model", "dmg", "--movie", movie, "--serial-out", *engine, timeout=60)
                self.assertEqual(res.returncode, 0, res.stderr)
                self.assertEqual(fields(res.stdout)["serial"], "AA")

    def test_no_picture_from_before_a_power_cycle(self):
        # After a power cycle no pixel from before the cut is shown again: the first completed
        # frame after power-on is the one a fresh start shows first (the blank LCD-off picture).
        # A synthetic boot ROM keeps the LCD off for some frames, then shows a red background.
        boot = bytearray(0x900)
        code = assemble("ld sp,$fffe\nld bc,$6000\nd: dec bc\nld a,b\nor c\njr nz,d\nld a,$80\n"
                        "ldh ($68),a\nld a,$1f\nldh ($69),a\nxor a\nldh ($69),a\nld a,$91\n"
                        "ldh ($40),a\nhang: jr hang", 0)[0]
        boot[:len(code)] = code
        image = rom("hang: jr hang", cgb=0x80)
        zero = 0xcbf29ce484222325
        for byte in bytes(160 * 144 * 2):
            zero = ((zero ^ byte) * 0x100000001b3) & 0xFFFFFFFFFFFFFFFF
        cut, on = 30 * 140448, 30 * 140448 + 100000
        with tempfile.TemporaryDirectory() as tmp:
            paths = {n: os.path.join(tmp, n) for n in ("t.gb", "b.bin", "m.rbm", "d.txt")}
            with open(paths["t.gb"], "wb") as f:
                f.write(image)
            with open(paths["b.bin"], "wb") as f:
                f.write(boot)
            with open(paths["m.rbm"], "w", newline="\n") as f:
                f.write("rbm 1\nmodel cgb\nboot_rom yes\nrom_sha256 %s\nstart power-on\nlength 9000000\n"
                        "p %d 0\np %d 1\n" % (hashlib.sha256(image).hexdigest(), cut, on))
            for engine in ([], ["--reference"]):
                runs = {}
                for movie in ([], ["--movie", paths["m.rbm"]]):
                    res = ratboy("run", paths["t.gb"], "--model", "cgb", "--boot", paths["b.bin"], "--ticks",
                                 "9000000", "--dump", paths["d.txt"], "--dump-every", "70224", *movie, *engine,
                                 timeout=120)
                    self.assertEqual(res.returncode, 0, res.stderr)
                    with open(paths["d.txt"]) as f:
                        rows = [line.split() for line in f if line.startswith("f ")]
                    runs[bool(movie)] = [(int(r[r.index("t") + 1]), int(r[r.index("frame") + 1], 16)) for r in rows]
                fresh = [h for t, h in runs[False] if h != zero]
                before = [h for t, h in runs[True] if t < cut]
                after = [h for t, h in runs[True] if t >= on and h != zero]
                self.assertNotEqual(before[-1], fresh[0], engine)
                self.assertEqual(after[0], fresh[0], engine)

    def test_frame_after_power_cycle(self):
        # docs/interfaces.md, dump field `frame`: the last completed frame, all 0 before the first
        # one. A power cycle starts that over: the first sample after power-on shows no picture.
        zero = 0xcbf29ce484222325
        for byte in bytes(160 * 144 * 2):
            zero = ((zero ^ byte) * 0x100000001b3) & 0xFFFFFFFFFFFFFFFF
        image = rom("hang: jr hang", cgb=0x80)
        with tempfile.TemporaryDirectory() as tmp:
            movie = os.path.join(tmp, "m.rbm")
            dump = os.path.join(tmp, "d.txt")
            with open(movie, "w", newline="\n") as f:
                f.write("rbm 1\nmodel cgb\nboot_rom no\nrom_sha256 %s\nstart power-on\nlength 2000000\n"
                        "p 1000000 0\np 1100000 1\n" % hashlib.sha256(image).hexdigest())
            for engine in ([], ["--reference"]):
                res = run_rom(image, "--model", "cgb", "--movie", movie, "--dump", dump,
                              "--dump-every", "50000", *engine, timeout=120)
                self.assertEqual(res.returncode, 0, res.stderr)
                with open(dump) as f:
                    rows = [line.split() for line in f if line.startswith("f ")]
                frames = {int(r[r.index("t") + 1]): int(r[r.index("frame") + 1], 16) for r in rows}
                before = [h for t, h in frames.items() if 300000 < t < 1000000]
                after = [h for t, h in frames.items() if 1100000 <= t < 1150000]
                self.assertTrue(before and all(h != zero for h in before), engine)
                self.assertTrue(after and all(h == zero for h in after), engine)

    def test_reset_stall(self):
        # --reset-stall, a movie convention (docs/semantics-power.md "How long the power is off"):
        # a hard reset in a movie (power off and on due at one instruction boundary) holds the power
        # off for that many ticks from the boundary. `gbp` is 101 * 65536 T-cycles = 13238272 ticks.
        image = rom("hang: jr hang")
        with tempfile.TemporaryDirectory() as tmp:
            movie = os.path.join(tmp, "m.rbm")
            with open(movie, "w", newline="\n") as f:
                f.write("rbm 1\nmodel cgb\nboot_rom no\nrom_sha256 %s\nstart power-on\nlength 20000000\n"
                        "p 8 0\np 8 1\n" % hashlib.sha256(image).hexdigest())
            for engine in ([], ["--reference"]):
                ticks = {}
                for stall in ([], ["--reset-stall", "800000"], ["--reset-stall", "gbp"]):
                    res = run_rom(image, "--model", "cgb", "--movie", movie, "--until-pc", "150", *stall,
                                  *engine, timeout=120)
                    self.assertEqual(res.returncode, 0, res.stderr)
                    ticks[tuple(stall)] = int(fields(res.stdout)["ticks"])
                # Reset at tick 8, then `nop; jp $0150` (40 ticks) from the power-on.
                self.assertEqual(ticks[()], 48, engine)
                self.assertEqual(ticks[("--reset-stall", "800000")], 48 + 800000, engine)
                self.assertEqual(ticks[("--reset-stall", "gbp")], 48 + 13238272, engine)

    def test_movie_header_model(self):
        # Without --model the movie header's model is used (docs/movie-format.md); a different
        # --model wins, with a warning that names both. A on reset: $01 DMG, $11 CGB/AGB.
        image = rom("ld ($c000),a\nld a,b\nld ($c001),a\nhang: jr hang", cgb=0x80)
        with tempfile.TemporaryDirectory() as tmp:
            movie = os.path.join(tmp, "m.rbm")

            def play(header, *args):
                with open(movie, "w", newline="\n") as f:
                    f.write("rbm 1\nmodel %s\nboot_rom no\nrom_sha256 %s\nstart power-on\nlength 2000000\n"
                            % (header, hashlib.sha256(image).hexdigest()))
                res = run_rom(image, "--movie", movie, "--peek", "c000", "--peek", "c001", *args)
                self.assertEqual(res.returncode, 0, res.stderr)
                out = fields(res.stdout)
                return out["peek c000"] + out["peek c001"], res.stderr

            for header, seen in (("dmg", "0100"), ("cgb", "1100"), ("agb", "1101")):
                self.assertEqual(play(header), (seen, ""))
                self.assertEqual(play(header, "--model", header), (seen, ""))
            got, err = play("cgb", "--model", "agb")
            self.assertEqual(got, "1101")
            self.assertIn("warning: --model agb differs from the movie's model cgb", err)
            got, err = play("agb", "--model", "dmg")
            self.assertEqual(got, "0100")
            self.assertIn("warning: --model dmg differs from the movie's model agb", err)

    def test_resume_state_under_movie(self):
        # --load-state with --movie continues the movie from the state's tick: a power cycle that is
        # already in the state is not applied again, and the buttons held then are held on. The
        # program counts its starts in cartridge RAM, which a power cycle keeps, and stores the
        # action buttons it reads.
        image = rom("""
            ld a,$0a
            ld ($0000),a
            ld a,($a000)
            inc a
            ld ($a000),a
            ld a,$10
            ldh ($00),a
        again:
            ldh a,($00)
            ld ($c000),a
            jr again
        """, cart_type=0x03, ram_code=2)
        off, end = 1000000, 2000000
        with tempfile.TemporaryDirectory() as tmp:
            movie = os.path.join(tmp, "m.rbm")
            state = os.path.join(tmp, "s.st")

            def play(*args):
                return fields(self.run_ok(image, "--model", "dmg", "--movie", movie, "--regs",
                                          "--peek", "a000", "--peek", "c000", "--state-hash", *extra, *args))

            for on, extra in ((off + 1, []), (off + 200000, []), (off + 1, ["--reset-stall", "800000"])):
                with open(movie, "w", newline="\n") as f:
                    f.write("rbm 1\nmodel dmg\nboot_rom no\nrom_sha256 %s\nstart power-on\nlength %d\n"
                            "i 500000 01\np %d 0\np %d 1\n"
                            % (hashlib.sha256(image).hexdigest(), end, off, on))
                straight = play()
                # Before, around (within an instruction of) and after the events.
                stops = [600000] + [t + d for t in (off, on, off + 800000) for d in (-8, 0, 8, 16, 24)] + [1500000]
                for stop in stops:
                    play("--ticks", str(stop), "--save-state", state)
                    self.assertEqual(play("--load-state", state), straight, (on, extra, stop))

    def test_bad_argument(self):
        self.assertEqual(run_rom(rom(), "--no-such-flag").returncode, 2)


if __name__ == "__main__":
    unittest.main()
