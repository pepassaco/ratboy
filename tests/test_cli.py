"""The command line of docs/interfaces.md, on synthetic ROMs."""
import hashlib
import os
import tempfile
import unittest

from harness import MOONEYE_PASS, SERIAL, fields, need_ratboy, regs, rom, run_rom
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

    def test_bad_argument(self):
        self.assertEqual(run_rom(rom(), "--no-such-flag").returncode, 2)


if __name__ == "__main__":
    unittest.main()
