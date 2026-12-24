"""The command line of docs/interfaces.md, on synthetic ROMs."""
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

    def test_bad_argument(self):
        self.assertEqual(run_rom(rom(), "--no-such-flag").returncode, 2)


if __name__ == "__main__":
    unittest.main()
