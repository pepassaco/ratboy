"""Tests for bk2_to_rbm.py. Run: python -m unittest discover -s tools/movie -p 'test_*.py'"""

import hashlib
import os
import re
import sys
import tempfile
import unittest
import zipfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import bk2_to_rbm as conv  # noqa: E402

REPO = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
TPF = conv.TICKS_PER_FRAME

LOG_KEY = "LogKey:#Reset|#Power||P1 Up|P1 Down|P1 Left|P1 Right|P1 B|P1 A|P1 Select|P1 Start|"


def frame(power, up, down, left, right, b, a, select, start):
    def cell(on, letter):
        return letter if on else "."
    return ("|" + "." + "|" + cell(power, "P") + "||" + cell(up, "U") + "|" + cell(down, "D") +
            "|" + cell(left, "L") + "|" + cell(right, "R") + "|" + cell(b, "B") + "|" +
            cell(a, "A") + "|" + cell(select, "S") + "|" + cell(start, "T") + "|")


class Bk2Fixture:
    """Writes a synthetic .bk2 zip and a dummy ROM into a temporary directory."""

    def __init__(self, directory, log_lines, header_lines, rom=b"\x00ROM\x01"):
        self.dir = directory
        self.rom = rom
        self.rom_path = os.path.join(directory, "game.gb")
        with open(self.rom_path, "wb") as handle:
            handle.write(rom)
        self.bk2_path = os.path.join(directory, "run.bk2")
        with zipfile.ZipFile(self.bk2_path, "w") as archive:
            archive.writestr("Header.txt", "\n".join(header_lines) + "\n")
            archive.writestr("Input Log.txt", "\n".join([LOG_KEY] + log_lines) + "\n")


def default_header(platform="GBC", sha1=None):
    lines = ["Platform\t" + platform, "Emulator BizHawk"]
    if sha1 is not None:
        lines.append("SHA1 " + sha1)
    return lines


class TimeConstantTest(unittest.TestCase):
    def test_frame_ticks_match_rust_time_module(self):
        with open(os.path.join(REPO, "crates", "movie", "src", "time.rt"), encoding="utf-8") as handle:
            text = handle.read()
        match = re.search(r"TICKS_PER_FRAME: u64 = ([0-9_]+);", text)
        self.assertIsNotNone(match)
        self.assertEqual(int(match.group(1).replace("_", "")), TPF)
        self.assertEqual(TPF, 70224 * 2)


class ConvertTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.dir = self.tmp.name

    def tearDown(self):
        self.tmp.cleanup()

    def fixture(self, log_lines, header_lines=None, rom=b"\x00ROM\x01"):
        if header_lines is None:
            header_lines = default_header()
        return Bk2Fixture(self.dir, log_lines, header_lines, rom)

    def run_convert(self, fx, power_off=None, boot="no", model=None):
        return conv.convert(fx.bk2_path, fx.rom_path, boot == "yes", power_off, model)

    def test_buttons_change_only_at_frame_starts(self):
        fx = self.fixture([
            frame(0, 0, 0, 0, 0, 0, 0, 0, 0),
            frame(0, 0, 0, 0, 0, 0, 1, 0, 0),  # A from frame 1
            frame(0, 0, 0, 0, 0, 0, 1, 0, 0),  # held
            frame(0, 0, 0, 0, 0, 0, 0, 0, 0),  # released at frame 3
        ])
        text = self.run_convert(fx)
        self.assertIn("i " + str(TPF) + " 01\n", text)
        self.assertIn("i " + str(3 * TPF) + " 00\n", text)
        self.assertEqual(text.count("\ni "), 2)
        self.assertIn("length " + str(4 * TPF) + "\n", text)

    def test_direction_and_button_bits(self):
        fx = self.fixture([frame(0, 1, 0, 0, 0, 0, 0, 0, 0),
                           frame(0, 0, 1, 0, 0, 0, 0, 0, 0),
                           frame(0, 0, 0, 1, 0, 0, 0, 0, 0),
                           frame(0, 0, 0, 0, 1, 0, 0, 0, 0),
                           frame(0, 0, 0, 0, 0, 1, 0, 0, 0),
                           frame(0, 0, 0, 0, 0, 0, 0, 1, 0),
                           frame(0, 0, 0, 0, 0, 0, 0, 0, 1)])
        text = self.run_convert(fx)
        for tick_frame, value in [(0, "40"), (1, "80"), (2, "20"), (3, "10"),
                                  (4, "02"), (5, "04"), (6, "08")]:
            self.assertIn("i " + str(tick_frame * TPF) + " " + value + "\n", text)

    def test_header_fields(self):
        digest = hashlib.sha256(b"\x00ROM\x01").hexdigest()
        fx = self.fixture([frame(0, 0, 0, 0, 0, 0, 0, 0, 0)],
                          default_header(sha1=hashlib.sha1(b"\x00ROM\x01").hexdigest()))
        text = self.run_convert(fx, boot="yes")
        self.assertTrue(text.startswith("rbm 1\nmodel cgb\nboot_rom yes\nrom_sha256 " + digest +
                                        "\nstart power-on\nlength " + str(TPF) + "\n"))

    def test_gb_platform_is_dmg(self):
        fx = self.fixture([frame(0, 0, 0, 0, 0, 0, 0, 0, 0)], default_header("GB"))
        self.assertIn("model dmg\n", self.run_convert(fx))

    def test_model_override_wins(self):
        fx = self.fixture([frame(0, 0, 0, 0, 0, 0, 0, 0, 0)], default_header("GB"))
        self.assertIn("model cgb\n", self.run_convert(fx, model="cgb"))

    def test_unknown_platform_needs_override(self):
        fx = self.fixture([frame(0, 0, 0, 0, 0, 0, 0, 0, 0)], default_header("SGB"))
        with self.assertRaises(conv.ConvertError):
            self.run_convert(fx)

    def test_sha1_mismatch_is_refused(self):
        fx = self.fixture([frame(0, 0, 0, 0, 0, 0, 0, 0, 0)],
                          default_header(sha1="0" * 40))
        with self.assertRaises(conv.ConvertError):
            self.run_convert(fx)

    def test_savestate_start_is_refused(self):
        fx = self.fixture([frame(0, 0, 0, 0, 0, 0, 0, 0, 0)],
                          default_header() + ["StartsFromSavestate True"])
        with self.assertRaises(conv.ConvertError):
            self.run_convert(fx)

    def test_soft_reset_press_is_refused(self):
        fx = self.fixture([frame(0, 0, 0, 0, 0, 0, 0, 0, 0),
                           "|R|.||.|.|.|.|.|.|.|.|"])
        with self.assertRaises(conv.ConvertError):
            self.run_convert(fx)

    def test_unused_reset_column_is_accepted(self):
        fx = self.fixture([frame(0, 0, 0, 0, 0, 0, 0, 0, 0)])
        self.assertIn("length " + str(TPF) + "\n", self.run_convert(fx))

    def test_power_press_needs_off_ticks(self):
        fx = self.fixture([frame(0, 0, 0, 0, 0, 0, 0, 0, 0),
                           frame(1, 0, 0, 0, 0, 0, 0, 0, 0)])
        with self.assertRaises(conv.ConvertError):
            self.run_convert(fx)

    def test_power_press_emits_off_then_on_once_per_edge(self):
        fx = self.fixture([frame(0, 0, 0, 0, 0, 0, 0, 0, 0),
                           frame(1, 0, 0, 0, 0, 0, 0, 0, 0),
                           frame(1, 0, 0, 0, 0, 0, 0, 0, 0),
                           frame(0, 0, 0, 0, 0, 0, 0, 0, 0),
                           frame(1, 0, 0, 0, 0, 0, 0, 0, 0)])
        text = self.run_convert(fx, power_off=1000)
        self.assertIn("p " + str(TPF) + " 0\np " + str(TPF + 1000) + " 1\n", text)
        self.assertIn("p " + str(4 * TPF) + " 0\np " + str(4 * TPF + 1000) + " 1\n", text)
        self.assertEqual(text.count("p "), 4)

    def test_power_off_must_be_below_a_frame(self):
        fx = self.fixture([frame(1, 0, 0, 0, 0, 0, 0, 0, 0)])
        with self.assertRaises(conv.ConvertError):
            self.run_convert(fx, power_off=TPF)

    def test_power_on_after_last_frame_extends_length(self):
        fx = self.fixture([frame(0, 0, 0, 0, 0, 0, 0, 0, 0),
                           frame(1, 0, 0, 0, 0, 0, 0, 0, 0)])
        text = self.run_convert(fx, power_off=500)
        self.assertIn("length " + str(2 * TPF) + "\n", text)
        last = 2 * TPF - TPF + 500
        self.assertIn("p " + str(TPF + 500) + " 1\n", text)
        self.assertTrue(last < 2 * TPF)

    def test_round_trip_text_is_ascii_and_ordered(self):
        fx = self.fixture([frame(0, 0, 0, 0, 0, 0, 0, 0, 1),
                           frame(0, 0, 0, 0, 0, 0, 0, 0, 0)])
        text = self.run_convert(fx)
        text.encode("ascii")
        ticks = [int(line.split()[1]) for line in text.splitlines()[6:]]
        self.assertEqual(ticks, sorted(ticks))


if __name__ == "__main__":
    unittest.main()
