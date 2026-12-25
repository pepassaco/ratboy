"""`Gb::run_frame` returns for any software, through tools/consolecheck.

    CONSOLECHECK  the Rattle tool (default as for timercheck)

Skipped if the tool is not built, and fails instead with RATBOY_REQUIRE_ROMS set.
"""
import os
import subprocess
import unittest

from test_timercheck import tool_command

CAP = 1 << 24  # gb::RUN_FRAME_MAX_CYCLES


def rom(code):
    image = bytearray(0x8000)
    image[0x100:0x104] = bytes([0x00, 0xC3, 0x50, 0x01])  # nop; jp $0150
    image[0x150:0x150 + len(code)] = code
    return bytes(image)


# jr -2
IDLE = rom(bytes([0x18, 0xFE]))
# LCD on, LCD off, again: ld a,$91; ldh ($40),a; xor a; ldh ($40),a; jr -9
TOGGLE = rom(bytes([0x3E, 0x91, 0xE0, 0x40, 0xAF, 0xE0, 0x40, 0x18, 0xF7]))


class RunFrame(unittest.TestCase):
    def setUp(self):
        self.tool = tool_command("consolecheck")
        if not self.tool:
            if os.environ.get("RATBOY_REQUIRE_ROMS"):
                self.fail("consolecheck is not built")
            self.skipTest("consolecheck is not built")

    def run_frame(self, model, image):
        done = subprocess.run(self.tool, input=b"FRM0" + bytes([model]) + image,
                              capture_output=True, timeout=600)
        self.assertEqual(done.returncode, 0, done.stderr[-2000:])
        cycles, frames = done.stdout.split()
        return int(cycles), int(frames)

    def test_ordinary_software_reaches_the_frame_boundary(self):
        for model in (0, 1):
            cycles, frames = self.run_frame(model, IDLE)
            self.assertEqual(frames, 1)
            self.assertLessEqual(cycles, 2 * 17556)

    def test_endless_lcd_toggling_returns(self):
        for model in (0, 1):
            cycles, frames = self.run_frame(model, TOGGLE)
            self.assertEqual((cycles, frames), (CAP, 0))


if __name__ == "__main__":
    unittest.main()
