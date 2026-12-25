"""A speed switch back to normal speed while the PPU's clock is still 0.

The PPU's clock only advances with the LCD on, so a boot ROM that switches speed twice before it
ever enables the LCD reaches the switch with that clock at 0. Gambatte-Speedrun r717
(libgambatte/src/video/ppu.cpp, `PPU::speedChange`) takes one cycle off an unsigned counter
there: it wraps, and nothing reads it until enabling the LCD sets it again. ratboy once aborted
on the subtraction. No program can reach this after a stock boot ROM (which enables the LCD
first) or without one (the post-boot state has the LCD on).
"""
import os
import tempfile
import unittest

from harness import assemble, need_ratboy, regs, rom, run_rom

SWITCH = "ld a,1\nldh ($4d),a\nstop\n"


def boot_rom(code):
    """A CGB boot ROM that runs `code` from 0, then hands over to the cartridge at $0100."""
    image = bytearray(0x900)
    start = assemble("jp $0200", 0)[0]
    image[0:len(start)] = start
    body = assemble("ld sp,$fffe\nld a,$80\nldh ($4c),a\n" + code + "jp $00fc", 0x200)[0]
    image[0x200:0x200 + len(body)] = body
    image[0xFC:0x100] = assemble("ld a,$11\nldh ($50),a", 0xFC)[0]
    return bytes(image)


class SpeedChangeAtPpuTimeZero(unittest.TestCase):
    def setUp(self):
        need_ratboy(self)

    def test_double_and_back_before_the_lcd_is_ever_on(self):
        # The cartridge then enables the LCD and waits for line 144 to show the PPU still runs.
        game = rom("""
          ldh a,($4d)
          ld d,a
          ld a,$91
          ldh ($40),a
        wait: ldh a,($44)
          cp 144
          jr nz,wait
          ld b,b
        hang: jr hang
        """, cgb=0x80)
        with tempfile.TemporaryDirectory(prefix="ratboy_") as tmp:
            boot = os.path.join(tmp, "boot.bin")
            with open(boot, "wb") as f:
                f.write(boot_rom(SWITCH + SWITCH))
            done = run_rom(game, "--model", "cgb", "--boot", boot, "--frames", "10", "--regs")
        self.assertEqual(done.returncode, 0, done.stderr + done.stdout)
        out = regs(done.stdout)
        self.assertEqual(out["A"], 144, done.stdout)
        self.assertEqual(out["D"], 0x7E, done.stdout)


if __name__ == "__main__":
    unittest.main()
