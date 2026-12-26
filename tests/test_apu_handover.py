"""The sound unit at $0100 without a boot ROM is the one the real boot ROM leaves.

Both machines save their state when the program counter first reaches $0100; the sound unit's
section (crates/apu/src/state.rt) must be the same bytes, on a DMG and on a CGB.

Needs the boot ROMs (RATBOY_GAMES, default /games: dmg_boot.bin, cgb_boot.bin) and a test ROM
with a logo from RATBOY_ROMS; they cannot be in the repository.
"""
import os
import tempfile
import unittest

from harness import missing, need, need_ratboy, ratboy

GAMES = os.environ.get("RATBOY_GAMES", "/games")
# A cartridge for each console (the CGB one is flagged CGB: a DMG cartridge's boot takes longer).
ROMS = {
    "dmg": ("game-boy-test-roms", "blargg", "dmg_sound", "rom_singles", "01-registers.gb"),
    "cgb": ("game-boy-test-roms", "blargg", "cgb_sound", "rom_singles", "01-registers.gb"),
}
# Bytes of `Apu::save_state`: tag, the unit's fields, 48 registers, the four channels.
HEAD = 1 + 5 + 1 + 2 + 1                  # bytes before the registers
SIZE = HEAD + 48 + 2 * 24 + 8 + 18 + 24


def clock(state):
    """`cc` of the sound section at the start of `state`."""
    return state[7] | state[8] << 8


class Handover(unittest.TestCase):
    def setUp(self):
        need_ratboy(self)

    def state(self, rom, model, *boot):
        with tempfile.TemporaryDirectory(prefix="ratboy_") as tmp:
            path = os.path.join(tmp, "s.st")
            done = ratboy("run", rom, "--model", model, *boot, "--until-pc", "100",
                          "--frames", "1000", "--headless", "--save-state", path)
            self.assertEqual(done.returncode, 0, done.stderr)
            with open(path, "rb") as f:
                return f.read()

    def check(self, model):
        boot = os.path.join(GAMES, model + "_boot.bin")
        if not os.path.isfile(boot):
            missing(self, "no " + boot)
        rom = need(self, *ROMS[model])
        real = self.state(rom, model, "--boot", boot)
        made = self.state(rom, model)
        # The sound section is found by its registers, which both states hold.
        regs = bytes.fromhex("0080f3c187")
        at = real.find(regs) - HEAD
        self.assertGreaterEqual(at, 0)
        self.assertEqual(real[at], 1)
        self.assertEqual(made[made.find(regs) - HEAD:][:SIZE].hex(), real[at:][:SIZE].hex())
        self.assertNotEqual(clock(real[at:]), 0)

    def test_dmg(self):
        self.check("dmg")

    def test_cgb(self):
        self.check("cgb")


if __name__ == "__main__":
    unittest.main()
