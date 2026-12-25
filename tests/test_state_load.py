"""Loading a save state must reject values that no real run holds."""
import os
import tempfile
import unittest

from harness import need_ratboy, ratboy, rom


def ppu_starts(state):
    """Candidate offsets of the display unit's section: chip code, five flags (chip-dependent, then
    the render switch), the never-set `r717_pixels` flag, the clock (8 bytes), one byte, then the
    VRAM size. Other sections can look alike, so there may be more than one."""
    for size in (b"\x00\x20\x00\x00", b"\x00\x40\x00\x00"):
        at = state.find(size)
        while at >= 0:
            head = state[at - 16:at - 9]
            if at >= 16 and head[0] <= 3 and all(b <= 1 for b in head[1:]) and head[6] == 0:
                yield at - 16
            at = state.find(size, at + 1)


def said(run):
    return str(run.stdout) + str(run.stderr)


class StateLoadTests(unittest.TestCase):
    def test_r717_pixels_flag_is_rejected(self):
        need_ratboy(self)
        with tempfile.TemporaryDirectory() as tmp:
            game = os.path.join(tmp, "t.gb")
            with open(game, "wb") as f:
                f.write(rom("loop: jr loop"))
            good = os.path.join(tmp, "good.st")
            ratboy("run", game, "--frames", "2", "--headless", "--save-state", good)
            with open(good, "rb") as f:
                state = bytearray(f.read())
            bad = os.path.join(tmp, "bad.st")

            def load_with(offset, value):
                changed = bytearray(state)
                changed[offset] = value
                with open(bad, "wb") as f:
                    f.write(changed)
                return ratboy("run", game, "--frames", "1", "--headless", "--load-state", bad)

            # The display unit's flag is the one where 2 (no boolean) fails its section.
            flags = [s + 6 for s in ppu_starts(state)]
            flags = [i for i in flags if "Section(1)" in said(load_with(i, 2))]
            self.assertEqual(len(flags), 1, "display unit section not found")
            flag = flags[0]
            ok = ratboy("run", game, "--frames", "1", "--headless", "--load-state", good)
            self.assertEqual(ok.returncode, 0, ok.stdout)
            refused = load_with(flag, 1)
            self.assertNotEqual(refused.returncode, 0)
            self.assertIn("cannot load state", str(refused.stdout) + str(refused.stderr))
            self.assertIn("Section(1)", str(refused.stdout) + str(refused.stderr))

    def test_corrupted_times_are_rejected(self):
        """A clock or event time far from the others would make the catch-up after loading run
        almost for ever: the load must refuse it, at once."""
        need_ratboy(self)
        with tempfile.TemporaryDirectory() as tmp:
            game = os.path.join(tmp, "t.gb")
            with open(game, "wb") as f:
                f.write(rom("loop: jr loop"))
            good = os.path.join(tmp, "good.st")
            ratboy("run", game, "--frames", "2", "--headless", "--save-state", good)
            with open(good, "rb") as f:
                state = bytearray(f.read())
            bad = os.path.join(tmp, "bad.st")

            def load_with(offset, value):
                changed = bytearray(state)
                changed[offset] = value
                with open(bad, "wb") as f:
                    f.write(changed)
                return ratboy("run", game, "--frames", "3", "--headless", "--load-state", bad,
                              timeout=60)

            starts = [s for s in ppu_starts(state)
                      if b"Section(1)" in said(load_with(s + 6, 2)).encode()]
            self.assertEqual(len(starts), 1, "display unit section not found")
            start = starts[0]
            clock = int.from_bytes(state[start + 7:start + 15], "little")
            def word(offset):
                return int.from_bytes(state[offset:offset + 8], "little")

            # ev[0..7], ev_ly, ev_next follow the display memories. Find them by their values: the
            # VBlank event (ev[2]) within two frames ahead, both LY times within a line.
            found = [at for at in range(start + 20, len(state) - 80)
                     if 0 < word(at + 64) - clock <= 912 and 0 < word(at + 72) - clock <= 912
                     and 0 < word(at + 16) - clock <= 140448 and word(at + 64) == word(at + 72)]
            self.assertTrue(found, "event times not found")
            events = found[0]

            corrupt = [start + 7 + 3, start + 7 + 5, start + 7 + 7]  # the clock
            corrupt += [events + 8 * i + 5 for i in range(10)]
            for offset in corrupt:
                value = state[offset] ^ 0x7F
                refused = load_with(offset, value)
                self.assertNotEqual(refused.returncode, 0, offset - start)
                self.assertIn("Section(1)", said(refused), offset - start)


if __name__ == "__main__":
    unittest.main()
