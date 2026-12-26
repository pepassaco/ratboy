"""Loading a save state must reject values that no real run holds: malformed values (`Section`)
and well-formed ones no console reaches from power-on (`Unreachable`)."""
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

    def _states(self, tmp):
        game = os.path.join(tmp, "t.gb")
        with open(game, "wb") as f:
            f.write(rom("loop: jr loop"))
        good = os.path.join(tmp, "good.st")
        ratboy("run", game, "--frames", "2", "--headless", "--save-state", good)
        with open(good, "rb") as f:
            state = bytearray(f.read())
        return game, good, state

    def _load_changed(self, tmp, game, changed):
        bad = os.path.join(tmp, "bad.st")
        with open(bad, "wb") as f:
            f.write(changed)
        return ratboy("run", game, "--frames", "3", "--headless", "--load-state", bad, timeout=60)

    def test_unreachable_console_is_rejected(self):
        """Well-formed values no run from power-on holds fail the reachable-state check
        (crates/gb/src/reach.rt): the state is refused with `Unreachable(0)`."""
        need_ratboy(self)
        with tempfile.TemporaryDirectory() as tmp:
            game, good, state = self._states(tmp)
            ok = ratboy("run", game, "--frames", "3", "--headless", "--load-state", good)
            self.assertEqual(ok.returncode, 0, said(ok))
            # Header: magic, version, console, power-on counter (8 bytes), six u64 counters; then
            # the CPU: 8 registers, SP, PC, three flags, the phase, the next access (4 bytes), six
            # latches, then the pending interrupt acknowledgement (tag, value) at offset 82.
            ack = bytearray(state)
            ack[82] = 1
            refused = self._load_changed(tmp, game, ack)
            self.assertNotEqual(refused.returncode, 0)
            self.assertIn("Unreachable(0)", said(refused))
            # More than 2^58 ticks: past the theorems' bound.
            late = bytearray(state)
            late[8:16] = (1 << 60).to_bytes(8, "little")
            refused = self._load_changed(tmp, game, late)
            self.assertNotEqual(refused.returncode, 0)
            self.assertIn("Unreachable(0)", said(refused))
            # HALT with the pins reading: a halted CPU has idle pins.
            halted = bytearray(state)
            halted[71] = 3
            halted[72] = 0
            refused = self._load_changed(tmp, game, halted)
            self.assertNotEqual(refused.returncode, 0)
            self.assertIn("Unreachable(0)", said(refused))

    def test_unreachable_display_unit_is_rejected(self):
        """A stale event cache (`ev_next` not the earliest event) passes the safety checks but no
        display unit a console reaches has it: `Unreachable(1)`."""
        need_ratboy(self)
        with tempfile.TemporaryDirectory() as tmp:
            game, good, state = self._states(tmp)
            starts = [s for s in ppu_starts(state)
                      if b"Section(1)" in said(self._load_changed(tmp, game, state[:s + 6] + b"\x02" + state[s + 7:])).encode()]
            self.assertEqual(len(starts), 1, "display unit section not found")
            start = starts[0]
            clock = int.from_bytes(state[start + 7:start + 15], "little")

            def word(offset):
                return int.from_bytes(state[offset:offset + 8], "little")

            found = [at for at in range(start + 20, len(state) - 80)
                     if 0 < word(at + 64) - clock <= 912 and 0 < word(at + 72) - clock <= 912
                     and 0 < word(at + 16) - clock <= 140448 and word(at + 64) == word(at + 72)]
            self.assertTrue(found, "event times not found")
            ev_next = found[0] + 72
            stale = bytearray(state)
            stale[ev_next:ev_next + 8] = (word(ev_next) + 1).to_bytes(8, "little")
            refused = self._load_changed(tmp, game, stale)
            self.assertNotEqual(refused.returncode, 0)
            self.assertIn("Unreachable(1)", said(refused))

    def test_loaded_run_continues_the_run(self):
        """A genuine state loads, and the run from it ends where the uninterrupted run ends."""
        need_ratboy(self)
        with tempfile.TemporaryDirectory() as tmp:
            game, good, state = self._states(tmp)
            whole = ratboy("run", game, "--frames", "5", "--hash", "--peek", "ff44")
            resumed = ratboy("run", game, "--frames", "5", "--hash", "--peek", "ff44", "--load-state", good)
            self.assertEqual(whole.returncode, 0, said(whole))
            self.assertEqual(resumed.returncode, 0, said(resumed))
            self.assertEqual(str(whole.stdout), str(resumed.stdout))


if __name__ == "__main__":
    unittest.main()
