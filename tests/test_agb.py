"""The Game Boy Advance family (`--model agb`: Game Boy Advance, Game Boy Advance SP, Game Boy
Player running Game Boy software): the boot hand-over.

Sources (docs/semantics-power.md "Game Boy Advance family"):
    gb-bootroms https://codeberg.org/ISSOtm/gb-bootroms src/cgb.asm (the agb variant ends with
        `inc b` and reaches $0100 one M-cycle later than the CGB)
    Pan Docs https://gbdev.io/pandocs/Power_Up_Sequence.html (CPU registers, AGB columns)
    TCAGBD section 5.1 (system counter at $0100: AGB/AGS $1EA4 for a CGB game, $2680 for a DMG
        game, against the CGB's $1EA0 and $267C)
    mooneye misc/boot_regs-A, misc/boot_div-A (pass: AGB, AGS)

Runs without a boot ROM, except the synthetic boot ROM tests, which build their own image.
"""
import os
import tempfile
import unittest

from harness import assemble, need_ratboy, ratboy, regs, rom, run_rom
from test_boot_state import decode


def patched(image, at, data):
    image = bytearray(image)
    image[at:at + len(data)] = data
    return bytes(image)


def with_header(image, old=0x00, title_sum=None):
    """`image` with old licensee code `old` and, if given, a title whose bytes sum to
    `title_sum` (the CGB flag byte $0143 kept), header checksum fixed."""
    image = bytearray(image)
    image[0x14B] = old
    if title_sum is not None:
        rest = sum(image[0x134:0x144]) - image[0x142]
        image[0x142] = (title_sum - rest) & 0xFF
        assert sum(image[0x134:0x144]) & 0xFF == title_sum
    x = 0
    for b in image[0x134:0x14D]:
        x = (x - b - 1) & 0xFF
    image[0x14D] = x
    return bytes(image)


class Agb(unittest.TestCase):
    def setUp(self):
        need_ratboy(self)

    def start(self, image, model, *extra):
        """The registers at $0100."""
        res = run_rom(image, "--model", model, *extra, "--until-pc", "100", "--frames", "600",
                      "--regs", "--headless")
        self.assertEqual(res.returncode, 0, res.stderr)
        return regs(res.stdout)

    def state(self, image, model, *extra):
        with tempfile.TemporaryDirectory(prefix="ratboy_") as tmp:
            path = os.path.join(tmp, "t.gb")
            state = os.path.join(tmp, "s.st")
            with open(path, "wb") as f:
                f.write(image)
            res = ratboy("run", path, "--model", model, *extra, "--until-pc", "100", "--frames", "600",
                         "--headless", "--save-state", state)
            self.assertEqual(res.returncode, 0, res.stderr)
            with open(state, "rb") as f:
                return decode(f.read())

    # Pan Docs "Power Up Sequence": CGB cartridge on an AGB: A=$11 F=$00 B=$01 C=$00 DE=$FF56
    # HL=$000D SP=$FFFE.
    def test_registers_cgb_cartridge(self):
        r = self.start(rom(cgb=0x80), "agb")
        self.assertEqual((r["A"], r["F"], r["B"], r["C"], r["D"], r["E"], r["H"], r["L"], r["SP"]),
                         (0x11, 0x00, 0x01, 0x00, 0xFF, 0x56, 0x00, 0x0D, 0xFFFE))

    # mooneye misc/boot_regs-A: a DMG cartridge (licensee not Nintendo's): A=$11 F=$00 B=$01
    # C=$00 D=$00 E=$08 H=$00 L=$7C SP=$FFFE. On a CGB the same header gives F=$80 B=$00.
    def test_registers_dmg_cartridge(self):
        image = rom()
        r = self.start(image, "agb")
        self.assertEqual((r["A"], r["F"], r["B"], r["C"], r["D"], r["E"], r["H"], r["L"], r["SP"]),
                         (0x11, 0x00, 0x01, 0x00, 0x00, 0x08, 0x00, 0x7C, 0xFFFE))
        c = self.start(image, "cgb")
        self.assertEqual((c["F"], c["B"]), (0x80, 0x00))

    # gb-bootroms src/cgb.asm (agb): the boot ROM's last instruction before the hand-over is
    # `inc b`, so with a DMG cartridge of Nintendo's licensee code (B = the title sum on a CGB) the
    # flags are those of `inc b` from that sum: Z when it wraps to 0, H when the low nibble was $F,
    # N and C clear (Pan Docs: "F: result of inc b"). HL follows the CGB's choice for the sum.
    def test_inc_b_flags(self):
        for total, b, f, hl in ((0x0F, 0x10, 0x20, 0x007C), (0xFF, 0x00, 0xA0, 0x007C),
                                (0x10, 0x11, 0x00, 0x007C), (0x43, 0x44, 0x00, 0x991A),
                                (0x58, 0x59, 0x00, 0x991A), (0x7F, 0x80, 0x20, 0x007C)):
            image = with_header(rom(), old=0x01, title_sum=total)
            r = self.start(image, "agb")
            self.assertEqual((r["B"], r["F"], (r["H"] << 8) | r["L"]), (b, f, hl), "title sum %02x" % total)
            c = self.start(image, "cgb")
            self.assertEqual((c["B"], c["F"]), (total, 0x80), "title sum %02x on a CGB" % total)

    # TCAGBD 5.1: the system counter at $0100 is $1EA4 (CGB game) or $2680 (DMG game) on AGB and
    # AGS, $1EA0 / $267C on a CGB (headers without a licensee path of their own).
    def test_system_counter(self):
        for image, cgb, agb in ((rom(cgb=0x80), 0x1EA0, 0x1EA4), (rom(), 0x267C, 0x2680)):
            self.assertEqual(self.state(image, "cgb")["timer.counter"], cgb)
            self.assertEqual(self.state(image, "agb")["timer.counter"], agb)

    # The AGB boot ROM's last `call` is one byte earlier than the CGB's: the return address's low
    # byte left on the boot stack at $FFFC is $F8, not $F9.
    def test_stack_byte(self):
        for cgb_flag in (0x80, 0x00):
            image = rom(cgb=cgb_flag)
            self.assertEqual(self.state(image, "agb")["mem.hram"][0x7C], 0xF8)
            self.assertEqual(self.state(image, "cgb")["mem.hram"][0x7C], 0xF9)

    def test_dmg_and_cgb_unchanged_by_the_option(self):
        """`--model cgb` and `--model dmg` are the CGB-C and DMG-B as before."""
        image = rom()
        r = self.start(image, "dmg")
        self.assertEqual((r["A"], r["F"], r["B"]), (0x01, 0xB0, 0x00))

    # --- synthetic boot ROMs: what the CGB-to-AGB edit does to a boot ROM image ---------------

    @staticmethod
    def boot_image(tail, size=0x900):
        """A boot ROM image: `ld sp,$fffe; ld b,$41`, the sound unit on (as a real boot ROM leaves
        it; tests/test_boot_state.py finds its state by that), `jp $00f2`, then `tail` at $00F2 (to $00FF),
        and a `ret` at $0300 for its `call`. `size` $800 leaves out the $100-$1FF gap."""
        image = bytearray(size)
        head = assemble("ld sp,$fffe\nld a,$80\nldh ($26),a\nld b,$41\njp $00f2", 0)[0]
        image[0:len(head)] = head
        code = assemble(tail, 0xF2)[0]
        assert len(code) == 14
        image[0xF2:0x100] = code
        at = 0x300 if size == 0x900 else 0x200
        image[at] = 0xC9
        return bytes(image)

    CGB_TAIL = "jr $00f6\nnop\nnop\ncall $0300\nxor a\nldh ($70),a\nld a,$11\nldh ($50),a"
    # An image that already ends the Game Boy Advance way (three nops, `inc b`) runs unchanged.
    AGB_TAIL = "nop\nnop\nnop\ncall $0300\nxor a\nldh ($70),a\ninc b\nld a,$11\nldh ($50),a"

    def boot_run(self, model, boot):
        with tempfile.TemporaryDirectory(prefix="ratboy_") as tmp:
            path = os.path.join(tmp, "boot.bin")
            with open(path, "wb") as f:
                f.write(boot)
            r = self.start(rom(cgb=0x80), model, "--boot", path)
            s = self.state(rom(cgb=0x80), model, "--boot", path)
        return r["B"], s["timer.counter"], s["mem.hram"][0x7C:0x7E]

    def test_cgb_boot_rom_gets_the_agb_ending(self):
        for size in (0x900, 0x800):
            boot = self.boot_image(self.CGB_TAIL, size)
            b_cgb, counter_cgb, stack_cgb = self.boot_run("cgb", boot)
            b_agb, counter_agb, stack_agb = self.boot_run("agb", boot)
            self.assertEqual((b_cgb, b_agb), (0x41, 0x42))
            self.assertEqual((counter_agb - counter_cgb) & 0xFFFF, 4)
            # The call's return address: $00F9 on a CGB, $00F8 after the edit.
            self.assertEqual(stack_cgb, bytes([0xF9, 0x00]))
            self.assertEqual(stack_agb, bytes([0xF8, 0x00]))

    def test_other_boot_rom_runs_unchanged(self):
        boot = self.boot_image(self.AGB_TAIL)
        self.assertEqual(self.boot_run("cgb", boot), self.boot_run("agb", boot))
        self.assertEqual(self.boot_run("agb", boot)[0], 0x42)

    # --- the console in the command line, movies and save states -------------------------------

    def test_bad_model(self):
        res = run_rom(rom(), "--model", "gba", "--frames", "1")
        self.assertNotEqual(res.returncode, 0)
        self.assertIn("dmg, cgb or agb", res.stderr)

    def test_movie_header(self):
        import hashlib
        image = rom("hang: jr hang", cgb=0x80)
        with tempfile.TemporaryDirectory(prefix="ratboy_") as tmp:
            movie = os.path.join(tmp, "m.rbm")
            for model, ok in (("agb", True), ("gba", False)):
                with open(movie, "w", newline="\n") as f:
                    f.write("rbm 1\nmodel %s\nboot_rom no\nrom_sha256 %s\nstart power-on\nlength 200000\n"
                            % (model, hashlib.sha256(image).hexdigest()))
                res = run_rom(image, "--model", "agb", "--movie", movie, "--regs")
                self.assertEqual(res.returncode == 0, ok, res.stderr)

    def test_save_state_records_the_console(self):
        image = rom("hang: jr hang", cgb=0x80)
        with tempfile.TemporaryDirectory(prefix="ratboy_") as tmp:
            path = os.path.join(tmp, "t.gb")
            with open(path, "wb") as f:
                f.write(image)
            states = {}
            for model in ("cgb", "agb"):
                states[model] = os.path.join(tmp, model + ".st")
                res = ratboy("run", path, "--model", model, "--frames", "3", "--headless",
                             "--save-state", states[model])
                self.assertEqual(res.returncode, 0, res.stderr)
            for model in ("cgb", "agb"):
                for source in ("cgb", "agb"):
                    res = ratboy("run", path, "--model", model, "--frames", "4", "--headless",
                                 "--load-state", states[source], "--regs")
                    self.assertEqual(res.returncode == 0, model == source, (model, source, res.stderr))
            with open(states["agb"], "rb") as f:
                self.assertEqual(decode(f.read())["head.model"], 2)
            with open(states["cgb"], "rb") as f:
                self.assertEqual(decode(f.read())["head.model"], 1)

    def test_save_state_version(self):
        """State format version 2 (docs/interfaces.md): every console round-trips; a version 1
        state (the layout before the console code 2 and the sound unit's `agb` byte) is refused."""
        with tempfile.TemporaryDirectory(prefix="ratboy_") as tmp:
            for model, flag in (("dmg", 0x00), ("cgb", 0x80), ("agb", 0x80)):
                path = os.path.join(tmp, model + ".gb")
                with open(path, "wb") as f:
                    f.write(rom("hang: jr hang", cgb=flag))
                first, again = os.path.join(tmp, "a.st"), os.path.join(tmp, "b.st")
                res = ratboy("run", path, "--model", model, "--frames", "3", "--headless", "--save-state", first)
                self.assertEqual(res.returncode, 0, res.stderr)
                res = ratboy("run", path, "--model", model, "--frames", "3", "--headless", "--load-state", first,
                             "--save-state", again)
                self.assertEqual(res.returncode, 0, res.stderr)
                with open(first, "rb") as f:
                    a = f.read()
                with open(again, "rb") as f:
                    b = f.read()
                self.assertEqual((a[:4], a[4]), (b"RBST", 2))
                self.assertEqual(a, b, model)
                old = os.path.join(tmp, "v1.st")
                with open(old, "wb") as f:
                    f.write(a[:4] + bytes([1]) + a[5:])
                res = ratboy("run", path, "--model", model, "--frames", "3", "--headless", "--load-state", old)
                self.assertNotEqual(res.returncode, 0)
                self.assertIn("state version 1", res.stderr)


if __name__ == "__main__":
    unittest.main()
