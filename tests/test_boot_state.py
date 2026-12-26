"""A start without a boot ROM leaves the machine as the real boot ROM does at $0100.

For headers that take every path through the boot ROMs, both machines save their state when the
program counter first reaches $0100, and every field must be the same: CPU registers, system
counter, I/O, VRAM, OAM, HRAM, WRAM, palettes and the PPU's and the sound unit's internal state.

Left out, on purpose:
- the boot ROM's own data, which this repository must not hold: VRAM tile $19 (the registered
  mark, $8190-$819F) and on a CGB the work data the boot ROM leaves in WRAM bank 2
  ($D000-$DCFC, zero without a boot ROM);
- history that nothing reads again (the CPU's operand latches, the VRAM DMA's last opcode, the time
  of the last OAM change, the length of the last LCD-off period);
- host state (the run's counters, the crystal's phase, whether pixels are drawn).

The Game Boy Advance family (`--model agb`) is compared with a run of the CGB boot ROM with the
Game Boy Advance ending (crates/gb/src/power.rt `prepare_boot`).

Needs the boot ROMs (RATBOY_GAMES, default /games) and a test ROM with a logo from RATBOY_ROMS;
with r717's power-on data there (poweron-r717-*.bin) the comparison is made on that too.
"""
import os
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor

from harness import header_checksum, missing, need, need_ratboy, ratboy, rom

GAMES = os.environ.get("RATBOY_GAMES", "/games")
JOBS = int(os.environ.get("RATBOY_JOBS") or min(8, os.cpu_count() or 1))
DISABLED = (1 << 64) - 1


class R:
    def __init__(self, b):
        self.b, self.at, self.out = b, 0, {}

    def n(self, k):
        v = int.from_bytes(self.b[self.at:self.at + k], "little")
        self.at += k
        return v

    def raw(self, k):
        v = self.b[self.at:self.at + k]
        assert len(v) == k
        self.at += k
        return v

    def get(self, prefix, spec):
        for word in spec.split():
            name, size = word.split(":")
            self.out[prefix + name] = self.raw(int(size[1:])) if size[0] == "x" else self.n(int(size))

    def times(self, prefix, names, base):
        for name in names.split():
            v = self.n(8)
            self.out[prefix + name] = v if v in (0, DISABLED) else (v - base) % (1 << 64)


def decode(b):
    r = R(b)
    r.get("head.", "magic:4 version:1 model:1 counter:2 ticks:8 cycles:8 frames:8 vblanks:8 instructions:8 resets:8")
    r.get("cpu.", "a:1 f:1 b:1 c:1 d:1 e:1 h:1 l:1 sp:2 pc:2 ime:1 ime_scheduled:1 halt_bug:1 phase:1 next:4 "
          "opcode:1 cb_opcode:1 step:1 z:1 w:1 irq_latch:1 irq_ack:2 joypad_held:1 idu_addr:3 gambatte_halt:1")
    r.get("gb.", "ie:1 iflag:1 svbk:1 key0:1 ff72:1 ff73:1 ff74:1 ff75:1 rp:1 tick_phase:1 ppu_irq_hold:1 "
          "double_speed:1 speed_armed:1 stop_mode:1 boot_mapped:1 cgb_mode:1 powered:1 blank_lcd:1 "
          "counter_reset_due:1 switch_pause:4 stall:4 lcd_off_dots:4 halt_cycles:4")
    r.get("timer.", "counter:2 tima:1 tma:1 tac:1 reload:1 reload_t:1 irq_sent:1")
    r.get("dma.", "reg:1 pos:1 start_pos:1 running:1 src:1 halted_before:1")
    r.get("hdma.", "src:2 dst:2 ff55:1 request:1 copying:1 bytes_left:2 after_len:2 tail:1 resume:1 fetched:1 "
          "was_halted:1 halt_state:1 halt_snapshot:1 short:1 no_irq:1 halt_opcode:1 prefetched:1 off_active:1")
    r.get("serial.", "sb:1 sc:1 active:1 left:4 cnt:1 fast:1")
    r.get("joypad.", "select:1 buttons:1 lines:1")
    due, irq_time, wram = r.n(8), r.n(8), r.n(4)
    r.get("mem.", "wram:x%d hram:x127 fea0:x96" % wram)
    r.get("ppu.", "chip:1 cgb:1 cgb_dmg:1 cpu_halted:1 oam_dma:1 render:1 r717_pixels:1")
    cc = r.n(8)
    r.out["gb.ppu_irq_due"] = (due - cc) % (1 << 64) if r.out["gb.ppu_irq_hold"] else 0
    r.out["gb.irq_time_age"] = min((cc - irq_time) % (1 << 64), 8)
    r.out["ppu.cc"] = cc
    r.get("ppu.", "accessed_oam_row:1")
    vram = r.n(4)
    r.get("ppu.", "vram:x%d oam:x160 extra_oam:x96 bg_pal:x64 obj_pal:x64 dmg_colors:x24 bg_palette:x64 "
          "sp_palette:x64" % vram)
    r.get("ppu.", "io_lcdc:1 io_stat:1 io_scy:1 io_scx:1 io_lyc:1 io_dma:1 io_bgp:1 io_obp0:1 io_obp1:1 io_wy:1 "
          "io_wx:1 io_vbk:1 io_bcps:1 io_ocps:1 io_opri:1 vram_bank:1 stat_reg:1")
    r.times("ppu.", "ev0 ev1 ev2 ev3 ev4 ev5 ev6 ev7 ev_ly ev_next next_m0_time", cc)
    r.get("ppu.", "ms_lyc:1 ms_stat:1")
    r.times("ppu.", "lyc_time", cc)
    r.get("ppu.", "lyc_src:1 lyc_stat_src:1 lyc_cur:1 lyc_stat_cur:1 ly:1")
    r.times("ppu.", "ly_time", cc)
    r.get("ppu.", "ds:1 state:1")
    r.times("ppu.", "now last_m0_time", cc)
    r.get("ppu.", "cycles:8 tileword:4 ntileword:4 lcdc:1 scy:1 scx:1 wy:1 wy2:1 wx:1 win_draw_state:1 wscx:1 "
          "win_ypos:1 reg0:1 reg1:1 attrib:1 nattrib:1 xpos:1 endx:1 we_master:1")
    r.get("ppu.", "sp_x:x11 sp_oampos:x11 sp_line:x11 sp_attrib:x11 sp_word:x44 next_sprite:1 current_sprite:1 "
          "fb_line:1 oam_buf:x80 oam_lsbuf:x40")
    r.times("ppu.", "oam_lu", cc)
    r.get("ppu.", "oam_last_change:1 large_sprites_src:1 sprite_map:x1440 sprite_num:x144 irq:1")
    r.times("ppu.", "irq_time", cc)
    r.get("ppu.", "hdma_request:1 hblank_edge:1 vblank_edge:1 off_cycles:8")
    ppu_end = r.at
    # The pixel pipeline feeds nothing back; find the APU by its tag, model and length:
    env, length = "cd:4 nr2:1 volume:1", "cd:4 count:2"
    # The sound unit's own model byte: CGB for the Game Boy Advance family (console code 2) too.
    r.at = apu_start(b, ppu_end, min(r.out["head.model"], 1))
    r.get("apu.", "tag:1 cgb:1 agb:1 double_speed:1 lu_odd:1 dot_phase:1 skip:1 cc:2 enabled:1 regs:x48")

    def sub(p, spec):
        r.get("apu." + p, spec)
    for ch in ("ch1.", "ch2."):
        sub(ch, "cd:4 period:2 pos:1 duty:1 high:1")
        sub(ch + "env.", env)
        sub(ch + "len.", length)
        sub(ch, "nr4:1 master:1 reloaded:1")
    sub("sweep.", "cd:4 shadow:2 nr0:1 neg:1")
    sub("ch3.", "dac:1 nr3:1 nr4:1")
    sub("ch3.len.", length)
    sub("ch3.", "cd:4 just_read:1 pos:1 shift:1 buf:1 master:1")
    sub("ch4.env.", env)
    sub("ch4.len.", length)
    sub("ch4.", "nr3:1 reg:2 cd:4 live:1 nr4:1 master:1")
    return r.out


def apu_start(b, at, model):
    # tag 1, cgb = model, agb and three more bools, skip, cc, enabled
    fifo = None
    for i in range(at, len(b) - 100):
        if b[i] == 1 and b[i + 1] == model and b[i + 2] < 2 and b[i + 3] < 2 and b[i + 4] < 2 \
                and b[i + 5] < 2 and b[i + 6] < 4 and b[i + 8] < 0x80 and b[i + 9] == 1:
            if fifo is not None:
                pass
            fifo = i
    assert fifo is not None
    return fifo


HISTORY = ("head.", "ppu.cc", "cpu.opcode", "cpu.cb_opcode", "cpu.z", "gb.tick_phase", "ppu.render",
           "ppu.off_cycles", "ppu.oam_lu", "hdma.fetched")
# A DMG has no palette RAM.
NOT_ON_DMG = ("ppu.bg_pal", "ppu.obj_pal")
# The boot ROM data left out: offsets into VRAM and into WRAM.
VRAM_OUT = range(0x190, 0x1A0)
WRAM_OUT = range(0x2000, 0x2CFD)

# The title sums and fourth letters for which a CGB boot ROM's choice depends on the letter.
LETTERS = [
    (0x0D, 0x45), (0x0D, 0x52), (0x18, 0x49), (0x18, 0x4B), (0x27, 0x42), (0x27, 0x4E),
    (0x28, 0x41), (0x28, 0x46), (0x46, 0x45), (0x46, 0x52), (0x61, 0x41), (0x61, 0x45),
    (0x66, 0x45), (0x66, 0x4C), (0x6A, 0x49), (0x6A, 0x4B), (0xA5, 0x41), (0xA5, 0x52),
    (0xB3, 0x42), (0xB3, 0x52), (0xB3, 0x55), (0xBF, 0x20), (0xBF, 0x43), (0xC6, 0x20),
    (0xC6, 0x41), (0xD3, 0x49), (0xD3, 0x52), (0xF4, 0x20), (0xF4, 0x2D),
]


def title(total, letter=0):
    """Sixteen title bytes (the last the CGB flag, 0) with this sum and fourth letter."""
    t = bytearray(16)
    t[0], t[3] = 0x41, letter
    t[14] = (total - sum(t)) & 0xFF
    return bytes(t)


def differences(real, made, dmg):
    a, b = decode(real), decode(made)
    out = []
    for name in a:
        x, y = a[name], b[name]
        if x == y or name.startswith(HISTORY) or (dmg and name.startswith(NOT_ON_DMG)):
            continue
        if isinstance(x, bytes):
            left_out = {"ppu.vram": VRAM_OUT, "mem.wram": WRAM_OUT}.get(name, range(0))
            at = [i for i in range(len(x)) if x[i] != y[i] and i not in left_out]
            if at:
                out.append("%s at %s: boot ROM %s, without %s" % (
                    name, [hex(i) for i in at[:8]], x[at[0]:at[0] + 8].hex(), y[at[0]:at[0] + 8].hex()))
        else:
            out.append("%s: boot ROM %#x, without %#x" % (name, x, y))
    return out


class BootState(unittest.TestCase):
    def setUp(self):
        need_ratboy(self)

    def logo(self):
        # The logo the boot ROMs check comes from a fetched test ROM, never from this file.
        donor = need(self, "game-boy-test-roms", "mooneye-test-suite", "acceptance", "boot_regs-dmgABC.gb")
        with open(donor, "rb") as f:
            return f.read()[0x104:0x134]

    def image(self, logo, cgb=0, name=b"RATBOY", old=0, new=b"\0\0", checksum_zero=False):
        image = bytearray(rom(title=b""))
        image[0x104:0x134] = logo
        image[0x134:0x134 + len(name)] = name
        if cgb:
            image[0x143] = cgb
        image[0x144:0x146] = new
        image[0x14B] = old
        image[0x14D] = header_checksum(image)
        if checksum_zero:
            image[0x14C] = (image[0x14C] + image[0x14D]) & 0xFF
            image[0x14D] = header_checksum(image)
            assert image[0x14D] == 0
        return bytes(image)

    def one(self, model, image, poweron):
        # The Game Boy Advance family runs the CGB boot ROM image (and the CGB's power-on data).
        files = "cgb" if model == "agb" else model
        boot = os.path.join(GAMES, files + "_boot.bin")
        data = os.path.join(GAMES, "poweron-r717-%s.bin" % files)
        args = ["--poweron", data] if poweron else []
        with tempfile.TemporaryDirectory(prefix="ratboy_") as tmp:
            path = os.path.join(tmp, "t.gb")
            with open(path, "wb") as f:
                f.write(image)
            states = []
            for extra in (["--boot", boot], []):
                state = os.path.join(tmp, "s.st")
                done = ratboy("run", path, "--model", model, *extra, *args, "--until-pc", "100",
                              "--frames", "2000", "--headless", "--save-state", state)
                if done.returncode != 0:
                    return ["ratboy failed: " + done.stderr]
                with open(state, "rb") as f:
                    states.append(f.read())
        return differences(states[0], states[1], model == "dmg")

    def check(self, model, cases):
        """`cases`: name -> header arguments."""
        files = "cgb" if model == "agb" else model
        if not os.path.exists(os.path.join(GAMES, files + "_boot.bin")):
            missing(self, "no %s_boot.bin in %s" % (files, GAMES))
        logo = self.logo()
        images = {name: self.image(logo, **kw) for name, kw in cases.items()}
        jobs = [(name, False) for name in images]
        if os.path.exists(os.path.join(GAMES, "poweron-r717-%s.bin" % files)):
            jobs += [(name, True) for name in list(images)[:12]]
        with ThreadPoolExecutor(JOBS) as pool:
            found = pool.map(lambda job: (job, self.one(model, images[job[0]], job[1])), jobs)
            wrong = {job: diff for job, diff in found if diff}
        self.assertEqual(wrong, {}, "%d of %d cases differ" % (len(wrong), len(jobs)))

    PATHS = {
        "plain": {}, "licensee 01": dict(old=1), "new licensee 01": dict(old=0x33, new=b"01"),
        "new licensee 02": dict(old=0x33, new=b"02"), "new licensee none": dict(old=0x33),
        "licensee 02": dict(old=2), "checksum zero": dict(checksum_zero=True),
        "logo map": dict(old=1, name=title(0x43)), "logo map 58": dict(old=1, name=title(0x58)),
    }

    def test_dmg(self):
        self.check("dmg", self.PATHS)

    def test_cgb_cartridges(self):
        cases = {"%02x %s" % (flag, name): dict(kw, cgb=flag)
                 for flag in (0x80, 0xC0) for name, kw in self.PATHS.items() if "map" not in name}
        cases.update({"flag %02x" % flag: dict(cgb=flag) for flag in (0x84, 0x88)})
        self.check("cgb", cases)

    def test_dmg_cartridges_on_cgb(self):
        self.check("cgb", self.PATHS)

    def test_every_title_sum(self):
        self.check("cgb", {"sum %02x" % s: dict(old=1, name=title(s)) for s in range(256)})

    def test_agb_cgb_cartridges(self):
        cases = {"%02x %s" % (flag, name): dict(kw, cgb=flag)
                 for flag in (0x80, 0xC0) for name, kw in self.PATHS.items() if "map" not in name}
        self.check("agb", cases)

    def test_agb_dmg_cartridges(self):
        self.check("agb", self.PATHS)

    def test_agb_every_title_sum(self):
        # Every B the `inc b` can start from, so every Z and H result of it.
        self.check("agb", {"sum %02x" % s: dict(old=1, name=title(s)) for s in range(256)})

    def test_every_fourth_letter_row(self):
        cases = {"sum %02x letter %02x" % r: dict(old=1, name=title(*r)) for r in LETTERS}
        cases.update({"new %02x %02x" % r: dict(old=0x33, new=b"01", name=title(*r)) for r in LETTERS[::5]})
        self.check("cgb", cases)


if __name__ == "__main__":
    unittest.main()
