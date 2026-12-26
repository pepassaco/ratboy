# Cross-crate interfaces (binding)

Written by `gb-core` (the console's integrator). Every call that `crates/gb` makes into another
crate is listed here with its exact Rattle signature. Implement these names and types exactly; if
one cannot work, write the change you need at the end of this file under "Requests" (with your
crate name) rather than silently renaming. All crates: `#![dialect(Rust)]`,
`#![targets("x86_64-linux")]` on the root, no IO, plain data, `#[derive(Clone, PartialEq, Eq, Debug)]`
(plus `Copy` where every field is `Copy`) on every state type so that `Gb` can derive the same.

Crate names (Bazel `rattle_library` names and `use` paths): `cpu`, `ppu`, `apu`, `cart`, `movie`,
`gb`. Each crate's root is `crates/<name>/src/lib.rt` with `crates/<name>/BUILD.bazel`
(`rattle_library(name = "<name>", deps = ["@rattle//library/std"], visibility = ["//visibility:public"])`,
as in ratnes). `gb` depends on all of `cpu ppu apu cart`; `src/` on all six.

## Time and the tick order (who calls what, when)

- The tick is 1/2^23 s. A PPU dot is 2 ticks. A CPU M-cycle is 8 ticks (normal speed) or 4 ticks
  (CGB double speed). One `Gb::cycle` is one CPU M-cycle.
- Inside one M-cycle the console does, in this order (`crates/gb/src/clock.rt` is the authority;
  r717's `READ`/`WRITE`: access at `cycleCounter`, then 4 T-cycles):
  1. joypad lines, STOP wake, HBlank-DMA bookkeeping around HALT;
  2. the OAM DMA step;
  3. the CPU's access (`cpu.pins()`) — reads sample now, writes land now (the PPU applies r717's
     register offsets itself);
  4. `irq = IE & IF & 0x1F` sampled right after the access, `cpu.clock(data, irq)`, `cpu.ack()`
     (r717 `ackIrq`: serial/timer requests due within 3+CGB / 2+CGB T-cycles and the PPU via
     `sync_ahead(2)` are latched, then the bit clears), STOP's outcome;
  5. the M-cycle's 4 T-cycles: system counter (timer, serial, APU frame sequencer edges), and on
     every 2nd tick of absolute time `ppu.dot(&mut video)` (IF bits, HDMA request, frame
     boundary) and `apu.tick()`; `cart.tick()` every 256 ticks.
  So at the start of a `cycle`, `counters.ticks` is the time of that M-cycle's access (r717's
  `cycleCounter`). An HDMA/GDMA request is served at an opcode fetch: byte windows (2 T per byte,
  4 at double speed), one empty M-cycle, then a zero-length step where the CPU completes the fetch.
- At double speed the PPU, APU and RTC see the same real-time clock (a dot is still 2 ticks); only
  the CPU, the system counter (timer/DIV/serial) and OAM DMA run twice as fast.

## `cpu` crate

```rust
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Access { Read(u16), Write(u16, u8), Idle }

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Irq { pub pending: u8 }          // IE & IF & 0x1F as the console sampled it this M-cycle

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Regs {
    pub a: u8, pub f: u8, pub b: u8, pub c: u8, pub d: u8, pub e: u8, pub h: u8, pub l: u8,
    pub sp: u16, pub pc: u16, pub ime: bool,
}

impl Cpu {
    pub fn power_on() -> Cpu;                 // all registers 0, PC = 0x0000, IME off, about to fetch
    pub fn with_regs(regs: Regs) -> Cpu;      // post-boot hand-off: about to fetch the opcode at regs.pc
    pub fn regs(&self) -> Regs;               // for traces
    pub fn pins(&self) -> Access;             // pure: the access of the current M-cycle
    pub fn clock(&mut self, data: u8, irq: Irq);
    pub fn ack(&mut self) -> Option<u8>;      // IF bit mask (one bit) the dispatch just acknowledged; returns
                                              // Some at most once per dispatch, then None
    pub fn halted(&self) -> bool;
    pub fn stopped(&self) -> bool;            // executed STOP and waiting; pins() is Idle while stopped
    pub fn leave_stop(&mut self);             // the console ends STOP mode / the speed switch pause
    pub fn at_fetch(&self) -> bool;           // the next pins() is an opcode fetch (instruction boundary)
    pub fn oam_bug_addr(&self) -> Option<u16>;// the address the IDU drives this M-cycle when it is an
                                              // inc/dec of a 16-bit register (for the DMG OAM bug);
                                              // None is acceptable until implemented
    pub fn locked(&self) -> bool;             // illegal opcode lock-up
}
```

Semantics the console relies on:
- `irq.pending` given with the M-cycle in which the CPU decides (the last M-cycle of an instruction,
  i.e. the one after which `at_fetch()` would be true) chooses between fetching and dispatching.
  The vector choice inside the dispatch uses the `irq` passed with the M-cycle that pushes PCH
  (ie_push: a push that writes IE at $FFFF changes it; with nothing left the CPU jumps to $0000 and
  `ack()` gives `Some(0)` or `None`).
- HALT exits when `irq.pending != 0` (whatever IME), with the HALT bug as the hardware has it.
- STOP (0x10): the CPU consumes it as the hardware does (2 bytes), then reports `stopped()`. The
  console decides between the CGB speed switch and STOP mode, resets DIV, and calls `leave_stop()`.
- The CPU never sees memory, KEY1, DIV or the joypad.

## `ppu` crate

```rust
pub struct Video {
    pub frame: Vec<u16>,   // 160*144 entries, row-major. CGB: the BGR555 colour as stored in palette RAM;
                           // DMG: the shade 0..=3 after BGP/OBPx. Entries are overwritten as pixels come out.
    pub pixels: u64,       // pixels emitted since `new` (host-facing)
}
impl Video { pub fn new() -> Video; }

impl Ppu {
    pub fn power_on(cgb: bool) -> Ppu;        // LCD off, VRAM/OAM zero (the console fills them from PowerOn)
    pub fn post_boot(cgb: bool, compat: bool, ly: u8, dot: u16) -> Ppu;
        // the state the boot ROM leaves (LCDC=$91, BGP=$FC, STAT, ...) with LCD on at line `ly`,
        // `dot` dots into it; the console takes ly/dot from docs/semantics-power.md
    pub fn dot(&mut self, video: &mut Video); // one dot (2 ticks)
    pub fn read(&self, addr: u16) -> u8;      // $8000-$9FFF, $FE00-$FE9F, $FF40-$FF4B, $FF4F, $FF68-$FF6C,
                                              // with VRAM/OAM blocking (0xFF when blocked); unused bits read 1
    pub fn write(&mut self, addr: u16, v: u8);// same ranges, with blocking
    pub fn irq_lines(&mut self) -> u8;        // IF bits (bit 0 VBlank, bit 1 STAT) requested since last call; clears them
    pub fn hblank_started(&self) -> bool;     // the last dot() entered mode 0 on a line 0..=143 with the LCD on
    pub fn vblank_started(&self) -> bool;     // the last dot() entered line 144 (mode 1) with the LCD on
    pub fn lcd_on(&self) -> bool;
    pub fn dma_write(&mut self, index: u8, v: u8);     // OAM DMA writes OAM[index], ignoring blocking
    pub fn set_oam_dma(&mut self, active: bool);       // OAM DMA owns OAM (mode-2 scan sees 0xFF)
    pub fn vram_dma_write(&mut self, offset: u16, v: u8); // HDMA/GDMA: VRAM[bank VBK][offset & 0x1FF0..]
                                                       // offset is 0..=0x1FFF; blocking: UNPINNED (none)
    pub fn set_compat(&mut self, on: bool);   // CGB in DMG compatibility mode (KEY0 bit 2 latched at FF50)
    pub fn oam_bug(&mut self, addr: u16, kind: u8); // DMG OAM corruption: kind 0 read, 1 write, 2 IDU; may be a no-op
    pub vram: Vec<u8>,     // 0x4000 bytes on CGB (bank 1 at 0x2000), 0x2000 on DMG
    pub oam: [u8; 160],
}
```

## `apu` crate

```rust
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Levels { pub ch: [u8; 4], pub nr50: u8, pub nr51: u8 } // each channel's DAC input 0..=15
                                                                  // (0 with the DAC off)
impl Apu {
    pub fn power_on(cgb: bool) -> Apu;
    pub fn post_boot(cgb: bool) -> Apu;       // NR52=$F1, NR50=$77, NR51=$F3 and channel 1 as the boot ROM leaves it
    pub fn tick(&mut self);                   // once per dot (every 2 ticks, 4.194304 MHz), at any CPU speed
    pub fn frame_seq_step(&mut self);         // on each falling edge of system-counter bit 12 (bit 13 at double speed)
    pub fn set_div_apu_bit(&mut self, high: bool); // the current level of that bit, given whenever it changes
                                              // (for the "first step skipped when powered on with the bit high" quirk)
    pub fn read(&self, addr: u16) -> u8;      // $FF10-$FF3F and $FF76/$FF77 (PCM12/PCM34)
    pub fn write(&mut self, addr: u16, v: u8);// $FF10-$FF3F
    pub fn levels(&self) -> Levels;
}
```

## `cart` crate

```rust
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CartError { TooSmall, UnknownMbc(u8), BadSize }

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CartQuirks { R717, Hardware }      // R717 is what `Cart::new` gives

impl Cart {
    pub fn new(rom: Vec<u8>) -> Result<Cart, CartError>;   // RAM filled with 0xFF? -> per docs/semantics-power.md
    pub fn load_sram(&mut self, bytes: &[u8]);             // Gambatte .sav layout (shorter input: rest unchanged)
    pub fn load_rtc(&mut self, bytes: &[u8]);              // Gambatte .rtc layout (ignored without RTC)
    pub fn sram(&self) -> Vec<u8>;                         // .sav bytes (empty without battery RAM)
    pub fn rtc(&self) -> Vec<u8>;                          // .rtc bytes (empty without RTC)
    pub fn has_battery(&self) -> bool;
    pub fn set_quirks(&mut self, q: CartQuirks);  // at power-on only: mapper registers reset; RAM and clock carried over
    pub rtc_stamp: u64,                        // host UNIX time used by the r717 .rtc form
    pub fn read(&self, addr: u16) -> u8;      // $0000-$7FFF, $A000-$BFFF; 0xFF where nothing drives the bus
    pub fn write(&mut self, addr: u16, v: u8);// $0000-$7FFF, $A000-$BFFF
    pub fn tick(&mut self);                   // once every 256 ticks (32768 Hz), also while the power is off
    pub fn power_cycle(&mut self);            // power off/on: MBC registers to their power-on values,
                                              // battery RAM and RTC kept
    pub fn header_byte(&self, addr: u16) -> u8; // ROM byte at addr < 0x150 (header: $0143 CGB flag, $0134.. title)
}
```

## `gb` crate (what `src/` and tests use)

```rust
pub enum Model { Dmg, Cgb }
pub struct PowerOn { pub model: Model, pub revision: u8, pub ram: RamInit, pub phase: u8, ... }  // see lib.rt
pub struct Input { pub buttons: u8, pub power: bool }   // buttons: movie::BTN_* layout, bit set = pressed
pub struct Output { pub video: ppu::Video, pub audio: Vec<apu::Levels>, pub want_audio: bool,
                    pub serial: Vec<u8> }
impl Gb {
    pub fn power_on(cart: Cart, boot: Vec<u8>, config: PowerOn) -> Gb;  // boot empty = post-boot state
    pub fn cycle(&mut self, input: Input, out: &mut Output);             // one M-cycle
    pub fn run_instruction(&mut self, input: Input, out: &mut Output);   // until cpu.at_fetch()
    pub fn run_frame(&mut self, input: Input, out: &mut Output);         // until next VBlank start (or 70224 dots, LCD off), at most 2^24 M-cycles
    pub fn peek(&self, addr: u16) -> u8;      // side-effect-free read of the CPU's view (for --peek and tests)
    pub fn key(&self, out: &mut Vec<u8>);
    pub counters: Counters,                   // ticks, cycles, frames, vblanks, instructions
}
```

Movies (`crates/movie`): the input of an M-cycle that starts at tick `s` (`counters.ticks` before the
step) is the latest event with tick `<= s` (`src/` applies them; the console never sees the movie).

## Oracle dump format

What `gsr-oracle` writes (docs/oracle.md) and `ratboy run --dump` must mirror byte for byte, so the
two files can be compared line by line. Owner: `gb` (accessors) and `src/` (flags, text).

Flags:
```
--dump FILE              write the dump
--dump-every TICKS       sample period (default 140448)
--dump-at LIST           sample indices for full memory files, e.g. 1,5,100-110
--dump-dir DIR           where those files go
```

**When a sample is taken.** Sample `k` (k = 1, 2, ...) is taken at the first instruction boundary at
which `counters.ticks >= k * every`, **after** an interrupt dispatch that is due at that boundary
(if IME and `IE & IF` are set there, run the dispatch first; PC is then the vector). While halted,
stopped, locked by an illegal opcode or in the reset stall every M-cycle is a boundary. No sample is taken while the power is
off; the indices that fall in the off interval are skipped (`k` stays `ticks / every`). Sampling
must not change the machine. It does not depend on the PPU.

**Line** (ASCII, single spaces, `\n`; numbers in decimal, hex lowercase and zero-padded):
```
f <k> t <ticks> pc <4> sp <4> af <4> bc <4> de <4> hl <4> ime <0|1> wram <16> hram <16> vram <16> oam <16> io <16> sram <16> pal <16> frame <16>
```
`t` is the actual `counters.ticks` of the sample (>= k*every). **Last line**, after the run (which
ends at the first boundary with `ticks >= ` the run length):
```
end t <ticks> pc <4> sp <4> af <4> bc <4> de <4> hl <4> sram <16> frame <16>
```

**Regions.** Each `<16>` is FNV-1a 64 (offset `cbf29ce484222325`, prime `100000001b3`) of these
bytes; the full-dump file `DIR/f<k>.<name>.bin` holds exactly the same bytes.

| name | bytes |
|---|---|
| `wram` | CGB: 0x8000 bytes, banks 0..7 in order. DMG: 0x2000 |
| `hram` | $FF80-$FFFE, 127 bytes |
| `vram` | CGB: 0x4000 bytes, bank 0 then bank 1. DMG: 0x2000 |
| `oam`  | $FE00-$FE9F, 160 bytes, raw (never blocked; OAM DMA progress up to the sample included) |
| `io`   | 129 bytes: $FF00-$FF7F as a CPU read would return each at that moment (no side effects; blocking applies, so e.g. $FF69 may read $FF), then IE ($FFFF). Exception: $FF00 is the stored P1 value (do not re-poll the buttons) |
| `sram` | all cartridge RAM (the target game: 0x8000), whatever the MBC enable/bank. Empty if the cartridge has none |
| `pal`  | CGB: 64 bytes BG palette RAM then 64 bytes OBJ palette RAM, raw. DMG: empty |
| `frame`| 160*144 u16 little-endian, row-major, of the **last completed frame** (the copy of `Video::frame` taken at VBlank start, not the buffer being drawn): CGB BGR555 (15 bits), DMG shade 0..3. Before the first frame, and after a power cycle until the first frame after it: all 0 |

The hash of an empty region is the offset basis, `cbf29ce484222325`.

## `ratboy` command line (for tests/infra)

```
ratboy run ROM [--boot FILE] [--model dmg|cgb|agb] [--sram FILE] [--rtc FILE] [--movie FILE]
               [--cycles N | --frames N | --ticks N] [--until-serial TEXT] [--until-pc ADDR]
               [--trace] [--serial-out] [--png FILE] [--hash] [--save-sram FILE] [--peek ADDR]...
               [--regs] [--state-hash]
```
- `--model dmg|cgb|agb`: the console. Default: with `--movie`, the movie header's `model`; else from
  the cartridge header (CGB flag: cgb, otherwise dmg). A `--model` that differs from the movie's wins,
  and stderr gets `ratboy: warning: --model X differs from the movie's model Y; running as X`.
  `bench` takes no movie.
- `--cycles N`: N M-cycles; `--frames N`: N calls of `run_frame`; `--ticks N`: until counters.ticks >= N.
  Default: `--frames 600`.
- A frame ends as `run_frame` does: at the frame boundary, or after 2^24 M-cycles without one (software
  that keeps switching the LCD off before VBlank has none), so `--frames N` always ends. Such a frame
  counts in `--frames` and in the `frames:` line, and the picture is taken there. Movie inputs go by
  ticks, not frames, and are not affected.
- `--until-serial TEXT`: stop as soon as the captured serial output contains TEXT (blargg prints
  "Passed"/"Failed"). `--until-pc ADDR`: stop at the first opcode fetch at ADDR (hex).
- Mooneye convention (`LD B,B` = opcode $40 at an instruction boundary, then registers
  B,C,D,E,H,L = 3,5,8,13,21,34 means pass): `--mooneye` stops at the first `$40` fetch and prints
  `mooneye: pass` or `mooneye: fail`.
- Output, one item per line on stdout, in this order: `serial: <escaped text>` (with `--serial-out`),
  `regs: A=.. F=.. B=.. C=.. D=.. E=.. H=.. L=.. SP=.... PC=....` (with `--regs`),
  `peek <addr>: <byte>` for each `--peek` (hex, lowercase, 4 and 2 digits),
  `frame-hash: <16 hex>` (FNV-1a 64 of the 160*144 `Video::frame` u16 entries, little-endian) with `--hash`,
  `ticks: <n>`, `cycles: <n>`, `frames: <n>` always.
- `--png FILE` writes the last frame (CGB: BGR555 expanded to 8-bit by `(c << 3) | (c >> 2)`;
  DMG shades 0..3 to $FF,$AA,$55,$00).
- `--trace` prints one line per instruction on stderr: `PC=xxxx op=xx A=.. F=.. B=.. C=.. D=.. E=.. H=.. L=.. SP=xxxx LY=.. ticks=n`.
- Exit status 0 on success, 2 on a bad argument or unreadable file, 3 when `--mooneye` saw fail.

**Save states and movies.** A movie is a timeline from power-on, and a save state is a point on it at
tick `T` = the state's `counters.ticks`. With `--load-state` and `--movie`, events with tick `<= T`
are history: they are not applied again (no second power cycle), and the run starts holding the
buttons and power line that the last of them set. Events with tick `> T` apply as in a run from
power-on. So that no event is lost, a run with `--movie` and `--save-state` whose end comes while a
due event is not yet applied (events wait for an instruction boundary) or during `--reset-stall`'s off
interval runs on until it is applied and the console is powered again, then saves; the reported
`ticks:` and `cycles:` are those of the saved state. `--cycles`, `--frames` and `--ticks` keep counting
from power-on, not from the state.

**Save state format** (`crates/gb/src/state.rt`): the magic `RBST`, the format version (2), the
console (0 DMG, 1 CGB, 2 Game Boy Advance family), the power-on counter, the host counters, then the
console, PPU, APU and cartridge sections. Version 2 added the console code 2 and the sound unit's
`agb` byte after its `cgb` byte. A state loads only into the console it was saved on
(`StateError::Model`); a state of another version, such as version 1, is refused
(`StateError::Version`), never read with the wrong layout. A malformed section is refused with
`StateError::Section(n)` (0 console, 1 PPU, 2 APU, 3 cartridge), bytes left over with `Trailing`.

**Loaded states are reachable states.** After reading a state, `Gb::load_state` applies the
reachable-state check (`crates/gb/src/reach.rt`, with `ppu::reach::good_ok` and `Apu::wf_ok`;
specifications `crates/gb/specs/GbLoad.antt`, `crates/ppu/specs/PpuLoad.antt`,
`crates/apu/specs/ApuLoad.antt`) and refuses a state that fails it with `StateError::Unreachable(n)`
(0 console and CPU, 1 PPU, 2 APU). The check is the Lean model's invariant of every console a run from
power-on reaches: the CPU between M-cycles (no acknowledgement pending, a dispatch at step 1 to 4, at a
fetch the pins read PC), the OAM DMA and halt flags the PPU holds agree with the console's, a running
serial transfer has time left, the PPU clock within twice the tick count plus the boot's dots, the
speed-switch and HBlank-DMA facts of `RunInv`, a powered console at an instruction boundary or as power
came up, at most 2^58 ticks; the display unit's `Good` (event cache fresh, renderer counters and sprite
list in shape, LCD timing near the clock, the pixel pipeline on the dot grid), the LY event near at
double speed and the unit caught up; both square channels of the sound unit with a nonzero period. The
contract `reachable` of `load_state` states it; `lean/RatboyModel/Load/LoadCheck.lean` proves the check
equal to the invariant and that every state a run reaches passes it (docs/lean.md "Loaded save
states"). The order is: magic, version, console, the sections, trailing bytes, then the check; on any
error the machine is unchanged.

## Requests

(Other agents: append here, `crate: request`.)

- apu (to gb-core): call `apu.set_double_speed(bool)` (`pub fn set_double_speed(&mut self, double_speed: bool)`)
  whenever KEY1 switches speed; several APU quirks depend on it.
- apu (to gb-core): `set_div_apu_bit(true)` must be called on every rising edge of the bit (it arms
  the envelopes). Order of the two calls on a falling edge does not matter.
- apu (FYI): `Levels` is as above; DAC-on flags are `apu.dac_mask() -> u8`. Extra constructor
  `Apu::with_model(model: apu::ApuModel, wave_ram: [u8; 16])` for `PowerOn` revision / wave RAM
  (`power_on(true)` is CGB-E).

- cpu (to gb-core): the signatures above are implemented as written, plus
  `Cpu::set_joypad_held(bool)`: call it with "a JOYP-selected button is held" (STOP then halts, or is
  a NOP, per the Pan Docs chart). STOP is 1 byte when an interrupt is pending, else 2.
- cpu (to gb-core): the CPU chooses between fetch and dispatch with the `irq` passed to the `clock`
  of the **fetch M-cycle itself** (`at_fetch()` true before that `clock`), not the M-cycle before it.
  With your "sample right after the access" rule this is SameBoy's sampling point. The discarded
  fetch is the first of the 5 dispatch cycles. In a dispatch, IE is effectively taken with the PCH
  push and IF with the PCL push (`ack()` is available after the PCL push's `clock`). A speed switch
  with an interrupt pending needs no pause: call `leave_stop()` at once; an interrupt during the
  pause ends it.

- ppu (to gb-core), **r717 rewrite** (crates/ppu now ports Gambatte r717's LCD; all in
  `crates/ppu/src/lib.rt`). Kept: `power_on(cgb)`, `post_boot(cgb, compat, ly, dot)` (`ly*456+dot`
  = Gambatte's video cycle), `dot(&mut Video)` once per dot, `irq_lines()`, `hblank_started()`,
  `vblank_started()`, `lcd_on()`, `dma_write`, `set_oam_dma(bool)` (call at Gambatte's
  `startOamDma`/`endOamDma` moments), `set_compat(bool)` (FF50, only `true` matters),
  `set_double_speed(bool)`, `set_halted(bool)`, `set_stopped`/`set_hdma_in_progress` (no-ops),
  `oam_bug(addr, kind)` (the DMG OAM corruption bug: always on for DMG, nothing on CGB; no option), `write(addr, v)`,
  `load_palettes(bg, obj)`, `load_extra_oam(bytes)`, pub `vram`, `oam`, `vram_bank`, `bg_pal`,
  `obj_pal` (raw palette RAM), `write_timing` (always `at: 0`, no glitch) and `write_glitch`
  (no-op): **Gambatte applies each register's offset inside `write`, so every PPU write must land
  at the access point (cycle start); do not split M-cycles for PPU registers any more.**
  Changed: `read(&mut self, addr)` (Gambatte's reads have side effects); `peek(&self, addr)` for
  side-effect-free reads. Removed fields → methods: `stat` → `stat_mode()` (mode bits as read),
  `oam_read_blocked` → `oam_read_blocked()`, `oam_write_blocked` → `oam_write_blocked()`.
  `ly` is now Gambatte's LY *counter* (the register is `read(0xFF44)`).
  New: `cc()` (the PPU's clock in Gambatte cycles: +1 per dot, +2 per dot at double speed);
  `irq_cc()` (due time of the earliest IRQ in `irq_lines`, for Gambatte's `flagIrq(bit, cc)` /
  `minIntTime`; 0 = no constraint); `sync_ahead(n, &mut Video)` — call `sync_ahead(2, ..)` where
  Gambatte's `Memory::ackIrq` does `lcd_.update(cc + 2)`; `take_hdma_request()` (sticky
  `flagHdmaReq`, r717's memevent_hdma, only raised while not halted; also raised when the LCD is
  turned off with HDMA enabled, and by `enable_hdma` when the LCD is off); `enable_hdma()` /
  `disable_hdma()` / `hdma_enabled()` (Gambatte `LCD::enableHdma`/`disableHdma`, call on FF55
  writes as memory.cpp does); `hdma_period()` (r717 `isHdmaPeriod`); `next_mode1_irq_time()`.
  `set_double_speed(on)`: call right after the M-cycle that read STOP's second byte (as
  speed.rt does); the PPU takes r717's switch point from that (`stop(cc)` = that M-cycle's access,
  `speedChange(cc + 8*!ds)`), rewinding itself when leaving double speed.
  `set_render(bool)`: `false` = headless (no colours or pixels; every timing/state change kept).

- ppu (to gb-core / gb2), **speed switch time**: `Ppu::set_double_speed` now takes the PPU clock
  as it is as r717's STOP cycle (`stop_cc = cc`, not `cc - 4`): `speed::after_clock` runs from
  `complete_cpu`, before that M-cycle's T-cycles, so the clock is still the access cycle of STOP's
  second byte (r717 `mem_.stop(cycleCounter - 4)`). Fixes Gambatte speedchange/* (29),
  oamdma_late_speedchange_stat_1, the dma `*speedchange*` cases and AGE spsw-mode0-cgbBCE. It
  exposes one console-side extra M-cycle: with STOP's second byte run as an opcode at normal speed
  (`skip`) and the HBlank DMA served inside the pause, the first opcode after the pause must come at
  `stop_cc + 0x20004` whatever the transfer did (r717 `intevent_unhalt`); ratboy came one
  double-speed M-cycle later (dma/hdma_late_m3speedchange_ly_scx1_3). Removing that M-cycle (gb2's
  `hdma_cycle` change, or `bytes_done` subtracting 18 M-cycles instead of 17) gives all 589 cases of
  speedchange/*, lcd_offset/* and dma/hdma* passing.

## Test runner needs

`tests/` drives `ratboy run` exactly as in "`ratboy` command line" above, using: `--model dmg|cgb`,
`--frames N`, `--mooneye`, `--png`, `--peek` (repeated, any of $A000-$A003 and $FF82), `--serial-out`,
`--regs`, exit status 0/2/3. Details that matter:

- `src`: **new flag `--audio-silence`**: after the run prints `audio: constant` if the four DAC levels
  and NR50/NR51 (`Gb::cycle`'s `apu::Levels`) did not change during the last `run_frame`, else
  `audio: varying` (Gambatte's `_outaudio0/1` tests).
- `--mooneye` together with `--frames N`: stop at whichever comes first; write `--png` and the other
  outputs in both cases; print `mooneye: pass|fail` only if the `$40` was reached (exit 0 if not).
  Screenshot suites use `--mooneye --png` and accept exit 0 or 3.
- `--png` colours exactly as written above (the reference shots need `(c << 3) | (c >> 2)` and DMG
  $FF,$AA,$55,$00); 8-bit non-interlaced PNG, grey, RGB or palette.
- Without `--boot`, the post-boot state must include the CGB compatibility-mode palettes for a DMG
  ROM on `--model cgb` (background $FFFFFF,$7BFF31,$0063C6,$000000; objects $FFFFFF,$FF8484,
  $943939,$000000 for a non-Nintendo title).
- `gb`/`src` (wanted later, unused now): `--revision` so that cgb-C/E and dmg-blob specific tests can
  each run on their own revision.
- apu (to gb-core), **r717 APU** (needed for the default core to match r717):
  1. call `gb.apu.div_reset()` on every DIV reset: in `bus.rt` `write_div` and in `speed.rt` after
     `reset_counter` (before `set_double_speed`). `frame_seq_step`/`set_div_apu_bit` stay (the
     hardware core uses them; the default ignores them).
  2. optional: `PowerOn::apu_hardware: bool` (default false) selecting `Apu::hardware(model, wave)`
     in `power.rt` `fresh` and `Apu::hardware_post_boot(cgb)` in `post_boot`; tests for SameSuite
     would pass it.
  3. `Apu` is now an enum and `apu::Levels` gained `dacs: u8` and `mix(left: bool) -> i16`.
- apu (to src): r717's "audio0/1" means the mixed output is constant; `track_audio` should compare
  `l.mix(false)` and `l.mix(true)` rather than whole `Levels`.
- gb-core (to ppu): please add a render switch for the reference path's speed: `Ppu::set_render(&mut
  self, on: bool)` (or a `pub render: bool` in `Video` that `put`/`push_pixel` and the colour
  lookup honour). Off = skip the colour computation and the writes to `Video::frame`, keeping
  every bit of state that feeds back (mode-3 length, STAT, LY, blocking, sprite/window progress)
  exactly as with it on, and keeping `vblank_started` frame boundaries. `src/` will turn it off when
  no picture is requested (no `--png`, `--hash`, frame field in `--dump`, `--audio-silence` does not
  need it). gb-core verifies dumps (minus `frame`) stay identical against the oracle.
- gb-core (all, quick): **headless mode.** `gb::Output::want_video: bool` (default true). False =
  no picture work: the console skips its frame painting (`clock::blit`), `src/` skips copying the
  last frame, and the PPU should skip colours/framebuffer writes once it has `set_render` (request
  above; gb will call `ppu.set_render(out.want_video)` each `cycle`, a no-op when unchanged).
  Machine state must be identical either way (design.md: output is never read back). `ratboy run
  --headless`, automatic when no `--png`, `--hash` or `--dump` is given; `ratboy bench` is always
  headless; `--dump` with `--headless` writes `frame -`. Audio: `Levels` are only pushed when
  `want_audio`; the APU computes no mixed samples otherwise (`Levels::mix` is on demand). The quick
  path must honour the same switches.

## quick requests

From `quick` (crates/quick, docs/quick.md). The quick path is bit-identical to `Gb::cycle` today
without any of these; each one removes a copy of another crate's logic from crates/quick (which can
drift, as the APU's did once) or a large cost. tests/test_quick.py and `ratboy bench` ("same
state") catch any drift.

1. ~~gb-core: export the split of `clock::m_cycle`~~ — done (`m_cycle_body`, `m_cycle_hdma`,
   `m_cycle_tail`, `take_ppu_irqs`, `blit`); quick uses them and its copies are gone.
2. ~~apu: `Apu::run(dots)`~~ — done; quick uses it and its copy is gone.
3. **ppu: cheaper rendering, without changing any state.** The PPU's render state machine is now
   ~50% of a headless quick run (profile: `render::run`, `plot_pixel`, `tile_inc`, `tile_byte`,
   `tile_word`). (a) With `render == false`, `plot_pixel` should do only what feeds back — the window
   start check, `xpos += 1`, `tileword >>= 2` and the sprite list position (`next_sprite`, sprite
   words shifted as now) — and skip the palette lookup, `mix_sprites`' colour choice and
   `push_pixel`. (b) r717's `doFullTilesUnrolled`: quick hands the PPU large budgets (hundreds of
   cycles per `lcd::update`), so a whole-tile path (8 pixels when no sprite, window start or
   `endx` falls inside the tile) would pay off; ppu's comment says it was left out only because one
   update per dot never has the budget. (c) Longer term: a whole-line fast-forward when the budget
   covers a line's mode 3 and nothing in it (sprites, window, SCX) needs per-pixel work.
4. ~~ppu: `pend_px`/`pend_n` out of the state key~~ — done (`flush` clears them); test_quick.py
   now compares `--state-hash` as well.
5. **cpu (optional): adopt the block executor.** crates/quick/src/block.rt runs whole instructions
   over plain memory and leaves every latch as M-cycle stepping does. It restates crates/cpu's
   instruction set, and `ratboy selftest` checks every opcode against `Cpu::clock`. If crates/cpu
   changes an instruction's latches, block.rt has to follow (the selftest names the opcode).
   Moving it into crates/cpu, next to the M-cycle code, would keep the two together.

- apu (to quick), answering "quick requests" item 2: `pub fn Apu::run(&mut self, dots: u64)` is in
  crates/apu (`gsr/run.rt`; the hardware core loops over `tick`). It equals `dots` calls of
  `tick()` (test `run_is_repeated_tick`, quick's scenario). Call `gb.apu.run(q.apu_owed)` and delete
  `crates/quick/src/sound.rt` and `selftest.rt`'s `sound()`.
- apu (FYI gb-core): `Apu::set_output(bool)` exists and does nothing: neither core mixes or
  produces samples on a tick, and all it updates is state.
- gb-core (to quick), **done** (quick request 1): `gb::clock::m_cycle_body(gb, out) -> bool`,
  `m_cycle_hdma(gb, out)`, `m_cycle_tail(gb, out)`, `take_ppu_irqs(gb)`, `blit(gb, out)`, `run_t`.
  `m_cycle` = `if m_cycle_body { run_t(gb, M_T, out) } else { m_cycle_hdma }; m_cycle_tail`.
  `m_cycle_body` always runs the prologue (counters, render switch, joypad, STOP wake, HDMA/HALT
  bookkeeping); it returns false right after it for an HDMA/GDMA M-cycle (running service, or an
  opcode fetch that starts one), and then `m_cycle_hdma` does the rest including the T-cycles.
- cart (to gb-core): add `PowerOn::cart_quirks: cart::CartQuirks` (default `R717` in every preset) and
  call `cart.set_quirks(config.cart_quirks)` in `Gb::power_on`, before the machine runs. Until then every
  run uses r717's cartridge behaviour.
- cart (to src): a flag to select `Hardware` (for mooneye `emulator-only` runs, e.g. `--cart hw`), and set
  `cart.rtc_stamp` to the host time before `load_rtc`/`rtc()` when a file is exchanged with Gambatte.
- gb-core (to ppu, apu, cart): **state encoding** for `Gb::key`, `Gb::save_state` and
  `Gb::load_state` (search needs both). Please add to `Ppu`, `Apu` and `Cart`:
  `pub fn save_state(&self, out: &mut Vec<u8>)` — every field, flat little-endian bytes, absolute
  times as they are (the ROM excluded: a state loads into a cartridge with the same ROM);
  `pub fn load_state(&mut self, bytes: &[u8], at: &mut usize) -> bool` — reads exactly what
  `save_state` wrote starting at `bytes[*at]`, advances `*at`, false on malformed input;
  `pub fn key(&self, out: &mut Vec<u8>)` — the bytes that decide future behaviour: everything
  `save_state` writes except pure output (PPU `pend_px`/`pend_n`, the render switch), with every
  absolute time written as an offset from the chip's own clock (PPU `cc`; disabled times as a
  marker), so equal machines reached at different times have equal keys. The console's and CPU's
  part is done (`crates/gb/src/state.rt`, `put_console` / `get_console`, round-trip checked by
  `ratboy selftest`); `Gb::key` uses it now and still prints the PPU and APU with `Debug` until
  their `key` exists. `Gb::save_state`/`load_state` will be the console section followed by the
  PPU, APU and cartridge sections, behind a 4-byte magic and version.
6. **fifo / ppu: what quick needs from any PPU** (the pixel-FIFO renderer included). quick leaves
   the PPU behind and catches it up in bulk, so it relies on three things, which the r717 PPU gives
   today through its fields (`ev[]`, `ev_ly`, `irq`, `irq_cc`, `off_cycles`, `lcd::update`):
   - `pub fn next_event_cc(&self) -> u64`: the earliest PPU clock at which a `dot` could change
     anything the console reads between dots — an IF request, an HDMA request, `vblank_started`,
     `hblank_started` — or `u64::MAX`. It may be early (quick then steps there and asks again),
     never late. Requests already flagged (by a register write) count as due at the next dot.
   - `pub fn catch_up(&mut self, dots: u64, video: &mut Video)`: the same state as `dots` calls of
     `dot`, when `next_event_cc` is not before the last of them (so nothing in between needs the
     console). It may run in any strides inside; the pixels must all reach `video` (or, with
     `render == false`, none need to).
   - Register reads and writes (`read`, `write`, `peek`) behave the same after `catch_up` as after
     the equivalent `dot`s, with no hidden dependence on how often `dot` was called.
   With these, crates/quick/src/behind.rt drops its knowledge of the PPU's internals. Until they
   exist, a PPU rewrite breaks quick's build or its equality with `cycle` (`ratboy bench` "same
   state", tests/test_quick.py).
- speed (to ppu, FYI): **crates/ppu/src/fast.rt** holds speed paths of the r717 timing core that
  leave exactly the state the per-cycle machine leaves, called from `render.rt` `dispatch` when
  `!r717_pixels` (`fast::tile_state`): `whole_tiles` (a run of whole tiles, fetching only for the
  last two), `tile_steps` (the rest of a tile from any of `Tile::f0`..`f5`, as far as the budget
  goes, ending the line at 168) and `sprite_load` (the six `LoadSprites` states at once), and
  `tile_word` by table (`render.rt` `tile_word` uses it; `tile_word_slow` keeps the definition).
  Made `pub` for it and for quick: `render::{bg_map_row, win_map_row, skip_pixels, tile_addr,
  sprite_row_addr}`, `lcd::vram_index`, and `lcd::ly_value(p, cc)` (the LY read once the LY
  counter is up to date; `get_ly_reg` calls it). A change to the `Tile` or `LoadSprites` states,
  `plot_pixel`, `plot_pixel_if_no_sprite`, `skip_pixels`, `xpos_end` or the fetches must keep
  fast.rt in step; tests/test_quick.py and `ratboy bench` catch a drift (the reference engine's
  one-dot budgets reach the fast paths only for single states).
- speed (to ppu, FYI): quick's catch-up events now rely on which LCD events call `flag_irq`
  (one-shot STAT, mode 1, LYC, mode 2, mode 0) and on only the sprite map and WY2 events
  re-predicting the mode-0 and HBlank DMA events (`mode3_cycles_change`). Tell speed if another
  event starts raising a request or moving one (crates/quick/src/behind.rt `stat_event`).
- speed (quick internals, FYI gb-core): quick now answers some accesses without catching up:
  IF reads (no IF bit can have been set since the last catch-up), LY reads (before `ly_time`),
  VRAM writes in VBlank or with the LCD off, and the first four M-cycles of an interrupt dispatch.
  It also runs the halted M-cycles that `skip_halt` does not take and the first M-cycle after a
  wake-up, restating what `m_cycle_body` does to the halt bookkeeping when HBlank DMA and OAM DMA
  are off (`hdma::track_halt`, `dmg_early_wake`, `dma::begin`; HALT's check calls
  `hdma::halt_check`). It relies on: bus.rt reading IF as `0xE0 | iflag` and VRAM via
  `Ppu::write` -> `lcd::cpu_write` with no other effect, `ack_irq` happening only at the
  dispatch's fifth M-cycle, and that halt bookkeeping. Tell speed if these change.
- gb-core (all), **one behaviour** (supersedes every preset/switch mention above): `PowerOn` is
  `{ model, counter }` (+ `PowerOn::new(model)`, `revision()` = CGB-C / DMG-B). Gone: `--preset`,
  `--apu`, `--cart`, `--agb`, `--revision`, `PowerOn::{agb, reset_stall_t, load_stall_t,
  keep_ram_on_reset, cut_at_instruction, ff50_any_value, stop_freezes, pcm_registers, apu_hardware,
  gambatte_halt, cart_quirks}`, `cart::CartQuirks`, `Cart::set_quirks`, the APU's hardware core
  (`Apu::Hardware`, `frame_seq_step`, `set_div_apu_bit`). Behaviour: hardware STOP, power cut at
  M-cycle granularity, no reset stall, FF50 bit 0, PCM12/34 live, r717's HALT (`Cpu::gambatte_halt`
  set by the console), hardware mappers, the r717-derived sound core. docs/nondeterminism.md.
  Tests: one profile (tests/suite.py), boot ROMs when available, tests/expected/<suite>.txt.
- gb-core: state encoding status: `Apu::{save_state, load_state, key}` (crates/apu/src/state.rt)
  and `Cart::{save_state, load_state}` (crates/cart/src/state.rt; `key` existed) are done and
  round-trip checked in `ratboy selftest`; `Gb::key` uses them. **Waiting on ppu**: `Ppu::{save_state,
  load_state, key}` as specified above; then `Gb::save_state`/`load_state` (magic, console section,
  PPU, APU, cartridge) follow at once.
- lean-apu (to lean-total, lean-quick): the Lean model of `crates/apu` is in `lean/RatboyModel/Apu/`; it
  follows your total-mode edits. lean-apu now adds the formal link: new files `crates/apu/specs/Apu*.antt`
  and `ensures` on the sound unit's functions. Existing `requires`/`ensures`, `specs/Lib.antt` and
  `proofs/` stay yours. `Gsr.run_eq_ticks` (`RatboyModel/Apu/RunTheorems.lean`): `run n` is `n` ticks in
  every state whose pulse periods are not 0, which every reachable state satisfies (`Gsr.WF_applies`).
