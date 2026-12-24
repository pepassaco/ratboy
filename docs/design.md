# Design

ratboy is a hardware-accurate Game Boy / Game Boy Color emulator written in Rattle, modelled on
[ratnes](https://github.com/mikolalysenko/ratnes). It is two things at once: an emulator you can run,
and a definition of what the console does that tools and proofs can reason about. Its first use is
speedrun research on Pokémon Yellow (English) on a Game Boy Color with the CGB boot ROM, the setup
the Any% leaderboard requires. Accuracy target: bit-for-bit agreement with Gambatte-Speedrun r717 (and GSE in GBP mode), the only
emulators the leaderboards allow, by default; real hardware test ROMs pin behaviour, and where hardware
is proven to differ from r717 that behaviour is a `PowerOn` option. SameBoy and other emulators are
not references.

## The machine is a transition system

```
power_on : Rom × Sram × BootRom? × PowerOn → Gb
cycle    : Gb × Input → Gb × Output
```

- **`Gb` is plain data**: registers, latches, counters, WRAM, HRAM, VRAM, OAM, palettes, cartridge
  RAM and RTC, in structs, fixed arrays and byte vectors. No pointers between parts, no callbacks, no
  host handles. A savestate is this value written out.
- **`cycle` is a function.** It does no IO and reads only its arguments.
- **`Input`** is what the outside world does during one step: the eight buttons and the power line
  (`power: bool`). A movie is a sequence of inputs.
- **`Output`** is what leaves the machine: the pixels produced during the step (with their x, y and
  15-bit colour, or 2-bit shade on DMG), the four channel DAC levels, and serial-out bytes. Output is
  never read back.

### Time

The time unit is the **tick**, 1/2^23 s (8.388608 MHz, the CGB crystal). A PPU dot is always 2
ticks. A CPU T-cycle is 2 ticks at normal speed and 1 tick at CGB double speed, so an M-cycle is 8
or 4 ticks. The DMG has a 2^22 Hz crystal, i.e. the same 2 ticks per dot, so one unit serves both
models. Time is always counted, never measured: a run's length is its tick count / 2^23 s.

### One step is one CPU M-cycle

The SM83 performs at most one bus access per M-cycle (read, write or none), and the other chips see
those accesses at specific T-cycles inside the M-cycle. So the unit of the semantics is the CPU
M-cycle, and the CPU is an explicit state machine stepped one M-cycle at a time, never an interpreter
that runs a whole instruction and calls back into the bus.

Inside one step the console advances tick by tick in a fixed, documented order (crate `gb`,
`clock.rt`): PPU dots, the 16-bit system counter (DIV, the timer's falling-edge detector, the APU
frame sequencer, the serial clock), OAM DMA and CGB HDMA, the point inside the M-cycle where a read
samples the bus and where a write lands, the point where the CPU samples IE & IF, and STOP/speed
switch. Every such offset is a named constant with the test that pins it, or the word `UNPINNED`.

Coarser steps are derived: an instruction step is `cycle` until the next opcode fetch; a frame is
`cycle` until the next start of VBlank (or, with the LCD off, every 70224 dots).

Inside the machine, time is relative: what is due later is kept as a distance. Counts that only the
host reads sit in `Gb::counters` and are not part of a state's identity (`Gb::key`).

### Nothing is random; everything unknown is a parameter

Each difference between real consoles is a field of `PowerOn` with a documented default, never a
hidden constant: the model (DMG, CGB, CGB in GBP/AGB mode) and revision, the contents of WRAM/HRAM/VRAM/OAM at power-on,
the CPU/PPU phase at power-on, the boot ROM (an input file supplied by the user, never stored in this
repository; or a documented post-boot register state when there is none), and the length of the
power-off interval of a hard reset. The default for each is the value that makes ratboy agree with
Gambatte-Speedrun, and docs/nondeterminism.md says so.

### Power and hard reset

`Input::power = false` holds the console off. While off the CPU does nothing and all volatile state
decays to its power-on value; only the cartridge's battery-backed RAM and RTC survive. A write to
cartridge RAM survives exactly when it completed (its M-cycle's write point) before the power went
down. Save corruption in Pokémon depends on this to the cycle, so it is pinned against
Gambatte-Speedrun's hard reset behaviour (docs/semantics-power.md).

### Open bus and access blocking are state

Reads of unmapped addresses and of VRAM/OAM while the PPU blocks them return what the hardware
returns, and any latch involved is a field of the state.

## Crates

Each crate is small, has no IO and depends only on those listed.

| Crate | What it models | Depends on |
|---|---|---|
| `crates/cart` | ROM header, MBC1/2/3(+RTC)/5 (+rumble), HuC1, HuC3, MMM01, cartridge RAM, RTC (time passes only through `cycle`) | |
| `crates/cpu` | The SM83 core, one M-cycle at a time: all opcodes, CB prefix, HALT and the HALT bug, EI delay, interrupt dispatch (incl. the IE-write-during-push quirk), STOP, illegal-opcode lockup | |
| `crates/ppu` | The DMG/CGB picture unit, one dot at a time: modes, STAT/LY/LYC timing and IRQ edges, mode-3 length (SCX, window, sprites, CGB), VRAM/OAM blocking, OAM bug inputs, CGB palettes and VRAM banks, DMG compatibility mode | |
| `crates/apu` | The four channels, frame sequencer (driven by the system counter), NR52, wave RAM (incl. DMG corruption), CGB PCM12/PCM34 | |
| `crates/gb` | The console: ticks and their order, bus decode, WRAM (8 banks), HRAM, IE/IF, timer, OAM DMA, HDMA/GDMA, KEY1/STOP/double speed, serial, joypad, infrared stub, FF72–FF77, boot ROM mapping, power, `cycle`, `key` | all of the above |
| `crates/movie` | Input movies (own format; BizHawk/Gambatte-Speedrun input logs) and exact rational time | |
| `src/` | The `ratboy` program: files, command line, traces, pictures, sound, serial capture, SRAM in/out | all |

Chips talk through values, like pins:

- **CPU.** `cpu.pins() -> Access` is the access it wants this M-cycle: `Read(addr)`,
  `Write(addr, data)` or `Idle`. `cpu.clock(data, irq)` completes the M-cycle with the byte read
  (ignored for writes) and `irq: Irq { pending: u8 }` (IE & IF & 0x1F as sampled by the console).
  It reports interrupt acknowledgement through `cpu.ack() -> Option<u8>` (the bit to clear in IF) and
  HALT/STOP state through `cpu.halted()`, `cpu.stopped()`. The CPU never sees memory.
- **PPU.** `ppu.dot(&mut out)` advances one dot. `ppu.read(addr)`, `ppu.write(addr, v)` cover
  $8000–$9FFF, $FE00–$FE9F and $FF40–$FF4B, $FF4F, $FF68–$FF6C with the blocking rules.
  `ppu.irq_lines() -> u8` gives the VBlank and STAT interrupt request edges raised since last asked.
  `ppu.dma_write(index, v)` is OAM DMA's write; `ppu.hblank_started()` paces HDMA.
- **APU.** `apu.tick()` per T-cycle (or per 2 MHz/1 MHz step, as the hardware does),
  `apu.frame_seq_step()` on the system-counter bit's falling edge, `apu.read(addr)`, `apu.write(addr, v)`,
  `apu.levels()`.
- **Cartridge.** `cart.read(addr)`, `cart.write(addr, v)` for $0000–$7FFF and $A000–$BFFF,
  `cart.tick()` for the RTC, `cart.sram()` to export battery RAM (+RTC) in Gambatte's .sav/.rtc layout.
  Each MBC is a variant of one enum, never a trait object.

## TAS input and speed (requirements, not "later")

Gambatte-Speedrun has no TAS input and no fast headless mode; ratboy exists to search and optimise
TAS runs, so both are core requirements:

- **TAS input.** Input is exact: buttons and power can change at any M-cycle (`Input` per step), movies
  place changes at exact ticks, and a frame-based API (`run_frame(input)`) is a derived convenience.
  Hard resets are inputs like any other, at an exact instruction boundary.
- **Fork.** A state is copied millions of times. The ROM never changes and is shared, not copied
  (cartridge ROM is held outside the per-state data). The mutable state stays small and flat:
  `save_state()`/`load_state()` are plain byte copies, target well under 64 KiB for a CGB game
  (WRAM 32 KiB + VRAM 16 KiB + cart RAM dominate), and restore in microseconds.
- **Identity.** `Gb::key` = everything that feeds back into `cycle`; equal keys behave identically.
  Output buffers and host-only counters are excluded.
- **Speed without output.** With no picture/sound requested, producing them costs nothing.
- **Speed targets.** The headless `cycle` path must run well above real time; a `quick` path
  (event-driven catch-up, as Gambatte's scheduler does: PPU/APU/timer advanced lazily to the next
  event or bus access that can observe them) must reach at least Gambatte's headless speed and is
  only allowed because it is proved (later) and tested (now: bit-identical to `cycle` on every test ROM
  and on full game movies) to equal `cycle`.
- **Measured, always.** `ratboy bench ROM --frames N` reports frames/s for `cycle` and `quick`, and
  `tools/build.sh fast` builds the optimised (-O3, whole-program) executable the numbers refer to.
- **Parallel search** runs one machine per process/thread over shared read-only ROM; nothing in
  `crates/` prevents it (no globals, no statics).

## What search needs (later)

Search steps the same semantics the hardware tests pin. Game knowledge (Pok�mon addresses, route rules)
never enters `crates/`.

## How the proofs attach (later)

As in ratnes: Rust dialect (memory-safe, overflow-checked), `#![total]` on every machine crate, then
functional specifications in AnTT and a Lean formalization of the machine. The code is shaped for
this from the start: small functions, plain `match` arms, `for`/`while`, explicit `wrapping_*`
arithmetic, enums instead of `dyn`, no closures capturing `&mut`.
