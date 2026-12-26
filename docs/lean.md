# The Lean model

`lean/` is a Lean 4 formalization of the console, for proofs about the machine and, later, about
speedrun routes. It mirrors ratnes (`docs/lean.md` there) in shape: a Lake project pinned to
`leanprover/lean4:v4.24.0`, Lean core only (no Mathlib, no packages), an executable differential
checker, and an axiom audit printed by `lake build`.

## What ratboy proves (v0.2.0)

Axioms: `propext` and `Quot.sound` only; no `sorry`. A run below is a list of inputs (buttons and the power
line), starting at `Gb::power_on`; the bounds are on the clock (about 2^56 M-cycles).

- **The fast engine is the reference.** `quick::run` returns what `slow_run` (`Gb::cycle` repeated) returns,
  from power-on, with rendering on or off, for every cartridge, boot ROM, input and stop condition with
  `stop.ticks ≤ 2^58` (`QuickUnit.quick_eq_cycle`).
- **The whole machine: code = specification = model.** The Rattle contracts of `crates/gb` and the chip
  crates prove `Gb::cycle` equal to the exported specification; Lean proves the model `Machine.run` equal to
  the same specification over whole runs, for a drawing console (`run_link_from_power_on`) and a headless
  one (`run_link_headless`, `HeadlessSpec.run_link_video`).
- **The `crates/quick` code that runs** is linked to its model (`LinkRunUnit.run_power_on`): console and
  serial output; the picture, when wanted (`run_picture_power_on`); the audio samples, one per powered
  M-cycle of the reference run (`slow_audio_power_on`).
- **The picture** of a drawing console is carried through the machine-level theorem
  (`Video.run_video_from_power_on`). A headless run claims no picture.
- **Totality.** Every crate under `crates/` is `#![total]`: no panic, overflow abort or endless loop.
- **Loaded save states** (since v0.2.0). `Gb::load_state` accepts exactly the states of the reachable-state
  invariant (`Load.load_ok_iff`), every state a run reaches passes (`Load.saved_passes`), and quick = cycle
  and the whole-machine link hold from every accepted state (`Load.quick_eq_cycle_loaded`,
  `Load.run_link_loaded`). See "Loaded save states" below.

Not claimed: the front-end program (`src/`: files, movies, dumps, PNG), the byte decoding of the console
and cartridge sections of a save state (tested, see below), and that the model is the hardware (that rests
on the test ROM suites and differential tests).

## Status

| Part | State |
|---|---|
| SM83, all opcodes, one M-cycle per step (`RatboyModel/Cpu/`) | written; 500,000 / 500,000 SingleStepTests cases pass; the interrupt/HALT/EI scenarios of `tests/test_cpu.py` are checked at build time; theorems below |
| Cartridge, every board (`RatboyModel/Cart/`) | written; agrees with `crates/cart` on 3,000 random operation streams (see "Peripherals") |
| Timer, IE/IF, CPU dispatch (`Timer.lean`, `Gb/Irq.lean`) | written; agrees with `crates/gb` on 3,000 timer streams and 3,000 programs (1.8 M M-cycles) |
| Bus decode, serial, joypad, boot ROM, power and hard reset (`Gb/{Console,Bus,Serial,Joypad,Power}.lean`) | written; agrees with `crates/gb` on random streams of bus accesses, power cycles, joypad, serial, DMA and HDMA activity; console theorems below ("Console") |
| Sound unit (`RatboyModel/Apu/`) | written; agrees with `crates/apu` on 20,000 random operation streams; theorems in "Sound unit"; the model is linked to the code's contracts (`Apu::{tick, run, read, write, ...}`, "Sound unit", "Formal link") |
| OAM DMA, HDMA/GDMA, HALT, STOP and speed switch, the M-cycle order (`Gb/{Dma,Hdma,Speed,Clock}*.lean`) | written; agrees with `crates/gb` after every M-cycle on 3,000 programs (4.46 M M-cycles); theorems below ("DMA and the CPU pauses") |
| Display unit, timing core and pixel FIFO (`RatboyModel/Ppu/`) | written; agrees with `crates/ppu` on 3,000 random operation streams and 15 test-ROM traces (about 280,000 trace lines, the whole saved state and the picture compared on each); theorems in "Display unit"; formal link in progress ("PPU link conventions") |
| The whole machine (`Machine*.lean`): one `cycle` composed of all the parts | written; determinism, hard reset, save survival, key soundness, frame structure ("The whole machine"); whole-machine differential test: the whole 10,540-frame game movie and 21 test ROMs × 60 frames agree with `ratboy run --reference --dump` on every dump field ("The whole machine") |
| Tie to the Rattle code | Two-sided (the Rattle contracts and the model both against one exported specification): **CPU, cartridge, timer and sound unit** ("The formal link", "Sound unit"); interrupt flags and the leaves of `crates/gb`; parts of the PPU (`Ppu/Link*.lean`: LY counter, interrupt events, palettes, LCD, sprites, OAM bug, pixel pipeline, renderer, state bytes, port methods) and of `crates/quick` (`Quick/`: timer, block, `behind`, `lib.rt` helpers). Model side only: **the whole machine**, `Machine.run` = the specification's cycle, power-up included (`Machine.Link.run_link`, "The formal link for `crates/gb`"); the Rattle M-cycle (`clock.rt`) and `Gb::cycle` carry `ensures machine` against the same specification (hand proofs in `crates/gb/proofs/{Machine,MCycle,Top}.antt`), the M-cycle where power comes back included. The PPU and APU enter the specification as operation dictionaries; the real PPU and APU are plugged in on the Lean side, for a whole drawing run from power-on with no open hypothesis but the clock's range (`Machine.Link.Real.run_link_from_power_on`). The rest of `crates/` is related by testing. The picture is carried through the machine-level theorem too, for a console that asks for it (`Machine.Link.Video.run_video_from_power_on`), and through `crates/quick` (`LinkRunUnit.run_picture_power_on`) |

A theorem proved here is a theorem about the Lean definitions. For the CPU it is also a theorem about
the emulator's code ("The formal link"); for the other components it is not, yet.

## CPU theorems

In `RatboyModel/Cpu/`; axioms `propext` and `Quot.sound` only (audit: `RatboyCheck/AxiomsCpu.lean`).

| File | Theorems |
|---|---|
| `Table.lean` | M-cycles and bytes per opcode (data, not theorems). `ratboy-cpu-check` compares every SingleStepTests case with it |
| `Timing.lean` | `plain_timing`, `conditional_timing`, `cb_timing`: for every state, bus bytes and interrupt lines, each opcode other than STOP and HALT stays in execution for exactly the table's M-cycles (taken and not taken), then fetches, or locks if illegal; unconditional non-jumps and CB leave PC after their last byte |
| `Control.lean` | `dispatch_five_cycles` (IME off at once, `$PC` pushed high then low in cycles 4 and 5, SP − 2, fetch after the fifth); `ei_schedules`, `instruction_after_ei`, `ei_delays_one_instruction`; `halted_stays`, `halted_wakes`, `halt_bug_keeps_pc` |
| `SpecEq.lean` | `flags_eq`, `carry_in_eq`, `add_eq`, `sub_eq`, `inc_eq`, `dec_eq`, `signed_eq`: results and Z N H C are the specification's (H is the carry or borrow of bit 3, C of bit 7) |
| `Daa.lean` | `daa_add`, `daa_sub`: after ADD/ADC or SUB/SBC of two-digit BCD numbers, DAA leaves the BCD result, with C the decimal carry or borrow (all 100 × 100 × 2 cases, reduced to 19 × 20 digit sums or differences) |
| `Run.lean` | `run_congr`: the state after `n` cycles depends only on the start state and the first `n` bus bytes and interrupt lines; `run_add` |
| `Link.lean` | `clock_eq`: for every state, bus byte and interrupt lines, the model's M-cycle is the specification's (and so the emulator's). One lemma per function below it |

Not covered: PC of taken and untaken jumps, the cycle counts of STOP and HALT (only their scenarios),
and the timing of `gambatte_halt = true` (the console's HALT): `clock_eq` includes it, but no timing
theorem or Lean check exercises it.

`kernel_rfl` (`KernelRfl.lean`) is `rfl` checked by the kernel alone, which computes `Nat.land` on
literals where the elaborator stops. It adds no axiom. Because it never fails while the proof is
being elaborated, do not put it first in a `first | … | …`; a false use shows as a kernel error or
as Lean running out of memory.

## Peripherals: timer, interrupts, cartridge

### Models

| Lean | Mirrors | Not modelled |
|---|---|---|
| `Ratboy.Timer` (`Timer.lean`) | `gb/timer.rt`, every function | |
| `Ratboy.Gb.Irqs`, `Mini` (`Gb/Irq.lean`) | IE/IF in `gb/bus.rt`; `apply_edges`, the timer parts of `ack_irq` and `write_if`, and the M-cycle order of `gb/clock.rt` | serial and PPU latches in `ack_irq`, held PPU requests, HDMA. `Mini` is only CPU + timer + IE/IF + HRAM + ROM, to compare that order |
| `Ratboy.Cart` (`Cart/`) | `cart/{lib,header,window,mbc1,mbc2,mbc3,mbc5,huc1,huc3,mmm01,rtc,key,save}.rt`, the plain board, `seconds_counted` / `set_counted` of `rtc_r717.rt` | the unreachable `r717` behaviour; save states; the header fields that choose nothing |

The key bytes (`Cart.key`) hold constants where the Rattle key holds fields only the unreachable
behaviour changes.

### Theorems (axioms: `propext`, `Quot.sound`; audit in `RatboyCheck/AxiomsPeriph.lean`)

- **ROM.** `write_rom`, `tick_rom`, `advance_rom`, `power_cycle_rom`, `load_sram_rom`, `load_rtc_rom`:
  nothing changes it. `register_write_keeps_ram`: mapper register writes leave RAM alone.
- **Power.** On every board `power_cycle_keeps_battery_ram`; the clocks survive
  (`power_cycle_keeps_mbc3_clock`, `_huc3_clock`); `power_cycle_idem`.
- **The write point.** For a run of bus writes and clock ticks cut after `k` operations (`cut`):
  `write_survives_iff`: a write that alone lands in a battery RAM cell, with a value the cell did not
  hold, is there after the cut iff `pre.length < k`. `cut_ignores_later`, `cut_ram`.
- **After power-up.** `write_after_power_cycle_keeps_ram`: on MBC1, MBC2, MBC3, MBC5, HuC3 and MMM01
  a RAM write before any register write is lost. It is **not** so for HuC1 and plain ROM+RAM boards,
  which have no RAM enable (`#guard` in `RatboyCheck/Mbc5.lean`).
- **Clocks.** MBC3 `Rtc.tick_time`: with in-range registers and not halted, one crystal period moves
  the time forward by one modulo 512 days, and the carry bit is set on the wrap; `ticks_time` for `n`
  periods; `tick_halted`. HuC3 `Huc3.tick_time`: the same modulo 4096 days.
- **Timer interrupt.** `tick_irq_from_overflow` (no request otherwise), `tick_overflow`,
  `overflow_irq_timing` (with no register write, the request comes with the fourth T-cycle after the
  overflowing one and TIMA reads 0 until then), `write_div_in_cycle_a`,
  `write_tima_in_cycle_a_cancels`, `t_cycle_sets_if`.

The power theorems above are about the cartridge; the console's are in "Console".

## Console: bus, serial, joypad, power

| Lean | Mirrors | Not modelled |
|---|---|---|
| `Gb/Console.lean` | `gb/lib.rt` (`Gb`, `PowerOn`, `Input`), the data of `dma.rt`, `hdma.rt`, `serial.rt`, `joypad.rt`, `init.rt` | the PPU and APU: type parameters with the operations the glue calls (`PpuPort`, `ApuPort`) |
| `Gb/Bus.lean` | `gb/bus.rt`: decode, WRAM banks (SVBK), HRAM, compatibility-mode gating, the CGB-C $FEA0 RAM, FF50 | the DMA conflict paths and the HDMA/DMA register writes are `BusHooks` |
| `Gb/Serial.lean`, `Gb/Joypad.lean` | `gb/serial.rt`, `gb/joypad.rt` | |
| `Gb/Power.lean` | `gb/power.rt` (the Game Boy Advance family's boot hand-over included: `prepare_boot`'s boot ROM edit, `post_boot_regs`' `inc b`, `agb_t`, the stack byte), `Gb::cycle`, `hard_reset`, `power_on` | `cycle` takes the powered M-cycle as a parameter |

Theorems (axioms `propext`, `Quot.sound`; audit `RatboyCheck/AxiomsConsole.lean`):

- **Hard reset** (`Gb/ConsoleTheorems.lean`). `hard_reset_eq`: the state after `hard_reset` is
  `fresh` on `cart.power_cycle`, keeping only the tick phase, `blank_lcd` and the host's counters.
  `hard_reset_keeps_battery_ram`, `hard_reset_forgets`.
- **Power off and on by the input line.** `off_and_on_cart`: after any number of M-cycles off, the
  cartridge is the power-cycled one plus crystal ticks, on a fresh console.
- **The save theorem.** `save_survives_iff`: in a run of M-cycles cut by a power-off after `k`
  cycles, a RAM write made in cycle `i` is in battery RAM after power-on iff `i < k`.
  `machine_save_survives_iff` (`Gb/ConsoleCycle.lean`) is that for the whole machine, `Gb::cycle`
  with `clock::m_cycle`: `m_cycle_cartSteps` proves that an M-cycle reaches the cartridge only by
  the CPU's write (`cycle_write`) and then at most eight ticks' worth of crystal.
- **M-cycle length.** `m_cycle_ticks`: four T-cycles' ticks (8 at normal speed, 4 at double), except
  the zero-length HDMA resume inside a speed switch's pause.
- **Boot ROM.** `ff50_unmaps`, `boot_stays_unmapped`: once FF50 bit 0 is written, no bus access maps
  the boot ROM again.
- **ROM.** `traffic_rom`: no sequence of CPU accesses changes the cartridge ROM or the boot ROM.
- **Serial** (`Gb/SerialTheorems.lean`). `serial_transfer`: an internal-clock transfer lasts more
  than 7 and at most 8 serial clocks, requests the interrupt on its last T-cycle only, and leaves
  SB = $FF with SC bit 7 clear (no partner, no DIV write meanwhile).

The bus theorems hold for any `BusHooks` satisfying `BusHooks.Frame` (the hooks do not write the
cartridge, boot ROM, power-on data, FF50 latch, power latch or tick counts, and the DMA conflict area
is below $FE00); `hooks_frame` proves it of the model's DMA, HDMA and interrupt functions.

`tools/consolecheck` + `tests/test_consolecheck.py` compare the model with `crates/gb`, including
the OAM DMA conflicts, the HDMA registers (the model's own `Dma`/`Hdma` functions) and whether a
write reaches the PPU and APU. The PPU's and APU's answers are taken from the Rattle run.

## DMA and the CPU pauses

`Gb/Dma.lean` (`dma.rt`; the class `DmaPpu`, the PPU operations beyond `PpuPort`, and `ClockApu`),
`Gb/Hdma.lean` (`hdma.rt`, the `BusHooks`), `Gb/Speed.lean` (`speed.rt`), `Gb/ClockTick.lean` and
`Gb/Clock.lean` (`clock.rt`), one Lean function per Rattle function. The PPU is abstract: a theorem
holds for every PPU that meets the assumptions it states.

Theorems (`propext`, `Quot.sound`; audit `RatboyCheck/AxiomsDma.lean`):

- **OAM DMA** (`DmaTheorems`): written while idle and not restarted or halted, M-cycle `k + 1`
  leaves the first `k` source bytes in OAM (`running_after`); after 162 M-cycles the DMA is idle and
  OAM is the 160 bytes (`oam_dma_copies`, `oam_dma_bytes`). Assumes `PpuLaws` (`dma_write` writes
  OAM).
- **HDMA/GDMA** (`HdmaTheorems`): the T-cycles of an M-cycle leave CPU and DMA alone; a byte window
  moves the next bytes, at most 2 (1 at double speed) (`moved_copy_window`); a general request of
  `n` blocks moves `16 n` bytes and FF55 ends at $FF (`gdma_moves`; CPU not halted, destination
  counter not passing $FFFF); an HBlank request moves at most 16 (`hblank_at_most_one_block`) and
  `finish` leaves no request (`finish_clears`, `no_request_no_service`). "One block per HBlank"
  rests on the PPU raising one request per HBlank, which is the PPU's side and not proved.
- **Speed switch** (`SpeedTheorems`): it flips KEY1 bit 7 (`switch_toggles`, `key1_bit7`) and sets a
  pause of 32768 M-cycles; with no interrupt pending the CPU is stopped for exactly that many calls
  of `after_clock`, one per CPU M-cycle (`pause_ends`). A HDMA inside the pause is not covered.
- **HALT** (`ClockTheorems`): a halted CPU leaves HALT exactly when `IE & IF != 0`
  (`halt_exit_iff`); HALT's second cycle halts, dispatches with the HALT as return address, or (IME
  clear) runs the next byte without advancing PC (`halt_halts`, `halt_ime`, `halt_bug`).
- **The bus** (`ClockTheorems`): while a transfer holds the CPU, the CPU is not clocked
  (`copying_cpu_frozen`). An M-cycle does carry two bus users when a service starts (the CPU's opcode
  fetch, then the first byte window), and a window moves two bytes at single speed, so "one access
  per M-cycle" is true of the CPU, not of the bus.

**Formal link**: the functions that touch only the console's own state carry `ensures` and the model
is proved equal to the same specifications, the PPU's answers being arguments on both sides:

- `DmaLink` (`specs/GbDma.antt`): `source_of`, `in_conflict_area`, `OamDma::idle`/`busy`,
  `dma::write`, `read_key1`, `ticks_per_t`, `stall_cycles`.
- `HdmaLink` (`specs/GbHdma.antt`): $FF51-$FF54, the HDMA record's updates at a request, at HALT's
  entry, check and exit, at a write of $FF55 while on, at a service's start and end, and the OAM DMA
  position.
- `SpeedLink`: the counter reset (timer and IF), the pause counter after the wake-up and during the
  pause, the pause shortening of a transfer, the KEY1 flip.

Over the whole console (`specs/GbDmaMachine.antt`), `Machine/LinkDmaOps.lean` proves the model equal to
the specification of `dma::begin`, `step_during_hdma`, `poll`, `track_halt`, `halt_check`,
`hdma::start`, `copy_cycle` and `finish`, `stop_wake`, the counter reset, the speed switch and
`after_clock`, for every PPU and APU (audit `RatboyCheck/AxiomsDma.lean`). The bus reads
(`BusAgrees`) and the T-cycles (`RunT`) are hypotheses. On the Rattle side, `ensures machine`
contracts tie `dma::source_byte`, `hdma::poll`, `start`, `finish`, `speed::stop_wake`,
`reset_counter` and `count_reset` to the same specification (`source_byte`'s holds for a
cartridge the specification covers). The functions that need the PPU's timing core have no
contract yet and are tied to the code by testing only. Not specified here: the $FF55 and OAM
register writes, the DMA conflict reads and writes.

**Totality**: every function of `dma.rt`, `hdma.rt`, `speed.rt`, `clock.rt` and `timer.rt` is
`#[total]`; `trial.py` proves those whose callees are total (the rest wait for the PPU's and bus's).

**Differential test** (`tools/dmacheck`, `ratboy-dma-check`, `tests/test_dmacheck.py`): random
programs on the real console, the model replaying the PPU's answers from the trace, the state
compared after every M-cycle and the memories at the end. Whether mode 3 dropped one of HDMA's VRAM
writes is the PPU's answer: the replay takes the real byte after checking it is what the model wrote
or what was there. 3,000 programs: 4,426,000 M-cycles, 451,624 OAM DMA bytes, 203,912 HDMA bytes,
2,955 services, 2.1 M halted, 211,279 pause and 380,009 STOP-mode M-cycles, 622 speed switches. CPU
accesses to VRAM and OAM are not made with the LCD on. Not exercised: serial transfers, APU, cartridge mappers, the DMG OAM bug.

## Differential tests

```sh
RATBOY_OUT=<name> bash tools/build.sh timercheck && RATBOY_OUT=<name> bash tools/build.sh cartcheck
(cd lean && lake build ratboy-timer-check ratboy-cart-check)
RATBOY_OUT=<name> python -m unittest discover -s tests -p 'test_*check.py'     # on Windows
```

The Python drivers generate the operation streams, pipe them into the Rattle tool (in WSL) and the
Lean executable (on Windows) and require the same bytes. In the build sandbox there is no Lean, so the
tests are skipped there. `RATBOY_DIFF_CASES` sets the number of cases (default 3,000).

## Display unit (`RatboyModel/Ppu/`)

### Model

Every Rattle function of `crates/ppu` has a Lean function of the same name (conventions in the header
of `Ppu/Types.lean`):
- the timing core: `Lycnt`, `Irqs`, `Palette`, `Sprites`, `RenderBase`/`Render`, `Fast`, `Predict`, `Lcd`,
  `OamBug`;
- the pixel pipeline: `Fifo`, `Fifo/{Base,Pixel,Fetch,Mode3,Queue,Line}`;
- the save-state encoding: `State`;
- the methods of `impl Ppu`: `Ppu`.

`Core` holds every field the timing core reads or writes. `Ppu extends Core` with `render` and `fifo`.
The timing core's functions take and return `Core`, and the pipeline's return only a `Fifo`
(`(p : Ppu) (f : Fifo) → Fifo`). That the picture feeds nothing back is therefore partly a matter of
types. `Ppu/Port.lean` makes it a `MachinePpu` for the whole machine (`Unit`: the PPU and the
console's `Output::video`).

### Differential test

`tools/ppucheck` (Rattle) and `ratboy-ppu-check` (Lean, `RatboyCheck/PpuTrace.lean`) replay the same
operation streams. The streams contain register, VRAM and OAM writes and reads, dots, `catch_up`,
render switches, OAM DMA, HDMA, speed switches, halts, `irq_lines`, `sync_ahead` and save/load. After
each operation both print the values, the signals and FNV hashes of `save_state` (pipeline included),
`key` and the frame, and the test requires equal bytes. `tests/test_ppucheck.py` has three tests:
- random cases (`RATBOY_DIFF_CASES`, default 3,000);
- cases that print the whole saved state on every line;
- streams captured from 15 test ROMs run in the console (`ppucapture`, `tools/ppucheck/src/capture.rt`):
  mealybug `m3_*`, dmg-acid2, cgb-acid2, and Gambatte interrupt, window, sprite, HDMA and speed-switch
  tests.

Mutation checks: changing one cycle of `ly_value` gives 29 differing lines. An object-palette change
is caught by the ROM traces and, after the generator was widened, by the random cases (437 lines).

```sh
RATBOY_OUT=<name> bash tools/build.sh ppucheck && RATBOY_OUT=<name> bash tools/build.sh ppucapture
(cd lean && lake build ratboy-ppu-check)
RATBOY_OUT=<name> RATBOY_REQUIRE_ROMS=1 python -m unittest discover -s tests -p test_ppucheck.py
```

### Theorems (axioms `propext`, `Quot.sound`; audit `RatboyCheck/AxiomsPpu.lean`)

| File | Theorems |
|---|---|
| `RenderTheorems.lean` | `exec_core`: every operation of `impl Ppu` (`Op`, 25 kinds) gives a core result and a value that depend only on the core. They do not depend on `render`, the pipeline or the picture. `run_core` lifts this to runs, and `render_irrelevant` states it for a run and the same run with any other render switches (headless included): the same machine-visible state and the same values |
| `StateTheorems.lean` | `load_save`: `load_state` of `save_state p` gives back `p`, all fields, for every well-formed `p` (array sizes, pipeline bounds). `load_save_independent`: the result does not depend on the PPU loaded into. `wellFormed_power_on` |
| `Frame.lean` | `Render.update_lcdView`/`_kept`: the renderer (state machine, fast paths, predictions, sprite sorting) changes no LCD-level field: registers, memories, events, LY counter, interrupt lines. Also `Render.update_pend` (no pixel is queued without r717's pixels), `_wy2`, `_next_m0_time`, and the same for `Predict` and `Sprites` |
| `LcdTheorems.lean` | 78 theorems. LY: `ly_event` (mod 154, +456 or 912 cycles), one dot is one line cycle (`lineCycle_dot`, `frame_pos_event`), `ly_value` reads the next line 6 cycles (10 at double speed) early and 0 on line 153. STAT mode: `get_stat_mode`, a closed form (2 → 3 → 0 per line, 1 on lines 144–153, r717's edges). Interrupts: what each event raises (`m1_event`, `lyc_event`, `m2_event`, `m0_event`, `oneshot_event`, `silent_event`), with due times. The schedules: VBlank at frame cycle 144·456−2, LYC at LYC·456−2, mode 2 at line cycle 452, each within one frame or line. Blocking: exact conditions for VRAM, OAM and palette access, and their relation to the STAT mode (`mode3_vram_blocked` …) |
| `QuickLaws.lean`, `Halt*.lean`, `QuietGb.lean` | What the quick engine needs (`RatboyModel/Quick/`): `Unit.halt_flag` (with no OAM DMA in the PPU and HBlank DMA off, the console's T-cycles commute with `set_halted`); `read_ly_before` (before the LY counter moves, reading LY is `ly_value`); `write_vram_off`/`_vblank`; `obj_oam_dma` (during OAM DMA the pipeline reads live OAM at no more than one byte, every other byte from its copy); `quiet_ppu`, which is `QuietPpu` (before the dot `next_ppu_dot` names, no dot raises an enabled interrupt or ends a frame) under `QuietGood` (the clock below 2^63; the VBlank event scheduled while the LCD is on) |
| `FifoSplit.lean` | `catch_up_pipe_lazy`: the picture part of `catch_up n` = n dots, under quick's `dots_to_event` condition (`Lazy`: no timed event before the last dot; LY increments anywhere; LCD on or off) and `PipeOk` (the pipeline on the dot grid at double speed). Also `runTo_runTo`: running the pipeline to t1, then to t2, equals running it to t2. `position_ly_event`: an LY increment does not move the pipeline's line position |
| `CatchUp*.lean` | The machine-visible part of `catch_up n` = n dots. `catch_up_off`: with the LCD off, before the frame boundary. `catch_up_idle`: with the LCD on and no event due inside the n dots; it assumes `FastRun` (each fast path, `Fast.tile_state`, equals running its states one by one) and `Runs` (the per-state run stays within the run loop's fuel and ranges; at double speed `now` and `next_m2_time` have the same parity). `runs_split`: the per-state renderer gives the same result however its budget is split. `run_loop_eq_sloop`: under `FastRun`, the real run loop is the per-state machine |
| `FrameLaw.lean` | `frameLawUpTo`: `FrameLaw` for `Unit` below a clock bound (`FrameLawUpTo`; as written, `Machine.FrameLaw` cannot hold through the wrap of the 64-bit clock): with the LCD on, a dot keeps it on and moves the frame position by one modulo 70,224, and VBlank starts exactly at frame cycle 144·456 − 2. It assumes `GoodDot` (the mode-0 and HDMA predictions land after the event being run). `frameLawUpTo_quiet` holds without it when no mode-0 STAT event and no HDMA are scheduled. `vblank_once_upTo`: one VBlank in any 70,224 dots. `post_boot_quiet` and `lcd_on_base`: post-boot and the LCD-on edge establish the invariant. The whole machine uses these in `Machine/ConsoleFrame.lean` |
| `PredictPos.lean`, `LoopEnds.lean`, `CallsSettle.lean` | The event loop ends. `predict_gt`: the predictor (`predicted_next_xpos_time`) returns a time at least one step after the renderer clock. `evs_step` (`GoodPpu.EvsStep`): every memory event leaves each event slot after its own time or unchanged, and moves its own slot after that time. `loop_ends`: from the loop invariant `LI c B`, `update_loop 10000` runs every event due up to `c` within its fuel (at most 179 steps). `good_afterDot'` is `good_afterDot` with no event-loop hypotheses. `settle_of`/`calls_full`: catch_up's multi-dot event loop settles within its fuel (at most about 2,330 steps for n < 2^20), which discharges `Calls.settle` |
| `VramNat.lean`, `VramLcd.lean`, `VblankPut.lean` | `run_put_vblank` (`RunPutVblank` for `Good`): with the pixel pipeline off, a VRAM store commutes with the dots before `ly_time` and before the renderer's wake-up position (`Wake.lean`, `now + step·(−cycles)`; quick's `vram_until` checks it). Only the renderer's run reads VRAM; before the wake-up position no renderer call runs a state, and the events, the LY counter, the predictor, the sprite tables, `flush` and `refresh_ev_next` commute with replacing VRAM (`vram_nat`, a copy of `oam_nat`) |

In progress:
- discharging `GoodDot` (FrameLaw), `FastRun` and the quick engine's hypothesis shape for the
  core part of catch_up (an event on the last dot; LY increments inside);
- that the invariants these theorems assume (`QuietGood`, `Lazy.sync`, `PipeOk`, well-formedness)
  hold on every reachable state.

### Formal link

The specifications are in `crates/ppu/specs/`. `PpuState`/`PpuAbs` hold the state, and there is one
module per Rattle module. The Lean side is `Ppu/Link*.lean`, with `PortLink.absCore`; see "PPU link
conventions".
- Linked both ways: all of `lycnt.rt` (7 functions), all of `irqs.rt` (13), `palette.rt` (6 of 8),
  the render helpers `shl_ds`, `vram_at` and `oam_at`, and the console port methods (`Ppu/Link.lean`).
- `render.rt` and `fast.rt` (`Ppu/LinkRender*.lean`, `Ppu/LinkFast.lean`). The model and the specification
  use different number types, so the links hold under bounds that keep the model's words from wrapping.
  `Ppu/RunBounds.lean` states the renderer's part (`Bnd`: tile, pixel and sprite counters) and proves
  `dispatch`, `run`, `update` and `set_lcdc` keep it, so `run_link_bnd` and `update_link_bnd` assume it
  only at entry, with the line's times (`Time`) and, for `update`, a clock and budget far from the `i64`
  range. That every reachable state has these is not proved yet.
- `lcd.rt`, `predict.rt` and the `lib.rt` port methods that run the LCD (`Ppu/LinkPredict.lean`,
  `Ppu/LinkLcd*.lean`, `Ppu/LinkPortLcd.lean`). Those links take the runs of `Lcd.update` they make
  as hypotheses (`CatchL`, `UpL`). `Ppu/LinkLcdOk.lean` discharges them from `LcdOk`: `Bnd`, LY at
  most 153 and, with the LCD on, an LY time in `[912, 2^61)`. It proves the event loop keeps these
  (`loop_ok`), and it drops `update_link`'s budget-overflow hypotheses, because the specification wraps
  the budget as `Int64` does. So `catch_up_ok`, `cpu_read_ok`, `cpu_write_ok`, the blocking queries and
  every port method (`read_ok`, `peek_ok`, `write_ok`, `dot_ok`, …) need only `LcdOk`, plus the clock
  room `cc < 2^60` for writes. `Ppu/GoodSpeed.lean` derives the frame position after the speed
  switch's catch-up from `Good`: `set_double_speed_good` needs only that, at double speed with the LCD
  on, the LY event is at most a line after the clock. Right after a `sync_ahead` it can be 2 cycles
  further, and `frame_cycles` would then wrap. `Ppu/GoodLy*.lean` grade that fact (`G k`: at most
  `912 + k` after the clock): a dot lowers the grade by 2, operations that catch up to the clock keep
  it, register writes and `sync_ahead` raise it to at most 2, and the switch into double speed leaves 8.
  `Ppu/GoodPush.lean`: the FF40-FF4B pipeline queue never moves the pipeline's clock, so the pipeline
  stays on the dot grid (`Fal`) and `PipeOk` holds after a register write.
- `crates/ppu` is `#![total]`: no panic or overflow abort and no endless loop, for any state and
  input. Where a loaded state no console reaches would have aborted, sprite-list, OAM and VRAM
  indices beyond the arrays read 0 and drop writes (as the specification's `at` and `set` do), and
  clock and line counters wrap.

## Sound unit (`RatboyModel/Apu/`)

`Ratboy.Apu` mirrors `crates/apu` (`Units`, `Channels`, `Gsr`, `Apu`, `State`), one function per
Rattle function: the four channels, the frame-sequencer clock `cc`, register reads and writes with
their masks, NR52 power, the speed switch (`lu_odd`), the CGB-C PCM12 read glitch of the pulse
channels, `run`, `post_boot` and the save state. `u64` counts are `Nat`; `i32` is `Int32`.
Not modelled: `ApuModel`'s unused predicates and `set_output`.

`tools/apucheck` and `ratboy-apu-check` replay random operation streams (writes, ticks, `run`, DIV
resets, speed switches, reads, corrupted save states); after every operation they print the whole
saved state, PCM12/34, the levels and $FF10-$FF3F. 3,000 cases (174k lines) and, once, 20,000 cases
(1.15M lines) were identical (`tests/test_apucheck.py`).

Theorems (axioms `propext`, `Quot.sound`; audit `RatboyCheck/AxiomsApu.lean`):

| Theorem | Statement |
|---|---|
| `Gsr.run_eq_ticks` | `g.run n = g.ticks n` when the pulse periods are not 0 (`g.WF`) |
| `Gsr.WF_applies`, `run_eq_ticks_reachable` | every state reached from power-on by ticks, runs, writes, DIV resets and speed switches is `WF` |
| `Gsr.read_mask`, `read_write_only` | every `READ_MASK` bit of $FF10-$FF2F reads 1; write-only registers read $FF |
| `Gsr.power_off_reg` | NR52 = 0: channels and DACs off, NR10-NR51 zero, NR52 reads $70, wave RAM kept; length counters full on a CGB, kept on a DMG |
| `Gsr.power_on_keeps_lengths`, `write_off_cgb` | power-on keeps the length counters; a powered-off CGB ignores writes |
| `Length.until_toInt`, `Gsr.length_ch2`/`3`/`4` | a counter expires at its `count`-th multiple of $2000; with no write the channel is on after `n` steps iff it was and `n` is less than that distance |
| `Gsr.sequencer_period` | `cc` is back after $10000 dots and not before |
| `Apu.load_save`, `key_inj` | `load_state` of `save_state` gives the unit and offset back; equal keys, equal units |
| `Gsr.agb_wave_read`, `agb_wave_write` (with `agb_wave_index`) | on the Game Boy Advance family (`agb`), while channel 3 plays, $FF30-$FF3F read $FF and writes change nothing |

### Formal link

The route of "The formal link": `crates/apu/specs/*.antt` (exported to `RatboyModel/Spec/Apu*.lean`),
`ensures` on the Rattle functions, and `Link*.lean` proving the model equal to the exported
definitions. `absCore`/`absApu` map the model's state to the specification's.

| Theorem | Statement |
|---|---|
| `tick_eq`, `write_eq`, `read_eq`, `levels_eq`, ... (`LinkUnit`, `LinkWrite`) | ticks, register writes and reads, NR52, DIV reset, speed switch, levels, construction and post-boot |
| `run_eq`, `apu_run_eq` (`LinkRun`) | `run dots` is the specification's `apu_run`, which mirrors `gsr/run.rt` (quiet stretches in one go), for every `u64` `dots` |
| `spec_run_eq_ticks` (`LinkRun`) | so on every state with nonzero pulse periods, `Apu::run`'s specification is `dots` ticks of it |
| `Apu.save_state_link`, `key_link`, `load_state_link` (`LinkState`) | the state bytes, and what loading them leaves (unit, offset, answer, on any input), are the specification's `apu_save` and `apu_load` (`specs/ApuFlat.antt`), which `state.rt` carries as contracts; with them the model's `load_save` and `key_inj` speak of the code |

## Building and checking

On Windows, with the toolchain on F: (nothing is installed on C:):

```sh
export ELAN_HOME='F:\ratboy-ref\lean\elan'
export PATH="/f/ratboy-ref/lean/elan/bin:$PATH"
cd /d/PKM/ratboy/lean
lake build                                                   # model, facts, scenarios, axiom audit
./.lake/build/bin/ratboy-cpu-check.exe 'F:\ratboy-roms\sm83\v1'      # all 500,000 cases, a few seconds
./.lake/build/bin/ratboy-cpu-check.exe 'F:\ratboy-roms\sm83\v1' 100  # first 100 cases of each file
```

`lean/.lake` (about 16 MB) is ignored by git.

## Shape of the model

The model is the transition system of [design.md](design.md):

```
powerOn : Cart × BootRom × InitData × PowerOn → Gb
cycle   : Gb → Input → Gb × Output
```

Every definition is a total function on plain data: no `partial`, no `IO`, no `sorry`, no axioms
beyond Lean's `propext` / `Quot.sound` / `Classical.choice`. Totality is therefore not a theorem to
prove but a condition of compiling. (`partial` appears only in the checker's JSON reader.)

Names follow the Rattle code: one Lean namespace per crate, one function per Rattle function, the
same field names. A reader can audit the two side by side, and a later generated model can be
diffed against this one. `u8`/`u16` are `UInt8`/`UInt16`, which wrap as the registers do.

### Components

Each is a structure with its own step functions; chips talk through values, as in the crates.

| Lean | Mirrors | State | Step |
|---|---|---|---|
| `Ratboy.Cpu` | `crates/cpu` | `Cpu` | `pins`, `clock data irq`, `ack` (one M-cycle) |
| `Ratboy.Cart` | `crates/cart` | `Cart` = ROM, `Mbc`, RAM, battery, RTC | `read`, `write`, `tick` (32768 Hz), `power_cycle` |
| `Ratboy.Timer` | `gb/timer.rt` | 16-bit counter, TIMA/TMA/TAC, reload phase | `tick` (one T-cycle) returning edges; register writes |
| `Ratboy.Ppu` | `crates/ppu` | registers, mode/line/dot, VRAM, OAM, palettes, fetcher/sprite latches | `dot`, `read`, `write`, `irq_lines`, `dma_write` |
| `Ratboy.Apu` | `crates/apu` | four channels, frame sequencer, wave RAM | `tick`, `frame_seq_step`, `read`, `write`, `levels` |
| `Ratboy.Gb.Bus` | `gb/bus.rt` | (decode only; open-bus latches live in `Gb`) | `cpu_read`, `cpu_write` |
| `Ratboy.Gb.Dma` | `gb/dma.rt`, `hdma.rt` | OAM DMA and HDMA/GDMA registers and progress | `begin`, `start`, `copy_cycle` |
| `Ratboy.Gb.Power` | `gb/power.rt`, `init.rt` | `PowerOn`, power line, stall | `fresh`, `settle`, `hard_reset`, `off_cycle` |
| `Ratboy.Gb` | `gb/lib.rt`, `clock.rt` | all of the above plus WRAM, HRAM, IE/IF | `cycle` |

`cycle` keeps the order of `clock.rt`: inputs and STOP wake, DMA step, the CPU access, the IE & IF
sample and `Cpu.clock`, then four T-cycles (timer edges, serial, then one or two ticks each: PPU
dot and APU every second tick, cartridge crystal every 256th).

Two points differ from the CPU and MBC5 written so far, and matter for the rest:

- **Memory.** VRAM, WRAM, OAM and cartridge RAM are `ByteArray`. Proofs about them need a few
  `get!`/`set!` lemmas (write them once in `RatboyModel/Mem.lean`). ROM and boot ROM are part of
  the state value but no function writes them; prove that once (`cycle_rom`).
- **Output** is produced by separate functions of the state where possible, so that state theorems
  never mention pixels or samples. Where the output is produced inside a step (serial bytes, pixels)
  it is returned, never stored.

The PPU and APU are being reworked toward Gambatte-Speedrun r717, including its event-time
bookkeeping. Model them **last**, after their Rattle code stops moving. Lean files that derive from
r717 carry the attribution header AGENTS.md requires (the repository is GPL-2.0-only).

## The formal link

Facts the links of several components share (bit operations and tests on machine integers as
operations on `Nat`, the exporter's integer operations, list indexing) are in
`RatboyModel/LinkLemmas.lean`, once.

The route is ratnes's:

1. `crates/cpu/specs/*.antt` state the functions as `abbrev` definitions.
2. The Rattle functions carry `ensures { … specs.f … }`, proved by the compiler.
3. `tools/lean/export.py` (from ratnes) translates the specs to Lean, definitions only, each file
   stamped with its source's git blob hash.
4. Lean proves the model equal to the exported definitions.

So: Rattle function = AnTT spec (checked by AnTT), Lean spec = AnTT spec (trusting the exporter and
`RatboyModel/Prelude.lean`), model = Lean spec (checked by Lean).

### The chain for the CPU

| Spec (`crates/cpu/specs/`) | Lean (`RatboyModel/Spec/`) | Contents |
|---|---|---|
| `State.antt` | `State.lean` | `Core`: every field of `Cpu`, with `u8`/`u16` as numbers |
| `Alu.antt` | `Alu.lean` | results and flags of the ALU |
| `Regs.antt` | `Regs.lean` | register access and scheduling of the next M-cycle |
| `Step.antt` | `Step.lean` | every `exec_*` and interrupt function, and `clock` |
| `Abs.antt` | not exported | the implementation's `Cpu` as `Core` (renames constructors, nothing else) |

- **Implementation = spec.** `Cpu::clock` has
  `ensures { specs.abs.core self.new ≡ specs.step.clock (specs.abs.core self.old) «data» irq.pending }`,
  and every function under it has the same kind of clause. No proof is written by hand: the default
  tactic `auto` proves every goal. A wrong spec is rejected (checked by changing one opcode or flag
  constant, which leaves that function's goal open).
- **Model = spec.** `clock_eq : abs (clock c data irq) = Spec.Step.clock (abs c) data.toNat irq.pending.toNat`.
- **Totality.** `crates/cpu` is `#![total]`: no panic, no endless loop, no IO, for any state and input.
  The one recursion (HALT's overlapped fetch) has its sizes in `proofs/Invariants.antt`.
  `acknowledge` is a chain of `if`s rather than a loop.

Not in the chain: `pins`, `ack`, `jump`, `with_regs`, `power_on`, `leave_stop` and the other small
methods of `Cpu` (the model has some of them, by transliteration), and the CPU's savestate code if any.

### The chain for the cartridge

`crates/cart/specs/` (`CartState`, `CartMbc`, `CartRtc`, `CartHuc3`, `CartBoard`, and the unexported
`CartAbs`), exported to `RatboyModel/Spec/Cart*.lean`; `RatboyModel/Cart/Link.lean` proves the model of
`RatboyModel/Cart/` equal to it (audit: `RatboyCheck/AxiomsCart.lean`, `propext` and `Quot.sound`).

- **Linked:** every board's register writes, bank selection and RAM window; the MBC3 clock (tick,
  advance, latch, read, write); the HuC3 microcontroller and its clock; on the whole cartridge
  `window`, `read`, `read_driven`, `write`, `tick`, `advance`, `reset_registers`, `power_cycle`, `rumble`.
- **Conditions:** the ensures hold with the `r717` flags off (`specs.abs.hardware`), as `lib.rt`
  `build` leaves them; the specification does not describe the r717 paths. The Lean theorems for
  `advance` and `advance_seconds` need fewer than 10^18 ticks or seconds (the Rattle counters are `u64`).
- **Not linked:** loading (`Cart::new`, the header), save files (`save.rt`), save states (`state.rt`),
  `key.rt`.
- **Not total:** `crates/cart` is not `#![total]` yet. Totality needs invariants on `Cart` (RAM indices
  from `window` below `ram.len()`, ROM at least 32 KiB), measures for the loading loops, and either
  total r717 paths or their removal.
- Hand-written proofs are needed only for the two `&mut` dispatches (`proofs/Lib.antt`: `write_register`
  and `reset_registers`); loop invariants are in `proofs/Invariants.antt`.

### The chain for the timer

`crates/gb/specs/GbTimer.antt` (with `GbAbs`), exported to `RatboyModel/Spec/GbTimer.lean`;
`RatboyModel/Timer/Link.lean` proves every function of `RatboyModel/Timer.lean` equal to it, and every
function of `gb/timer.rt` has the matching `ensures` (audit: `RatboyCheck/AxiomsTimer.lean`).
`crates/gb` is not `#![total]`, and only the timer has specifications. To make the contracts provable,
`timer.rt` compares `Reload` with `matches!` (the derived `==` has no contract) and splits `tick`,
`write_div` and the speed switch into small methods.

One proof is computed: `not16` (`~~~x` on `UInt16`) checks all 65,536 values in the kernel, because
core's lemmas about complement use `Classical.choice`. It adds some 25 seconds to the build.

The Game Boy Advance family's TAC write (`agb_tac_tick`, docs/semantics-gb.md) is part of the same
chain: `write_tac_abs` holds for both values of `agb`, and `agb_tick_abs` links the tick condition.
The console passes `PowerOn::is_agb` (`GbIrq.written_timer`'s `agb`, `GbBusMachine.timer_written`),
so every console theorem covers both consoles. Likewise `$FEA0-$FEFF` (`GbBusMachine.read_unusable`,
`write_unusable`, `GbDmaMachine.oam_put`; `LinkBus.unusable_echo_eq`) and the sound unit's `agb`.

### The chain for IE and IF

`crates/gb/specs/GbIrq.antt`, exported to `RatboyModel/Spec/GbIrq.lean`; `RatboyModel/Gb/IrqLink.lean`
proves the IE/IF functions of `RatboyModel/Gb/Irq.lean` equal to it (audit: `RatboyCheck/AxiomsIrq.lean`).

- **Linked:** `apply_edges`, the CPU's view of `IE & IF`, the read of $FF0F, the timer, IF and IE after
  `write_if`, and the timer's latch and the cleared bit of `ack_irq`.
- **The serial port and the PPU:** `Serial::tick`, `latch_serial` (the latch `write_if` and `ack_irq`
  share), `apply_ppu_irqs` (`take_ppu_irqs` on what the PPU answers: `irq_cc`, `irq_lines` and `cc`
  are inputs, not specified), `release_held`; `RatboyModel/Gb/FlagsLink.lean` proves the console
  model's `ack_irq`, `write_if` and `take_ppu_irqs` equal to them.
- **T-cycle:** `counter_t` (timer, serial, IF). The rest of `t_cycle` is the PPU, APU and cartridge
  ticks, which are not specified here.
- **Address decode:** `write_irq_register` / `read_irq_register` ($FF04–$FF07, $FF0F, $FFFF), linked
  to the console model's `write_io_low` / `read_high` and to `Irqs.write` / `read`.
- **Invariant:** a running serial transfer has `0 < left ≤ 4096` (`SerialBound`), kept by `tick`, the
  SC write, the DIV write and the latch.
- Audit: `RatboyCheck/AxiomsFlags.lean`.

### Commands

From Git Bash at the repository root:

```sh
# Rattle proofs of crates/cpu, in the sandbox. A trial: reports open goals, writes no theorem.
# First run about 1 minute (logic and std contracts), then about 10 s; memory about 3 GB.
RATBOY_MEMORY=8G bash tools/build.sh run python3 -B /ratnes/tools/lean/trial.py crates/cpu
# one function, without the functions it uses (names as the compiler prints them: alu-add)
RATBOY_MEMORY=8G bash tools/build.sh run python3 -B /ratnes/tools/lean/trial.py crates/cpu --only alu-add --no-callees
# the verdict for the library: write the theorem and type check it
RATBOY_MEMORY=8G bash tools/build.sh run python3 -B /ratnes/tools/lean/trial.py crates/cpu --full
# export the specs to Lean; --check fails if the generated files are stale (needs Python: use WSL)
wsl -e bash -lc 'cd /mnt/d/PKM/ratboy && python3 tools/lean/export.py'
wsl -e bash -lc 'cd /mnt/d/PKM/ratboy && python3 tools/lean/export.py --check'
# Lean side: model = spec
cd lean && lake build
```

`.github/workflows/proof.yml` runs `export.py --check` and `trial.py --full` for `crates/cpu` and
`crates/cart` and `crates/gb` on every push that touches them, `tools/lean` or `tools/ci`. `tests/test_lean_export.py` runs the check in the
test suite.

`--full` is what Bazel does for a library: the `theorem` step, then the `typing` step. `typing` needs
`--contracts` of every crate below; without them it fails with "the MIR of … fails its type check with
`--max-type-depth 128`", whatever the depth. Nothing is linked: a whole-program verdict would need the
other crates proved too.

### Extending it

- A new or changed CPU behaviour: change the Rust, `specs/*.antt` and the model, export, and run the
  three checks. `clock_eq` fails if the model and the spec differ; the trial fails if the code and the
  spec differ.
- Another crate: a `BUILD.bazel` if it has none, the same files, its root
  modules added to `CRATES` in `tools/lean/export.py`. Spec module names are shared by all crates. `State`-like spec records keep the
  ensures short; an `Abs.antt` that only renames keeps the specs exportable.
- Contract notes: a `&Cpu` argument is `cpu.now`, a `&mut Cpu` `cpu.old` / `cpu.new`; a caller sees only
  its callee's `ensures`, so annotate bottom-up; `data` is a reserved word (write `«data»` in contracts);
  a multi-line clause starts on the line below `{`; `proofs/Lib.antt` must export `auto` as
  `default_tactic` with `pub`.
- Lean notes: after `split` or `cases` on a field, `rw` also rewrites that field inside record updates
  of `abs c`; rewrite only the condition (`nb`, `sb` in `Link.lean`) or prove a lemma for every value of
  the flag and apply it.

### The PPU's local port methods

`crates/ppu/specs/PpuPort.antt` specifies the `lib.rt` methods that do not run the timing core:
`is_cgb`, `cc`, `irq_lines`, `irq_cc`, `hblank_started`, `take_hdma_request`, `vblank_started`,
`lcd_on`, `hdma_enabled`, `dma_write`, `vram_dma_write`, `set_halted`, `set_stopped`,
`set_hdma_in_progress`, `refresh_ev_next`, `disable_hdma`, `set_compat`, `load_extra_oam`,
`load_palettes`, `push_pixel` and `flush`. The functions are over the state record `PpuCore`
(`PpuState.antt`; `PpuAbs.antt` maps the implementation to it). The clauses also say that the
render switch and the pixel pipeline are kept. `Ppu/Link.lean` proves the Lean model equal to the
same functions (`absCore` in `Ppu/AbsCore.lean`; audit `RatboyCheck/AxiomsPpuPort.lean`: only
`propext` and `Quot.sound`).

The methods that run the timing core (`sync_ahead`, `read`, `write`, `peek`, the OAM blocking
tests, `hdma_period`, `enable_hdma`, `set_oam_dma`, `set_double_speed`, `oam_bug`) have no
contract yet: theirs will compose the specifications of `lcd.rt` and `render.rt`.

### PPU link conventions (`crates/ppu`, owner `lean-ppu`)

The chain is the CPU's, one module at a time. The worked example is `lycnt.rt`: specification
`crates/ppu/specs/PpuLycnt.antt`, clauses in `lycnt.rt`, export `RatboyModel/Spec/PpuLycnt.lean`, and
the Lean side in `RatboyModel/Ppu/LinkCore.lean`. `irqs.rt` (`PpuIrqs`) and `palette.rt`
(`PpuPalette`, with loop invariants) follow the same rules.

- **Files.** Module `foo.rt` gets `crates/ppu/specs/PpuFoo.antt` and `RatboyModel/Ppu/LinkFoo.lean`.
  `specs/Lib.antt` gets `pub mod PpuFoo` and `pub use Rattle.ppu.specs.PpuFoo as foo`; the alias is
  the Rattle module name: `lycnt`, `irqs`, `palette`, `render`, `lcd` … Make that edit atomic, as one
  scripted insertion that keeps every other line. Add `"PpuFoo"` to the `"ppu"` list of
  `tools/lean/export.py` and run the exporter in WSL. Loop invariants go in
  `crates/ppu/proofs/Invariants.antt`, one record per function (`loop-i = λ now. …`).
- **State.** There is one state record: `PpuCore`, every field the timing core uses (`PpuState.antt`,
  the Lean model's `Ratboy.Ppu.Core`), plus `PpuFifo`, and `PpuState = { core; render; fifo }`. In a
  clause, the abstraction is `specs.ppu_abs.core p.now` for `p: &Ppu`, and `p.old`/`p.new` for
  `&mut Ppu`. On the Lean side it is `PortLink.absCore` (`Ppu/AbsCore.lean`). The picture is
  `PpuVideo` (`PpuVideo.antt`, `Ppu/AbsVideo.lean`). Never add a second abstraction of `Ppu`.
- **Names.** A spec function has the Rattle function's name. If a `&mut Ppu` function also returns a
  value, the new state is `f` and the value is `f_result`, both functions of the old state; the
  clause is `(core p.new ≡ specs.m.f (core p.old) …) × (result ≡ specs.m.f_result (core p.old) …)`.
  `irqs.rt`'s `ms_set`/`*_flag` predate this rule. Pure helpers that several modules need are
  imported from the module that owns them, never redefined:
  - `PpuLycnt`: `w64`, `sub64`, `shl_ds`;
  - `PpuPalette`: `at` (list index, 0 outside);
  - `PpuIrqs`: `ev_at`, `disabled`;
  - `PpuRender`: `vram_at`, `oam_at`.
- **Pixel pipeline.** The Lean model writes its functions as `(p : Ppu) (f : Fifo) → Fifo` (`p` is
  read only). Their specs have the same shape, `PpuCore → PpuFifo → … → PpuFifo` (plus `PpuVideo`
  where pixels are made). `render`, which is not in `PpuCore`, is an extra `Bool` argument where it is
  read (`fifo::run`). Their clauses say every other field is kept (`specs.ppu_abs.ppu p.new ≡ record
  (specs.ppu_abs.ppu p.old) { fifo = … }`). `PortLink.absFifo` (`Ppu/AbsFifo.lean`) is the Lean twin
  of `specs.ppu_abs.fifo`.
- **Kernel depth.** An exported spec that branches (`match`) on a comparison involving `w64`/`sub64`
  (which add `2^64` to a variable) can make the kernel report "deep recursion" when it is unfolded
  (`simp only [Spec.f]`, `unfold`, even `f.eq_1`). The workaround is in `LinkCore.lean`
  (`next_line_cycle_body`, `lyc_reg_change_spec`): rewrite the generated matcher with a closed
  equation (`Spec.g.match_N = fun b x y => pick b (x ()) (y ())`) before unfolding.
- **Numbers.** Every integer is ℕ, except `i64`, which is ℤ.
  - `wrapping_add`/`wrapping_sub` and `as` truncation are written modulo the width: `w64 x` and
    `sub64 a b = (a + 2^64 − b) % 2^64`; `x % 256` for `as u8`.
  - Rattle's checked `+ - *` (they abort on overflow) are plain ℕ operations. The clause is proved on
    the paths that return, and it agrees with the code there.
  - The Lean model wraps everywhere. A Lean link theorem therefore carries the no-overflow
    hypothesis that the checked operation implies, e.g. `cc.toNat + 6 < 2^64` for `ms_lyc_change`,
    or `p.ly.toNat ≤ 153` where Rattle computes `153 - ly`.
  - The clock `cc`, event times and `ly_time` are `u64` that never wrap in a run (2^64 cycles is
    about 300,000 years). `DISABLED = 2^64 − 1` is a marker, not a time. Link theorems may assume
    times below, say, 2^63.
- **Arrays.** Index with `opt (get_elem? l i)` and a pattern-defined `opt`, as `ev_at` and `at` do,
  or the prover does not match Rattle's indexing. Writes use `set l i v`; loops are structural
  recursion on ℕ (`f_upto zero … = …; f_upto (suc k) … = step (f_upto k …) k`) with the matching
  loop invariant.
- **Reserved names.** A spec parameter cannot be called `cc` (the exporter reserves it), so use `t`.
  `data` is an AnTT keyword, so use `d`, or `«data»` inside a clause.
- **Lean side.** Write one theorem per function, `f_link`:
  `absCore (M.f p …) = PpuFoo.f (absCore p) (… .toNat)`, or `(M.f p …).toNat = …` for values. The
  model in `RatboyModel/Ppu/` never changes for a proof; equation lemmas are fine. The model is the
  reference for every Rattle line: it is differential-tested bit for bit (`tests/test_ppucheck.py`).
  Only `propext` and `Quot.sound` are allowed (no `bv_decide`, no `native_decide`). Several core
  lemmas use `Classical.choice`: `Array.extract_size`, `Array.getElem_extract`,
  `Array.toList_extract`, `Nat.and_two_pow_sub_one_eq_mod`, `Nat.testBit_two_pow_sub_one`.
- **Frame clause.** Every timing-core `&mut Ppu` function that a `lib.rt` method reaches carries a
  second clause, `ensures { (p.new.render ≡ p.old.render) × (p.new.fifo ≡ p.old.fifo) }`, next to
  its core clause, so the methods can show that the render switch and the pixel pipeline are kept.
- **Post-call parameter.** Inside `crates/ppu` every clause relates `p.new` to a specification of
  `p.old`; there is no other hidden state. The console's specifications take the PPU after a
  timing-core call as a parameter (above), and this link closes that.

### The formal link for `crates/quick/src/lib.rt`

Specification: `crates/quick/specs/QuickLibStep.antt` (and `QuickLib.antt`). Lean: `Quick/LinkLib.lean` proves
the model (`Quick/Lib.lean`, `Loop.lean`) equal to it for `plain_pc`, `m_ticks`, `cycles_to`, `runnable`,
`hdma_on`, `plain`, `plain_but_dma`, `leave_halt`, `skip_halt`, `skip_stall`, `complete`, `halted_cycle`,
`ppu_cc_now`, `ly_now`, `vram_until`, `wram_at` and `touches_apu` (audit `RatboyCheck/AxiomsQuickLib.lean`).
`complete` and `halted_cycle` are stated away from HALT's check M-cycle (`hdma::halt_check` has no contract).
The Rattle contracts compile but have not passed a trial yet. Not linked: `quick_cycle`, `dma_cycle`,
`behind_cycle`, `step`, `quick_run`, `run` and their catch-ups (they need specifications of `behind.rt`,
`dma::begin` and `Gb::cycle`).

## Properties, in order

1. **Totality.** Done by construction for what exists.
2. **The CPU spec equals the implementation** ("The formal link"): done up to `Cpu::clock`.
3. **CPU invariants**: F's low nibble stays zero (not proved); `step` stays within each
   instruction's length and every instruction ends within 6 M-cycles (follows from `Timing.lean`,
   except STOP and HALT).
4. **Cartridge**: ROM never changes; RAM size never changes; RAM changes only by a CPU write to
   $A000–$BFFF with RAM enabled (proved for MBC5).
5. **Save-RAM persistence under hard reset at instruction boundaries**: for any state at a boundary,
   `hard_reset` preserves cartridge RAM and RTC and yields a state that otherwise depends only on
   `PowerOn`, `InitData`, the ROM and the tick phase. Corollary used by the route: a RAM write
   survives iff its instruction started before the cut (semantics-power.md). The MBC5 half is
   proved (`Cart.power_cycle_keeps_battery_ram`); the console half is `hard_reset_eq` and
   `save_survives_iff` ("Console"), for hard reset at any M-cycle.
6. **For the route search**:
   - `key` soundness: equal keys give equal keys and outputs under the same input. Search pruning
     rests on this.
   - Determinism is free (functions); *input locality* is not: the game reads buttons only through
     JOYP, so two inputs that agree on the selected lines give the same step. This bounds branching.
   - `quick = cycle^n` for whatever fast path exists, before any bound uses it.
   - Instruction-level summaries: running straight-line code from WRAM/ROM with interrupts off
     takes the table's M-cycle count. Lower bounds on route segments are sums of these.
   - The SRAM effect of the SAVE routine as a function of where the reset cuts it.

   Game facts (addresses, routines, route rules) go in a separate library (kept outside this repository) that
   imports the model; the model never imports it, and no ROM bytes are committed. A proof about a
   particular ROM takes the ROM as a hypothesis (with its hash).

## Validating the model

1. **SingleStepTests** (`ratboy-cpu-check`): per case, every M-cycle's address, data and direction,
   then registers, flags, IME, EI and RAM. Same conventions as `tools/cpucheck`. Mutation control:
   dropping the carry from the half-carry in `add` gives 261 failures.
2. **Scenarios** (`RatboyCheck/Scenarios.lean`): the twelve interrupt/HALT/EI cases. They pin the
   model against the implementation's reading of the sources, not against hardware.
3. **Cartridge**: `#guard` checks now. Next: a differential that drives `crates/cart` and the model
   with the same pseudo-random reads, writes and power cycles (needs a `tools/cartcheck`, which is
   outside `lean/`).
4. **Whole console**: once `Gb.cycle` exists, a `ratboy-run` Lean executable that takes a ROM,
   power-on data and a `.rbm` movie and writes the oracle dump format (docs/interfaces.md, "Oracle
   dump format"). Compare byte for byte with `ratboy run --dump` and with `gsr-oracle`
   (docs/oracle.md). Before that, component dumps: timer against mooneye `acceptance/timer`.
   Compiled Lean will be much slower than the Rattle build; thousands of frames are the realistic
   range, not whole runs.

## Console glue: ownership

- `lean-console` owns `Gb/Console.lean` (the shared record `Ratboy.Gb.Gb P A`, the plain data of
  every part including `OamDma` and `Hdma`, and the PPU/APU interfaces `PpuPort`/`ApuPort`) and
  `Gb/{Bus,Serial,Joypad,Power}*.lean`.
- `lean-dma` owns `Gb/{Dma,Hdma,Speed,Clock}*.lean`: the functions on that record. A further PPU
  operation it needs goes into its own class extending `PpuPort`, not into `Console.lean`.
- `Gb/Bus.lean` cannot import those files (they import it, as `dma.rt` and `hdma.rt` call
  `bus.rt`), so the calls from `bus.rt` into them are the fields of `Ratboy.Gb.BusHooks`
  (the OAM DMA conflict read and write, `dma_write`, `hdma_write`, `lcd_turned_on`,
  `take_ppu_irqs`), which `lean-dma`'s functions fill in.
- `lean-machine` owns the whole machine: `RatboyModel/Machine.lean` and `RatboyModel/Machine/*.lean`
  (the top-level `cycle`, `power_on`, `key`, the interfaces `MachinePpu`/`MachineApu`, the sound
  unit's instance, the whole-machine theorems), `RatboyCheck/Machine*.lean`, the dump executable
  `ratboy-machine` (`RatboyMachineMain.lean`) and `tests/test_lean_machine.py`. It composes the
  files above and edits none of them.

## The whole machine (`Ratboy.Machine`)

The Game Boy is **one** transition system, `RatboyModel/Machine.lean`. The components above are its
parts, not separate models: every theorem in this section is about the composed `cycle`, and it is
the reference that `quick` and every other system theorem are stated against.

```lean
-- state: the complete record of Gb/Console.lean (CPU, PPU P, APU A, cart, timer, DMA/HDMA,
-- speed, serial, joypad, WRAM/HRAM/FEA0, IE/IF, boot latch, power, stall, tick phase, counters)
Ratboy.Gb.Gb P A
-- generic in the chips: [MachinePpu P] (DmaPpu + dump accessors) [MachineApu A] (ClockApu + levels)
Ratboy.Machine.power_on : Cart → ByteArray → InitData → PowerOn → Gb P A
Ratboy.Machine.cycle    : Gb P A → Input → Gb P A × Machine.Output
--   = Gb.cycle Clock.m_cycle (lib.rt Gb::cycle: buttons, power::settle, off_cycle | m_cycle)
Ratboy.Machine.run      : Gb P A → List Input → Gb P A          -- a movie
Ratboy.Machine.steps    : (Nat → Input) → Nat → Gb P A → Gb P A
Ratboy.Machine.key      : Gb P A → Gb P A                       -- the state without counters
Ratboy.Machine.Console  := Gb Ratboy.Ppu.Unit Ratboy.Apu.Apu    -- the concrete machine
```

`cycle` follows `lib.rt` and `clock.rt` exactly: the joypad lines take the input's buttons,
`power::settle` acts on the power line, then `power::off_cycle` or `clock::m_cycle` (prologue, OAM
DMA step, the CPU's access, `IE & IF` sampled and `Cpu.clock`, acknowledge, STOP/speed switch, then
four T-cycles of system counter, serial and one or two ticks — a PPU dot, its interrupt requests,
the VBlank bookkeeping and an APU tick on every second tick, the cartridge crystal on every 256th —
or an HDMA/GDMA service M-cycle), and `m_cycle_tail`. `Machine.Output` is the serial bytes and the
M-cycle's DAC levels; the picture is read from the state (`MachinePpu.frame`: the PPU model's
`Unit` holds the PPU and the frame it draws). `set_render` (`want_video`) is left out: it changes
only output.

| File | Contents |
|---|---|
| `Machine.lean` | `Output`, `power_on`, `cycle`, `run`, `outputs`, `steps`, `key`, `hard_reset`, `run_frame` |
| `Machine/Classes.lean` | `MachinePpu` (`DmaPpu` + `bg_pal`, `obj_pal`, `frame`), `MachineApu` (`ClockApu` + `levels`) |
| `Machine/Apu.lean` | the sound unit's model plugged in (`apu_model`, `Apu::with_model`) |
| `Machine/Init.lean` | `init.rt`: the `--poweron` layout and `InitData::builtin` |
| `Machine/Console.lean` | `Console := Gb Ratboy.Ppu.Unit Ratboy.Apu.Apu` |
| `Machine/Run.lean` | determinism, hard reset by the power line |
| `Machine/Save.lean` | save survival over machine runs |
| `Machine/Key.lean`, `Machine/Frame.lean`, `Machine/Blind.lean` | key soundness; the walk of `m_cycle` it rests on, and the two proof-producing tactics of that walk (`blind`, `keeps`: they build terms the kernel checks, so nothing in them is trusted) |
| `Machine/FrameStructure.lean`, `Machine/ConsoleFrame.lean` | dots, VBlank and the frame; its instance for the PPU model |

### Theorems (axioms `propext`, `Quot.sound`; audit `RatboyCheck/AxiomsMachine.lean`)

For every PPU and APU (the chips are type parameters), unless an assumption is stated.

- **Determinism.** `steps_congr`, `outputs_congr`: the state after `n` M-cycles and the outputs on
  the way depend only on the starting state and the first `n` inputs; `run_append`, `steps_add`,
  `run_eq_steps` (a movie is `steps`).
- **Hard reset, end to end.** `power_cycle_eq`: from any powered state, the power line low for
  `n + 1` M-cycles and then high gives, at the first powered M-cycle, `clock::m_cycle` of `fresh`
  (what `Gb::power_on` builds) on the cartridge power-cycled after its crystal ran through the off
  time, with the same files; only the tick phase, `blank_lcd` and the host counters carry over.
  `power_cycle_forgets`: two consoles with the same files, cartridge battery RAM/RTC (after
  `Cart.power_cycle`), counters, tick phase and `blank_lcd` are equal after it, whatever their
  volatile state. `power_cycle_keeps_battery_ram`. The instant reset `Gb::hard_reset` is
  lean-console's `hard_reset_eq` / `hard_reset_forgets`.
- **Save survival.** `save_survives_iff`: in a powered run of the machine, a write to a battery RAM
  cell (that nothing else touches and that held another value) is there after a power cut of any
  length iff the writing M-cycle ran before the cut. `cut_keeps_ram`: after a cut, battery RAM is
  what it held at the cut; `run_powered`. These are corollaries of lean-console's
  `machine_save_survives_iff` / `m_cycle_cartSteps` (`Gb/ConsoleCycle.lean`: the M-cycle reaches the
  cartridge only by the CPU's write and the crystal ticks).
- **Key soundness.** `equal_keys_same_future` (= `key_sound blind_holds`), `key_sound_steps`:
  equal keys give, under every input sequence, equal outputs and equal keys. `blind_holds`: the
  step function never reads the host counters except to update them, for every path of the
  M-cycle (stall, CPU access, HDMA/GDMA service, speed switch, STOP) and of the power line
  (`m_cycle_blind`, `cycle_blind`, one lemma per function of `clock.rt` and what it calls).
- **Invariants of every step.** `cycle_powered` (the power latch follows the input line),
  `cycle_files` (boot ROM image, power-on data, configuration and cartridge ROM never change),
  `m_cycle_powered`, `m_cycle_fixed` (also the cartridge's battery flag and RAM size).
- **Frame structure.** `tick_dot`, `tick_no_dot`, `dot_frames`: the PPU gets a dot on every second
  tick at either speed, and the frame counter moves exactly when it reports the start of VBlank
  after that dot. `cycle_ticks` (from lean-console's `m_cycle_ticks`): a powered M-cycle is
  exactly 8 ticks (4 dots) at normal speed and 4 (2 dots) at double speed, except the zero-length
  end of an HDMA transfer inside a speed switch's pause; `frame_m_cycles`: 70224 dots are 17556
  normal-speed M-cycles. `vblank_once`: for a PPU satisfying `FrameLaw inv pos vb` (on the states
  of its invariant `inv`, which dots keep, with the LCD on, a dot moves the position in the frame by
  one modulo 70224, and VBlank starts when it reaches `vb`), any 70224 consecutive dots contain
  exactly one start of VBlank (`vblanks_eq` says which). For the console's display unit
  (`Machine/ConsoleFrame.lean`, from lean-ppu's `FrameLawUpTo` in `Ppu/FrameLaw.lean`, valid while
  the PPU clock is below 2^63): `unit_vblank_once_quiet` (states with no mode-0 STAT event or HDMA
  scheduled), `unit_vblank_once` (any state of the PPU invariant; still carries lean-ppu's
  `GoodDot` hypothesis).

### Whole-machine differential test

`ratboy-machine` (`RatboyMachineMain.lean`, `RatboyCheck/MachineDump.lean`) is `ratboy run
--reference --dump` on `Console`: same options (`--boot`, `--model`, `--poweron`, `--movie`,
`--ticks/--frames/--cycles`, `--dump-every`, `--headless`), same sampling rule and the same dump
lines. The runner follows `src/main.rt` on a power cycle too: the last completed frame goes to all
0 and the carried frame buffer to the blank colour. `tests/test_lean_machine.py` runs both on a
sample of test ROMs (blargg, mooneye, Gambatte; `RATBOY_LEAN_MACHINE_ALL=1` for more), on a
synthetic movie with power cycles (with pictures) and on a prefix of the game movie (headless), and
requires the two dumps equal byte for byte. Results against the current code: the whole game movie
(10,540 frames, boot ROM, r717 power-on data, a power cycle), with pictures, as `--model cgb` and
as `--model agb`: all 10,541 lines identical, frame hashes included. 21 test ROMs × 60 frames, with
and without the picture: every line identical (the last difference, $FF77 PCM34 on blargg
`06-ld r,r`, went with the sound model's catch-up to a `crates/apu` change). Earlier differences found
by this test and fixed: blit's painting of LCD-off and held frames (`DmaPpu.paint`), the picture
surviving a power cycle (`PpuPort.carry_output`), and the runner keeping the old picture after
a power cycle:

```sh
RATBOY_OUT=<name> bash tools/build.sh dev
(cd lean && lake build ratboy-machine)
RATBOY_OUT=<name> RATBOY_REQUIRE_ROMS=1 python -B -m unittest discover -s tests -p test_lean_machine.py
```

### The formal link for `crates/gb` (Gb::cycle = spec = Lean)

The route is the CPU's and the cartridge's, bottom up:

1. The functions of `crates/gb` carry `ensures` against `crates/gb/specs/Gb*.antt`, leaves first
   (timer, IE/IF, joypad, serial, bus decode, DMA/HDMA steps, speed switch, power).
2. The chips stay abstract, as in Lean: the specs of `crates/gb` refer to the PPU, APU and cartridge
   only through their own specs, so the gb link is one theorem for every chip implementation, like
   `Machine.cycle`.
3. `Gb::cycle` carries `ensures machine` against `specs.mcycle.cycle_video` (`GbCycle.antt`), and
   `Machine/Link*.lean` prove `Machine.cycle` equal to the exported specification.
4. With the PPU's and APU's own links, the chips' operation records are their specifications, on
   both sides.

On the Lean side, step 3 holds over every PPU
and APU: `GbMachine.antt` (the whole console, the chips as operation records), `GbClock.antt`,
`GbDmaMachine.antt`, `GbBusMachine.antt` and `GbCycle.antt` follow the code's order, and
`Machine.Link.cycle_link` (`Machine/LinkPower.lean`, with `LinkAbs`, `LinkBus`, `LinkDmaOps`,
`MachineLinkClock`, `LinkCycle`) proves that `Machine.cycle` is `GbCycle.cycle`, serial bytes
included, from states whose serial transfer is in range (`SerialBound`, true from power-on).
Powering up is included (`specs/GbPower.antt`, `LinkPowerUp.lean`, on the boot state of
`LinkBoot.lean`): `cycle_link_power`, and for a whole movie `run_link`, whose only hypothesis,
`SerialBound`, holds at power-on (`power_on_bounded`) and is kept by every cycle (`cycle_bounded`).
In those specifications the display and sound units a power-up leaves are inputs.

The chips plug in (`Machine/ChipNat.lean`, generated by `tools/lean/chipnat.py`: the console
specifications commute with a change of the chips' states, for operations that agree):
`cycle_link_chips` (`LinkRealApu.lean`) for any agreeing display and sound operations, and end to
end for the sound unit: `cycle_link_apu` and `run_link_apu` say `Machine.cycle` with `Apu.Apu` is
the specification running on the APU's own specification, the one the contracts of `crates/apu`
state.

The display unit plugs in too (`LinkPpuReal.lean`, on the walk of `LinkWalk.lean`): `cycle_link_real` says `Machine.cycle` with
`Ppu.Unit` and `Apu.Apu` is the specification on both chips' own specifications (`portS`, `coreS`:
`GbMachineAbs.antt`'s `port` and `timing`, arguments cut to the width the code passes). The display
links hold on states of `Good` below the clock room, not on every state, so the naturality theorems
run on the states that are `Good`, rendering, at clock `c` (every operation but the dot keeps them),
and the functions that run a dot (`dot` up to `m_cycle`) are carried by hand with the clock budget
(`Sim`; a cycle moves the clock by at most 16). That walk is written once (`LinkWalk.lean`, namespace
`Ratboy.Machine.Link.Walk`) over `Walk.Side`: the specification's display state and dictionaries, the
invariant's last part (`Walk.Tail`: the clock, and for this instance the render switch), and the few
facts that depend on them (agreement on the `Good` states, the dot, the speed switch); `LinkPpuReal.lean`,
`LinkPpuAny.lean` and `LinkVideo.lean` are its three instances (`realSide`, `anySide`, `videoSide`), and
`LinkPpuBase.lean` holds what they share. `Ppu/FifoVideo.lean` shows the pipeline's state does
not depend on the picture. `cycle_link_real` takes `Laws` (`Good` kept by each remaining operation)
and `Good` of the state it starts from and of the state a power-up leaves; `Machine/ReachLink.lean`
discharges them (`laws`, `write_law`, from `Ppu/Good{Write,Hdma,Oam,Flip}.lean`).

**The whole run** (`Machine/ReachLink.lean`, namespace `Ratboy.Machine.Link.Real`):

```lean
theorem run_link_from_power_on (cart boot init config) (inputs : List Input)
    (room : Reach.BOOT + 16 * inputs.length + 40 < ROOM) :
    absGS (Machine.run (Gb.power_on cart boot init config) inputs) =
      (inputs.foldl (fun m i => ((Machine.cycle m.1 i).1,
          GbCycle.cycle portS coreS apuRustOps (upS (pressed m.1 i)) m.2 i.buttons.toNat i.power))
        (power_on, absGS power_on)).2            -- power_on := Gb.power_on cart boot init config
```

For every cartridge, boot ROM, power-on data, configuration and input sequence, power cycles
included, `Machine.run` with the display and sound units is the run of the exported specification on
the chips' own specifications. The one hypothesis, `room`, keeps the display clock below 2^60
(about 2^56 M-cycles). The specification's port renders; a headless console is
`Ratboy.Machine.RenderFree.run_link_headless` (`Machine/RenderFreeLink.lean`, with `RenderFree.lean`):
started with rendering off (or either setting), `Machine.run` agrees with the same specification fold
on everything but the display unit's render switch and pixel pipeline (`coreView`), and its outputs
are those of the drawing console; the hypothesis is the same `room`. No state outside the picture
depends on `render`. In the model a power cycle turns rendering on again; the emulator applies the
host's `want_video` at the start of every powered M-cycle (`clock.rt` `render_switch`). 
**The picture** (`Machine/VideoNat.lean`, `VideoPair.lean`, `LinkVideo.lean`, `RunVideo.lean`, namespace
`Ratboy.Machine.Link.Video`). `crates/gb`'s specification gives the picture an M-cycle leaves in `Output::video`
(`GbCycle.cycle_picture` and one `_picture` function per console function, with the picture operations
`GbMachineAbs.picture`; Lean twin `picS`). In Lean the display state is paired with its picture: `pairPort port pic w`
and `pairCore core pic` run the console's own functions on `P × V`, the dot and the catch-up drawing and `paint`
filling when `w` (`want_video`) asks. `VideoPair.lean` proves, for every function that draws, that the run on the paired
states is the run on the states with `X_picture` beside it (`pair_cycle_video`); the functions that do not draw commute
with the pairing by `VideoNat.lean` (also generated by `tools/lean/chipnat.py`: naturality with display
operations agreeing on everything but `paint`, `dot` and `sync_ahead`). `LinkVideo.lean` runs `LinkWalk.lean`'s
simulation on the paired states (`videoSide`) (`toPpuV u = (toPpu u, absVideo u.video)`): `cycle_link_video`. Then:

```lean
theorem run_video_from_power_on (cart boot init config) (inputs : List Input)
    (room : Reach.BOOT + 16 * inputs.length + 40 < ROOM) :
    absVideo (Machine.run (Gb.power_on cart boot init config) inputs).ppu.video =
      (inputs.foldl (fun m i => ((Machine.cycle m.1 i).1,
          GbCycle.cycle portS coreS apuRustOps (upS (pressed m.1 i)) m.2.1 i.buttons.toNat i.power,
          GbCycle.cycle_picture portS coreS apuRustOps picS (upS (pressed m.1 i)) m.2.1
            i.buttons.toNat i.power true m.2.2))
        (power_on, absGS power_on, absVideo power_on.ppu.video)).2.2
```

The model is the console that asks for the picture (`want_video = true`: the model has no switch, and its `blit`
always paints). Per step: `run_step_video`; parts of an M-cycle (for the quick engine): `body_picture_eq`,
`m_cycle_picture_eq`, `m_cycle_hdma_picture_eq`. Headless (`want_video = false`): the model's picture is not
claimed; `RenderFree.run_link_headless` and `HeadlessSpec` cover everything else, and what `crates/gb` leaves in
`Output::video` then is `cycle_picture … false` (the Rattle clause of `Gb::cycle`: no fill at frame boundaries).

**Headless links** (`Output.want_video = false`; axioms `propext`, `Quot.sound`). `Real.Inv`'s
`render = true` is needed only for `PortAgrees.render` (the model's dictionary `portOf` reads the
switch as on, `portS` reads `p.render`); every PPU link holds at either setting, and no console
specification reads `GbPpuPort.render` except `GbCycle.rendered`, `switched` and `cycle_video`.

| File | Contents |
|---|---|
| `Machine/RenderNat.lean` | generated by `tools/lean/chipnat.py`: the naturality of `ChipNat.lean` without `PortAgrees.render` |
| `Machine/RenderIrr.lean` | reading the switch any other way gives the same result (`m_cycle_irr`, `cycle_irr`, `cycle_sent_irr`) |
| `Machine/LinkPpuAny.lean` | `LinkWalk.lean`'s walk with an invariant without `render` (`anySide`, the switch read as on); `Any.cycle_link_any` is `cycle_link_real`'s statement at either setting |
| `Machine/RenderKeep.lean` | `Reach.machine_cycle_render`: a cycle in which the power does not come back keeps the switch |
| `Machine/HeadlessSpec.lean` | `cycle_video_same`, `cycle_video_sent_same`: the spec's `cycle_video` with any `want` agrees with `cycle` on `RenderFree.coreView`, serial byte included; `run_link_video`: the spec's run with `cycle_video .. want` is the model's run from `RenderFree.headless r`, on `coreView`, power cycles included; `absGS_set_render`, `first_cycle_video` |
| `Quick/LinkStepAny.lean`, `Quick/LinkSentAny.lean` | `behind_cycle_link_any`, `behind_sent_link_any`, `whole_sent_link_any`, `cycle_video_any`; the same files state the cases for a rendering unit (`LinkStep.behind_cycle_link`, `LinkSent.behind_sent_link`, `whole_sent_link`, `cycle_video_real`) |

`run_link_real` is the same from any state satisfying `Run`
(`Reach.Inv`, `SerialBound`, `ReachRun.RunInv`, `Real.Inv`); `run_step` shows one cycle keeps it.
`RunInv` (`ReachRun.lean`, kept by `ReachCycle.lean`) is the machine invariant behind `Ready`, what
the display operations need of the state around them (`ReachReady.lean`, with `ReachStp`,
`ReachYoung`, `ReachNear`, `ReachResume`, `ReachFrozen`, `ReachAck`, `ReachPowerUp`).
On the Rattle side the M-cycle is linked: `clock.rt` and the functions it calls in `bus.rt`,
`dma.rt`, `hdma.rt`, `speed.rt`, `joypad.rt` and `power.rt` carry `ensures machine`, and
`Gb::cycle` carries it for a console that is powered (`machine`), stays off (`dark`) or powers up
(`rise`, where the display and sound units are some states). The loop and branch proofs are in
`crates/gb/proofs/{Invariants,Machine,MCycle,Bus,Top}.antt`; the pixel engine's independence from
the picture is `proofs/Indep.antt`. The contracts that reach the cartridge assume
`specs.cartabs.hardware` of it and keep it.

`GbConsole.antt` / `Gb/ConsoleLink.lean` link `Serial::{idle, period, cnt_for, tick, read_sc,
write_sc, div_reset}` (`tick`'s contract is `GbIrq`'s), `Joypad::{power_on, lines_now, read}`,
`joypad::{update, write}`, `is_ppu_register`, `ppu_owned`, `unusable_index`, `wram_index`,
`compat_hidden`, `write_ff50` (the boot latch and the mode), the register latches of `write_io`
(`write_latch`), the I/O registers of `read_high` (`read_ports`), `at_boundary`, `off_cycle` and
`post_boot_regs`.

`power.rt`'s `settle`, `fresh`, `power_up` and `hard_reset` carry `ensures` for what survives (the
configuration, ROM images, power-on data, tick phase, `blank_lcd`, the reset count, the power and
stall latches; `fresh` also the cartridge) with no spec of their own: they are not exported. Not
claimed: the cartridge after `power_up` (the derived `Cart::clone` has no contract) and what the PPU
and APU hold. Also linked in `bus.rt`: `byte`, `set_byte`, `read_other` (WRAM, HRAM, IE), `write_plain`
(WRAM, HRAM; for ROM, SRAM, VRAM, OAM and sound only what stays unchanged), `write_ff50` (the idle case,
and the picture through `set_compat`) and `write_unusable` (what stays unchanged). Not linked: the
results of `bus.rt` paths that go through the PPU or the cartridge (`read_plain`, the rest of
`read_other`, `write_plain` and `write_unusable`; `write_io`'s serial and timer arms are `GbIrq`'s),
`state.rt`, `key.rt`.

The post-boot state is linked through the whole-console record (`specs/GbBoot.antt`,
`Machine/LinkBoot.lean`): `apply_io`, `post_boot` (its stages `boot_start`, `boot_fill`,
`boot_finish`) and `init.rt`'s `boot_choice` with its tables. The specification states everything
outside the display and sound units, whose states after their own operations are inputs.

### What remains for a complete formalization

- lean-ppu's `GoodDot` hypothesis of `FrameLaw.Inv`, and that no other operation of an M-cycle
  moves the PPU's frame position while LCDC is not written: with `cycle_ticks` and
  `unit_vblank_once` they give "VBlank once every 17556 M-cycles at normal speed" for the whole
  machine.
- `quick = cycle` has its own list (next section).

## quick = cycle (`RatboyModel/Quick/`)

`crates/quick` is the engine `ratboy run` uses. It is tested bit-identical with `Gb::cycle` on every
suite ROM. This section states the proof that it is the same machine and records how much of it is done.

### Where the proof lives

**In Lean, over the models.** The reference is `Ratboy.Machine.cycle`; quick is modelled in
`RatboyModel/Quick/` by transliteration, one Lean function per Rattle function, as for the other
components. Reasons:

- The reference exists as one Lean transition system, generic in the PPU and APU (`Gb P A` with
  `[MachinePpu P] [MachineApu A]`). An AnTT proof (ratnes's route: `ensures` on `quick::run` in
  terms of `Nes::cycle`) would first need functional specifications of all of crates/gb, the r717
  PPU and the APU. None of them exists, and the PPU's would be very large.
- Quick depends on PPU internals (its event times, the LY counter, when VRAM is read). In Lean those
  become explicit hypotheses: a structure of laws in the house style of `Dma.PpuLaws`, which the
  PPU model then discharges. The theorem therefore says exactly what quick assumes of the PPU and
  APU.
- The tie to the Rattle code is then the same as for the other components: quick's Lean model is
  checked against `crates/quick` by tests (`ratboy selftest`, `tests/test_quick.py`) until a formal
  link (AnTT specs of crates/quick exported to Lean) replaces them.

### The theorem

The theorem covers every PPU `P` and APU `A` that satisfy the laws, every state reached from
power-on, every input and every `Stop`. If `slow_run` (one `cycle`, then `cycle` until the stop
condition) stops after `n` M-cycles at state `g` with serial output `o`, then `quick::run` returns
`g` and `o`. Conversely, whatever `quick::run` returns is `slow_run`'s result. Each turn of its
loop runs at least one M-cycle, so the `u64` guard never runs out for `n < 2^64`. The theorem
assumes no `Output::want_audio` (`supported`); with it, `run` is `slow_run` itself.

```lean
-- RatboyModel/Quick/Sim.lean, proved for any lagging engine (no hypothesis left):
theorem loop_eq_refLoop (h : Sound q f stop) (l) (hl : q.Inv l) (fuel) (t)
    (href : refLoop f stop fuel (q.real l) = some t) : ∃ r, q.loop fuel l = some r ∧ q.real r = t
theorem refLoop_of_loop (h : Sound q f stop) (l) (hl : q.Inv l) (fuel) (r)
    (hr : q.loop fuel l = some r) : q.Inv r ∧ ∃ n, refLoop f stop (n + 1) (q.real l) = some (q.real r)
```

`quick_eq_cycle` (`Quick/Equiv.lean`) instantiates these with `f` = `Machine.cycle` at the run's
input (state and serial output), `stop` = `should_stop` on the reference state, and `q.loop` =
`run`'s loop.

### The release theorem (`Quick/QuickThm.lean`, `Quick/QuickUnit.lean`)

Axioms `propext` and `Quot.sound` (audit `RatboyCheck/AxiomsQuick.lean`).

- `QuickThm.quick_eq_cycle_x` / `slow_of_quick_x`: the theorem above for any PPU and APU, as a
  structure of quick's laws (`QuickThm.Hyps`: `Cases.Env`, `BodyLaws` with its premise `Pre` and
  `pre_ok` (the premise holds on reachable consoles), `IoLaws` with `hcs` (reachable PPUs are
  caught up), `PutLaws`, stall, DMA, VRAM store, serial, peek), from any start state whose first
  `Gb::cycle` ends in the reference invariant. `quick_run` is lib.rt `run` (`Final.quick_run_model`
  over `CaseBlock.blk`).
- `QuickUnit.quick_eq_cycle` / `cycle_eq_quick`: the same for the real display unit (`Ppu.Unit`)
  and sound unit (`Apu.Apu`), from `Gb::power_on` (= `Machine.power_on`) with the picture on or off
  (`r`; off is headless), for any cartridge, boot ROM, input, `Stop` with `stop.ticks ≤ 2^58`, and
  fuel.
- `QuickUnit.quick_eq_cycle_sane` / `cycle_eq_quick_sane`: the corollary from any start state that
  satisfies `SaneU`, with fewer than 2^58 ticks. `SaneU` is machine-link's `Reach.Sane`,
  `Reach.FinOk` (the fetch boundary), lean-ppu's `Good`, lean-apu's `Apu.WF`, the LY event near at
  double speed (`GoodLy.G 4`), run-thm's `ReachRun.RunInv`, and `Caught` (the display unit caught up
  between M-cycles). Loaded save states satisfy it (next section).
- Supporting files: `Machine/ReachApu.lean` (any invariant of the sound unit closed under its
  console operations holds on every reachable console; `Apu.WF` is, `QuickUnit.apu_closed`),
  `Quick/QuickPre.lean` (`pre_ok`: good-body's `Pre` from `Reach.Sane`, `RunInv` and the LY grade,
  through run-thm's `ready_of`), `Quick/QuickStart.lean` (single speed after `Gb::power_on`).
- Plugged in: the M-cycle body (good-body's `BodyLaws` with `Link.Real.Laws` from lcd-good's
  `good_write` and good-dma's `good_enable_hdma`/`good_set_oam_dma`/`good_set_double_speed`), the
  I/O laws (`GoodPpu.io_laws_good`), the register writes at power-on (`GoodPpu.write_law`), the bulk
  APU run (`Apu.bulk`), `obs` (`GoodPpu.obs_laws_good`), bulk PPU (`GoodBulk.bulk'`), DMA
  (`good_dma_write`), quiet (`Ppu.quiets`), `Good` and `RunInv` at the start.

The theorems have no hypothesis besides `stop.ticks ≤ 2^58` (and, for the corollary, `SaneU` of
the start state): every law quick needs of the display unit, the sound unit and the machine is proved
for these units. The last pieces were run-thm's `ReachRun.cycle_keeps` (`Gb::cycle` keeps `Good`,
the LY grade and `RunInv`, with `Good` at each of its T-cycle runs, `Reach.RunsGood`; picture on or
off), caught-on's `GoodPpu.caught_start`, and machine-link's `Reach.cycle_caught`.

**Both render settings, whole machine.** Next to the release theorem, the whole-machine link from
power-on is stated for the drawing console (`Machine/ReachLink.lean`, `run_link_from_power_on`:
`Machine.run` from `Gb::power_on` is the specification's run) and for the headless one
(`Machine/RenderFreeLink.lean`, `run_link_headless r`: from `headless r` = `Gb::power_on` with the
render switch set to `r`, the run agrees with the specification's on everything but the render switch
and the pixel pipeline, and its outputs equal the drawing console's), for every input sequence the
display clock has room for (`Reach.BOOT + 16 · inputs.length + 40 < ROOM`). `QuickUnit.start` is
`headless r`, so `quick::run` = `slow_run` covers both settings too.

**The code that runs.** `Quick/LinkRun.lean` proves the specifications of `lib.rt`'s `quick_run`,
`step`, `run` and `slow_run` (`crates/quick/specs/QuickRun.antt`, which the Rattle contracts prove
equal to the code) equal to the loop model; `LinkRunUnit.run_power_on` composes it with
`QuickUnit.quick_eq_cycle`: from power-on, `run` (quick or with sound) returns exactly the reference
run's console and serial output, at either picture setting (`start chunk ..`); a cartridge the
loader accepts, `stop.ticks ≤ 2^58`.

**The picture.** `crates/quick`'s contracts state `Output::video` too (`ensures picture` on `behind.rt`'s
`after_dot`, `ppu_dots`, `sync` and `lib.rt`'s `catch_up`, `settle`, `behind_cycle` and its parts, `step`, `run`,
`slow_run`; `rise_picture` for a power-up inside a run, with the same chips as the state), against `*_picture`
functions in `specs/QuickSync.antt`, `QuickStep.antt`, `QuickRun.antt` built on `crates/gb`'s. The engine's lazy
drawing (`ppu_dots` moves the clock and draws at the next dot) is stated as it runs, skip then one dot
(`QuickSync.stepped_picture`); that this equals the dots one at a time is `Ppu/FifoSplit.catch_up_pipe_lazy`
(through `Ppu/QuickBulk`, `GoodBulk`), so `QuickUnit.quick_eq_cycle` already equates the display unit's picture.
Lean: `Quick/LinkPicture.lean`, `LinkPicture2.lean`, `LinkRunPicture.lean`, `LinkRunUnitPicture.lean`:
`run_picture_power_on` (and `_new` for every image `Cart::new` accepts): from `Gb::power_on` with the picture
wanted, with or without sound, the specification of `run`'s picture is the display unit's picture at the end of
the reference run (`Final.slow_run_model`), whose picture `Machine.Link.Video.run_video_from_power_on` states as
`GbCycle.cycle_picture`. Same hypotheses (`stop.ticks ≤ 2^58`, the ROM size `Cart::new` gives); axioms `propext`,
`Quot.sound` (`RatboyCheck/AxiomsQuick.lean`). Headless (`want_video = false`) claims no picture.

### Loaded save states (`Quick/LoadState.lean`, `Load/*.lean`)

`Gb::load_state` (crates/gb/src/state.rt) decodes the bytes, then refuses the state unless it passes the
reachable-state check: `reach::console_ok` (crates/gb/src/reach.rt), `ppu::reach::good_ok`
(crates/ppu/src/reach.rt) and `Apu::wf_ok` (crates/apu/src/state.rt), which carry contracts against
`GbLoad.antt`, `PpuLoad.antt` and `ApuLoad.antt` (exported to `Spec/GbLoad.lean`, `Spec/PpuLoad.lean`,
`Spec/ApuLoad.lean`; each specification function is the Lean definition of the same name). Its contract
`reachable`: `result ≡ Ok tt → specs.load.load_ok (specs.machineabs.gb self.new) ≡ true`.

| Theorem | Statement |
|---|---|
| `LoadState.LoadInv` | `SaneU` without its input-dependent `FinOk`, and `Reach.Start` of a powered console |
| `LoadState.load_inv_start`, `load_inv_cycle`, `load_inv_run` | `LoadInv` at power-on (picture on or off), kept by every `Gb::cycle` below the tick bound, so on every console a run reaches |
| `LoadState.sane_first_load` | the first cycle from a `LoadInv` state ends in `SaneU` of its input |
| `LoadState.quick_eq_cycle_load`, `cycle_eq_quick_load` | quick = cycle from every `LoadInv` state with at most 2^58 ticks |
| `LoadState.run_link_load` | `Machine.run` is the specification's run from every `LoadInv` state, rendering or not (`Any.cycle_link_any`) |
| `Load.wf_ok_iff`, `ly_near_iff`, `good_ok_iff`, `console_ok_iff` | each part of the check is exactly its Lean invariant (`Apu.WF`; `GoodLy.G k`; `Good ∧ G 4 ∧ Caught`; `Sane ∧ RunInv ∧ Start ∧ ticks ≤ 2^58`) |
| `Load.load_ok_iff` | `load_ok (absGS g) = true ↔ LoadInv g ∧ ticks ≤ 2^58` |
| `Load.saved_passes` | every console a run from power-on reaches (fewer than 2^55 inputs) passes the check |
| `Load.quick_eq_cycle_loaded`, `cycle_eq_quick_loaded`, `run_link_loaded` | the corollaries for every state the loader accepts |

Audit: `RatboyCheck/AxiomsLoad.lean`. The finite form of `GoodC`'s `pipe ∧ fal` (for every `n`) is
`(render → fifo.cc + step < 2^64) ∧ (render ∧ ds → fifo.cc ≡ cc (mod 2) ∨ max_target ≤ fifo.cc)`.
Round trip: `Ppu.load_save` and `Apu.load_save` cover the chips' sections; the console and cartridge
sections are not modelled in Lean and are checked by test (`ratboy selftest`, tests/test_state_load.py).
Corpus (not in the repository): 164,533 version-2 states saved at many points of 4,690 test-ROM runs (both
engines, picture on and off, both models) and of three game movies (CGB and DMG, quick engine and
mid-instruction M-cycle points) all pass the check and load back to the same machine; from 10,430 of them,
v0.1.0 and the checking loader run on identically.

### The simulation relation

Quick's state is `(Quick, Gb, Output)`. It **stands for** this reference state:

    real (q, gb, out) = settle (q, gb, out)     -- sync, cart_sync, apu_flush, set_halted (held gb)

That is the console with everything that is behind caught up to `counters.ticks`. `Inv` is what
makes this meaningful, and every step preserves it:

1. **Interval.** The timer, serial port, PPU and tick phase stand at `q.synced`, the cartridge
   crystal at `q.cart_at`, and the APU at `q.synced` minus `q.apu_owed` dots, all at or before
   `counters.ticks`. Over `[q.synced, ticks)` neither `stop_mode` nor `double_speed` changed (both
   change only in M-cycles that catch up first). The interval is shorter than 177,000 T-cycles
   (`Quick.Timer.run_eq_ticks_wf`); one frame is at most 140,448.
2. **Nothing behind can be seen yet.** For every tick `t` with `q.synced ≤ t < q.next_event`,
   running the parts that are behind to `t` sets no IF bit that IE enables, moves no frame counter,
   and ends no serial transfer that IE enables (`next_event_for` is sound). With `q.if_valid`, it
   sets no IF bit at all before `q.if_until`.
3. **Independence.** The parts that are behind read nothing the CPU changes in quick's own
   M-cycles (WRAM, HRAM, cartridge RAM, CPU registers, counters). VRAM is written behind the PPU's
   back only before `vram_until` (the PPU reads no VRAM before then), and OAM only by `dma_cycle`
   while the DMA owns it.
4. **The map.** `q.boot = gb.boot_mapped`; `q.rom_lo` and `q.rom_hi` are the cartridge's ROM
   offsets of $0000 and $4000; `q.wram_hi` is `wram_index $D000`.
5. **Halt flag.** The PPU's halted flag may lag `held gb`; `dot` does not read it while neither
   OAM DMA nor HBlank DMA runs (the halt flag law below).
6. **Plain state.** The M-cycles quick runs by itself see no OAM DMA conflict, HDMA, STOP, speed
   pause, held PPU request, pending joypad change, `hdma.no_irq` or `hdma.prefetched` (`plain`,
   `runnable`). At HALT's check quick takes `hdma::halt_check` as `complete_cpu` does.

### The steps

The table follows `lib.rt` after the speed round of 2026-12-25 (docs/quick.md "Structure changes").
"Reference half" is what `m_cycle_body` does in the state quick shortcuts. "Lagging half" is that
the parts left behind still stand for the reference.

| Step (lib.rt) | real moves by | Reference half | Lagging half |
|---|---|---|---|
| first `cycle` + `resynced` | 1 | – (a whole `cycle`) | nothing behind: `real` is the identity up to the halt flag |
| `catch_up` (obs) | 0 | – | lean-quick `flushed_eq_run_t` (proved) |
| `should_stop` (obs) | – | – | frames, serial, ticks, cycles and PC agree after `catch_up`; `Stop::opcode` outside plain memory catches everything up first (`plain_pc`) |
| `quick_cycle`, plain read/write/idle | 1 | **proved**: `Steps.body_running` + `Steps.cpu_access_read`/`_write`/`_idle`, assembled in `Equiv.plain_read_body` | **proved** given the lag form: `Equiv.plain_cycle_lag` (over `flushed_eq_run_t`, `run_t_Gc`); open: `IE & IF` agreement (lean-quick `QuietPpu`) |
| `quick_cycle` at HALT's check | 1 | `hdma::halt_check` with HDMA off sets the snapshot to 0 (as fixed) | as above, plus the halt flag law (below) |
| `quick_cycle` IF read (`if_exact`), LY read (`ly_now`), VRAM write (`vram_free`) | 1 | PPU laws: LY is `ly_value` before `ly_time`; a VRAM write in VBlank or with the LCD off only stores | open |
| `block::run` | 1–6 per instruction | lean-quick `BlockEq*` (Block.exec = `Cpu.clock` M-cycles over plain memory) | `plain_cycle_lag` per M-cycle |
| `skip_halt` | `n` | **proved**: `Steps.body_halted` | `n` uses of `lag_mcycle` (open: assembly) |
| `halted_cycle` | 1 | **proved**: `Steps.halted_cycle_eq` (body and tail = quick's state at the old tick) | `plain_cycle_lag` form; halt flag law |
| `leave_halt` then `quick_run` | – | `track_halt`'s exit with HDMA off and `halt_state ≠ 2` only clears the bookkeeping | open |
| `skip_stall` | `n` | **proved**: `Steps.body_stall` | as `skip_halt` |
| `dma_cycle` | 1 | `dma::begin` mid-transfer | PPU law: the PPU reads no OAM byte the DMA writes ahead of its own time (`fifo/mode3.rt obj_oam` reads `oam[a]` only for `a < dest(t)`) |
| `behind_cycle` | 1 | any `m_cycle_body` | **proved** given the lag form: `Equiv.behind_cycle_lag` |
| whole `cycle` | 1 | – | `settle` = `real` by definition |
| `settle` at the end | 0 | – | definition of `real` |

The **halt flag law**: with no OAM DMA and HBlank DMA off, `Ppu::dot` does not read `cpu_halted`
(it is read only by `lcd.rt flag_hdma_video`, behind `EV_HDMA`, and by `fifo/line.rt add_object`
while OAM DMA runs). Quick sets the flag at `halted_cycle` or `behind_cycle`, possibly before the
behind dots of the M-cycle that entered HALT, which the reference runs with the old flag.

**The PPU clock room.** The PPU's event times are `UInt64` (`DISABLED` = 2^64 − 1), so its laws need
the clock `cc` far from wrapping. No invariant that every dot keeps can bound `cc`. So the bound is
a hypothesis of each law: `Behind.ROOM` = 2^60, and `BulkPpu.good_dot`, `BulkPpu.cc_dot` (a dot
moves `cc` by at most 2), `BulkPpu.quiet` and `QuietPpu` each assume room over the dots they cover.
Quick carries the bound on the lagging console:
- `LagOk` and `LagW` have the fields `clock` (`cc ≤ 2 · synced + 2^19`; the boot ROM's dots are the
  slack, machine-link's `Reach.Sane.clock`) and `tick` (`ticks < 2^59 − 2^18`). Together
  they give `flushed_eq_run_t`'s room (`Assembly.room_of`).
- Plain steps keep `clock` as it is. A catch-up re-establishes it, since the dots move `cc` by at
  most 2 each (`good_iter`).
- `Assembly.Laws.cc_halted`/`cc_write`/`cc_vram` say that the other operations quick applies to the
  lagging PPU keep `cc`.
- `Stop.Quiet` covers the T-cycles that end below tick 2^59 − 2^18.
- The release theorem therefore covers any run of fewer than 2^58 ticks, about 2,000 years of emulated
  time (`stop.ticks ≤ 2^58`).

**HBlank DMA requests.** A stale HBlank request can outlive `disable_hdma`, so "HDMA off ⇒ no
request" is not a law of every PPU state. Quick's `plain` checks the PPU's sticky request flag, and
`Laws.HdmaLaws.rq_flag` (flag clear ⇒ no request taken) with `rq_run_t`/`rq_halted` carries that across
the lag to the real state.

### Building blocks

Theorems the composition uses, all with axioms `propext` and `Quot.sound` only (audit:
`RatboyCheck/AxiomsQuickBlocks.lean`). Models are transliterations of `crates/quick`.

| Files (`RatboyModel/Quick/`) | Statement |
|---|---|
| `Timer.lean` | `run_eq_ticks`: `timer::run t n` is `n` calls of `Timer::tick` (state and interrupt), for every state and `n`. `until_overflow_spec`: before the `m`-th tick nothing overflows, the `m`-th does |
| `TimerLink.lean` | the model is the exported specification `QuickTimer`, which `timer.rt`'s `run` and `until_overflow` are proved equal to (`ensures`; trial proof) |
| `Block.lean`, `BlockRun.lean`, `BlockThm.lean` | `block_eq`: for every opcode, CB included, if `block::exec` accepts an instruction, that many `Cpu::clock` M-cycles over the same plain memory (any read and write functions) make the same accesses and end in the same CPU and memory |
| `BlockReject.lean` | `exec_reject`: a rejected instruction changes only what `run` puts back |
| `Behind.lean`, `BehindEq.lean` | `flushed_eq_run_t`: `sync` then `apu_flush` is `run_t` (the T-cycles of `Gb::cycle`), from a state where the parts are behind. `run_t_Gc`: the T-cycles commute with the CPU's writes (registers, WRAM, HRAM, its counters). PPU and APU facts used: `BulkPpu`, `BulkApu` |
| `BehindNext.lean` | `next_event_sound`: in the T-cycles before `next_event_for`, no IF bit that IE enables is set and no frame ends (PPU fact used: `QuietPpu`) |

The APU's bulk run is `Ratboy.Apu.Gsr.run_eq_ticks` (`Apu/RunTheorems.lean`). Proving `block_eq`
takes one theorem per opcode; a full build of them takes about ten minutes.

The differential test `tools/quickcheck` runs random programs under `quick::run`, cut at random
M-cycle counts, and under `Gb::cycle`, and compares the savestate key, counters, serial output and
frame after every run (`tests/test_quickcheck.py`).

A difference the proofs found: `sync` owed the APU dots in STOP mode, when `dot` does not tick it
(fixed; `tests/test_quick.py` `QuickStopSound`).

### Status

- **The final theorem** (`Quick/Final.lean`, axioms `propext` and `Quot.sound`). `quick_run_model`
  is the Lean model of lib.rt `run`: the first whole `Gb::cycle`, `resynced`, then the loop (catch-up at
  events, the full catch-up before a `Stop::opcode` peek outside plain memory, `should_stop`,
  `step`), then `settle`.
  - `quick_run_eq_slow_run`: if `slow_run_model` stops within the fuel at `t`, `quick_run_model`
    returns `t`.
  - `slow_run_of_quick_run`: the converse.
  - Hypotheses: `Sim.Sound` for the engine (the step facts below), the invariant after the first
    cycle, and the PPU's halt flag set by that cycle.
- **Proved** (audit `RatboyCheck/AxiomsQuick.lean`):
  - `Sim.lean`: the composition.
  - `PlainBus.lean`: on plain memory with no OAM DMA, `cpu_read`/`cpu_write` are quick's direct
    accesses.
  - `Steps.lean`: the reference half of every shortcut in the table marked so.
  - `Frame.lean`: `run_t_rest`. The T-cycles never write the CPU's side.
  - `Equiv.lean`: the lagging half of an M-cycle (`lag_mcycle`, `plain_cycle_lag`,
    `behind_cycle_lag`), and the bodies of plain read/write/idle M-cycles.
  - `Assembly.lean`: the catch-up invariant `LagOk` (lean-quick's `flushed_eq_run_t` hypotheses),
    kept by a quick M-cycle (`lagok_adv`).
    - `plain_read_step`, `plain_wram_step`, `plain_hram_step`, `plain_idle_step`: the reference
      M-cycle of the real state is the real state after quick's M-cycle.
    - The PPU facts used are the fields of `Assembly.Laws`.
  - `Final.lean`: the loop head and `settle` keep the real state (`obs_real`, `settle_real`,
    `catch_up_real`).
  - `Whole.lean`: `whole_step`. lib.rt's slow path (`settle`, a whole `Gb::cycle`, `resynced`)
    moves the real state by exactly one reference cycle (PPU fact used: `halted_twice`).
  - `CompleteEq.lean`: `complete_eq`. lib.rt's `complete()` (the end of every quick M-cycle) is
    clock.rt `complete_cpu` with `hdma.no_irq` and `ppu_irq_hold` clear, no acknowledgement and
    no speed-switch pause.
  - `Assembly.lean`, more cases:
    - `plain_rom_step` (ROM and boot-ROM reads; `CartRom.lean`: the cartridge crystal never moves
      the ROM map);
    - `halted_step`, `halted_plain_step`, `halted_iter`: `k` halted M-cycles (`skip_halt`) move
      the real state by `k` reference cycles (`Commute.lean`: the T-cycles don't read
      `halt_cycles`);
    - `whole_m_cycle`.
  - `Assembly.Laws` takes the PPU's own OAM DMA flag (`Idle`) for the halt-flag law, as lean-ppu
    proved it (`Ppu.Unit.halt_flag`, with `ppu.oam_dma = false`).
  - `Assembly.step_generic` (any CPU-side update the T-cycles don't read; `Commute.run_t_Wr`),
    `real_set_halted`, `halted_cycle_step` (lib.rt `halted_cycle`).
  - `Stop.lean`: the stop condition agrees after the loop head (`stop_agree`, `at_stop_pc_agree`,
    `real_ticks`, `real_frames`, `peek_plain_rest`).
  - `LeaveHalt.lean`: the first M-cycle after HALT is the M-cycle of the console `leave_halt` clears
    (`body_leave`, `m_cycle_leave`).
  - `CaseCart.lean`: cartridge RAM reads and cartridge writes, with `cart_sync` and `remap`
    (`plain_cartram_read_step`, `plain_cart_write_step`, `remap_map`). It introduces `LagW`, the
    catch-up invariant without the crystal's origin, because after a cartridge write no `cart0` exists;
    `flushed_lagW` gives the real state of a `LagW` console.
  - `CaseIo.lean`: the IF read, the LY read and the direct VRAM write (`if_read_step`,
    `ly_read_step`, `vram_write_step`), under `IoLaws` (handed to lean-ppu; mostly lean-ppu's
    `read_ly_before`/`read_ly_off`/`write_vram_off`/`write_vram_vblank`, plus a `Caught` invariant).
  - `CaseBlock.lean`: a model `blk` of block.rt `run` and `blk_cycles`: `k` M-cycles of block runs are
    `k` reference cycles (lean-quick's `block_eq` composed with the plain steps). The VRAM-write
    M-cycle inside a block is a hypothesis (`StepAt.vram`).
  - `AssemblyW.lean`, `CaseIoW.lean`, `CaseBlockW.lean`: every step lemma under `LagW`. The block's
    VRAM-write M-cycle is closed (`blk_cycles_w'`, under a small `PutLaws`).
  - `Sound.lean`: the final theorem as `quick_eq_cycle_of_cases`. `sound_of_cases` gives
    `Sim.Sound` from a structure `Cases` (the loop head keeps the invariant and the real state; the
    stop condition agrees; each `StepKind` is `CaseOk`). `step_kind` proves that every lib.rt `step`
    is one of seven kinds (dma, stall, skip, halted, run, behind, whole). Also proved: the loop
    invariant `Inv`, `obs_keeps_real`, `stop_agrees`, and `stop_eq_obs` (the stop condition agrees
    after the loop head, given that `PpuPort.peek` ignores the halt flag).
  - `CpuStops.lean`: only opcode $10 stops the CPU (`CaseQCycle.clock_ns`).
  - `Loop.lean` and `Lib.lean` model lib.rt (`block::run` is a parameter, for lean-quick's model).
- **Found while stating the relation (quick ≠ cycle before the fixes).**
  - `quick_cycle`, then `dma_cycle`, ran HALT's check M-cycle without `hdma::halt_check`, so a stale
    `hdma.halt_snapshot` survived. Both were confirmed by state-key differences on CGB programs (an
    HBlank-DMA HALT in HBlank, then a VBlank HALT loop, or a HALT in HRAM during OAM DMA).
  - The speed agent is folding every quick M-cycle into one `complete()` that restates
    `complete_cpu`.
  - Also fixed: `plain` refuses `hdma.prefetched`/`short`/`no_irq`; `Stop::opcode` outside plain
    memory catches everything up before the peek.
- **Closed:** the model theorem is complete (see "The release theorem"): every case of `CasesL` is
  assembled, and quick = cycle holds for the concrete display and sound units from power-on (picture
  on or off) and from any `SaneU` start state, with no hypothesis left.
- **Open:**
  3. The formal link of crates/quick to its Lean model is done, picture included ("The code
     that runs" above; `LinkBlock*.lean`, `BehindLink.lean`, `LinkLib.lean`, `LinkRun*.lean`).
