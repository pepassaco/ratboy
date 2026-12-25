# The quick path (crates/quick)

ratboy has one emulator, and `crates/quick` is its engine: `ratboy run` and `ratboy bench` drive
the console through it. It ends every run in exactly the state that `Gb::cycle`, the reference
engine, would leave, bit for bit, and gets there much faster. The reference engine stays for
checking (the hidden flag `ratboy run --reference`, used by tests/test_quick.py) and for the
specification and proofs. `--trace` and `--audio-silence`, which look at every M-cycle, use it
too. The
design rule (docs/design.md, "TAS input and speed") is that quick is only allowed because it is
tested to equal `cycle` now, and will be proved to later.

## Why `cycle` is slow

`Gb::cycle` is one CPU M-cycle. Inside it, each of the 4 T-cycles steps the timer and the serial
port, and each dot steps the PPU (`Ppu::dot`, which runs r717's `LCD::update` up to that dot) and
the APU (`Apu::tick`). That comes to about 70,000 PPU and APU calls per frame, and most of them
change nothing anyone looks at.

## How quick runs

The machine is split in two:

- **The CPU runs ahead.** `quick_run` runs whole instructions at once (`block.rt`) when every
  access of the instruction is plain memory: ROM or the boot ROM, WRAM, HRAM, or IE as read, with
  writes to WRAM and HRAM. Plain memory has no side effects and nothing else observes it. When an
  instruction can't run whole, single M-cycles go through `Cpu::pins` / `Cpu::clock` with the
  same plain accesses (`quick_cycle`). That covers cartridge RAM, cartridge register writes and
  the instructions `block.rt` leaves out (HALT, STOP, the illegal opcodes).
- **Everything else stays behind** (`behind.rt`): the timer, serial port, PPU, APU and cartridge
  crystal stand at tick `Quick::synced` while the CPU's `counters.ticks` moves on. `behind::sync`
  brings them up to date in bulk:
  - the timer in closed form (`timer.rt`: TIMA counts the falling edges of one counter bit);
  - the PPU by stepping straight to the dot of each of its own events (an LCD event, the end of
    an LCD-off frame, a held interrupt request). After each such dot, the console's own
    `clock::take_ppu_irqs` and `clock::blit` run and the frame counters move, exactly as after
    that `Ppu::dot` in `cycle`;
  - the APU with `Apu::run(dots)`;
  - the cartridge crystal with one `Cart::tick` per 256 ticks.

When the behind parts catch up:

- **At events.** `behind::next_event` gives the first tick at which the CPU could see something
  new: a request from an interrupt source that IE enables (the PPU's next event, the timer's next
  overflow, the end of a serial transfer), a frame boundary, or a timer overflow already under
  way. The CPU never runs past it. As r717's scheduler does, `iflag` may lag in bits IE does not
  enable, but `IE & IF`, which is all the CPU sees, is always exact. So the CPU may even run with
  an interrupt pending, as long as it doesn't dispatch one.
- **At M-cycles that aren't plain.** IO, VRAM, OAM (but see the exceptions under "Speed"), the
  first and last step of an OAM DMA, an interrupt's acknowledgement (the fifth M-cycle of the
  dispatch), a DMG waking from HALT, an opcode kept through a HALT or a speed switch's pause,
  and the few cycles in which a PPU request is held until its due time (HALT's check sees it). These go through gb-core's own `clock::m_cycle_body`,
  after everything is caught up to that M-cycle's access; only its 4 T-cycles stay behind
  (`behind_cycle`). While HDMA/GDMA is enabled, requested or running, every M-cycle is a whole
  `Gb::cycle`: the PPU raises HDMA requests only while the CPU isn't halted, so an M-cycle's dots
  have to run before the next halt state is set. A power change and the first M-cycle of every
  run are also a whole `Gb::cycle`. An M-cycle behind also keeps the order of the PPU's halt
  flag: its dots see the flag of the end of the M-cycle before, and `m_cycle_tail` sets the new
  one after them, so when the M-cycle changes it (HALT or a speed switch's pause beginning or
  ending) its dots run before the tail. The flag gates HBlank DMA requests and, while OAM DMA
  runs, what the pixel pipeline's sprite scan reads (fifo/line.rt `add_object`).
- **In the middle of an OAM DMA** with the CPU running in HRAM (the usual wait loop), the DMA step
  runs without catching anything up (`dma_cycle`): while the DMA owns OAM, the PPU's timing core
  reads $FF from it, so the byte written can't be seen. Not when a picture is wanted: the pixel
  pipeline reads OAM behind the clock at the byte the DMA would be writing at that time, which
  after a frozen transfer (HALT, a speed switch's pause) is not written yet.
- **When the CPU is halted or held.** With nothing pending, the CPU skips straight to the next
  event (`skip_halt`, and `skip_stall` for the reset stall).
- **At the end of every run** (`settle`), so the caller sees the very `Gb` that `cycle` would
  have made.

### Headless

`Output::want_video = false` (what `ratboy run` picks when no `--png`, `--hash` or `--dump`
asks for a picture, and what `bench` always uses) turns off picture work in the PPU and the
console. Quick honours it the same way: it calls `m_cycle_body`, which sets `Ppu::set_render`,
and it skips the frame painting in `blit`. When the picture is wanted, quick steps the PPU at
most 24 dots at a time, so that its 32-entry pixel queue never overflows.

## Speed

`ratboy bench ROM --frames N` runs N frames both ways from power-on with no output, and reports
frames/s for each, whether the two final states are equal (`same state: yes`), the counts in
`quick::Stats`, and the time to copy a savestate (`Gb::clone`).

### Against r717

The comparison is with r717's own core run the way a frontend runs it: `GB::runFor` in
whole-frame chunks (35112 samples) with a video buffer (r717 always renders) and no output, the
target game with its boot ROM, headless, no input. (`gsr-oracle run` is not a speed baseline:
it writes a state line every frame and steps CGB one instruction per call. An earlier version of
this page compared against it and wrongly found quick 1.4× faster.) The driver is a 40-line
program linked against the oracle's libgambatte objects, kept outside the repository.

The machine is shared (24 cores, other agents' jobs), so the figures are user-mode CPU cycles
from the hardware counters (`perf_event_open`), which the load disturbs much less than time, as
the minimum of 3 to 5 runs interleaved with r717's; user time agrees within the noise. 6000
frames:

| | CPU cycles | relative to r717 |
|---|---|---|
| r717 `runFor` (renders pixels) | 1.52 G | 1.00 |
| ratboy quick before this round (`tools/build.sh fast`, no profile) | 4.22 G | 2.77× slower |
| ratboy quick now, without the profile (`PROFILE= tools/build.sh fast`) | 2.21 G | 1.45× slower |
| ratboy quick now, with the profile (`tools/build.sh fast`) | 1.72 G | 1.13× slower |

User time at load 4 to 8 (5 interleaved runs, median): r717 0.41 s, ratboy before 1.10 s, now
0.475 s with the profile (best run 0.43 s). So quick is now about level with r717 (1.1× slower),
from 2.6 to 2.8× slower. The goal is twice r717's speed; that is still about 2.3× away.

What this round changed (each bit-identical to `cycle`: tests/test_quick.py on all suite ROMs
and the game movie, `ratboy bench`):

- **PPU timing core** (`crates/ppu/src/fast.rt`, hooked into `render.rt` `dispatch` when the
  r717 renderer draws no pixels, which is always now: the pixel FIFO draws them): from any tile
  state, a run of whole tiles in one step (fetching only for the last two tiles, whose latches
  survive; the others' are shifted out unseen) or the rest of the tile as far as the budget goes
  (`tile_steps`, which also ends the line); a sprite fetch (the six `LoadSprites` states) in one
  step (`sprite_load`); `tile_word` by table.
- **Block executor** (`block.rt`): runs on `Gb::cpu` in place, with the plain memory borrowed
  beside it (`Mem`); no struct copy per instruction (an instruction that turns out not plain
  puts back only the latches the handlers touch before deciding); writes VRAM in VBlank or with
  the LCD off.
- **Fewer M-cycles behind**: an interrupt dispatch runs its first four M-cycles on the quick
  path (only the acknowledgement needs everything caught up); a read of IF is answered at once
  when no IF bit can have been set since the last catch-up (`behind::next_event_for` with all
  sources); a read of LY at once before the LY counter's next move (`lcd::ly_value`); a VRAM
  write at once in VBlank or with the LCD off (`vram_until`); the first halted M-cycle and the
  wake-up (`halted_cycle`) and the first M-cycle after it (`leave_halt`), whose bookkeeping
  (`hdma::track_halt`, `dmg_early_wake`, `dma::begin`) reduces to a few flags while HBlank DMA and
  OAM DMA are off (a DMG wake-up, which reads the PPU clock, and an opcode kept through a HALT
  or a speed switch's pause still go behind). M-cycles run behind for an access fell from about
  360 to about 60 a frame on this workload.
- **Profile-guided optimisation** (`tools/profile`, ported from ratnes): 1.15 to 1.35×.

Where a quick run's time goes now (sampling profile, profiled build): block executor ~36%, PPU
timing core ~27% (`render::run` and the per-cycle states around sprites, the line start and
budget ends), quick's loop and catch-up ~25%, M-cycles behind ~6%, APU ~2%.

What is left, roughly in order: the PPU's per-cycle states (sprites and the first tile of each
line still go cycle by cycle); quick's loop and `sync` (the PPU is caught up at every M-cycle
run behind, so its budgets stay small); the block executor's per-instruction cost (the opcode
fetch from ROM, the checks at the top of the loop); the acknowledging M-cycle of each
interrupt still goes behind.

Cost of `dma_cycle` refusing while a picture is wanted (2026-12-25; 6000 CGB frames with
`--hash`, user time, minimum of 9 runs interleaved with a build without the refusal, on a heavily
loaded machine, load about 110, so read the figures as rough): with one OAM DMA a frame and a
halted CPU otherwise, no measurable cost (6.8 s against 7.2 s); with OAM DMA running all the time
(a synthetic worst case), twice the time (20.9 s against 10.5 s). Headless runs are unaffected.

## Structure changes (for the Lean models of crates/quick)

Changed in the speed round of 2026-12-25; models of `quick` should follow:

- `step`: a halted CPU that `skip_halt` does not move runs `halted_cycle` (one M-cycle); a
  running CPU is quick when `runnable` or `leave_halt` (which first clears the halt bookkeeping
  as `m_cycle_body` would). `runnable` also admits `Phase::Interrupt` with `cpu.step < 4`.
- `plain_but_dma` also refuses `hdma.prefetched`, `hdma.short` and `hdma.no_irq`.
- `quick_cycle` runs interrupt-dispatch M-cycles up to the acknowledgement (refuses
  `Phase::Interrupt` with `step >= 4`), calls `hdma::halt_check` at HALT's check, and answers
  three accesses without catching up: IF reads (`if_exact`, cached in `Quick::if_until` /
  `if_valid`, from `behind::next_event_for(.., 0x1F)`), LY reads (`ly_now`), VRAM writes
  (`vram_free` / `vram_until`).
- `quick_run`'s loop bound is `cycles_to(gb, limit, stop)` passes (was a constant guard); it
  never ends the loop early. `timer::run`'s bound is `n` passes, likewise. `block::run` keeps
  its constant guard: hitting it only returns early, and the caller goes on with the same state.
- `block::run` works on `gb.cpu` in place, with the plain memory borrowed as `block::Mem`; an
  instruction that turns out not plain restores `pc`, `opcode`, `z`, `w`, `cb_opcode`, `ime`,
  `ime_scheduled` (near `limit` it runs on a copy instead); the fetch latches (`next`,
  `idu_addr`, `phase`, `step`) are set once, after the last instruction. Writes may go to VRAM
  (`Plan::vram`).
- `settle` sets the PPU's halt flag from `clock::held` (HALT or a speed switch's pause).
- `behind::next_event` is `next_event_for(gb, q, gb.ie)`. With IE's STAT bit, its PPU part is
  `behind::stat_event`: only the LCD events that can raise the STAT request (one-shot, mode 1,
  LYC, mode 2, mode 0; HBlank DMA's to be safe) and, while the mode-0 or HBlank DMA event is
  scheduled, the sprite map and WY2 events that re-predict them; no longer `ev_ly` or the others
  (catch-ups at events fell by half).
- `behind::div2` / `mod2`: divisions by the powers of two in quick (dot and crystal phases, the
  timer period, `cycles_to`) as shifts and masks.
- `run` catches everything up (`catch_up`, `cart_sync`, `apu_flush`) before `should_stop` when
  `Stop::opcode` is watched and PC is outside plain memory (`plain_pc`), and `quick_run` returns
  there, since `Gb::peek` would read parts left behind.
- Every M-cycle quick runs itself (`quick_cycle`, `dma_cycle`, `halted_cycle`) ends in
  `complete`, which restates clock.rt `complete_cpu` step by step (HALT's check with
  `hdma::halt_check` and the kept-opcode case; the clock with `IE & IF`); the parts it leaves
  out are excluded by `plain_but_dma` (`hdma.no_irq`, `ppu_irq_hold`, `switch_pause`) or never
  reached (the acknowledgement). Two counterexamples from lean-qproof came from sites that
  skipped `hdma::halt_check` (`quick_cycle`, then `dma_cycle`); tests/test_quick.py has both
  (`hdma_halt_snapshot`, `dma_halt_snapshot`). `dma_cycle` also requires `stall == 0`.
- quickfuzz found two picture-only differences (the state agreed): `behind_cycle` set the PPU's
  halt flag before the M-cycle's dots ran (`dma_scan_halt`, `dma_scan_wake`, `dma_scan_speed`),
  and `dma_cycle` stepped a once frozen DMA ahead of the pixel pipeline (`dma_frozen_speed`).
- A DMG CPU halted with PC in $FF00-$FF7F wakes early and reads at PC in the same M-cycle
  (`dmg_early_wake`); `behind_cycle` had not caught the APU up, since the halted CPU's pins are
  idle. `touches_apu` is now true while halted (`early_wake_apu`).

  Where quick reproduces the rest of `clock::m_cycle` for those M-cycles:
  | `m_cycle` step | quick |
  |---|---|
  | `counters.cycles`, `counters.instructions` at a fetch | every site |
  | `set_render` | the run's `want_video` is fixed, set by its first whole `Gb::cycle` |
  | `joypad::update` | `plain_but_dma` requires the lines unchanged |
  | `speed::stop_wake` | `plain_but_dma` refuses STOP mode |
  | `hdma::track_halt` | no-op when `runnable`; restated in `halted_cycle` and `leave_halt` |
  | stall | `step` runs `skip_stall` first; `dma_cycle` requires 0 |
  | pixel pipeline's OAM reads | `dma_cycle` refuses `ppu.render` |
  | `dmg_early_wake` | no-op when `runnable`; restated in `halted_cycle` (a DMG wake-up is left behind) |
  | HDMA start | `plain_but_dma` refuses any request, service or enable |
  | `dma::begin` | no-op when `runnable` (no DMA, not halted before); called by `dma_cycle`; restated in `halted_cycle` |
  | kept opcode (`hdma.prefetched`) | refused |
  | the access (`bus`) | plain memory only, plus IF (`if_exact`), LY (`ly_now`), VRAM (`vram_free`) |
  | DMG OAM bug | refused when the IDU address is in $FE00-$FEFF (`quick_cycle`); `block::run` stops near it |
  | `complete_cpu` | `complete` (above) |
  | the T-cycles | left behind (`sync`) |
  | `m_cycle_tail` (`Ppu::set_halted`) | `halted_cycle`, `behind_cycle` (dots first when the flag changes), `settle`. A quick HALT (`complete`) leaves the old flag; its readers are HBlank DMA requests (off) and the sprite scan during OAM DMA, where the next M-cycle goes behind and sets it before its dots |

  `block::run` (whole instructions) never runs HALT, STOP, a dispatch or an illegal opcode,
  and a rejected instruction has changed only the latches it puts back (checked by inspection
  of every handler's early returns: operand reads move `pc`; `z`, `w` and `cb_opcode` are set
  before some checks; flags and registers change only after the last check).

## Equality with `cycle`

- `tests/test_quick.py` runs `ratboy run` with and without `--reference`, each with and without a
  picture, and compares the dump (docs/interfaces.md "Oracle dump format"), registers, serial
  output, frame hash, state hash (`Gb::key`) and exit status. It does this on synthetic ROMs that stress what quick
  leaves behind (timer, STAT/LYC, VBlank, serial interrupts with HALT, the HALT bug, running with
  an interrupt pending and IME off, OAM DMA, DIV writes, switching the LCD off and on, MBC5 and
  WRAM banking, the CGB speed switch), and on a sample of the test ROMs the suites run
  (`RATBOY_QUICK_ALL=1` for all of them). `RATBOY_QUICK_GAME` adds a game movie.
- tools/fuzz/quickfuzz.py generates random programs aimed at quick's shortcuts and compares the
  two engines, shrinking a mismatch; `QuickFuzz` in tests/test_quick.py runs `RATBOY_FUZZ_N` of
  them (20).
- `ratboy bench` compares the final state keys.
- `ratboy selftest` checks `timer::run` against `Timer::tick` from 4000 random states. It also
  runs `block::step` against `Cpu::clock`, M-cycle by M-cycle, for every opcode and every CB
  opcode from 60 random states each, and fails if any opcode `block` should handle never runs.

## What quick copies from other crates

`block.rt` restates the SM83 instruction set as crates/cpu implements it, latches included.
`behind.rt` `after_dot` restates the end of clock.rt `dot`. `selftest.rt` and the tests above
catch any drift, so keep these in step when the originals change.

## For search (stage 3)

A search drives machines in-process, through the library rather than the command line:

- `quick::run(&mut Quick, &mut Gb, Input, &mut Output, Stop)` runs until a tick, an M-cycle
  count, a frame boundary, an instruction boundary at a PC, or new serial output, and always
  returns with everything caught up.
- A savestate is the `Gb` value: `clone()` copies it in about 1.4–1.9 µs, and the cartridge ROM,
  boot ROM and power-on data are shared behind `Arc`. gb-core's flat encoding (crates/gb
  `state.rt`: `Gb::key`, `Gb::save_state`, `Gb::load_state`) gives the caller-buffer form and the
  binary key. Every `quick::run` returns caught up, so these can be used between any two runs.
- Planned: a `run_frames(n)` / `run_until_pc` convenience over `Stop`, and keeping one `Quick`
  per machine across runs (it holds nothing between runs today, so this is only about avoiding
  the first whole `Gb::cycle` of each run).
