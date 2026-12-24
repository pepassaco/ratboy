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
- **At M-cycles that aren't plain.** IO, VRAM, OAM, the first and last step of an OAM DMA,
  interrupt dispatch, entering or leaving HALT, and the few cycles in which a PPU request is held
  until its due time (HALT's check sees it). These go through gb-core's own `clock::m_cycle_body`,
  after everything is caught up to that M-cycle's access; only its 4 T-cycles stay behind
  (`behind_cycle`). While HDMA/GDMA is enabled, requested or running, every M-cycle is a whole
  `Gb::cycle`: the PPU raises HDMA requests only while the CPU isn't halted, so an M-cycle's dots
  have to run before the next halt state is set. A power change and the first M-cycle of every
  run are also a whole `Gb::cycle`.
- **In the middle of an OAM DMA** with the CPU running in HRAM (the usual wait loop), the DMA step
  runs without catching anything up (`dma_cycle`): while the DMA owns OAM, the PPU reads $FF from
  it, so the byte written can't be seen.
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

Measured on a shared 24-core machine that other jobs were also using (load average 15 to 30),
so read the numbers as ratios between runs interleaved back to back. Each figure is the minimum of
5 runs. The workload is the target game with its boot ROM and power-on data, 6000 frames,
headless, user CPU time:

| | user time | relative |
|---|---|---|
| Gambatte-Speedrun r717 libgambatte (headless oracle) | 1.28–1.32 s | 1.00 |
| ratboy (quick engine) | 0.90–0.92 s | about 1.4× faster than r717 |
| ratboy `--reference` (`Gb::cycle`) | | 6 to 15× slower than quick, depending on the load |

`bench` on 3000 frames: quick 3089 to 5118 frames/s, against 199 to 783 for `cycle` in the same
run (the range is the machine's load). Same state: yes. A savestate copy takes 1.4 to 1.9 µs.

Where a quick run's time goes, from a sampling profile (a ptrace sampler over `nm` symbols):

| Part | Share |
|---|---|
| PPU render state machine (`render::run`, `tile_byte`, `tile_word`, `plot_pixel`, ...) | ~42% |
| CPU: block executor (`block::run`, about 12 ns an instruction) and M-cycle path | ~25% |
| quick's own loop (`run`, `quick_run`) | ~8% |
| Catching up (`sync`, `next_event`, timer, cartridge, `remap`) | ~11% |
| Non-plain M-cycles (`m_cycle_body`, bus, PPU registers) | ~6% |
| APU (`Apu::run`) | ~2% |

Before quick's last steps the same profile read: APU ~37% (stepped dot by dot; now `Apu::run`),
PPU ~50% (`plot_pixel` drew colours while headless; the PPU now skips them), CPU M-cycle stepping
~30% (now whole instructions). An interrupt pending with IME off used to force M-cycle stepping
(about 1100 M-cycles a frame); it no longer does.

What is left to get past 2× r717: the PPU is now the largest part, and its owners have the
requests (docs/interfaces.md "quick requests" 3, a whole-tile path; 6, the hooks any new PPU needs
so that quick keeps working). On quick's side, the CPU and the loop are about a third of the time,
and there is maybe 10–15% more to win there.

## Equality with `cycle`

- `tests/test_quick.py` runs `ratboy run` with and without `--reference`, each with and without a
  picture, and compares the dump (docs/interfaces.md "Oracle dump format"), registers, serial
  output, frame hash, state hash (`Gb::key`) and exit status. It does this on synthetic ROMs that stress what quick
  leaves behind (timer, STAT/LYC, VBlank, serial interrupts with HALT, the HALT bug, running with
  an interrupt pending and IME off, OAM DMA, DIV writes, switching the LCD off and on, MBC5 and
  WRAM banking, the CGB speed switch), and on a sample of the test ROMs the suites run
  (`RATBOY_QUICK_ALL=1` for all of them). `RATBOY_QUICK_GAME` adds a game movie.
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
