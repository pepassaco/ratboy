# The Lean model

`lean/` is a Lean 4 formalization of the console, for proofs about the machine and, later, about
speedrun routes. It mirrors ratnes (`docs/lean.md` there) in shape: a Lake project pinned to
`leanprover/lean4:v4.24.0`, Lean core only (no Mathlib, no packages), an executable differential
checker, and an axiom audit printed by `lake build`.

## Status

| Part | State |
|---|---|
| SM83, all opcodes, one M-cycle per step (`RatboyModel/Cpu/`) | written; 500,000 / 500,000 SingleStepTests cases pass; the interrupt/HALT/EI scenarios of `tests/test_cpu.py` are checked at build time; theorems below |
| Cartridge, every board (`RatboyModel/Cart/`) | written; agrees with `crates/cart` on 3,000 random operation streams (see "Peripherals") |
| Timer, IE/IF, CPU dispatch (`Timer.lean`, `Gb/Irq.lean`) | written; agrees with `crates/gb` on 3,000 timer streams and 3,000 programs (1.8 M M-cycles) |
| Bus, OAM DMA, HDMA, serial, joypad, console power, PPU, APU | not started |
| Tie to the Rattle code | **started**: seven ALU helpers of `crates/cpu` are proved equal to specs that are exported to Lean and proved equal to the model ("The formal link"). The rest of the model is a hand transliteration, related to `crates/` only by testing |

A theorem proved here is a theorem about the Lean definitions. Except for the functions of "The
formal link", it says nothing certain about the emulator until the model is generated from specs that
the implementation is proved equal to.

## CPU theorems

In `RatboyModel/Cpu/`; axioms `propext` and `Quot.sound` only (audit: `RatboyCheck/AxiomsCpu.lean`).

| File | Theorems |
|---|---|
| `Table.lean` | M-cycles and bytes per opcode (data, not theorems). `ratboy-cpu-check` compares every SingleStepTests case with it |
| `Timing.lean` | `plain_timing`, `conditional_timing`, `cb_timing`: for every state, bus bytes and interrupt lines, each opcode other than STOP and HALT stays in execution for exactly the table's M-cycles (taken and not taken), then fetches, or locks if illegal; unconditional non-jumps and CB leave PC after their last byte |
| `Control.lean` | `dispatch_five_cycles` (IME off at once, `$PC` pushed high then low in cycles 4 and 5, SP − 2, fetch after the fifth); `ei_schedules`, `instruction_after_ei`, `ei_delays_one_instruction`; `halted_stays`, `halted_wakes`, `halt_bug_keeps_pc` |
| `SpecEq.lean` | `flags_eq`, `carry_in_eq`, `add_eq`, `sub_eq`, `inc_eq`, `dec_eq`, `signed_eq`: results and Z N H C are the specification's (H is the carry or borrow of bit 3, C of bit 7) |
| `Daa.lean` | `daa_add`, `daa_sub`: after ADD/ADC or SUB/SBC of two-digit BCD numbers, DAA leaves the BCD result, with C the decimal carry or borrow (all 100 × 100 × 2 cases) |
| `Run.lean` | `run_congr`: the state after `n` cycles depends only on the start state and the first `n` bus bytes and interrupt lines; `run_add` |

Not covered: PC of taken and untaken jumps, the cycle counts of STOP and HALT (only their scenarios),
and the timing of `gambatte_halt = true` (the console's HALT), which no Lean check exercises.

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

The power theorems are about the cartridge. That a console hard reset is `Cart.power_cycle` plus a
fresh console (`gb/power.rt`) is read from the code, not proved: `Gb.Power` is not modelled.

### Differential tests

```sh
RATBOY_OUT=<name> bash tools/build.sh timercheck && RATBOY_OUT=<name> bash tools/build.sh cartcheck
(cd lean && lake build ratboy-timer-check ratboy-cart-check)
RATBOY_OUT=<name> python -m unittest discover -s tests -p 'test_*check.py'     # on Windows
```

The Python drivers generate the operation streams, pipe them into the Rattle tool (in WSL) and the
Lean executable (on Windows) and require the same bytes. In the build sandbox there is no Lean, so the
tests are skipped there. `RATBOY_DIFF_CASES` sets the number of cases (default 3,000).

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

The route is ratnes's:

1. `crates/<c>/specs/*.antt` state the functions as `abbrev` definitions.
2. The Rattle functions carry `ensures { … specs.f … }`, proved by the compiler (helped by `proofs/`).
3. `tools/lean/export.py` (from ratnes) translates the specs to Lean, definitions only, each file
   stamped with its source's git blob hash.
4. Lean proves the model's function equal to the exported one.

So: Rattle function = AnTT spec (checked by AnTT), Lean spec = AnTT spec (trusting the exporter and
`RatboyModel/Prelude.lean`), model = Lean spec (checked by Lean).

### What is linked today

| Rattle (`crates/cpu/src/alu.rt`) | Spec (`specs/Alu.antt` → `RatboyModel/Spec/Alu.lean`) | Model equality |
|---|---|---|
| `flags` | `flags` | `flags_eq` |
| `carry_in` | `carry_in` | `carry_in_eq` |
| `add` (`requires carry < 2`) | `add_a`, `add_f` | `add_eq` |
| `sub` | `sub_a`, `sub_f` | `sub_eq` |
| `inc`, `dec` | `inc_value`, `inc_f`, `dec_value`, `dec_f` | `inc_eq`, `dec_eq` |
| `signed` | `signed` | `signed_eq` |

All are `#[total]`: they cannot panic, loop or do IO. The default tactic `auto` proves every goal; there
is no hand-written proof. A wrong spec is rejected (checked by changing the half-carry bound in
`add_f`: the goal `alu-add-returns` stays open).

### Commands

From Git Bash at the repository root:

```sh
# Rattle proofs of crates/cpu, in the sandbox. A trial: reports open goals, writes no theorem.
# First run about 3 minutes (logic and std contracts), then about 5 s; memory about 3 GB.
RATBOY_MEMORY=8G bash tools/build.sh run python3 -B /ratnes/tools/lean/trial.py crates/cpu
# one function, without the functions it uses (names as the compiler prints them: alu-add)
RATBOY_MEMORY=8G bash tools/build.sh run python3 -B /ratnes/tools/lean/trial.py crates/cpu --only alu-add --no-callees
# the same, writing the crate's theorem
RATBOY_MEMORY=8G bash tools/build.sh run python3 -B /ratnes/tools/lean/trial.py crates/cpu --full
# export the specs to Lean; --check fails if the generated files are stale (needs Python: use WSL)
wsl -e bash -lc 'cd /mnt/d/PKM/ratboy && python3 tools/lean/export.py'
wsl -e bash -lc 'cd /mnt/d/PKM/ratboy && python3 tools/lean/export.py --check'
# Lean side: model = spec
cd lean && lake build
```

**No verdict yet.** `--full` writes the theorem of `cpu`, but a library is proved only once the
`rattle typing` step has checked it, and on this crate that step fails with "the MIR of `cpu` fails its
type check with `--max-type-depth 128`" (it names the derived `Debug::fmt` of `Cpu` as the largest
function). Nor is there a ratboy equivalent of ratnes's hosted proof job (`tools/prove.sh` and
`.github/workflows/check.yml`, which build with Bazel). Until then the guarantee is: every contract
goal is closed by the prover.

### Scaling to the crate

1. Add the remaining pure ALU functions (`add_hl`, `sp_offset`, `shift`, `bit`, `daa`) to `Alu.antt`,
   then `regs.rt`. Each needs `ensures` on every callee first: a caller does not see a callee's body.
2. State the registers as a spec record (ratnes's `CycleStep.antt`), then `exec_*`, `interrupt::step`
   and `Cpu::clock`, keeping each `match` small. `acknowledge` has a loop, so it needs
   `proofs/Invariants.antt`.
3. Put `#![total]` on the crate root once every function proves.
4. In Lean, prove `clock` equal to the exported step function, or replace the hand-written CPU by the
   generated one. The exporter maps `u8` to `Nat`; keeping the `UInt8` model and proving equalities, as
   `SpecEq.lean` does, keeps the existing theorems.
5. Run `export.py --check` in the test suite (`tests/`), and repeat for `cart`, `gb`.

Notes for writing contracts: a `&Cpu` argument is read as `cpu.now.f`, a `&mut Cpu` as `cpu.old.f` and
`cpu.new`; write `cpu.new ≡ record cpu.old { … }` so that callers know the other fields are unchanged.
`proofs/Lib.antt` must export `auto` as `default_tactic` with `pub`.

## Properties, in order

1. **Totality.** Done by construction for what exists.
2. **The CPU spec equals the implementation** ("The formal link"): started with the ALU helpers;
   `Cpu::clock` is the goal.
3. **CPU invariants**: F's low nibble stays zero (not proved); `step` stays within each
   instruction's length and every instruction ends within 6 M-cycles (follows from `Timing.lean`,
   except STOP and HALT).
4. **Cartridge**: ROM never changes; RAM size never changes; RAM changes only by a CPU write to
   $A000–$BFFF with RAM enabled (proved for MBC5).
5. **Save-RAM persistence under hard reset at instruction boundaries**: for any state at a boundary,
   `hard_reset` preserves cartridge RAM and RTC and yields a state that otherwise depends only on
   `PowerOn`, `InitData`, the ROM and the tick phase. Corollary used by the route: a RAM write
   survives iff its instruction started before the cut (semantics-power.md). The MBC5 half is
   proved (`Cart.power_cycle_keeps_battery_ram`); the rest needs `Gb.Power`.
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
