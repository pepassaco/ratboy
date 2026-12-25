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
| Tie to the Rattle code | **CPU, cartridge and timer**: proved equal to specifications that are exported to Lean, and the models proved equal to those ("The formal link"). The other components are related to `crates/` only by testing |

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
| `Daa.lean` | `daa_add`, `daa_sub`: after ADD/ADC or SUB/SBC of two-digit BCD numbers, DAA leaves the BCD result, with C the decimal carry or borrow (all 100 × 100 × 2 cases) |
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

## Console glue: ownership

- `lean-console` owns `Gb/Console.lean` (the shared record `Ratboy.Gb.Gb P A`, the plain data of
  every part including `OamDma` and `Hdma`, and the PPU/APU interfaces `PpuPort`/`ApuPort`) and
  `Gb/{Bus,Serial,Joypad,Power}*.lean`.
- `lean-dma` owns `Gb/{Dma,Hdma,Speed,Clock}.lean`: the functions on that record. A further PPU
  operation it needs goes into its own class extending `PpuPort`, not into `Console.lean`.
- `Gb/Bus.lean` cannot import those files (they import it, as `dma.rt` and `hdma.rt` call
  `bus.rt`), so the calls from `bus.rt` into them are the fields of `Ratboy.Gb.BusHooks`
  (`dma_busy` conflict read and write, `dma_write`, `hdma_write`, `lcd_turned_on`,
  `take_ppu_irqs`), which `lean-dma`'s functions fill in.
- `lean-machine` owns the whole machine: `RatboyModel/Machine.lean` and `RatboyModel/Machine/*.lean`
  (the top-level `cycle`, `power_on`, `key`, the interfaces `MachinePpu`/`MachineApu`, the sound
  unit's instance, the whole-machine theorems), `RatboyCheck/Machine*.lean`, the dump executable
  `ratboy-machine` (`RatboyMachineMain.lean`) and `tests/test_lean_machine.py`. It composes the
  files above and edits none of them.

## The whole machine (`Ratboy.Machine`)

One transition system, `RatboyModel/Machine.lean`; this is the reference that `quick` and every
system theorem are stated against:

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
```

`Machine.Output` is the serial bytes and the DAC levels of the M-cycle; the picture is read from
the state (`MachinePpu.frame`). The concrete machine is `Gb Ratboy.Ppu.Ppu Ratboy.Apu.Apu`
(instances: `Machine/Apu.lean`, and the PPU model's `MachinePpu` instance).
