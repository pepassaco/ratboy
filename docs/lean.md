# The Lean model

`lean/` is a Lean 4 formalization of the console, for proofs about the machine and, later, about
speedrun routes. It mirrors ratnes (`docs/lean.md` there) in shape: a Lake project pinned to
`leanprover/lean4:v4.24.0`, Lean core only (no Mathlib, no packages), an executable differential
checker, and an axiom audit printed by `lake build`.

## Status

| Part | State |
|---|---|
| SM83, all opcodes, one M-cycle per step (`RatboyModel/Cpu/`) | written; 500,000 / 500,000 SingleStepTests cases pass; the interrupt/HALT/EI scenarios of `tests/test_cpu.py` are checked at build time |
| MBC5 cartridge (`RatboyModel/Cart/Mbc5.lean`) | written; small `#guard` checks and save-RAM facts; not yet compared with `crates/cart` |
| Timer, bus, OAM DMA, HDMA, serial, joypad, power, PPU, APU, other MBCs | not started |
| Tie to the Rattle code | **none yet**: the model is a hand transliteration, related to `crates/` only by testing |

A theorem proved here is a theorem about the Lean definitions. Until the model is generated from
specs that the implementation is proved equal to, it says nothing certain about the emulator.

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

## Tying the model to the Rattle code

The route is ratnes's:

1. Each machine crate gets AnTT specs in `crates/<c>/specs/`: the transition functions as `abbrev`
   definitions.
2. Every machine method carries `ensures sem { self.new ≡ specs.f self.old }`, proved in the crate's
   `proofs/`. This needs `#![total]` on the crate first (today only `crates/movie` has it) and a
   proving entry point for ratboy (ratnes's `tools/prove.sh`; `tools/build.sh` checks no proof).
3. An exporter (`tools/lean/export.py`, adapted from ratnes) translates the spec files to Lean,
   definitions only, stamping each generated file with the source blob hash. `export.py --check`
   runs in the test suite so the Lean cannot drift.

Then the chain is: Rattle method = AnTT spec (checked by AnTT) and Lean definition = AnTT spec
(trusting the exporter, as ratnes does), so Lean theorems apply to the implementation.

**What happens to the hand-written model.** It is the draft of the specs: write
`crates/cpu/specs/*.antt` as a transliteration of `RatboyModel/Cpu`, export, run the same checker on
the generated files, and then delete the hand-written ones. Keep one definition of each component,
not two plus an equivalence proof. ratnes's exporter maps `u8` to `Nat`, so the generated model will
not use `UInt8` unless the exporter is extended to do so; decide that before writing large proofs
over the hand-written types. Until then, keep proofs short and structural.

## Properties, in order

1. **Totality.** Done by construction for what exists.
2. **The CPU spec equals the implementation** (`ensures sem` on `Cpu::clock`), then the export.
   This is the first end-to-end chain and it flushes out the proving and export tooling on the
   crate that is already stable.
3. **CPU invariants**: F's low nibble stays zero; `step` stays within each instruction's length;
   every instruction returns to `fetch`, `halted`, `stopped` or `locked` within 6 M-cycles.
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
