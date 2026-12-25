/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.Classes
import RatboyModel.Gb.Clock
import RatboyModel.Gb.Power
/-! # The whole machine

The Game Boy as **one** transition system (docs/design.md):

```
power_on : Cart × BootRom × InitData × PowerOn → Gb
cycle    : Gb → Input → Gb × Output
```

`Gb P A` (`Gb/Console.lean`, `crates/gb/src/lib.rt` `Gb`) is the complete state: CPU, PPU `P`,
APU `A`, cartridge (ROM, mapper, RAM, RTC), timer, OAM DMA, HDMA, KEY0/KEY1 and the speed switch,
serial, joypad, WRAM, HRAM, $FEA0-$FEFF, IE/IF, FF72-FF75, RP, the boot ROM latch, the power line,
the reset stall, the tick phase and the host counters. `cycle` is `Gb::cycle` of `lib.rt`, one CPU
M-cycle: the joypad lines take the input's buttons, `power::settle` acts on the power line, then
either `power::off_cycle` or `clock::m_cycle` (the M-cycle order of `clock.rt`: prologue, OAM DMA
step, the CPU's access, `IE & IF` sampled and `Cpu.clock`, then four T-cycles, each the system
counter, the serial clock and one or two ticks, a PPU dot and an APU tick on every second tick and
the cartridge crystal on every 256th; or an HDMA/GDMA service M-cycle), and `m_cycle_tail`.

The pieces are the component agents' (docs/lean.md, "Console glue: ownership"); this file only
composes them. Generic in the PPU and APU: every theorem in `Machine/*.lean` holds for every
`MachinePpu` and `MachineApu`, unless it states an assumption. `Console` is the concrete machine. -/

namespace Ratboy.Machine

open Ratboy.Gb

variable {P A : Type} [MachinePpu P] [MachineApu A]

/-- What leaves the machine in one M-cycle (`lib.rt` `Output`). The picture is read from the
state (`MachinePpu.frame`, the last completed frame), so it is not repeated here. -/
structure Output where
  /-- Bytes shifted out by the serial port. -/
  serial : List UInt8 := []
  /-- `m_cycle_tail`'s `Output::audio` entry: the DAC levels after a powered M-cycle; none while
  the power is off. -/
  levels : Option Ratboy.Apu.Levels := none
deriving Inhabited

/-- `Gb::power_on`: the machine as power is first applied. -/
def power_on (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn) : Gb P A :=
  Ratboy.Gb.power_on cart boot init config

/-- `Gb::cycle`: one CPU M-cycle. **The** step function. -/
def cycle (gb : Gb P A) (input : Input) : Gb P A × Output :=
  let (g, o) := Ratboy.Gb.cycle Clock.m_cycle gb input {}
  (g, { serial := o.serial,
        levels := if input.power then some (MachineApu.levels g.apu) else none })

/-- The state after `cycle` with each input of the list in turn (a movie). -/
def run : Gb P A → List Input → Gb P A
  | gb, [] => gb
  | gb, i :: is => run (cycle gb i).1 is

/-- The outputs of those steps, in order. -/
def outputs : Gb P A → List Input → List Output
  | _, [] => []
  | gb, i :: is => (cycle gb i).2 :: outputs (cycle gb i).1 is

/-- The state after `n` M-cycles of the input function `inputs` (the input of M-cycle `k` is
`inputs k`). -/
def steps (inputs : Nat → Input) : Nat → Gb P A → Gb P A
  | 0, gb => gb
  | n + 1, gb => steps (fun k => inputs (k + 1)) n (cycle gb (inputs 0)).1

/-- `Gb::key`, the search key (`key.rt`): everything that feeds back into `cycle`, i.e. the state
without the host counters. (`key.rt` also leaves out the ROM, the boot ROM image and the power-on
data, which no step writes; here they stay in the key, so equal keys also mean the same files.) -/
def key (gb : Gb P A) : Gb P A := { gb with counters := {} }

/-- `Gb::hard_reset`: power off and on in no time. -/
def hard_reset (gb : Gb P A) : Gb P A := Ratboy.Gb.hard_reset gb

/-- `Gb::run_instruction`'s stop: the CPU is about to fetch an opcode. -/
def at_fetch (gb : Gb P A) : Bool := Cpu.at_fetch gb.cpu

/-- The loop of `Gb::run_frame`: `cycle` while `counters.frames` still equals `frame` (the value
it had when the frame began), at most `fuel` times. -/
def run_frame_from (input : Input) (frame : UInt64) : Nat → Gb P A → Gb P A
  | 0, gb => gb
  | fuel + 1, gb =>
    if gb.counters.frames == frame then run_frame_from input frame fuel (cycle gb input).1 else gb

/-- `gb::RUN_FRAME_MAX_CYCLES`. -/
def RUN_FRAME_MAX_CYCLES : Nat := 2 ^ 24

/-- `Gb::run_frame`. -/
def run_frame (input : Input) (gb : Gb P A) : Gb P A :=
  run_frame_from input gb.counters.frames RUN_FRAME_MAX_CYCLES gb

end Ratboy.Machine
