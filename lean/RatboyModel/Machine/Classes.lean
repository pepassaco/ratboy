/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Gb.Dma
import RatboyModel.Apu.Gsr
/-! The interfaces the whole machine (`RatboyModel/Machine.lean`) needs of the display and sound
units, beyond what the console glue uses (`PpuPort`/`DmaPpu`, `ApuPort`/`ClockApu`). The extra
operations are output only: no function of the machine's state transition calls them, so every
state theorem holds for every implementation.

`lean-ppu` provides `instance : MachinePpu Ratboy.Ppu.Ppu`; the sound unit's instance is in
`Machine/Apu.lean`. -/

namespace Ratboy.Machine

open Ratboy.Gb

/-- The PPU as the whole machine sees it: `DmaPpu` (the state transition), plus the accessors of
the oracle dump (docs/interfaces.md, "Oracle dump format"). -/
class MachinePpu (P : Type) extends DmaPpu P where
  /-- CGB BG palette RAM, 64 bytes raw (empty on DMG). -/
  bg_pal : P → ByteArray
  /-- CGB OBJ palette RAM, 64 bytes raw (empty on DMG). -/
  obj_pal : P → ByteArray
  /-- The last completed frame, 160 × 144 row-major (`Video::frame` as copied at the start of
  VBlank): CGB BGR555, DMG shade 0..3. All 0 before the first frame. -/
  frame : P → Array UInt16

/-- The APU as the whole machine sees it: `ClockApu` (the state transition), plus the channel DAC
levels that `m_cycle_tail` pushes into `Output::audio`. -/
class MachineApu (A : Type) extends ClockApu A where
  levels : A → Ratboy.Apu.Levels

end Ratboy.Machine
