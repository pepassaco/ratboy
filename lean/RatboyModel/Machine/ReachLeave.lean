/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.ReachAll
import RatboyModel.Machine.ReachFin
import RatboyModel.Quick.LeaveHalt
/-! `leave_halt`'s clearing of the halt bookkeeping keeps the reachable-state facts. -/

namespace Ratboy.Machine.Reach

open Ratboy.Gb Ratboy.Ppu Ratboy.Quick.LeaveHalt

/-- `Sane` does not read what `leave_halt` clears. -/
theorem sane_cleared {A : Type} [MachineApu A] (g : Gb Ppu.Unit A) (s : Sane g) : Sane (cleared g) := by
  unfold cleared
  cases g.hdma.was_halted
  all_goals exact ⟨⟨s.inv.halted, s.inv.ack, s.inv.rom, s.inv.step, s.inv.fetch⟩, s.flag, s.idle,
    s.pending, s.serial, s.clock⟩

/-- Nor do the facts of the fetch boundary. -/
theorem finOk_cleared {P A : Type} [DmaPpu P] [ClockApu A] (input : Input) (g : Gb P A)
    (h : FinOk input g) : FinOk input (cleared g) := by
  unfold cleared
  cases g.hdma.was_halted
  all_goals exact h

#print axioms sane_cleared
#print axioms finOk_cleared

end Ratboy.Machine.Reach
