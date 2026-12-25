/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.LinkPower
/-! The serial port's bound, which the link of one cycle assumes, holds in every state a cycle
reaches from a state that has it, and after every power-up. The movie-level theorem is
`run_link_of` (`LinkPowerUp`). -/

namespace Ratboy.Machine.Link

open Ratboy.Gb RatboyModel.Spec

variable {P A : Type} [MachinePpu P] [MachineApu A]

/-- A cycle keeps the serial port's bound. -/
theorem cycle_bounded (g : Gb P A) (i : Input) (b : SerialBound g.serial) :
    SerialBound (Machine.cycle g i).1.serial := by
  let g0 : Gb P A := { g with joypad := { g.joypad with buttons := i.buttons } }
  have m : (Machine.cycle g i).1 = (Gb.cycle Clock.m_cycle g i {}).1 := rfl
  have c : Gb.cycle Clock.m_cycle g i {} =
      (if (settle g0 i.power).2 then Clock.m_cycle (settle g0 i.power).1 {}
        else (Gb.off_cycle (settle g0 i.power).1, {})) := by
    unfold Gb.cycle
    rfl
  have s : SerialBound (settle g0 i.power).1.serial := by
    unfold settle
    split
    · split
      · exact b
      · exact b
    split
    · exact b
    · exact power_up_bounded g0
  rw [m, c]
  split
  · exact m_cycle_bounded _ _ s
  · have o : ∀ h : Gb P A, (Gb.off_cycle h).serial = h.serial := fun h => by
      unfold Gb.off_cycle
      rw [off_ticks_others 8 h]
      dsimp only
      split <;> rfl
    show SerialBound (Gb.off_cycle _).serial
    rw [o]
    exact s

theorem run_bounded_serial (inputs : List Input) (g : Gb P A) (b : SerialBound g.serial) :
    SerialBound (Machine.run g inputs).serial := by
  induction inputs generalizing g with
  | nil => exact b
  | cons i is ih => exact ih _ (cycle_bounded g i b)

#print axioms cycle_bounded

end Ratboy.Machine.Link
