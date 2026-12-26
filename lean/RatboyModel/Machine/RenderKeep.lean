/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.ReachRender
/-! # A cycle keeps the render switch, unless the power comes back

`Reach.cycle_render` keeps a switch that is on (power-up turns it on). Without a power-up, a cycle
keeps the switch whichever way it is: powered, cut off, or off. -/

namespace Ratboy.Machine.Reach

open Ratboy.Gb Ratboy.Machine.Link

variable {P A : Type} [MachinePpu P] [MachineApu A] {β : Type} {obs : P → β}

/-- `cycle_obs` without the power-up: a value no operation changes is kept by a cycle in which
the power does not come back. -/
theorem cycle_obs_kept (L : ObsLaws obs) (g : Gb P A) (i : Input) (out : Gb.Output)
    (h : i.power = true → g.powered = true) :
    obs (Gb.cycle Clock.m_cycle g i out).1.ppu = obs g.ppu := by
  let g0 : Gb P A := { g with joypad := { g.joypad with buttons := i.buttons } }
  have c : Gb.cycle Clock.m_cycle g i out =
      (if (settle g0 i.power).2 then Clock.m_cycle (settle g0 i.power).1 out
        else (Gb.off_cycle (settle g0 i.power).1, out)) := by
    unfold Gb.cycle
    rfl
  have s : obs (settle g0 i.power).1.ppu = obs g.ppu := by
    have p0 : g0.powered = g.powered := rfl
    unfold settle
    split
    · split <;> rfl
    · next hp =>
      cases hq : i.power
      · rfl
      · exact absurd ((p0 ▸ h hq : g0.powered = true)) hp
  rw [c]
  split
  · exact (o_m_cycle _ _ L).trans s
  · have e : (Gb.off_cycle (settle g0 i.power).1).ppu = (settle g0 i.power).1.ppu := by
      unfold Gb.off_cycle
      rw [off_ticks_others 8 (settle g0 i.power).1]
      dsimp only
      split <;> rfl
    show obs (Gb.off_cycle _).ppu = _
    rw [e]; exact s

/-- **A cycle keeps the render switch** (on or off) when the power does not come back. -/
theorem cycle_render_kept (g : Gb Ppu.Unit A) (i : Input) (out : Gb.Output)
    (h : i.power = true → g.powered = true) :
    (Gb.cycle Clock.m_cycle g i out).1.ppu.ppu.render = g.ppu.ppu.render :=
  cycle_obs_kept unit_render g i out h

/-- The same for `Machine.cycle`. -/
theorem machine_cycle_render (g : Gb Ppu.Unit A) (i : Input) (h : i.power = true → g.powered = true) :
    (Ratboy.Machine.cycle g i).1.ppu.ppu.render = g.ppu.ppu.render :=
  cycle_render_kept g i {} h

end Ratboy.Machine.Reach

#print axioms Ratboy.Machine.Reach.machine_cycle_render
