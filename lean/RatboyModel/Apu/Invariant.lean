/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Apu.Theorems
import RatboyModel.Machine.Apu
import RatboyModel.Quick.Behind
/-! What the quick core needs of the sound unit: its well-formedness (`Gsr.WF`, nonzero pulse
periods) holds at power-on and after boot, is kept by every operation that changes the unit
(`Theorems.lean` proves it for `Gsr`), and under it `Apu::run n` is `n` ticks. A loaded save state
need not satisfy it. -/

namespace Ratboy.Apu

open Ratboy.Quick.Behind (iter)

def Apu.WF : Apu → Prop
  | .Gambatte g => g.WF

theorem Apu.WF_power_on (cgb : Bool) : (Apu.power_on cgb).WF := Gsr.WF_power_on _ _ _
theorem Apu.WF_with_model (m : ApuModel) (wave : Vector UInt8 16) : (Apu.with_model m wave).WF :=
  Gsr.WF_power_on _ _ _
theorem Apu.WF_post_boot (cgb : Bool) : (Apu.post_boot cgb).WF := Gsr.WF_post_boot cgb
theorem Apu.WF_boot_handover {a : Apu} (w : a.WF) : a.boot_handover.WF := by
  obtain ⟨g⟩ := a
  exact Gsr.WF_boot_handover w
theorem Apu.WF_boot_handover_after {a : Apu} (w : a.WF) (e c : UInt32) :
    (a.boot_handover_after e c).WF := by
  obtain ⟨g⟩ := a
  have h := Gsr.WF_boot_handover w
  have t : ∀ (n : Nat) (x : Gsr), x.WF → (Gsr.ticks n x).WF := fun n x w => Gsr.WF_ticks n w
  exact ⟨(t c.toNat _ h).1, (t e.toNat _ h).2⟩
theorem Apu.WF_tick {a : Apu} (w : a.WF) : a.tick.WF := by
  obtain ⟨g⟩ := a
  exact Gsr.WF_tick w
theorem Apu.WF_run {a : Apu} (w : a.WF) (n : Nat) : (a.run n).WF := by
  obtain ⟨g⟩ := a
  show (g.run n).WF
  rw [Gsr.run_eq_ticks n g w]
  exact Gsr.WF_ticks n w
theorem Apu.WF_div_reset {a : Apu} (w : a.WF) : a.div_reset.WF := by
  obtain ⟨g⟩ := a
  exact Gsr.WF_div_reset w
theorem Apu.WF_set_double_speed {a : Apu} (w : a.WF) (ds : Bool) : (a.set_double_speed ds).WF := by
  obtain ⟨g⟩ := a
  exact Gsr.WF_set_double_speed w ds
theorem Apu.WF_write {a : Apu} (w : a.WF) (addr : UInt16) (v : UInt8) : (a.write addr v).WF := by
  obtain ⟨g⟩ := a
  exact Gsr.WF_write w addr v

/-- **`run n` is `n` ticks**, on every unit the console can reach. -/
theorem Apu.run_eq_iter (a : Apu) (w : a.WF) (n : Nat) : a.run n = iter Apu.tick n a := by
  obtain ⟨g⟩ := a
  have t : ∀ (m : Nat) (h : Gsr), iter Apu.tick m (.Gambatte h) = .Gambatte (h.ticks m) := by
    intro m
    induction m with
    | zero => intro h; rfl
    | succ m ih => intro h; exact ih h.tick
  show Apu.Gambatte (g.run n) = _
  rw [Gsr.run_eq_ticks n g w, t]

theorem Apu.WF_iter_tick {a : Apu} (w : a.WF) (n : Nat) : (iter Apu.tick n a).WF := by
  rw [← Apu.run_eq_iter a w]; exact Apu.WF_run w n

/-- What `behind.rt` calls: `Apu::run`. -/
instance : Ratboy.Quick.Behind.QuickApu Apu :=
  { (inferInstance : Ratboy.Gb.ClockApu Apu) with run := fun a n => a.run n.toNat, wf := Apu.WF }

/-- `BulkApu` restricted to the well-formed units. -/
theorem Apu.bulk (a : Apu) (w : a.WF) (n : UInt64) :
    Ratboy.Quick.Behind.QuickApu.run a n = iter Ratboy.Gb.ClockApu.tick n.toNat a :=
  Apu.run_eq_iter a w n.toNat

end Ratboy.Apu
