/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.RenderNat
/-! # The console's specification does not read the render switch

Off `rendered`, `switched` and `cycle_video`, no console specification reads `GbPpuPort.render`:
by the render-free naturality (`RenderNat.lean`) with the identity maps, running it with the
switch read any other way gives the same. -/

namespace Ratboy.Machine.Link.RNat

open RatboyModel.Spec RatboyModel.Spec.GbMachine

variable {P A : Type}

/-- The display operations with the switch read by `r`. -/
abbrev reread (x : GbPpuPort P) (r : P → Bool) : GbPpuPort P := { x with render := r }

instance agrees_id (o : GbApuOps A) : Nat.Agrees (_root_.id : A → A) o o := by
  constructor <;> intros <;> rfl

instance core_id (c : GbPpuCore P) : Nat.CoreAgrees (_root_.id : P → P) c c := by
  constructor <;> intros <;> rfl

instance port_reread (x : GbPpuPort P) (r : P → Bool) :
    PortAgrees (_root_.id : P → P) x (reread x r) := by
  constructor <;> intros <;> rfl

theorem mapC_id (g : GbCore P A) : Nat.mapC _root_.id _root_.id g = g := rfl

variable (x : GbPpuPort P) (r : P → Bool) (c : GbPpuCore P) (o : GbApuOps A)

theorem m_cycle_irr (g : GbCore P A) :
    GbCycle.m_cycle (reread x r) c o g = GbCycle.m_cycle x c o g :=
  GbCycle_m_cycle (f := _root_.id) (h := _root_.id) g

theorem powered_cycle_irr (p : Bool) (g : GbCore P A) :
    GbCycle.powered_cycle (reread x r) c o p g = GbCycle.powered_cycle x c o p g :=
  GbCycle_powered_cycle (f := _root_.id) (h := _root_.id) p g

theorem m_cycle_sent_irr (g : GbCore P A) :
    GbCycle.m_cycle_sent (reread x r) c g = GbCycle.m_cycle_sent x c g :=
  GbCycle_m_cycle_sent (f := _root_.id) (h := _root_.id) g

theorem body_after_irr (g : GbCore P A) :
    GbCycle.body_after (reread x r) c o g = GbCycle.body_after x c o g :=
  GbCycle_body_after (f := _root_.id) (h := _root_.id) g

theorem body_runs_irr (g : GbCore P A) :
    GbCycle.body_runs (reread x r) c g = GbCycle.body_runs x c g :=
  GbCycle_body_runs (f := _root_.id) (h := _root_.id) g

theorem m_cycle_hdma_irr (g : GbCore P A) :
    GbCycle.m_cycle_hdma (reread x r) c o g = GbCycle.m_cycle_hdma x c o g :=
  GbCycle_m_cycle_hdma (f := _root_.id) (h := _root_.id) g

theorem cycle_irr (u : GbCore P A → GbCore P A) (g : GbCore P A) (b : Nat) (p : Bool) :
    GbCycle.cycle (reread x r) c o u g b p = GbCycle.cycle x c o u g b p :=
  cycle_nat (f := _root_.id) (h := _root_.id) u u (fun _ => rfl) g b p

theorem cycle_sent_irr (u : GbCore P A → GbCore P A) (g : GbCore P A) (b : Nat) (p : Bool) :
    GbCycle.cycle_sent (reread x r) c u g b p = GbCycle.cycle_sent x c u g b p :=
  cycle_sent_nat (f := _root_.id) (h := _root_.id) u u (fun _ => rfl) g b p

end Ratboy.Machine.Link.RNat

#print axioms Ratboy.Machine.Link.RNat.m_cycle_irr
#print axioms Ratboy.Machine.Link.RNat.cycle_irr
#print axioms Ratboy.Machine.Link.RNat.cycle_sent_irr
