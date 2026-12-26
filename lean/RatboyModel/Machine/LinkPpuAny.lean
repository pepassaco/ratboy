/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.LinkPpuReal
import RatboyModel.Machine.RenderIrr
/-! # The display unit's link at either render setting

The walk of `LinkWalk.lean` with an invariant that does not ask for rendering. `Real.Inv` asks for
it only so that the model's operations (`portOf`, which reads the switch as on) agree with the
specification's (`portS`, which reads it) on the switch. Here the specification's side reads it as
on too (`portST`), and since no console function but `rendered` reads it (`RenderIrr.lean`), the
result is the specification with `portS` again. -/

namespace Ratboy.Machine.Link.Any

open RatboyModel.Spec RatboyModel.Spec.GbMachine
open Ratboy.Gb Ratboy.Ppu Ratboy.Ppu.GoodPpu Ratboy.Ppu.PortLink
open Ratboy.Quick.Behind (ROOM)
open Ratboy.Machine.Link.Real (toPpu portS coreS Laws Grade g4 Room Mode PA CA oA GM GS M Resumes Ready
  absGS upS dot_eq flip_eq)
open RatboyModel.Spec.GbClock RatboyModel.Spec.GbDmaMachine RatboyModel.Spec.GbBusMachine
  RatboyModel.Spec.GbCycle

/-- The specification's display operations with the render switch read as on, as the model's. -/
abbrev portST : GbPpuPort PpuState.PpuState := RNat.reread portS (fun _ => true)

/-- `Good`, the LY event near, at clock `c`; rendering or not. -/
def Inv [γ : Grade] (c : Nat) (u : Ppu.Unit) : Prop :=
  Good u ∧ GoodLy.G γ.j u ∧ u.ppu.cc.toNat = c


/-- `Inv`'s last part: at clock `c`. -/
def anyTail : Walk.Tail where
  T c u := u.ppu.cc.toNat = c
  cc h := h
  keep _ _ e := e

/-- The walk's instance: either render setting, the specification's display state with the
switch read as on. -/
def anySide : Walk.Side :=
  { anyTail with
    Q := PpuState.PpuState, toQ := toPpu, port := portST, core := coreS
    specPort := fun m r => Walk.specPortG (τ := anyTail) (m := m) (r := r) (fun _ => true) (fun _ _ _ => rfl)
    specCore := fun m L r => Walk.specCoreG (τ := anyTail) (m := m) (L := L) (r := r)
    dot := dot_eq
    flip := flip_eq }

variable [γ : Grade] (L : Laws)

section Console
open RatboyModel.Spec.ApuState (ApuCore)
open Ratboy.Apu (absApu)

/-- `fS` follows `fA` from the states at any clock with room, and moves the clock by at most `K`. -/
def Sim (K : Nat) (fA : GM → GM) (fS : GS → GS) : Prop :=
  ∀ (c : Nat) (g : GM), Inv c g.ppu → c + K + 8 < ROOM →
    fS (M g) = M (fA g) ∧ ∃ c', c ≤ c' ∧ c' ≤ c + K ∧ Inv c' (fA g).ppu

/-- `Sim K` at one state. -/
def At (K c : Nat) (g : GM) (fA : GM → GM) (fS : GS → GS) : Prop :=
  fS (M g) = M (fA g) ∧ ∃ c', c ≤ c' ∧ c' ≤ c + K ∧ Inv c' (fA g).ppu

/-- A cycle the CPU does not run switches no speed. -/
theorem body_after_ds (z : GM) (h : body_runs PA CA z = false) :
    (body_after PA CA oA z).double_speed = z.double_speed :=
  Real.body_after_ds z h

include L in
theorem body_runs_eq (c : Nat) (g : GM) (h : Inv c g.ppu) (hi : c + 8 < ROOM) :
    body_runs portST coreS (M g) = body_runs PA CA g :=
  Walk.body_runs_eq (X := anySide) L c g h hi

include L in
theorem at_m_cycle_hdma (h4 : γ.j ≤ 4) (c : Nat) (g : GM) (h : Inv c g.ppu) (hi : c + 16 + 8 < ROOM)
    (two : 2 ≤ c) (x : Resumes c g) :
    At 16 c g (m_cycle_hdma PA CA oA) (m_cycle_hdma portST coreS oA) :=
  Walk.at_m_cycle_hdma (X := anySide) L h4 c g h hi two x

omit γ in
include L in
theorem at_body (c : Nat) (zm : Gb Ppu.Unit Ratboy.Apu.Apu) (h : @Inv g4 c zm.ppu)
    (hi : c + 8 < ROOM) (rd : Ready zm) :
    ∃ γ' : Grade, ((body_after PA CA oA (absGA zm)).double_speed = zm.double_speed → γ' = g4) ∧
      @At γ' 0 c (absGA zm) (body_after PA CA oA) (body_after portST coreS oA) :=
  Walk.at_body (X := anySide) L c zm h hi rd

omit γ in
theorem sent_eq (L : Laws) (c : Nat) (g : GM) (h : @Inv g4 c g.ppu) (hi : c + 8 < ROOM) :
    m_cycle_sent portST coreS (M g) = m_cycle_sent PA CA g :=
  Walk.sent_eq (X := anySide) L c g h hi

omit γ in
/-- **`Gb::cycle` with the real display and sound units is the specification**, the render switch
read as on. `g` is at clock `c` with room; on the M-cycle where power comes back, the fresh display
unit is at `c0`. `Ready` is asked of the state the M-cycle starts from. The clock moves by at most
16. -/
theorem cycle_link_st (L : Laws) (g : Gb Ppu.Unit Ratboy.Apu.Apu) (i : Input) (c c0 : Nat)
    (h : @Inv g4 c g.ppu) (hi : c + 24 < ROOM) (serial : SerialBound g.serial)
    (up : g.powered = false → i.power = true →
      @Inv g4 c0 (Ratboy.Gb.power_up (pressed g i)).ppu ∧ c0 + 24 < ROOM)
    (rd : i.power = true → Ready (Ratboy.Gb.settle (pressed g i) i.power).1) :
    absGS (Machine.cycle g i).1 =
        GbCycle.cycle portST coreS apuRustOps (upS (pressed g i)) (absGS g) i.buttons.toNat i.power ∧
      (Machine.cycle g i).2.serial.map UInt8.toNat =
        (GbCycle.cycle_sent portST coreS (upS (pressed g i)) (absGS g)
          i.buttons.toNat i.power).toList ∧
      ∃ c', c' ≤ max c c0 + 16 ∧ @Inv g4 c' (Machine.cycle g i).1.ppu :=
  Walk.cycle_link (X := anySide) L g i c c0 h hi serial up rd

end Console

/-! ## At either render setting -/

omit γ in
/-- `Real.Inv` with the render switch at `r`: `InvR true` is `Real.Inv`. -/
def InvR [γ : Grade] (r : Bool) (c : Nat) (u : Ppu.Unit) : Prop :=
  Good u ∧ GoodLy.G γ.j u ∧ u.ppu.render = r ∧ u.ppu.cc.toNat = c

omit γ in
theorem InvR.inv {γ : Grade} {r : Bool} {c : Nat} {u : Ppu.Unit} (h : @InvR γ r c u) : @Inv γ c u :=
  ⟨h.1, h.2.1, h.2.2.2⟩

omit γ in
theorem InvR.of_inv {γ : Grade} {c : Nat} {u : Ppu.Unit} (h : @Inv γ c u) : @InvR γ u.ppu.render c u :=
  ⟨h.1, h.2.1, rfl, h.2.2⟩

omit γ in
theorem invR_true [γ : Grade] (c : Nat) (u : Ppu.Unit) : @Real.Inv γ c u ↔ InvR true c u := Iff.rfl

omit γ in
theorem inv_of_real {γ : Grade} {c : Nat} {u : Ppu.Unit} (h : @Real.Inv γ c u) : @Inv γ c u :=
  ⟨h.1, h.2.1, h.2.2.2⟩

omit γ in
/-- **`Gb::cycle` with the real display and sound units is the specification, rendering or not**:
`Real.cycle_link_real` without `render = true`. -/
theorem cycle_link_any (L : Laws) (g : Gb Ppu.Unit Ratboy.Apu.Apu) (i : Input) (c c0 : Nat)
    (h : @Inv g4 c g.ppu) (hi : c + 24 < ROOM) (serial : SerialBound g.serial)
    (up : g.powered = false → i.power = true →
      @Inv g4 c0 (Ratboy.Gb.power_up (pressed g i)).ppu ∧ c0 + 24 < ROOM)
    (rd : i.power = true → Ready (Ratboy.Gb.settle (pressed g i) i.power).1) :
    absGS (Machine.cycle g i).1 =
        GbCycle.cycle portS coreS apuRustOps (upS (pressed g i)) (absGS g) i.buttons.toNat i.power ∧
      (Machine.cycle g i).2.serial.map UInt8.toNat =
        (GbCycle.cycle_sent portS coreS (upS (pressed g i)) (absGS g)
          i.buttons.toNat i.power).toList ∧
      ∃ c', c' ≤ max c c0 + 16 ∧ @Inv g4 c' (Machine.cycle g i).1.ppu := by
  obtain ⟨a, b, k⟩ := cycle_link_st L g i c c0 h hi serial up rd
  refine ⟨a.trans ?_, b.trans ?_, k⟩
  · exact RNat.cycle_irr portS (fun _ => true) coreS apuRustOps _ _ _ _
  · exact congrArg Option.toList (RNat.cycle_sent_irr portS (fun _ => true) coreS _ _ _ _)

#print axioms cycle_link_any

end Ratboy.Machine.Link.Any
