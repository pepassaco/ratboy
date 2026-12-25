/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.CallsSettle
import RatboyModel.Ppu.QuickInert
import RatboyModel.Ppu.QuickInertOff
/-! # `BulkPpu` for the display unit's invariant
quick's skip followed by one dot is `j + 1` real dots, picture included, on every state where
`GoodPpu.Good` holds: `catch_up (j + 1)` is `j + 1` dots (`catch_up_dots_on` with
`Quiet`, `Calls` and `Lazy` built from `Good`'s fields, or `catch_up_dots_off`), and the first `j`
console dots do nothing outside the PPU (`QuickInert`). -/

namespace Ratboy.Ppu.GoodBulk
open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Ppu Ratboy.Quick Ratboy.Quick.Behind Ratboy.Ppu.GoodDot
open Ratboy.Ppu.GoodPpu

variable {A : Type} [QuickApu A]

/-! ## One dot -/

theorem ppu_dot_ppu (gb : Gb Unit A) : (ppu_dot gb).ppu.ppu = (afterDot gb.ppu).ppu := by
  unfold ppu_dot after_dot
  dsimp only
  have t : (take_ppu_irqs { gb with ppu := DmaPpu.dot gb.ppu }).ppu = afterDot gb.ppu := take_ppu _
  generalize take_ppu_irqs { gb with ppu := DmaPpu.dot gb.ppu } = x at t ⊢
  split
  · rw [blit_ppu, t]
  · rw [t]

theorem good_dot (gb : Gb Unit A) (g : Good gb.ppu) (room : (DmaPpu.cc gb.ppu).toNat + 2 < ROOM) :
    Good (ppu_dot gb).ppu :=
  good_ppu (ppu_dot_ppu gb).symm (LoopEnds.good_afterDot' gb.ppu g room).1

theorem cc_dot (gb : Gb Unit A) :
    (DmaPpu.cc (ppu_dot gb).ppu).toNat ≤ (DmaPpu.cc gb.ppu).toNat + 2 := by
  show (ppu_dot gb).ppu.ppu.cc.toNat ≤ gb.ppu.ppu.cc.toNat + 2
  rw [ppu_dot_ppu]
  show (afterDot gb.ppu).ppu.toCore.cc.toNat ≤ _
  rw [afterDot_core]
  show (Ppu.dot_core gb.ppu.ppu.toCore gb.ppu.video).1.cc.toNat ≤ _
  rw [(dot_core_cc gb.ppu.ppu.toCore gb.ppu.video).1, UInt64.toNat_add]
  have : (if gb.ppu.ppu.ds then (2 : UInt64) else 1).toNat ≤ 2 := by split <;> decide
  omega

/-! ## The window facts from `Good` -/

theorem stepN_eq (p : Ppu) : CatchUp.stepN p.toCore = (FifoSplit.stepOf p).toNat := by
  rw [FifoSplit.stepOf_toNat]; rfl

/-- **`catch_up (n)` = `n` dots, LCD on**, from `Good` and the events after the first `n - 1` dots. -/
theorem window_good (p : Ppu) (v : Video) (n : Nat) (hn : 0 < n) (U : GoodU p) (C : GoodC p)
    (lcd : (p.lcdc &&& 0x80 == 0) = false) (hroom : p.cc.toNat + 2 * n < ROOM)
    (hev : ∀ i < NUM_EVENTS, p.cc.toNat + (n - 1) * CatchUp.stepN p.toCore < (p.evAt i).toNat) :
    Ppu.catch_up p n.toUInt64 v = CatchUp.dots n p v := by
  have T := C.tm lcd
  have E := U.evly lcd
  have hR : ROOM = 2 ^ 60 := rfl
  rw [hR] at hroom
  have hs := CatchUp.stepN_cases p.toCore
  have hss : (FifoSplit.stepOf p).toNat = CatchUp.stepN p.toCore := (stepN_eq p).symm
  have hlcd : ¬ p.lcdc &&& 0x80 = 0 := fun h => by rw [h] at lcd; exact absurd lcd (by decide)
  have hsoon := T.soon; have hlag := T.lag; have hlead := T.lead; have hlo := T.lo; have hneg := T.neg
  have hahead := T.ahead; have hnowly := T.nowly
  have hE : p.ev_ly.toNat = p.ly_time.toNat := by rw [show p.ev_ly = p.ly_time from E]
  -- `n` is below `2^20`: the mode 1 event is at most `M1_AHEAD` ahead
  have hm1 := C.m1 lcd
  have h2 := hev 2 (by decide)
  have hM : M1_AHEAD = 210672 := rfl
  have hEV : EV_M1IRQ = 2 := rfl
  rw [hEV, hM] at hm1
  have hshort : n < 2 ^ 20 := by
    have : (n - 1) * 1 ≤ (n - 1) * CatchUp.stepN p.toCore := Nat.mul_le_mul_left _ (by omega)
    omega
  have hlo30 : -(2 ^ 30) ≤ p.cycles.toInt := by
    rcases hs with e | e <;> rw [e] at hlo <;> omega
  have Q : CatchUp.Quiet (CatchUp.noEdges p.toCore) n (CatchUp.stepN p.toCore) :=
    { lcd := hlcd
      step := rfl
      ev := hev
      r717 := U.r717
      pend := U.pend
      sync := E
      cache := U.refreshed.symm
      ahead := by show p.cc.toNat < p.ev_ly.toNat; omega
      soon := by show p.ev_ly.toNat ≤ p.cc.toNat + 1000; rcases hs with e | e <;> rw [e] at hsoon <;> omega
      lag := by show p.now.toNat ≤ p.cc.toNat + 8; omega
      lagly := by show p.now.toNat ≤ p.ev_ly.toNat; omega
      neg := hneg
      lo := by show -(2 ^ 62) ≤ p.cycles.toInt; omega
      near := by show p.cc.toNat - p.now.toNat < 2 ^ 20; omega
      short := hshort
      wrap := by show p.cc.toNat < 2 ^ 63; omega }
  have H : CatchUp.Ch (CatchUp.noEdges p.toCore) :=
    ⟨U.r717, U.bnd.congr rfl rfl rfl rfl rfl rfl rfl, hneg, by show -(2 ^ 60) ≤ p.cycles.toInt; omega, E, U.ly, T.big, T.par, by show p.now.toNat ≤ p.ly_time.toNat; omega,
      by show p.ly_time.toNat ≤ p.now.toNat + 1000; rcases hs with e | e <;> rw [e] at hsoon <;> omega⟩
  have Cl := CallsSettle.calls_full (CatchUp.noEdges p.toCore) n (CatchUp.stepN p.toCore) Q H
    (by show p.ly_time.toNat < 2 ^ 60 + 2 ^ 20; rcases hs with e | e <;> rw [e] at hsoon <;> omega) hlo30 T.sz T.lyc
    T.lyev (fun i hi => Nat.le_of_lt (T.evs i hi).2)
  have hn2 : n * CatchUp.stepN p.toCore ≤ 2 * n := by rcases hs with e | e <;> rw [e] <;> omega
  have L : FifoSplit.Lazy p n :=
    { ev := fun _ i hi => by rw [hss]; exact hev i hi
      r717 := U.r717
      pend := U.pend
      ly := U.ly
      sync := fun _ => E
      wrap := by rw [hss]; omega }
  have ok := C.pipe n (by rw [hss]; omega)
  exact catch_up_dots_on p n _ v hn Q Cl L ok

/-- One dot is `catch_up 1`. -/
theorem catch_up_one (p : Ppu) (v : Video) : Ppu.catch_up p (1 : Nat).toUInt64 v = CatchUp.dots 1 p v := by
  have h1 : ((1 : Nat).toUInt64 == 0) = false := rfl
  have hz : ∀ st : UInt64, st * ((1 : Nat).toUInt64 - 1) = 0 := fun st => by
    show st * 0 = 0
    exact UInt64.mul_zero
  unfold Ppu.catch_up
  simp only [h1, Bool.false_eq_true, if_false, hz, UInt64.add_zero]
  split <;> rfl

/-! ## `BulkPpu.quiet` -/

theorem quiet (irqt : ∀ u : Unit, Good u → u.ppu.irq = 0 → u.ppu.irq_time = DISABLED)
    (gb : Gb Unit A) (j : Nat) (g : Good gb.ppu) (hroom : (DmaPpu.cc gb.ppu).toNat + 2 * (j + 1) < ROOM)
    (hj : j + 1 ≤ dots_to_event gb) :
    iter ppu_dot (j + 1) gb =
      ppu_dot { gb with ppu := QuickPpu.skip gb.ppu (UInt64.ofNat (ds_step gb * j)) } := by
  have hR : ROOM = 2 ^ 60 := rfl
  have hcc : DmaPpu.cc gb.ppu = gb.ppu.ppu.cc := rfl
  rw [hR, hcc] at hroom
  obtain ⟨U, C⟩ := id g
  have Cc := C (by rw [hR]; omega)
  have hst : CatchUp.stepN gb.ppu.ppu.toCore = (if gb.ppu.ppu.ds then 2 else 1) := rfl
  have hs2 : (if gb.ppu.ppu.ds then 2 else 1) ≤ 2 := by split <;> omega
  have hs1 : 1 ≤ (if gb.ppu.ppu.ds then 2 else 1) := by split <;> omega
  have hjs : j * (if gb.ppu.ppu.ds then 2 else 1) ≤ 2 * j := by
    rcases Nat.le_total (if gb.ppu.ppu.ds then 2 else 1) 1 with h | h
    · have : j * (if gb.ppu.ppu.ds then 2 else 1) ≤ j * 1 := Nat.mul_le_mul_left j h
      omega
    · have : j * (if gb.ppu.ppu.ds then 2 else 1) ≤ j * 2 := Nat.mul_le_mul_left j hs2
      omega
  refine quiet_of_window gb j (by omega) ?_ ?_
  · -- the first `j` dots are inert
    by_cases hj0 : j = 0
    · subst hj0; rfl
    by_cases lcd : (gb.ppu.ppu.lcdc &&& 0x80 == 0) = false
    · obtain ⟨irq0, hev, hold⟩ := window_on gb j lcd hj (by omega) (by omega)
      have hC : (UInt64.ofNat (gb.ppu.ppu.cc.toNat + j * (if gb.ppu.ppu.ds then 2 else 1))).toNat =
          gb.ppu.ppu.cc.toNat + j * (if gb.ppu.ppu.ds then 2 else 1) := by
        rw [UInt64.toNat_ofNat']; omega
      exact inert_on j gb _ lcd irq0 (irqt gb.ppu g irq0)
        (fun i hi => UInt64.lt_iff_toNat_lt.mpr (by rw [hC]; exact hev i hi)) (by rw [hC]; exact Nat.le_refl _) hold
    · have lcd' : (gb.ppu.ppu.lcdc &&& 0x80 == 0) = true := by
        cases h : (gb.ppu.ppu.lcdc &&& 0x80 == 0)
        · exact absurd h lcd
        · rfl
      obtain ⟨irq0, hf, hold⟩ := window_off gb j lcd' hj (by omega) (by omega)
      rw [frame_toNat] at hf
      have : (if gb.ppu.ppu.ds then 140448 else 70224) ≤ 140448 := by split <;> omega
      exact inert_off j gb lcd' irq0 (irqt gb.ppu g irq0) (by rw [frame_toNat]; exact hf)
        (by omega) (by omega) hold
  · -- `catch_up (j + 1)` is `j + 1` dots
    by_cases hj0 : j = 0
    · subst hj0; exact catch_up_one _ _
    by_cases lcd : (gb.ppu.ppu.lcdc &&& 0x80 == 0) = false
    · obtain ⟨_, hev, _⟩ := window_on gb j lcd hj (by omega) (by omega)
      exact window_good gb.ppu.ppu gb.ppu.video (j + 1) (by omega) U Cc lcd (by rw [hR]; omega)
        (fun i hi => by rw [hst, show j + 1 - 1 = j by omega]; exact hev i hi)
    · have lcd' : (gb.ppu.ppu.lcdc &&& 0x80 == 0) = true := by
        cases h : (gb.ppu.ppu.lcdc &&& 0x80 == 0)
        · exact absurd h lcd
        · rfl
      obtain ⟨_, hf, _⟩ := window_off gb j lcd' hj (by omega) (by omega)
      rw [frame_toNat] at hf
      have hl : gb.ppu.ppu.lcdc &&& 0x80 = 0 := eq_of_beq lcd'
      have hfN : CatchUp.frameN gb.ppu.ppu.toCore = if gb.ppu.ppu.ds then 140448 else 70224 := by
        unfold CatchUp.frameN; split <;> rfl
      have hss : (FifoSplit.stepOf gb.ppu.ppu).toNat = (if gb.ppu.ppu.ds then 2 else 1) :=
        FifoSplit.stepOf_toNat _
      have : (if gb.ppu.ppu.ds then 140448 else 70224) ≤ 140448 := by split <;> omega
      have hjj : j ≤ j * (if gb.ppu.ppu.ds then 2 else 1) := Nat.le_mul_of_pos_right _ hs1
      have hn2 : (j + 1) * (if gb.ppu.ppu.ds then 2 else 1) ≤ 2 * (j + 1) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      refine catch_up_dots_off gb.ppu.ppu (j + 1) gb.ppu.video (by omega) (by omega) hl
        (by rw [hfN, hst, show j + 1 - 1 = j by omega]; exact hf) ?_ (Cc.pipe (j + 1) (by rw [hss]; omega))
      exact
        { ev := fun h => absurd hl h
          r717 := U.r717
          pend := U.pend
          ly := U.ly
          sync := fun h => absurd hl h
          wrap := by rw [hss]; omega }

/-- **`BulkPpu`** for the display unit's invariant (given that a cleared interrupt request has
no due time). -/
theorem bulk (irqt : ∀ u : Unit, Good u → u.ppu.irq = 0 → u.ppu.irq_time = DISABLED) :
    BulkPpu (P := Unit) (A := A) (fun gb => Good gb.ppu) where
  good_dot gb g room := good_dot gb g room
  cc_dot gb _ := cc_dot gb
  quiet gb j g room hj := quiet irqt gb j g room hj
  frame _ _ _ _ _ g := g

/-- **`BulkPpu`** for the display unit's invariant (`Good` carries the interrupt fact). -/
theorem bulk' : BulkPpu (P := Unit) (A := A) (fun gb => Good gb.ppu) :=
  bulk (fun _ g h => g.1.irq h)

end Ratboy.Ppu.GoodBulk
