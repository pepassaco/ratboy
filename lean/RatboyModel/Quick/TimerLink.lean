/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.Timer
import RatboyModel.Timer.Link
import RatboyModel.Spec.QuickTimer
/-! The model of `crates/quick/src/timer.rt` is the specification the Rattle code is proved equal
to (`crates/quick/specs/QuickTimer.antt`). With `Quick.Timer.run_eq_ticks`: the emulator's
`timer::run` is `n` calls of `Timer::tick`. -/

namespace Ratboy.Quick.Timer

open Ratboy.Timer
open RatboyModel.Spec

abbrev Run := RatboyModel.Spec.QuickTimer.Run

private theorem and8 (x y : UInt8) : (x &&& y).toNat = Nat.land x.toNat y.toNat := by
  rw [UInt8.toNat_and]; rfl
private theorem beq8 (x y : UInt8) : (x == y) = Nat.beq x.toNat y.toNat := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, beq_iff_eq, UInt8.toNat_inj]

theorem idle_abs (t : Timer) : QuickTimer.idle (absTimer t) = (t.reload == .Idle) := by
  show (!GbTimer.overflowed (absReload t.reload) && !GbTimer.reloaded (absReload t.reload)) = _
  cases t.reload <;> rfl

theorem tick00 (t : Timer) :
    absTimer (t.tick 0 0).1 = GbTimer.tick (absTimer t) ∧
      (t.tick 0 0).2.irq = GbTimer.reload_irq (absTimer t) := by
  have h := tick_abs t 0 0
  exact ⟨h.1, congrArg GbTimer.EdgesCore.irq h.2⟩

theorem mod2_abs (x m : Nat) : QuickTimer.mod2 x m = mod2 x m := rfl

theorem period_abs (tac : UInt8) : QuickTimer.period tac.toNat = (tac_bit tac).toNat <<< 1 := by
  show GbTimer.tac_bit tac.toNat * 2 = _
  rw [← tac_bit_abs, Nat.shiftLeft_eq]

theorem skipped_abs (t : Timer) (n : Nat) :
    absTimer { t with counter := t.counter + UInt16.ofNat (n &&& 0xFFFF) } =
      QuickTimer.skipped (absTimer t) n := by
  have h : (t.counter + UInt16.ofNat (n &&& 0xFFFF)).toNat =
      (t.counter.toNat + Nat.land n 65535 % 65536) % 65536 := by
    rw [UInt16.toNat_add, UInt16.toNat_ofNat']
    rfl
  simp only [QuickTimer.skipped, absTimer, h]

theorem tima_add (x : UInt8) (k : Nat) : (x + UInt8.ofNat k).toNat = (x.toNat + k % 256) % 256 := by
  rw [UInt8.toNat_add, UInt8.toNat_ofNat']

theorem counted_abs (t : Timer) (k n : Nat) :
    absTimer { t with tima := t.tima + UInt8.ofNat k,
                      counter := t.counter + UInt16.ofNat (n &&& 0xFFFF) } =
      QuickTimer.counted (absTimer t) k n := by
  have e : ({ absTimer t with tima := ((absTimer t).tima + k % 256) % 256 } : GbTimer.TimerCore) =
      absTimer { t with tima := t.tima + UInt8.ofNat k } := by
    show _ = ({ absTimer t with tima := (t.tima + UInt8.ofNat k).toNat } : GbTimer.TimerCore)
    rw [tima_add]
    rfl
  refine (skipped_abs { t with tima := t.tima + UInt8.ofNat k } n).trans ?_
  show _ = QuickTimer.skipped
    ({ absTimer t with tima := ((absTimer t).tima + k % 256) % 256 } : GbTimer.TimerCore) n
  rw [e]

/-- **The loop of `timer::run` is the specification's.** -/
theorem run_loop_abs (fuel : Nat) (t : Timer) (left : Nat) (irq : Bool) :
    QuickTimer.run_loop fuel (absTimer t) left irq =
      { timer := absTimer (run_loop fuel t left irq).1, irq := (run_loop fuel t left irq).2 } := by
  induction fuel generalizing t left irq with
  | zero => rfl
  | succ fuel ih =>
    unfold run_loop
    show (match Nat.beq left 0 with
      | true => QuickTimer.done (absTimer t) irq
      | false => _) = _
    by_cases h0 : left = 0
    · subst h0; rfl
    have b0 : Nat.beq left 0 = false := by
      rw [Bool.eq_false_iff]; intro h; exact h0 (Nat.eq_of_beq_eq_true h)
    rw [b0, if_neg h0]
    dsimp only
    rw [idle_abs]
    by_cases hr : t.reload = .Idle
    case neg =>
      have hr' : (t.reload == .Idle) = false := by simpa using hr
      have hr'' : (t.reload != .Idle) = true := by simp [bne, hr']
      rw [hr', if_pos hr'']
      simp only [Bool.not_false]
      rw [← (tick00 t).1, ← (tick00 t).2]
      exact ih _ _ _
    have hr' : (t.reload == .Idle) = true := by simpa using hr
    have hr'' : ¬(t.reload != .Idle) = true := by simp [bne, hr']
    rw [hr', if_neg hr'']
    simp only [Bool.not_true]
    have off : Nat.beq (Nat.land (absTimer t).tac 4) 0 = (t.tac &&& 4 == 0) := by
      show Nat.beq (Nat.land t.tac.toNat 4) 0 = _
      rw [beq8, and8]; rfl
    rw [off]
    by_cases hoff : (t.tac &&& 4 == 0) = true
    case pos =>
      rw [hoff, if_pos rfl, ← skipped_abs]
      rfl
    have hoff' : (t.tac &&& 4 == 0) = false := by simpa using hoff
    rw [hoff']
    simp only [Bool.false_eq_true, ↓reduceIte, span_shift, mod2_period]
    have fe : QuickTimer.first_edge (absTimer t) =
        (tac_bit t.tac).toNat <<< 1 - t.counter.toNat % ((tac_bit t.tac).toNat <<< 1) := by
      unfold QuickTimer.first_edge
      show QuickTimer.period t.tac.toNat - QuickTimer.mod2 t.counter.toNat (QuickTimer.period t.tac.toNat) = _
      rw [period_abs, mod2_abs, mod2_period]
    have ed : QuickTimer.edges (absTimer t) left =
        1 + (left - QuickTimer.first_edge (absTimer t)) / ((tac_bit t.tac).toNat <<< 1) := by
      unfold QuickTimer.edges
      show 1 + _ / QuickTimer.period t.tac.toNat = _
      rw [period_abs]
    have tn : (absTimer t).tima = t.tima.toNat := rfl
    rw [ed, fe, tn]
    generalize hP : (tac_bit t.tac).toNat <<< 1 = P
    generalize hf : P - t.counter.toNat % P = first
    by_cases hlt : left < first
    · have b1 : Nat.ble first left = false := by
        rw [Bool.eq_false_iff]; intro h; exact absurd (Nat.le_of_ble_eq_true h) (by omega)
      rw [b1, if_pos hlt]
      simp only [Bool.not_false]
      rw [← skipped_abs]; rfl
    have b1 : Nat.ble first left = true := Nat.ble_eq_true_of_le (by omega)
    rw [b1, if_neg hlt]
    simp only [Bool.not_true]
    generalize he : 1 + (left - first) / P = edges
    by_cases hed : edges < 256 - t.tima.toNat
    · have b2 : Nat.ble (256 - t.tima.toNat) edges = false := by
        rw [Bool.eq_false_iff]; intro h; exact absurd (Nat.le_of_ble_eq_true h) (by omega)
      rw [b2, if_pos hed]
      simp only [Bool.not_false]
      rw [← counted_abs]; rfl
    have b2 : Nat.ble (256 - t.tima.toNat) edges = true := Nat.ble_eq_true_of_le (by omega)
    rw [b2, if_neg hed]
    simp only [Bool.not_true]
    have bo : QuickTimer.before_overflow (absTimer t) = first + (256 - t.tima.toNat - 1) * P - 1 := by
      show QuickTimer.first_edge (absTimer t) +
        (256 - t.tima.toNat - 1) * QuickTimer.period t.tac.toNat - 1 = _
      rw [fe, hP, hf, period_abs, hP]
    generalize hs : first + (256 - t.tima.toNat - 1) * P - 1 = s at bo ⊢
    have ao : QuickTimer.at_overflow (absTimer t) =
        absTimer { t with tima := t.tima + UInt8.ofNat (256 - t.tima.toNat - 1),
                          counter := t.counter + UInt16.ofNat (s &&& 0xFFFF) } := by
      show QuickTimer.counted (absTimer t) (256 - t.tima.toNat - 1)
        (QuickTimer.before_overflow (absTimer t)) = _
      rw [bo, counted_abs]
    rw [ao, bo, ← (tick00 _).1, ← (tick00 _).2]
    exact ih _ _ _

/-- **`timer::run` as specified is `n` ticks**: what the Rattle contract of `run` says, read on the
model's timer. -/
theorem spec_run (t : Timer) (n : Nat) :
    QuickTimer.run (absTimer t) n =
      { timer := absTimer (ticked t n).1, irq := (ticked t n).2 } := by
  show QuickTimer.run_loop n (absTimer t) n false = _
  rw [run_loop_abs]
  show ({ timer := absTimer (run t n).1, irq := (run t n).2 } : QuickTimer.Run) = _
  rw [run_eq_ticks]

/-- `until_overflow` of the model is the specification's. -/
theorem until_overflow_abs (t : Timer) : QuickTimer.until_overflow (absTimer t) = until_overflow t := by
  show (match Nat.beq (Nat.land (absTimer t).tac 4) 0 || !QuickTimer.idle (absTimer t) with
    | true => none
    | false => some (QuickTimer.overflow_in (absTimer t))) = until_overflow t
  unfold until_overflow
  have off : Nat.beq (Nat.land (absTimer t).tac 4) 0 = (t.tac &&& 4 == 0) := by
    show Nat.beq (Nat.land t.tac.toNat 4) 0 = _
    rw [beq8, and8]; rfl
  have nb : (!(t.reload == .Idle)) = (t.reload != .Idle) := rfl
  have ov : QuickTimer.overflow_in (absTimer t) =
      (tac_bit t.tac).toNat <<< 1 - mod2 t.counter.toNat ((tac_bit t.tac).toNat <<< 1) +
        (256 - t.tima.toNat - 1) * ((tac_bit t.tac).toNat <<< 1) := by
    unfold QuickTimer.overflow_in
    show QuickTimer.period t.tac.toNat - QuickTimer.mod2 t.counter.toNat (QuickTimer.period t.tac.toNat) +
      (256 - t.tima.toNat - 1) * QuickTimer.period t.tac.toNat = _
    rw [period_abs, mod2_abs]
  rw [off, idle_abs, nb, ov]
  dsimp only
  cases (t.tac &&& 4 == 0 || t.reload != Reload.Idle) <;> rfl

end Ratboy.Quick.Timer
