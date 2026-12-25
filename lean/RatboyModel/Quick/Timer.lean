/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
-- Derived from Gambatte-Speedrun r717 libgambatte/src/tima.cpp (GPL-2.0-only),
-- Copyright (C) 2007 sinamas and contributors.
import RatboyModel.Timer.Theorems
/-! The closed-form timer of `crates/quick/src/timer.rt` (`run`, `until_overflow`), transliterated,
and the proof that it is that many calls of `Timer.tick`. -/

namespace Ratboy.Quick.Timer

open Ratboy.Timer

/-! ## The reference: `n` calls of `tick` -/

/-- `n` T-cycles with no register write, and whether any of them requested the interrupt. -/
def ticked (t : Timer) : Nat → Timer × Bool
  | 0 => (t, false)
  | n + 1 =>
    let r := ticked t n
    let s := r.1.tick 0 0
    (s.1, r.2 || s.2.irq)

/-! ## `timer.rt`, transliterated. `n`, `left` are `u64` in Rattle: here naturals. -/

/-- `behind::div2`: `x / m` for `m` a power of two, as a shift. -/
def div2 (x m : Nat) : Nat := x >>> m.log2

/-- `behind::mod2`: `x % m` for `m` a power of two, as a mask. -/
def mod2 (x m : Nat) : Nat := x &&& (m - 1)

/-- Core's `Nat.log2_two_pow` and `Nat.and_two_pow_sub_one_eq_mod` use choice. -/
theorem div2_pow (x k : Nat) (h : (2 ^ k).log2 = k) : div2 x (2 ^ k) = x / 2 ^ k := by
  unfold div2
  rw [h, Nat.shiftRight_eq_div_pow]

/-- `span / period` as `run` writes it: a shift by the period's exponent. -/
def shifted (tac : UInt8) (span : Nat) : Nat :=
  match (tac &&& 3).toNat with
  | 0 => span >>> 10
  | 1 => span >>> 4
  | 2 => span >>> 6
  | _ => span >>> 8

theorem span_shift (tac : UInt8) (span : Nat) :
    shifted tac span = span / ((tac_bit tac).toNat <<< 1) := by
  have h : (tac &&& 3).toNat < 4 := by
    rw [UInt8.toNat_and]
    exact Nat.lt_succ_of_le Nat.and_le_right
  unfold tac_bit shifted
  generalize (tac &&& 3).toNat = n at h ⊢
  match n, h with
  | 0, _ => exact Nat.shiftRight_eq_div_pow span 10
  | 1, _ => exact Nat.shiftRight_eq_div_pow span 4
  | 2, _ => exact Nat.shiftRight_eq_div_pow span 6
  | 3, _ => exact Nat.shiftRight_eq_div_pow span 8

/-- The `while` loop of `run`; `fuel` is what is left of its `passes < n` bound. -/
def run_loop : Nat → Timer → Nat → Bool → Timer × Bool
  | 0, t, _, irq => (t, irq)
  | fuel + 1, t, left, irq =>
    if left = 0 then (t, irq)
    else if t.reload != .Idle then
      let r := t.tick 0 0
      run_loop fuel r.1 (left - 1) (irq || r.2.irq)
    else if t.tac &&& 4 == 0 then
      ({ t with counter := t.counter + UInt16.ofNat (left &&& 0xFFFF) }, irq)
    else
      let period := (tac_bit t.tac).toNat <<< 1
      let c := t.counter.toNat
      let first := period - mod2 c period
      if left < first then
        ({ t with counter := t.counter + UInt16.ofNat (left &&& 0xFFFF) }, irq)
      else
        let span := left - first
        let edges := 1 + shifted t.tac span
        let need := 256 - t.tima.toNat
        if edges < need then
          ({ t with tima := t.tima + UInt8.ofNat edges,
                    counter := t.counter + UInt16.ofNat (left &&& 0xFFFF) }, irq)
        else
          let s := first + (need - 1) * period - 1
          let t' := { t with tima := t.tima + UInt8.ofNat (need - 1),
                             counter := t.counter + UInt16.ofNat (s &&& 0xFFFF) }
          let r := t'.tick 0 0
          run_loop fuel r.1 (left - s - 1) (irq || r.2.irq)

/-- `quick::timer::run`. -/
def run (t : Timer) (n : Nat) : Timer × Bool := run_loop n t n false

/-- `quick::timer::until_overflow`. -/
def until_overflow (t : Timer) : Option Nat :=
  if t.tac &&& 4 == 0 || t.reload != .Idle then none
  else
    let period := (tac_bit t.tac).toNat <<< 1
    let first := period - mod2 t.counter.toNat period
    let need := 256 - t.tima.toNat
    some (first + (need - 1) * period)

/-! ## Lemmas on the reference -/

theorem ticked_add (t : Timer) (m n : Nat) :
    ticked t (m + n) =
      ((ticked (ticked t m).1 n).1, (ticked t m).2 || (ticked (ticked t m).1 n).2) := by
  induction n with
  | zero => simp [ticked]
  | succ n ih =>
    show ticked t ((m + n) + 1) = _
    simp only [ticked, ih, Bool.or_assoc]

theorem ticked_one (t : Timer) : ticked t 1 = ((t.tick 0 0).1, (t.tick 0 0).2.irq) := by
  simp [ticked]

/-- Core's `Nat.and_two_pow_sub_one_eq_mod` uses choice. -/
theorem and_mask (k x : Nat) : x &&& (2 ^ k - 1) = x % 2 ^ k := by
  induction k generalizing x with
  | zero => rw [Nat.pow_zero, Nat.sub_self, Nat.and_zero, Nat.mod_one]
  | succ k ih =>
    have pos : 0 < 2 ^ k := Nat.two_pow_pos k
    have m1 : (2 ^ (k + 1) - 1) % 2 = 1 := by rw [Nat.pow_succ]; omega
    have m2 : (2 ^ (k + 1) - 1) / 2 = 2 ^ k - 1 := by rw [Nat.pow_succ]; omega
    have low : (x &&& (2 ^ (k + 1) - 1)) % 2 = x % 2 := by
      rw [← Nat.and_one_is_mod, Nat.and_assoc, Nat.and_one_is_mod (2 ^ (k + 1) - 1), m1,
        Nat.and_one_is_mod]
    have high : (x &&& (2 ^ (k + 1) - 1)) / 2 = x / 2 % 2 ^ k := by
      rw [Nat.and_div_two, m2, ih]
    have r : x % 2 ^ (k + 1) = x % 2 + 2 * (x / 2 % 2 ^ k) := by
      have lt : x % 2 + 2 * (x / 2 % 2 ^ k) < 2 ^ (k + 1) := by
        have := Nat.mod_lt (x / 2) pos
        rw [Nat.pow_succ]; omega
      have eq : x = x % 2 + 2 * (x / 2 % 2 ^ k) + 2 ^ (k + 1) * (x / 2 / 2 ^ k) := by
        have a := Nat.div_add_mod x 2
        have b := Nat.div_add_mod (x / 2) (2 ^ k)
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
        omega
      conv => lhs; rw [eq]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]
    omega

theorem mod2_pow (x k : Nat) : mod2 x (2 ^ k) = x % 2 ^ k := and_mask k x

theorem low16 (n : Nat) : UInt16.ofNat (n &&& 0xFFFF) = UInt16.ofNat n := by
  apply UInt16.toNat_inj.mp
  simp only [UInt16.toNat_ofNat']
  rw [show (0xFFFF : Nat) = 2 ^ 16 - 1 from rfl, and_mask]
  omega

theorem tick_idle_off (t : Timer) (hr : t.reload = .Idle) (hoff : (t.tac &&& 4 != 0) = false) :
    t.tick 0 0 = ({ t with counter := t.counter + 1 }, {}) := by
  have h1 : t.step_reload = (t, false) := by simp [Timer.step_reload, hr]
  have hs : ∀ c, signal c t.tac = false := fun c => by simp [signal, hoff]
  simp [Timer.tick, h1, Timer.step_count, hs]

theorem ofNat_succ16 (x : UInt16) (n : Nat) :
    x + UInt16.ofNat (n + 1) = x + UInt16.ofNat n + 1 := by
  rw [UInt16.ofNat_add, ← UInt16.add_assoc]
  rfl

theorem ticked_off (t : Timer) (hr : t.reload = .Idle) (hoff : (t.tac &&& 4 != 0) = false) (n : Nat) :
    ticked t n = ({ t with counter := t.counter + UInt16.ofNat n }, false) := by
  induction n with
  | zero => simp [ticked]
  | succ n ih =>
    have := tick_idle_off { t with counter := t.counter + UInt16.ofNat n } hr hoff
    simp only [ticked, ih, this, ofNat_succ16]
    rfl

/-! ## Edges of the watched bit -/

/-- The falling edge of the watched bit comes exactly when the counter reaches a multiple of the
period. -/
theorem edge_iff (c : UInt16) (tac : UInt8) (hon : (tac &&& 4 != 0) = true) :
    (signal c tac && !signal (c + 1) tac) =
      decide ((c.toNat + 1) % ((tac_bit tac).toNat <<< 1) = 0) := by
  have hb : ∀ x : UInt16, signal x tac = decide (x.toNat &&& (tac_bit tac).toNat ≠ 0) := by
    intro x
    unfold signal
    rw [hon, Bool.true_and, Bool.eq_iff_iff]
    simp only [bne_iff_ne, ne_eq, decide_eq_true_eq]
    rw [← UInt16.toNat_inj, UInt16.toNat_and]
    rfl
  have hc : c.toNat < 65536 := c.toNat_lt
  have h1 : (c + 1).toNat = (c.toNat + 1) % 65536 := by simp [UInt16.toNat_add]
  rw [hb, hb, h1, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
    Decidable.not_not]
  have key : ∀ k, k < 15 →
      ((c.toNat &&& 2 ^ k ≠ 0 ∧ (c.toNat + 1) % 65536 &&& 2 ^ k = 0) ↔
        (c.toNat / 2 ^ k % 2 = 1 ∧ ¬((c.toNat + 1) % 65536 / 2 ^ k % 2 = 1))) := by
    intro k _
    rw [and_bit_ne_zero]
    refine and_congr_right fun _ => ?_
    rw [← and_bit_ne_zero]
    exact Decidable.not_not.symm
  rcases tac_bit_cases tac with h | h | h | h <;> rw [h]
  · refine (key 9 (by omega)).trans ?_
    simp only [Nat.reducePow, Nat.reduceShiftLeft]
    constructor
    · intro ⟨h1, h2⟩; omega
    · intro h; exact ⟨by omega, by omega⟩
  · refine (key 3 (by omega)).trans ?_
    simp only [Nat.reducePow, Nat.reduceShiftLeft]
    constructor
    · intro ⟨h1, h2⟩; omega
    · intro h; exact ⟨by omega, by omega⟩
  · refine (key 5 (by omega)).trans ?_
    simp only [Nat.reducePow, Nat.reduceShiftLeft]
    constructor
    · intro ⟨h1, h2⟩; omega
    · intro h; exact ⟨by omega, by omega⟩
  · refine (key 7 (by omega)).trans ?_
    simp only [Nat.reducePow, Nat.reduceShiftLeft]
    constructor
    · intro ⟨h1, h2⟩; omega
    · intro h; exact ⟨by omega, by omega⟩

theorem period_cases (tac : UInt8) :
    (tac_bit tac).toNat <<< 1 = 1024 ∨ (tac_bit tac).toNat <<< 1 = 16 ∨
      (tac_bit tac).toNat <<< 1 = 64 ∨ (tac_bit tac).toNat <<< 1 = 256 := by
  rcases tac_bit_cases tac with h | h | h | h <;> rw [h] <;> simp

theorem period_pow (tac : UInt8) : ∃ k, (tac_bit tac).toNat <<< 1 = 2 ^ k := by
  rcases tac_bit_cases tac with h | h | h | h <;> rw [h]
  · exact ⟨10, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨6, rfl⟩
  · exact ⟨8, rfl⟩

theorem mod2_period (x : Nat) (tac : UInt8) :
    mod2 x ((tac_bit tac).toNat <<< 1) = x % ((tac_bit tac).toNat <<< 1) := by
  obtain ⟨k, h⟩ := period_pow tac
  rw [h, mod2_pow]

theorem div2_period (x : Nat) (tac : UInt8) :
    div2 x ((tac_bit tac).toNat <<< 1) = x / ((tac_bit tac).toNat <<< 1) := by
  have l : ((tac_bit tac).toNat <<< 1).log2 < 11 ∧ 2 ^ ((tac_bit tac).toNat <<< 1).log2 = (tac_bit tac).toNat <<< 1 := by
    rcases period_cases tac with h | h | h | h <;> rw [h]
    · have e : Nat.log2 1024 = 10 := by simp [Nat.log2_def]
      rw [e]; exact ⟨by omega, rfl⟩
    · have e : Nat.log2 16 = 4 := by simp [Nat.log2_def]
      rw [e]; exact ⟨by omega, rfl⟩
    · have e : Nat.log2 64 = 6 := by simp [Nat.log2_def]
      rw [e]; exact ⟨by omega, rfl⟩
    · have e : Nat.log2 256 = 8 := by simp [Nat.log2_def]
      rw [e]; exact ⟨by omega, rfl⟩
  unfold div2
  rw [Nat.shiftRight_eq_div_pow, l.2]

theorem tick_idle_on (t : Timer) (hr : t.reload = .Idle) (hon : (t.tac &&& 4 != 0) = true)
    (ht : t.tima.toNat < 255 ∨ (t.counter.toNat + 1) % ((tac_bit t.tac).toNat <<< 1) ≠ 0) :
    t.tick 0 0 =
      ({ t with counter := t.counter + 1,
                tima := if (t.counter.toNat + 1) % ((tac_bit t.tac).toNat <<< 1) = 0
                        then t.tima + 1 else t.tima }, {}) := by
  have h1 : t.step_reload = (t, false) := by simp [Timer.step_reload, hr]
  simp only [Timer.tick, h1, UInt16.and_zero, bne_self_eq_false, Timer.step_count,
    edge_iff _ _ hon]
  by_cases he : (t.counter.toNat + 1) % ((tac_bit t.tac).toNat <<< 1) = 0
  · have hne : (t.tima == 0xFF) = false := by
      rcases ht with ht | ht
      · simp only [beq_eq_false_iff_ne, ne_eq]
        intro h; rw [h] at ht; exact absurd ht (by decide)
      · exact absurd he ht
    simp [he, Timer.increment, hne]
  · simp [he]

/-- Before the overflowing edge, TIMA counts the multiples of the period the counter passes. -/
theorem ticked_on (t : Timer) (hr : t.reload = .Idle) (hon : (t.tac &&& 4 != 0) = true)
    (k : Nat)
    (hk : t.tima.toNat + (t.counter.toNat % ((tac_bit t.tac).toNat <<< 1) + k) /
            ((tac_bit t.tac).toNat <<< 1) ≤ 255) :
    ticked t k =
      ({ t with counter := t.counter + UInt16.ofNat k,
                tima := t.tima + UInt8.ofNat
                  ((t.counter.toNat % ((tac_bit t.tac).toNat <<< 1) + k) /
                    ((tac_bit t.tac).toNat <<< 1)) }, false) := by
  induction k with
  | zero =>
    have : (t.counter.toNat % ((tac_bit t.tac).toNat <<< 1)) / ((tac_bit t.tac).toNat <<< 1) = 0 := by
      rcases period_cases t.tac with h | h | h | h <;> rw [h] <;> omega
    simp [ticked, this]
  | succ k ih =>
    have hc : t.counter.toNat < 65536 := t.counter.toNat_lt
    have htl : t.tima.toNat < 256 := t.tima.toNat_lt
    have hk' : t.tima.toNat + (t.counter.toNat % ((tac_bit t.tac).toNat <<< 1) + k) /
        ((tac_bit t.tac).toNat <<< 1) ≤ 255 := by
      rcases period_cases t.tac with h | h | h | h <;> rw [h] at hk ⊢ <;> omega
    have hcn : (t.counter + UInt16.ofNat k).toNat = (t.counter.toNat + k) % 65536 := by
      simp [UInt16.toNat_add]
    have hstep := tick_idle_on
      { t with counter := t.counter + UInt16.ofNat k,
               tima := t.tima + UInt8.ofNat
                 ((t.counter.toNat % ((tac_bit t.tac).toNat <<< 1) + k) /
                   ((tac_bit t.tac).toNat <<< 1)) } hr hon (by
        show (t.tima + UInt8.ofNat _).toNat < 255 ∨
          ((t.counter + UInt16.ofNat k).toNat + 1) % ((tac_bit t.tac).toNat <<< 1) ≠ 0
        rw [hcn]
        simp only [UInt8.toNat_add, UInt8.toNat_ofNat']
        by_cases h0 : ((t.counter.toNat + k) % 65536 + 1) % ((tac_bit t.tac).toNat <<< 1) = 0
        case neg => exact Or.inr h0
        refine Or.inl ?_
        rcases period_cases t.tac with h | h | h | h <;> rw [h] at hk hk' h0 ⊢ <;> omega)
    simp only [ticked, ih hk', hstep, hcn, ofNat_succ16, Bool.or_false]
    refine Prod.ext ?_ rfl
    simp only [Timer.mk.injEq, true_and, and_true]
    split <;> rename_i he
    · have : (t.counter.toNat % ((tac_bit t.tac).toNat <<< 1) + (k + 1)) /
            ((tac_bit t.tac).toNat <<< 1) =
          (t.counter.toNat % ((tac_bit t.tac).toNat <<< 1) + k) /
            ((tac_bit t.tac).toNat <<< 1) + 1 := by
        rcases period_cases t.tac with h | h | h | h <;> rw [h] at he ⊢ <;> omega
      rw [this, UInt8.ofNat_add, ← UInt8.add_assoc]
      rfl
    · have : (t.counter.toNat % ((tac_bit t.tac).toNat <<< 1) + (k + 1)) /
            ((tac_bit t.tac).toNat <<< 1) =
          (t.counter.toNat % ((tac_bit t.tac).toNat <<< 1) + k) /
            ((tac_bit t.tac).toNat <<< 1) := by
        rcases period_cases t.tac with h | h | h | h <;> rw [h] at he ⊢ <;> omega
      rw [this]

/-! ## The theorem -/

/-- Every pass takes at least one T-cycle, so with `left ≤ fuel` the loop is `left` ticks. -/
theorem run_loop_eq (fuel : Nat) (t : Timer) (left : Nat) (irq : Bool)
    (h : left ≤ fuel) :
    run_loop fuel t left irq = ((ticked t left).1, irq || (ticked t left).2) := by
  induction fuel generalizing t left irq with
  | zero =>
    have : left = 0 := by omega
    subst this; simp [run_loop, ticked]
  | succ fuel ih =>
    unfold run_loop
    split
    · rename_i h0; subst h0; simp [ticked]
    rename_i h0
    -- One tick by `tick` itself, then the rest.
    have step : ∀ (u : Timer) (l : Nat) (i : Bool), 0 < l → l - 1 ≤ fuel →
        run_loop fuel (u.tick 0 0).1 (l - 1) (i || (u.tick 0 0).2.irq) =
          ((ticked u l).1, i || (ticked u l).2) := by
      intro u l i hl hf
      rw [ih _ _ _ hf]
      have : l = 1 + (l - 1) := by omega
      conv => rhs; rw [this, ticked_add, ticked_one]
      simp only [Bool.or_assoc]
    split
    · exact step t left irq (by omega) (by omega)
    rename_i hr
    have hr' : t.reload = .Idle := by simpa using hr
    split
    · rename_i hoff
      have hoff' : (t.tac &&& 4 != 0) = false := by simp [bne, hoff]
      rw [ticked_off t hr' hoff', low16]
      simp
    rename_i hon
    have hon' : (t.tac &&& 4 != 0) = true := by simp [bne, Bool.eq_false_iff.mpr hon]
    have hc : t.counter.toNat < 65536 := t.counter.toNat_lt
    have htl : t.tima.toNat < 256 := t.tima.toNat_lt
    have hp := period_cases t.tac
    simp only [mod2_period, span_shift]
    split
    · rename_i hlt
      have hz : (t.counter.toNat % ((tac_bit t.tac).toNat <<< 1) + left) /
          ((tac_bit t.tac).toNat <<< 1) = 0 := by
        rcases hp with p | p | p | p <;> rw [p] at hlt ⊢ <;> omega
      rw [ticked_on t hr' hon' left (by omega), hz, low16]
      simp
    rename_i hge
    split
    · rename_i hed
      have he : (t.counter.toNat % ((tac_bit t.tac).toNat <<< 1) + left) /
            ((tac_bit t.tac).toNat <<< 1) =
          1 + (left - (((tac_bit t.tac).toNat <<< 1) -
            t.counter.toNat % ((tac_bit t.tac).toNat <<< 1))) / ((tac_bit t.tac).toNat <<< 1) := by
        rcases hp with p | p | p | p <;> rw [p] at hge ⊢ <;> omega
      rw [ticked_on t hr' hon' left (by rw [he]; omega), he, low16]
      simp
    rename_i hov
    generalize hP : (tac_bit t.tac).toNat <<< 1 = P at hp hge hov ⊢
    generalize hS : P - t.counter.toNat % P + (256 - t.tima.toNat - 1) * P - 1 = S
    have hSl : S < left := by
      have hdiv : (256 - t.tima.toNat - 1) * P ≤ left - (P - t.counter.toNat % P) := by
        have : 256 - t.tima.toNat - 1 ≤ (left - (P - t.counter.toNat % P)) / P := by omega
        exact (Nat.le_div_iff_mul_le (by omega)).mp this
      omega
    have hq : (t.counter.toNat % P + S) / P = 256 - t.tima.toNat - 1 := by
      have : t.counter.toNat % P + S = (P - 1) + (256 - t.tima.toNat - 1) * P := by
        rcases hp with p | p | p | p <;> subst p <;> omega
      rw [this, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]
      omega
    have before := ticked_on t hr' hon' S (by rw [hP, hq]; omega)
    rw [hP, hq] at before
    rw [low16]
    have hsplit : ticked t left =
        ((ticked (ticked t S).1 (left - S)).1,
          (ticked t S).2 || (ticked (ticked t S).1 (left - S)).2) := by
      rw [← ticked_add]; congr 1; omega
    rw [hsplit, before]
    simp only [Bool.false_or]
    exact step _ (left - S) irq (by omega) (by omega)

/-- **`timer::run` is `n` ticks**, for every state and every `n`. -/
theorem run_eq_ticks (t : Timer) (n : Nat) : run t n = ticked t n := by
  unfold run
  rw [run_loop_eq _ _ _ _ (Nat.le_refl n)]
  simp

/-- **`until_overflow` is sound**: with `some m`, the first `m - 1` ticks request nothing and
leave no overflow sequence, and the `m`-th overflows TIMA. -/
theorem until_overflow_spec (t : Timer) (m : Nat) (h : until_overflow t = some m) :
    0 < m ∧ (∀ k < m, (ticked t k).2 = false ∧ (ticked t k).1.reload = .Idle) ∧
      (ticked t m).2 = false ∧ (ticked t m).1.reload = .Overflowed := by
  unfold until_overflow at h
  split at h
  · cases h
  rename_i hc
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
  have hon : (t.tac &&& 4 != 0) = true := by simp [bne, hc.1]
  have hr : t.reload = .Idle := by simpa using hc.2
  have hcl : t.counter.toNat < 65536 := t.counter.toNat_lt
  have htl : t.tima.toNat < 256 := t.tima.toNat_lt
  have hp := period_cases t.tac
  simp only [mod2_period] at h
  injection h with h
  generalize hP : (tac_bit t.tac).toNat <<< 1 = P at hp h
  have hm : 0 < m := by
    rcases hp with p | p | p | p <;> subst p <;> omega
  have small : ∀ k < m, t.tima.toNat + (t.counter.toNat % P + k) / P ≤ 255 := by
    intro k hk
    have : (t.counter.toNat % P + k) / P < 256 - t.tima.toNat := by
      apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
      rcases hp with p | p | p | p <;> subst p <;> omega
    omega
  have at_ : ∀ k < m, ticked t k =
      ({ t with counter := t.counter + UInt16.ofNat k,
                tima := t.tima + UInt8.ofNat ((t.counter.toNat % P + k) / P) }, false) := by
    intro k hk
    have := ticked_on t hr hon k (by rw [hP]; exact small k hk)
    rwa [hP] at this
  refine ⟨hm, fun k hk => by rw [at_ k hk]; exact ⟨rfl, hr⟩, ?_⟩
  have hsplit : ticked t m =
      ((ticked (ticked t (m - 1)).1 1).1,
        (ticked t (m - 1)).2 || (ticked (ticked t (m - 1)).1 1).2) := by
    rw [← ticked_add]; congr 1; omega
  have hq : (t.counter.toNat % P + (m - 1)) / P = 256 - t.tima.toNat - 1 := by
    have : t.counter.toNat % P + (m - 1) = (P - 1) + (256 - t.tima.toNat - 1) * P := by
      rcases hp with p | p | p | p <;> subst p <;> omega
    rw [this, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]
    omega
  rw [hsplit, at_ (m - 1) (by omega), ticked_one, hq]
  generalize hu : ({ t with
      counter := t.counter + UInt16.ofNat (m - 1),
      tima := t.tima + UInt8.ofNat (256 - t.tima.toNat - 1) } : Timer) = u
  have uc : u.counter = t.counter + UInt16.ofNat (m - 1) := by rw [← hu]
  have ut : u.tac = t.tac := by rw [← hu]
  have ur : u.reload = .Idle := by rw [← hu]; exact hr
  have utima : u.tima = 0xFF := by
    rw [← hu]
    apply UInt8.toNat_inj.mp
    show (t.tima + UInt8.ofNat (256 - t.tima.toNat - 1)).toNat = 255
    simp only [UInt8.toNat_add, UInt8.toNat_ofNat', Nat.reducePow]
    omega
  have hcn : (t.counter + UInt16.ofNat (m - 1)).toNat = (t.counter.toNat + (m - 1)) % 65536 := by
    simp [UInt16.toNat_add]
  have hedge : (signal u.counter u.tac && !signal (u.counter + 1) u.tac) = true := by
    rw [ut, edge_iff _ _ hon, hP, uc, hcn, decide_eq_true_eq]
    have : (t.counter.toNat + (m - 1) + 1) % P = 0 := by
      have : t.counter.toNat + (m - 1) + 1 =
          P * (t.counter.toNat / P) + (256 - t.tima.toNat) * P := by
        have := Nat.div_add_mod t.counter.toNat P
        rcases hp with p | p | p | p <;> subst p <;> omega
      rw [this, Nat.add_mul_mod_self_right, Nat.mul_mod_right]
    rcases hp with p | p | p | p <;> subst p <;> omega
  rw [Bool.and_eq_true, Bool.not_eq_true'] at hedge
  have ov := tick_overflow u 0 0 ur utima hedge.1 hedge.2
  rw [ov.2.1, ov.1]
  exact ⟨rfl, rfl⟩

end Ratboy.Quick.Timer
