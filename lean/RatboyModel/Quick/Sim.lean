/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
/-! # A lagging simulation, in general

`crates/quick` runs the console with some of its parts behind: the CPU moves on while the timer,
serial port, PPU, APU and cartridge crystal stand at an earlier tick, and catch up later. This file
proves, for any such engine, that it ends in the state the reference engine ends in, from four
facts about its single steps. `Equiv.lean` states them for `quick::run` and `Gb::cycle`.

The reference is `slow_run` in `crates/quick/src/lib.rt`: one `cycle`, then `cycle` until the stop
condition holds. A lagging engine is

* a type `L` of lagging states (for quick: `Quick`, `Gb` and `Output` together);
* `real : L → S`, the reference state a lagging state stands for: everything that is behind,
  caught up (quick's `settle`). This is the simulation relation, as an abstraction function;
* `Inv`, what makes `real` meaningful (the parts behind are behind by a known interval, nothing
  in that interval can be seen yet, quick's map of plain memory is right, ...);
* `obs`, what runs before the stop condition is looked at (quick: the catch-up at an event);
* `qstop`, the stop condition as the lagging engine evaluates it, on its lagging state;
* `qstep`, one step (quick: a block of instructions, a jump over halted M-cycles, one M-cycle
  with its T-cycles left behind, or a whole `cycle`).

The loop is `run`'s: `obs`, look at `qstop`, `qstep`, until `qstop` holds or the fuel (quick's
`guard`) runs out. The four facts (`Sound`):

1. `obs` keeps `Inv` and `real`;
2. after `obs`, `qstop` says what `stop` says of the real state;
3. a step keeps `Inv` and moves the real state by `k ≥ 1` reference cycles,
4. without passing a state at which the reference would have stopped.

Then the lagging loop ends exactly where the reference loop ends (`loop_sound`), and whenever the
reference ends within the fuel the lagging loop ends too, at the same state (`loop_complete`,
`loop_eq_refLoop`). -/

namespace Ratboy.Quick.Sim

universe u v

variable {S : Type u} {L : Type v}

/-- `n` reference steps. -/
def iter (f : S → S) : Nat → S → S
  | 0, s => s
  | n + 1, s => iter f n (f s)

theorem iter_add (f : S → S) (m n : Nat) (s : S) : iter f (m + n) s = iter f n (iter f m s) := by
  induction m generalizing s with
  | zero => simp [iter]
  | succ m ih =>
    rw [Nat.add_right_comm]
    simp only [iter]
    exact ih (f s)

theorem iter_succ' (f : S → S) (n : Nat) (s : S) : iter f (n + 1) s = f (iter f n s) := by
  rw [iter_add]; rfl

/-- The reference's stopping point: from `s`, the first state at which `stop` holds is `n` steps
away and is `t`. `slow_run` returns `t` for `s` the state after its first `cycle`. -/
def Reaches (f : S → S) (stop : S → Bool) (s : S) (n : Nat) (t : S) : Prop :=
  t = iter f n s ∧ stop t = true ∧ ∀ j, j < n → stop (iter f j s) = false

/-- The stopping point is unique. -/
theorem reaches_unique {f : S → S} {stop : S → Bool} {s t t' : S} {n n' : Nat}
    (h : Reaches f stop s n t) (h' : Reaches f stop s n' t') : n = n' ∧ t = t' := by
  obtain ⟨ht, hs, hb⟩ := h
  obtain ⟨ht', hs', hb'⟩ := h'
  have hn : n = n' := by
    rcases Nat.lt_trichotomy n n' with hlt | heq | hgt
    · have := hb' n hlt; rw [← ht, hs] at this; cases this
    · exact heq
    · have := hb n' hgt; rw [← ht', hs'] at this; cases this
  subst hn
  exact ⟨rfl, ht.trans ht'.symm⟩

/-- The reference loop with fuel (`slow_run` after its first `cycle`): `none` when the fuel runs
out first. -/
def refLoop (f : S → S) (stop : S → Bool) : Nat → S → Option S
  | 0, _ => none
  | fuel + 1, s => if stop s then some s else refLoop f stop fuel (f s)

theorem refLoop_reaches {f : S → S} {stop : S → Bool} :
    ∀ (fuel : Nat) (s t : S), refLoop f stop fuel s = some t →
      ∃ n, n < fuel ∧ Reaches f stop s n t := by
  intro fuel
  induction fuel with
  | zero => intro s t h; simp [refLoop] at h
  | succ fuel ih =>
    intro s t h
    simp only [refLoop] at h
    by_cases hs : stop s = true
    · rw [if_pos hs] at h
      cases h
      exact ⟨0, by omega, rfl, hs, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    · rw [if_neg hs] at h
      obtain ⟨n, hn, ht, hst, hb⟩ := ih (f s) t h
      refine ⟨n + 1, by omega, ?_, hst, ?_⟩
      · rw [ht]; rfl
      · intro j hj
        cases j with
        | zero => simpa using hs
        | succ j => exact hb j (by omega)

theorem reaches_refLoop {f : S → S} {stop : S → Bool} :
    ∀ (n : Nat) (s t : S), Reaches f stop s n t → refLoop f stop (n + 1) s = some t := by
  intro n
  induction n with
  | zero =>
    intro s t ⟨ht, hs, _⟩
    simp only [iter] at ht
    subst ht
    simp [refLoop, hs]
  | succ n ih =>
    intro s t ⟨ht, hs, hb⟩
    have h0 : stop s = false := hb 0 (by omega)
    simp only [refLoop, h0]
    exact ih (f s) t ⟨ht, hs, fun j hj => hb (j + 1) (by omega)⟩

/-! ## The lagging engine -/

/-- A lagging engine over the reference states `S`. -/
structure Lag (S : Type u) (L : Type v) where
  real : L → S
  Inv : L → Prop
  obs : L → L
  qstop : L → Bool
  qstep : L → L

/-- `run`'s loop: `none` when the fuel runs out before the stop condition holds. -/
def Lag.loop (q : Lag S L) : Nat → L → Option L
  | 0, _ => none
  | fuel + 1, l =>
    if q.qstop (q.obs l) then some (q.obs l) else q.loop fuel (q.qstep (q.obs l))

/-- The four facts about single steps. -/
structure Sound (q : Lag S L) (f : S → S) (stop : S → Bool) : Prop where
  obs_inv : ∀ l, q.Inv l → q.Inv (q.obs l)
  obs_real : ∀ l, q.Inv l → q.real (q.obs l) = q.real l
  stop_eq : ∀ l, q.Inv l → q.qstop (q.obs l) = stop (q.real (q.obs l))
  step : ∀ l, q.Inv l → q.qstop (q.obs l) = false →
    ∃ k, 0 < k ∧ q.real (q.qstep (q.obs l)) = iter f k (q.real l) ∧
      (∀ j, 0 < j → j < k → stop (iter f j (q.real l)) = false) ∧
      q.Inv (q.qstep (q.obs l))

variable {q : Lag S L} {f : S → S} {stop : S → Bool}

/-- What the lagging loop returns stands for the reference's stopping point. -/
theorem loop_sound (h : Sound q f stop) :
    ∀ (fuel : Nat) (l r : L), q.Inv l → q.loop fuel l = some r →
      q.Inv r ∧ ∃ n, Reaches f stop (q.real l) n (q.real r) := by
  intro fuel
  induction fuel with
  | zero => intro l r _ hr; simp [Lag.loop] at hr
  | succ fuel ih =>
    intro l r hl hr
    simp only [Lag.loop] at hr
    have hst := h.stop_eq l hl
    rw [h.obs_real l hl] at hst
    by_cases hs : q.qstop (q.obs l) = true
    · rw [if_pos hs] at hr
      cases hr
      refine ⟨h.obs_inv l hl, 0, ?_, ?_, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
      · simp [iter, h.obs_real l hl]
      · rw [h.obs_real l hl, ← hst, hs]
    · rw [if_neg hs] at hr
      have hs' : q.qstop (q.obs l) = false := by simpa using hs
      obtain ⟨k, hk, hreal, hbetween, hinv⟩ := h.step l hl hs'
      obtain ⟨hr, n, ht, hst2, hb⟩ := ih _ r hinv hr
      refine ⟨hr, k + n, ?_, hst2, ?_⟩
      · rw [ht, hreal, iter_add]
      · intro j hj
        by_cases hjk : j < k
        · cases j with
          | zero => simp only [iter]; rw [← hst, hs']
          | succ j => exact hbetween (j + 1) (by omega) hjk
        · have := hb (j - k) (by omega)
          rw [hreal, ← iter_add] at this
          rwa [show k + (j - k) = j by omega] at this

/-- Whenever the reference stops within `n` steps, the lagging loop with more fuel than `n`
stops, at the same state. -/
theorem loop_complete (h : Sound q f stop) :
    ∀ (n : Nat) (l : L) (t : S) (fuel : Nat), q.Inv l → Reaches f stop (q.real l) n t →
      n < fuel → ∃ r, q.loop fuel l = some r ∧ q.real r = t := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro l t fuel hl hreach hfuel
    cases fuel with
    | zero => exact absurd hfuel (Nat.not_lt_zero _)
    | succ fuel =>
      simp only [Lag.loop]
      have hst := h.stop_eq l hl
      rw [h.obs_real l hl] at hst
      obtain ⟨ht, htrue, hb⟩ := hreach
      by_cases hs : q.qstop (q.obs l) = true
      · rw [if_pos hs]
        refine ⟨_, rfl, ?_⟩
        have h0 : stop (q.real l) = true := by rw [← hst, hs]
        cases n with
        | zero => simp only [iter] at ht; rw [ht, h.obs_real l hl]
        | succ n => have := hb 0 (by omega); simp only [iter] at this; rw [h0] at this; cases this
      · rw [if_neg hs]
        have hs' : q.qstop (q.obs l) = false := by simpa using hs
        obtain ⟨k, hk, hreal, hbetween, hinv⟩ := h.step l hl hs'
        have hkn : k ≤ n := by
          refine Nat.le_of_not_lt (fun hlt => ?_)
          cases n with
          | zero =>
            have : stop (q.real l) = true := by simp only [iter] at ht; rw [← ht]; exact htrue
            rw [← hst, hs'] at this; cases this
          | succ m =>
            have := hbetween (m + 1) (by omega) hlt
            rw [← ht, htrue] at this; cases this
        have hreach' : Reaches f stop (q.real (q.qstep (q.obs l))) (n - k) t := by
          refine ⟨?_, htrue, ?_⟩
          · rw [hreal, ← iter_add, show k + (n - k) = n by omega]; exact ht
          · intro j hj
            rw [hreal, ← iter_add]
            exact hb (k + j) (by omega)
        exact ih (n - k) (by omega) _ t fuel hinv hreach' (by omega)

/-- **The lagging run is the reference run.** If the reference loop, started at the state the
lagging loop stands for, stops within `fuel` steps at `t`, the lagging loop with the same fuel
stops at a state that stands for `t`; and whatever the lagging loop returns stands for the
reference's stopping point. -/
theorem loop_eq_refLoop (h : Sound q f stop) (l : L) (hl : q.Inv l) (fuel : Nat) (t : S)
    (href : refLoop f stop fuel (q.real l) = some t) :
    ∃ r, q.loop fuel l = some r ∧ q.real r = t := by
  obtain ⟨n, hn, hm⟩ := refLoop_reaches fuel _ _ href
  exact loop_complete h n l t fuel hl hm hn

/-- Conversely, what the lagging loop returns is what the reference loop returns, given enough
fuel (a lagging step may stand for many reference steps, so the reference needs more). -/
theorem refLoop_of_loop (h : Sound q f stop) (l : L) (hl : q.Inv l) (fuel : Nat) (r : L)
    (hr : q.loop fuel l = some r) :
    q.Inv r ∧ ∃ n, refLoop f stop (n + 1) (q.real l) = some (q.real r) := by
  obtain ⟨hinv, n, hn⟩ := loop_sound h fuel l r hl hr
  exact ⟨hinv, n, reaches_refLoop n _ _ hn⟩

end Ratboy.Quick.Sim
