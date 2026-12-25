/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.CaseBehind
/-! # quick = cycle: the `behind_cycle` step, assembled

The catch-up `behind_cycle` runs before its body, and the body on the real state (`CaseBehind`
shows the body does not see the sound unit). Work in progress: not imported yet. -/

namespace Ratboy.Quick.CaseBehind

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Gb.Speed Ratboy.Quick.Behind Ratboy.Quick.Lib
open Ratboy.Quick.Loop Ratboy.Quick.Assembly Ratboy.Quick.CaseCart

variable {P A : Type} [LibPpu P] [QuickApu A]

/-! ## 2. The catch-up before the body -/

/-- `behind_cycle`'s catch-up (lib.rt): everything up to the access, and the sound unit only when
the M-cycle may touch it. -/
def pre (chunk : Bool) (q : Lag) (gb : Gb P A) : Lag × Gb P A :=
  let (lag, gb) := sync chunk q gb
  let (lag, gb) := cart_sync lag gb
  if touches_apu gb then apu_flush lag gb else (lag, gb)

theorem pre_eq (chunk : Bool) (q : Lag) (gb : Gb P A)
    (hc : q.synced.toNat ≤ q.cart_at.toNat ∧ q.cart_at.toNat ≤ gb.counters.ticks.toNat) :
    pre chunk q gb = if touches_apu (sync chunk q gb).2 then
      apu_flush (sync chunk q gb).1 (sync chunk q gb).2 else sync chunk q gb := by
  unfold pre
  dsimp only
  rw [Final.sync_cart chunk q gb hc]

theorem flush_snd (q : Lag) (g : Gb P A) : (apu_flush q g).2 = Sa (apu_flush q g).2.apu g := by
  unfold apu_flush; dsimp only; split <;> rfl

theorem touches_tail (g : Gb P A) : touches_apu (tail g) = touches_apu g := rfl
theorem touches_Sa (a : A) (g : Gb P A) : touches_apu (Sa a g) = touches_apu g := rfl

/-- After the catch-up nothing is behind but, when the M-cycle cannot touch it, the sound unit. -/
theorem pre_lag (chunk : Bool) (q : Lag) (gb : Gb P A)
    (hc : q.synced.toNat ≤ q.cart_at.toNat ∧ q.cart_at.toNat ≤ gb.counters.ticks.toNat) :
    (pre chunk q gb).1.synced = gb.counters.ticks ∧ (pre chunk q gb).1.cart_at = gb.counters.ticks ∧
      (pre chunk q gb).2.counters.ticks = gb.counters.ticks := by
  have b := Final.sync_bounds chunk q gb hc
  have t := (Final.sync_ticks chunk q gb).1
  rw [pre_eq chunk q gb hc]
  split
  · have e : (apu_flush (sync chunk q gb).1 (sync chunk q gb).2).2.counters.ticks =
        (sync chunk q gb).2.counters.ticks := by rw [flush_snd]; rfl
    exact ⟨by show (sync chunk q gb).1.synced = _; rw [b.1, t],
      by show (sync chunk q gb).1.cart_at = _; rw [b.2, t], by rw [e, t]⟩
  · exact ⟨by rw [b.1, t], by rw [b.2, t], t⟩

/-- **The real state is the console the body runs on**, with the sound unit caught up. -/
theorem real_pre (chunk : Bool) (q : Lag) (gb : Gb P A)
    (hc : q.synced.toNat ≤ q.cart_at.toNat ∧ q.cart_at.toNat ≤ gb.counters.ticks.toNat) :
    real chunk q gb = Sa (flushed chunk q gb).apu (tail (pre chunk q gb).2) := by
  unfold real
  rw [pre_eq chunk q gb hc]
  split
  · rfl
  · show tail (apu_flush (sync chunk q gb).1 (sync chunk q gb).2).2 = _
    rw [flush_snd]
    rfl

/-- When the M-cycle may touch the sound unit, the catch-up flushed it: the real state is the
console the body runs on. -/
theorem real_touch (chunk : Bool) (q : Lag) (gb : Gb P A)
    (hc : q.synced.toNat ≤ q.cart_at.toNat ∧ q.cart_at.toNat ≤ gb.counters.ticks.toNat)
    (ht : touches_apu (pre chunk q gb).2 = true) :
    real chunk q gb = tail (pre chunk q gb).2 := by
  rw [pre_eq chunk q gb hc] at ht ⊢
  by_cases h : touches_apu (sync chunk q gb).2 = true
  · rw [if_pos h]; rfl
  · rw [if_neg h] at ht; exact absurd ht h

/-- **The body on the real state**, when the M-cycle cannot touch the sound unit: the body on the
lagging console, with the caught-up sound unit put in. -/
theorem body_real_calm (chunk : Bool) (q : Lag) (gb : Gb P A) (out : Output)
    (hc : q.synced.toNat ≤ q.cart_at.toNat ∧ q.cart_at.toNat ≤ gb.counters.ticks.toNat)
    (ht : touches_apu (pre chunk q gb).2 = false) :
    m_cycle_body (real chunk q gb) out =
      (Sa (flushed chunk q gb).apu (m_cycle_body (tail (pre chunk q gb).2) out).1,
       (m_cycle_body (tail (pre chunk q gb).2) out).2) := by
  rw [real_pre chunk q gb hc]
  exact body_Sa _ _ out (by rw [touches_tail]; exact ht)

/-- The body keeps the sound unit it does not touch. -/
theorem body_apu (g : Gb P A) (out : Output) (ht : touches_apu g = false) :
    (m_cycle_body g out).1.apu = g.apu := by
  have e := body_Sa g.apu g out ht
  have g0 : Sa g.apu g = g := rfl
  rw [g0] at e
  exact congrArg (fun r => r.1.apu) e

end Ratboy.Quick.CaseBehind
