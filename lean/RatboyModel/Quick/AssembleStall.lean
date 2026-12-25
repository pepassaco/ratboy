/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.Assemble
import RatboyModel.Quick.CaseDmaStall
/-! # quick = cycle: the reset-stall step for `Cases.InvX` -/

namespace Ratboy.Quick.AssembleStall

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Quick.Behind Ratboy.Quick.Lib Ratboy.Quick.Loop
  Ratboy.Quick.Assembly Ratboy.Quick.CaseCart

variable {P A : Type} [LibPpu P] [QuickApu A]

/-- `k` stall M-cycles keep `LagW`. -/
theorem lagw_advsN {Good Idle : Gb P A → Prop} (law : Laws Good Idle)
    (sl : CaseStallDma.StallLaws Good Idle) {q : Lag} (howe : q.apu_owed.toNat < 2 ^ 59 - 2 ^ 18) :
    ∀ (k : Nat) (gb : Gb P A) (n : Nat), LagW Good q gb n →
      gb.counters.ticks.toNat + k * (4 * ticks_per_t gb) < 2 ^ 59 - 2 ^ 18 - 8 →
      LagW Good q (CaseStallDma.advsN k gb) (n + 4 * k) := by
  intro k
  induction k with
  | zero => intro gb n w _; exact w
  | succ k ih =>
    intro gb n w ht
    rw [Nat.succ_mul] at ht
    have m : 4 ≤ 4 * ticks_per_t gb ∧ 4 * ticks_per_t gb ≤ 8 := by
      unfold ticks_per_t; split <;> exact ⟨by omega, by omega⟩
    have w' := CaseDmaStall.lagw_advs law sl w (by omega)
      (CaseHalt.owed_ok w howe gb.tick_phase.toNat 0 (by omega))
    have t1 : (CaseStallDma.advs gb).counters.ticks.toNat = gb.counters.ticks.toNat + 4 * ticks_per_t gb := by
      have := CaseHalt.advhN_ticks 1 gb (by omega)
      rw [Nat.one_mul, ← CaseDmaStall.advsN_ticks] at this
      exact this
    have tpt : ticks_per_t (CaseStallDma.advs gb) = ticks_per_t gb := by
      show ticks_per_t (CaseStallDma.advsN 1 gb) = _
      rw [CaseStallDma.advsN_eq]; rfl
    have := ih (CaseStallDma.advs gb) (n + 4) w' (by rw [t1, tpt]; omega)
    rw [show n + 4 * (k + 1) = n + 4 + 4 * k by omega]
    exact this

/-- **`StepKind.stall`.** -/
theorem step_stall (chunk : Bool) {input : Input} {stop : Stop} {Good Idle Owned Sane : Gb P A → Prop}
    (E : Cases.Env chunk input stop Good Idle Owned Sane) (sl : CaseStallDma.StallLaws Good Idle)
    (f0 : UInt64) (s0 : Nat) (l : Final.L P A) (g : Gb P A)
    (hx : Cases.InvX chunk Good Sane l) (hs : should_stop l.2.1 l.2.2 stop f0 s0 = false)
    (hi : input.power = true) (hpw : l.2.1.powered = true) (hpl : plain l.2.1 input = true)
    (hstall : l.2.1.stall > 0) (hk : skip_stall l.2.1 l.1.next_event stop = some g) :
    Sound.CaseOk chunk input stop f0 s0 (Cases.InvX chunk Good Sane) l (l.1, g, l.2.2) := by
  have howe := Cases.owed_lt hx
  obtain ⟨q, gb, out⟩ := l
  have inv := hx.inv
  obtain ⟨n, w⟩ := inv.lag
  dsimp only at hs hpw hpl hstall hk howe w
  have sf := E.facts _ hx.sane
  have rr := AssemblyW.rest_real_w chunk E.law w
  have p := CaseHalt.plain_facts hpl
  have hidle := Cases.idle_base chunk E.law E.back w (sf.idle (by rw [rr.dma]; exact p.dma)) gb.cart
  obtain ⟨_, _, _, hpos, hg⟩ := CaseDmaStall.skip_stall_facts hk
  have hpos' : 0 < cycles_to gb q.next_event stop := Nat.lt_of_lt_of_le hpos (Nat.min_le_left _ _)
  have b := CaseHalt.cycles_to_bounds gb q.next_event stop hpos'
  have wj : ∀ j, j < min (cycles_to gb q.next_event stop) gb.stall.toNat →
      LagW Good q.lag (CaseStallDma.advsN j gb) (n + 4 * j) := fun j hj =>
    have hj' : j < cycles_to gb q.next_event stop := Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _)
    lagw_advsN E.law sl howe j gb n w (Cases.ar_skip b.2.1 E.ticks hj' (Cases.ar_mul hj'))
  have en : ∀ j, DmaPpu.hdma_enabled (CaseStallDma.advsN j gb).ppu = false := fun j => by
    rw [CaseStallDma.advsN_eq]; exact p.en
  have c := CaseDmaStall.case_stall chunk E.law sl input stop f0 s0 (q, gb, out) g inv hs hi hpw hpl hstall hk
    howe (Or.inr E.ticks) hidle
    (fun j hj => Cases.hen_flushed chunk E.law E.hdma (wj j hj) (en j))
    (fun j hj => Cases.hrq_real chunk E.law E.hdma (wj j hj) (en j)
      (by rw [CaseStallDma.advsN_eq]; exact E.hdma.rq_flag _ (Cases.plain_rq' hpl)))
  refine Cases.caseOk_x chunk E.sane hx c (by have := E.ticks; omega) ?_ hx.owed
  show CaseObs.SerialOk g
  rw [hg, CaseStallDma.advsN_eq]
  exact hx.serial

end Ratboy.Quick.AssembleStall
