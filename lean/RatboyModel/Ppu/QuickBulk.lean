/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.QuickObs
import RatboyModel.Ppu.CatchUpQ
import RatboyModel.Ppu.FifoSplit
/-! # Toward `BulkPpu` for the concrete PPU

quick's skip (`QuickPpu.skip` then one `ppu_dot`, as `crates/quick/src/behind.rt ppu_dots` does it)
is `Ppu.catch_up` (lib.rt): the clock moves, and the one dot draws the deferred pixels. So
`BulkPpu.quiet` is `catch_up n = n dots`, picture included: `CatchUpQ.catch_up_quiet` (the
timing core) with `FifoSplit.catch_up_pipe_lazy` (the pipeline and the picture). -/

namespace Ratboy.Ppu

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Quick Ratboy.Quick.Behind Ratboy.Quick.Lib

/-- **quick's skip is `catch_up`.** Skipping `j` dots' worth of clock and running one dot is
`Ppu.catch_up` of `j + 1` dots. -/
theorem skip_dot_catch_up (u : Unit) (j : Nat) (hj : j + 1 < 2 ^ 64) :
    DmaPpu.dot (QuickPpu.skip u (UInt64.ofNat ((if u.ppu.ds then 2 else 1) * j))) =
      ⟨(Ppu.catch_up u.ppu (j + 1).toUInt64 u.video).1, (Ppu.catch_up u.ppu (j + 1).toUInt64 u.video).2⟩ := by
  have h0 : ((j + 1).toUInt64 == 0) = false := by
    cases h : (j + 1).toUInt64 == 0
    · rfl
    · have h2 := congrArg UInt64.toNat (beq_iff_eq.mp h)
      simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hj] at h2
      cases h2
  have hs : UInt64.ofNat ((if u.ppu.ds then 2 else 1) * j) =
      (if u.ppu.ds then (2 : UInt64) else 1) * ((j + 1).toUInt64 - 1) := by
    have hj' : (j + 1).toUInt64.toNat = j + 1 := by
      simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hj
    have one : (1 : UInt64).toNat = 1 := rfl
    have hsub : ((j + 1).toUInt64 - 1).toNat = j := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hj', one]; omega), hj', one]; omega
    apply UInt64.toNat_inj.mp
    have two : (2 : UInt64).toNat = 2 := rfl
    split <;> (rw [UInt64.toNat_mul, hsub, UInt64.toNat_ofNat']; first | rw [two] | rw [one]) <;> omega
  rw [hs]
  show Unit.dot (Unit.map u _) = _
  unfold Ppu.catch_up
  rw [h0]
  simp only [Bool.false_eq_true, if_false]
  unfold Unit.map Unit.dot
  dsimp only
  by_cases hl : (u.ppu.lcdc &&& 0x80 == 0) = true
  · simp only [hl, if_true]
  · simp only [hl, if_false, Bool.false_eq_true]

/-! ## `n` dots, appended at the end -/

theorem dots_same (n : Nat) (p : Ppu) (v : Video) : CatchUp.dots n p v = FifoSplit.dots n p v := by
  induction n generalizing p v with
  | zero => rfl
  | succ n ih => exact ih _ _

theorem dots_snoc (n : Nat) (p : Ppu) (v : Video) :
    CatchUp.dots (n + 1) p v = Ppu.dot (CatchUp.dots n p v).1 (CatchUp.dots n p v).2 := by
  induction n generalizing p v with
  | zero => rfl
  | succ n ih => exact ih _ _

theorem dots_render (n : Nat) (p : Ppu) (v : Video) : (CatchUp.dots n p v).1.render = p.render := by
  induction n generalizing p v with
  | zero => rfl
  | succ n ih => exact (ih _ _).trans (dot_render p v)

theorem ppu_ext {a b : Ppu} (h1 : a.toCore = b.toCore) (h2 : a.render = b.render) (h3 : a.fifo = b.fifo) :
    a = b := by
  cases a; cases b
  simp only at h1 h2 h3
  subst h1 h2 h3
  rfl

/-! ## `catch_up` = `n` dots, picture included -/

/-- **LCD on.** Under `catch_up_quiet`'s and `catch_up_pipe_lazy`'s conditions. -/
theorem catch_up_dots_on (p : Ppu) (n s : Nat) (v : Video) (hn : 0 < n)
    (Q : CatchUp.Quiet (CatchUp.noEdges p.toCore) n s) (C : CatchUp.Calls (CatchUp.noEdges p.toCore) n s)
    (L : FifoSplit.Lazy p n) (ok : FifoSplit.PipeOk p n) :
    Ppu.catch_up p n.toUInt64 v = CatchUp.dots n p v := by
  have core := CatchUp.catch_up_quiet p n v s hn Q C
  have pipe := FifoSplit.catch_up_pipe_lazy p n v L ok
  rw [← dots_same] at pipe
  have hr : (Ppu.catch_up p n.toUInt64 v).1.render = (CatchUp.dots n p v).1.render := by
    rw [dots_render]
    unfold Ppu.catch_up
    split
    · rfl
    · exact dot_render _ _
  exact Prod.ext (ppu_ext core hr pipe.1) pipe.2

/-- **LCD off.** Within the frame (the last dot may end it). -/
theorem catch_up_dots_off (p : Ppu) (n : Nat) (v : Video) (hn : 0 < n) (hn' : n < 2 ^ 32)
    (hl : p.lcdc &&& 0x80 = 0)
    (hf : p.off_cycles.toNat + (n - 1) * CatchUp.stepN p.toCore < CatchUp.frameN p.toCore)
    (L : FifoSplit.Lazy p n) (ok : FifoSplit.PipeOk p n) :
    Ppu.catch_up p n.toUInt64 v = CatchUp.dots n p v := by
  have core := CatchUp.catch_up_off_quiet p n v hn hn' hl hf
  have pipe := FifoSplit.catch_up_pipe_lazy p n v L ok
  rw [← dots_same] at pipe
  have hr : (Ppu.catch_up p n.toUInt64 v).1.render = (CatchUp.dots n p v).1.render := by
    rw [dots_render]
    unfold Ppu.catch_up
    split
    · rfl
    · exact dot_render _ _
  exact Prod.ext (ppu_ext core hr pipe.1) pipe.2

/-! ## `BulkPpu.quiet` from a window law -/

variable {A : Type} [QuickApu A]

/-- The PPU of `gb` replaced by `n` dots of it. -/
def withDots (n : Nat) (gb : Gb Unit A) : Gb Unit A :=
  { gb with ppu := ⟨(CatchUp.dots n gb.ppu.ppu gb.ppu.video).1, (CatchUp.dots n gb.ppu.ppu gb.ppu.video).2⟩ }

/-- **`BulkPpu.quiet`**, given the two window facts: in the first `j` dots the console's after-dot
part does nothing (`inert`), and `catch_up (j + 1)` is `j + 1` dots (`window`). -/
theorem quiet_of_window (gb : Gb Unit A) (j : Nat) (hj : j + 1 < 2 ^ 64)
    (inert : iter ppu_dot j gb = withDots j gb)
    (window : Ppu.catch_up gb.ppu.ppu (j + 1).toUInt64 gb.ppu.video = CatchUp.dots (j + 1) gb.ppu.ppu gb.ppu.video) :
    iter ppu_dot (j + 1) gb =
      ppu_dot { gb with ppu := QuickPpu.skip gb.ppu (UInt64.ofNat (ds_step gb * j)) } := by
  have e1 : iter ppu_dot (j + 1) gb = ppu_dot (iter ppu_dot j gb) := by
    have : ∀ (m : Nat) (x : Gb Unit A), iter ppu_dot (m + 1) x = ppu_dot (iter ppu_dot m x) := by
      intro m; induction m with
      | zero => intro x; rfl
      | succ m ih => intro x; exact ih (ppu_dot x)
    exact this j gb
  rw [e1, inert]
  have hd : ds_step gb = (if gb.ppu.ppu.ds then 2 else 1) := rfl
  rw [hd]
  unfold ppu_dot
  have e2 := skip_dot_catch_up gb.ppu j hj
  rw [e2, window, dots_snoc]
  rfl

end Ratboy.Ppu
