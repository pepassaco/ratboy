/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.RunMeasure
import RatboyModel.Ppu.RunBounds
/-! One renderer call (`Render.update s t`) from a state at rest, with `t` between the renderer's clock
and the LY event: what it leaves behind. The run stops (`runOk_timing`), keeps `kept`, moves `now` by
whole steps, and ends at rest; if it ran, the budget it ends with is not far below zero (`xpos_end`
restarts the line at most `2^16` cycles before the next mode 2). -/

namespace Ratboy.Ppu.CatchUp
open Ratboy.Ppu Ratboy.Ppu.Ppu Ratboy.Ppu.Render Ratboy.Ppu.Sprites

/-- `EndOk` when the LY event is near (within 10000 cycles of the clock). -/
theorem endOk_near (q : Core) (L : Int) (hly : q.ly.toNat < 154) (h1 : 6 * CatchUp.stepN q ≤ q.ly_time.toNat)
    (h2 : q.ly_time.toNat < 2 ^ 61) (hn : q.now.toNat ≤ q.ly_time.toNat)
    (hn' : q.ly_time.toNat ≤ q.now.toNat + 10000)
    (hpar : q.ds = true → q.now.toNat % 2 = q.ly_time.toNat % 2) (hL : L ≤ -(2 ^ 16)) : EndOk L q := by
  have hm := nm2_toNat q hly h1 (by omega)
  have hs := stepN_cases q
  have hcg : (if q.cgb then 2 else 1) ≤ 2 ∧ 1 ≤ (if q.cgb then 2 else 1) := by
    cases q.cgb
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
  generalize (if q.cgb then 2 else 1) = w at hm hcg
  have hb : (next_m2_time q).toNat < 2 ^ 62 := by
    rw [hm]; rcases hs with h | h <;> rw [h] <;> split <;> omega
  have hp : q.ds = true → q.now.toNat % 2 = (next_m2_time q).toNat % 2 := by
    intro hd
    have h2' : stepN q = 2 := by unfold stepN; rw [hd]; rfl
    rw [hm, h2', hpar hd]
    split <;> omega
  have e := endBudget_toInt q.ds q.now (next_m2_time q) (by omega) hb hp
  have es : (if q.ds then (2 : Int) else 1) = (stepN q : Int) := by unfold stepN; cases q.ds <;> rfl
  rw [es] at e
  rw [hm] at e
  have hly' : q.ly.toUInt64 = VRES - 1 → q.ly.toNat = 143 := by
    intro h
    have := congrArg UInt64.toNat h
    rw [UInt8.toNat_toUInt64] at this
    exact this
  refine ⟨?_, fun h => ?_, ?_⟩
  · rw [e]; rcases hs with h | h <;> rw [h] <;> split <;> omega
  · have h143 := hly' h
    rw [e]; rcases hs with h | h <;> rw [h] <;> split <;> omega
  · rw [e]; rcases hs with h | h <;> rw [h] <;> split <;> omega

theorem Runs.lo {L D p n r} (h : Runs L D p n r) : L ≤ r.cycles.toInt := by
  induction h with
  | done _ _ h => exact h
  | step _ _ _ ih => exact ih

/-- The bounds of `runOk_timing`, kept for reuse: `Bound` and `EndOk` at the run's start. -/
theorem timing_BE (s : Core) (t : UInt64) (hr : s.r717_pixels = false)
    (hc0 : -(2 ^ 60) ≤ s.cycles.toInt) (hc : s.cycles.toInt < 0) (hst : s.now.toNat ≤ t.toNat)
    (htl : t.toNat ≤ s.ly_time.toNat) (hfar : s.ly_time.toNat ≤ s.now.toNat + 10000)
    (hly : s.ly.toNat < 154) (h912 : 6 * CatchUp.stepN s ≤ s.ly_time.toNat) (hbig : s.ly_time.toNat < 2 ^ 61)
    (hpar : s.ds = true → s.now.toNat % 2 = s.ly_time.toNat % 2) :
    Bound (budget s t) (runStart s t) ∧ EndOk (-(2 ^ 16)) (runStart s t) ∧
      (runStart s t).now.toNat = s.now.toNat + stepN s * budget s t ∧
      (runStart s t).cycles.toInt = s.cycles.toInt + budget s t ∧ budget s t ≤ 10000 := by
  have hb : budget s t = (t.toNat - s.now.toNat) / stepN s := by
    unfold budget; rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hst)]
  have hs := stepN_cases s
  have hss : stepN s = if s.ds then 2 else 1 := rfl
  have hD : budget s t ≤ 10000 := by rw [hb]; rcases hs with h | h <;> rw [h] <;> omega
  have hD2 : stepN s * budget s t ≤ t.toNat - s.now.toNat := by
    rw [hb]; rcases hs with h | h <;> rw [h] <;> omega
  have hn : (runStart s t).now.toNat = s.now.toNat + (if s.ds then 2 else 1) * budget s t :=
    shl_toNat s.ds s.now (budget s t) (by omega)
  rw [← hss] at hn
  have hcy : (runStart s t).cycles.toInt = s.cycles.toInt + budget s t :=
    A_cycles_toInt _ _ _ s (by omega) (by omega) (by omega)
  have hm := nm2_toNat s hly h912 (by omega)
  have hm' : next_m2_time (runStart s t) = next_m2_time s := rfl
  have hw : (if s.cgb then 2 else 1) ≤ 2 := by
    cases s.cgb
    · decide
    · decide
  generalize (if s.cgb then 2 else 1) = w at hm hw
  have hpar' : s.ds = true → stepN s = 2 := by intro h; rw [hss, h]; rfl
  have hB : Bound (budget s t) (runStart s t) := by
    refine ⟨hr, by omega, by omega, ?_, ?_, ?_, by omega⟩
    · show (if s.ds then 2 else 1) * budget s t ≤ _
      rw [← hss]; omega
    · rw [hm', hm]; rcases hs with h | h <;> rw [h] <;> split <;> omega
    · intro hd
      have h2 := hpar' hd
      rw [hm', hm, hn, h2]
      have := hpar hd
      split <;> omega
  have hE : EndOk (-(2 ^ 16)) (runStart s t) :=
    endOk_near (runStart s t) _ hly h912 (by show s.ly_time.toNat < _; omega)
      (by show _ ≤ s.ly_time.toNat; omega) (by show s.ly_time.toNat ≤ _; omega)
      (by
        intro hd
        have h2 := hpar' hd
        have := hpar hd
        show _ = s.ly_time.toNat % 2
        rw [hn, h2]; omega)
      (by omega)
  exact ⟨hB, hE, hn, hcy, hD⟩

/-- **One renderer call from rest, forward.** -/
theorem upd_fwd (s : Core) (t : UInt64) (hr : s.r717_pixels = false) (hbn : RunBounds.Bnd s)
    (hc0 : -(2 ^ 60) ≤ s.cycles.toInt) (hc : s.cycles.toInt < 0) (hst : s.now.toNat ≤ t.toNat)
    (htl : t.toNat ≤ s.ly_time.toNat) (hfar : s.ly_time.toNat ≤ s.now.toNat + 10000)
    (hly : s.ly.toNat < 154) (h912 : 6 * CatchUp.stepN s ≤ s.ly_time.toNat) (hbig : s.ly_time.toNat < 2 ^ 61)
    (hpar : s.ds = true → s.now.toNat % 2 = s.ly_time.toNat % 2) :
    (Render.update s t).kept = s.kept ∧
    (Render.update s t).now.toNat = s.now.toNat + stepN s * budget s t ∧
    stepN s * budget s t ≤ t.toNat - s.now.toNat ∧ t.toNat - s.now.toNat < stepN s * budget s t + stepN s ∧
    (Render.update s t).cycles.toInt < 0 ∧
    (s.cycles.toInt + budget s t < 0 → (Render.update s t).cycles.toInt = s.cycles.toInt + budget s t) ∧
    (0 ≤ s.cycles.toInt + budget s t → -(2 ^ 16) ≤ (Render.update s t).cycles.toInt) ∧
    RunBounds.Bnd (Render.update s t) := by
  obtain ⟨hB, hE, hn, hcy, hD⟩ := timing_BE s t hr hc0 hc hst htl hfar hly h912 hbig hpar
  have R := runOk_timing s t hr hc0 hc hst htl hfar hly h912 (by omega) hpar
  have hbI : RunBounds.Bnd (runIn s t) := hbn.congr rfl rfl rfl rfl rfl rfl rfl
  have F : FastUpd s t := by
    intro j
    exact RunBounds.fastOk (RunBounds.sloop_good j _ hbI).1
      (sloop_r717 j _ (show (runIn s t).r717_pixels = false from hr))
  obtain ⟨N, r, _, hR, he⟩ := upd_runs s t ⟨hr, hst, by omega⟩ R F
  have hb : budget s t = (t.toNat - s.now.toNat) / stepN s := by
    unfold budget; rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hst)]
  have hs := stepN_cases s
  rw [he]
  change Runs _ _ (runStart s t) N r at hR
  have hk := Runs.keeps hR hB.1
  have hst' : (runStart s t).kept = s.kept := rfl
  refine ⟨hk.1.trans hst', by rw [hk.2.1, hn], by rw [hb]; rcases hs with h | h <;> rw [h] <;> omega,
    by rw [hb]; rcases hs with h | h <;> rw [h] <;> omega, hR.sloop.2, fun h => ?_, fun h => ?_, ?_⟩
  · cases hR with
    | done => exact hcy
    | step h0 => omega
  · obtain ⟨N', r', _, hR'⟩ := runs_mu (-(2 ^ 16)) _ (by omega) (runStart s t) hB hE 96000 (runStart s t)
      rfl rfl (by omega) hB.2.1 (by have := zr_le (runStart s t).state; omega)
    rw [Runs.det hR hR']
    exact hR'.lo
  · rw [← he]; exact RunBounds.update_bnd s t hbn


theorem i64_add_small (c k : Int64) (h0 : -(2 ^ 62) ≤ c.toInt) (h1 : c.toInt < 2 ^ 62)
    (k0 : -(2 ^ 62) ≤ k.toInt) (k1 : k.toInt < 2 ^ 62) : (c + k).toInt = c.toInt + k.toInt := by
  rw [Int64.toInt_add]; exact Int.bmod_eq_of_le (by omega) (by omega)

theorem upd_bwd (s : Core) (t : UInt64) (hc : s.cycles.toInt < 0) (hc0 : -(2 ^ 62) ≤ s.cycles.toInt)
    (hlt : t.toNat < s.now.toNat) (hd : s.now.toNat ≤ t.toNat + RLAG) (hn : s.now.toNat < 2 ^ 62)
    (h2 : s.ds = true → 2 ≤ t.toNat) :
    ∃ (n' : UInt64) (c' : Int64), Render.update s t = { s with now := n', cycles := c' } ∧
      n'.toNat ≤ t.toNat ∧ t.toNat < n'.toNat + stepN s ∧
      (n'.toNat : Int) - stepN s * c'.toInt = s.now.toNat - stepN s * s.cycles.toInt ∧
      c'.toInt < 0 ∧ s.cycles.toInt - RLAG ≤ c'.toInt := by
  have hR : RLAG = 8 := rfl
  rw [hR] at hd ⊢
  generalize hb : (if s.ds then (t - s.now).toInt64 >>> 1 else (t - s.now).toInt64) = b
  have eb := bud_toInt s t (by omega) (by omega)
  rw [hb] at eb
  have hS : (stepN s : Int) = if s.ds then 2 else 1 := by unfold stepN; cases s.ds <;> rfl
  have b1 : -8 ≤ b.toInt := by
    cases hd' : s.ds <;> simp only [hd', Bool.false_eq_true, if_false, if_true, Int.ediv_one] at eb <;> omega
  have b2 : b.toInt < 0 := by
    cases hd' : s.ds <;> simp only [hd', Bool.false_eq_true, if_false, if_true, Int.ediv_one] at eb <;> omega
  have b3a : (t.toNat : Int) - s.now.toNat - (stepN s - 1) ≤ stepN s * b.toInt := by
    rw [hS]
    cases hd' : s.ds <;> simp only [hd', Bool.false_eq_true, if_false, if_true, Int.ediv_one] at eb ⊢ <;> omega
  have b3b : stepN s * b.toInt ≤ (t.toNat : Int) - s.now.toNat := by
    rw [hS]
    cases hd' : s.ds <;> simp only [hd', Bool.false_eq_true, if_false, if_true, Int.ediv_one] at eb ⊢ <;> omega
  have hs12 := stepN_cases s
  have hc' : (s.cycles + b).toInt = s.cycles.toInt + b.toInt := by
    rw [Int64.toInt_add, Int.bmod_eq_of_le] <;> omega
  have hng : ¬ (s.cycles + b ≥ 0) := by
    intro h; have := (ge0 _).mp h; omega
  have hpos : 0 ≤ (s.now.toNat : Int) + (if s.ds then 2 else 1) * b.toInt := by
    rw [← hS]
    by_cases hd' : s.ds = true
    · have := h2 hd'; omega
    · have : stepN s = 1 := by unfold stepN; simp [hd']
      rw [this] at b3a ⊢; omega
  have nn := shl_toNat' s s.now b hpos (by have := s.now.toNat_lt; rw [← hS]; omega)
  rw [← hS] at nn
  rw [upd_named s t b hb, if_neg hng]
  refine ⟨_, _, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · rw [hc', nn]; push_cast; rw [Int.mul_add]; omega
  · rw [hc']; omega
  · rw [hc']; omega

end Ratboy.Ppu.CatchUp
