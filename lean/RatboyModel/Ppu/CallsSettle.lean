/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.CallsOk
import RatboyModel.Ppu.LoopEnds
/-! # `catch_up`'s event loop settles
`Calls.settle`: the event loop that `catch_up` runs from `p` to the clock of dot `n` stops within its
fuel of 10000, so more fuel changes nothing. Before the last dot only LY events are due (one per
line, at most about 2300 for `n < 2^20`); in the last dot the memory events look forward
(`LoopEnds.evs_loc`), so each time is visited a bounded number of times. `calls_full` is
`CatchUp.calls_of` with the settle clause discharged, from the timing facts `Tm` gives. -/

namespace Ratboy.Ppu.CallsSettle

open Lean Elab Tactic Meta in
/-- Splits the conjunctions among the hypotheses and drops the implications between propositions:
`omega` decides those through `Classical.propDecidable`, which the audit rejects. -/
local elab "clear_imps" : tactic => do
  let rec split (g : MVarId) (fuel : Nat) : MetaM MVarId := g.withContext do
    match fuel with
    | 0 => return g
    | fuel + 1 =>
      for d in (← getLCtx) do
        if d.isImplementationDetail then continue
        let t ← instantiateMVars d.type
        if t.isAppOfArity ``And 2 then
          let gs ← g.cases d.fvarId
          match gs[0]? with
          | some sg => return ← split sg.mvarId fuel
          | none => return g
      return g
  let g ← split (← getMainGoal) 64
  let g ← g.withContext do
    let mut g := g
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      if t.isArrow then
        if (← isProp t.bindingDomain!) then
          g ← (try g.clear d.fvarId catch _ => pure g)
    return g
  replaceMainGoal [g]

/-- `omega` on each part of a conjunction, first without implications among the hypotheses
(see `clear_imps`). -/
local macro "omega_c" : tactic =>
  `(tactic| focus ((repeat' apply And.intro) <;> first | (clear_imps; omega) | omega))
open Ratboy.Ppu Ratboy.Ppu.Lcd Ratboy.Ppu.CatchUp Ratboy.Ppu.LoopEnds Ratboy.Ppu.GoodDot

/-! ## More fuel changes nothing once the loop has stopped -/

theorem stop_of_evmin (q : Core) (c : UInt64) (h : c.toNat < (evmin q).toNat) :
    c < (if q.ev_ly ≤ (next_mem_event q).1 then q.ev_ly else (next_mem_event q).1) := by
  have B := GoodDot.evmin_bounds q
  obtain ⟨hidx, hev, _⟩ := FrameLaw.next_mem_spec q
  apply UInt64.lt_iff_toNat_lt.mpr
  split
  · have := B.1; omega_c
  · have := B.2 _ (by rw [ne8]; exact hidx); rw [hev] at this; omega_c

theorem loop_fix (c : UInt64) : ∀ (k : Nat) (q : Core), c.toNat < (evmin (update_loop k q c)).toNat →
    ∀ f, k ≤ f → update_loop f q c = update_loop k q c := by
  intro k
  induction k with
  | zero =>
    intro q h f _
    cases f with
    | zero => rfl
    | succ f => exact FrameLaw.loop_stop f q c (stop_of_evmin q c h)
  | succ k ih =>
    intro q h f hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega_c⟩
    by_cases hf1 : q.ev_ly ≤ (next_mem_event q).1
    · by_cases hct : c < q.ev_ly
      · rw [FrameLaw.loop_stop g q c (by rw [if_pos hf1]; exact hct),
          FrameLaw.loop_stop k q c (by rw [if_pos hf1]; exact hct)]
      · rw [FrameLaw.loop_ly g q c hf1 hct, FrameLaw.loop_ly k q c hf1 hct]
        rw [FrameLaw.loop_ly k q c hf1 hct] at h
        exact ih _ h g (by omega_c)
    · by_cases hct : c < (next_mem_event q).1
      · rw [FrameLaw.loop_stop g q c (by rw [if_neg hf1]; exact hct),
          FrameLaw.loop_stop k q c (by rw [if_neg hf1]; exact hct)]
      · rw [FrameLaw.loop_mem g q c hf1 hct, FrameLaw.loop_mem k q c hf1 hct]
        rw [FrameLaw.loop_mem k q c hf1 hct] at h
        exact ih _ h g (by omega_c)

/-! ## The invariant of a multi-dot loop with target `C` -/

structure G (C : Nat) (q : Core) : Prop where
  r717 : q.r717_pixels = false
  bnd : RunBounds.Bnd q
  neg : q.cycles.toInt < 0
  lo : -(2 ^ 30) ≤ q.cycles.toInt
  sync : q.ev_ly = q.ly_time
  ly : q.ly.toNat < 154
  big : 6 * CatchUp.stepN q ≤ q.ly_time.toNat
  par : q.ds = true → q.now.toNat % 2 = q.ly_time.toNat % 2
  le : q.now.toNat ≤ q.ly_time.toNat
  far : q.ly_time.toNat ≤ q.now.toNat + 1000
  top : q.ly_time.toNat ≤ C + 1000
  room : C + 2000 < 2 ^ 61
  sz : q.ev.size = 8
  lyc : q.evAt 3 = q.lyc_time
  lyev : q.ly_time.toNat ≤ (q.evAt 3).toNat + 456 * stepN q
  evs : ∀ i < 8, q.now.toNat ≤ (q.evAt i).toNat

theorem G.ch {C : Nat} {q : Core} (h : G C q) : Ch q :=
  ⟨h.r717, h.bnd, h.neg, by have := h.lo; omega_c, h.sync, h.ly, h.big, h.par, h.le, h.far⟩

theorem lyStep_keep (q : Core) : (FrameLaw.lyStep q).ev = q.ev ∧ (FrameLaw.lyStep q).lyc_time = q.lyc_time := by
  have hv := FrameLaw.render_view q q.ev_ly
  unfold FrameLaw.lyStep
  generalize Render.update q q.ev_ly = r at hv ⊢
  exact ⟨congrArg FrameLaw.View.ev hv, congrArg FrameLaw.View.lyc_time hv⟩

theorem lyStep_cy (q : Core) : (FrameLaw.lyStep q).cycles = (Render.update q q.ev_ly).cycles := by
  unfold FrameLaw.lyStep
  generalize Render.update q q.ev_ly = r
  rfl

/-- The renderer's lead after a call stays above `-(2^30)`. -/
theorem upd_lo (q : Core) (t : UInt64) (hl : -(2 ^ 30) ≤ q.cycles.toInt)
    (hno : q.cycles.toInt + ↑(budget q t) < 0 → (Render.update q t).cycles.toInt = q.cycles.toInt + ↑(budget q t))
    (hrun : 0 ≤ q.cycles.toInt + ↑(budget q t) → -(2 ^ 16) ≤ (Render.update q t).cycles.toInt) :
    -(2 ^ 30) ≤ (Render.update q t).cycles.toInt := by
  by_cases hc : q.cycles.toInt + ↑(budget q t) < 0
  · rw [hno hc]; omega_c
  · have := hrun (by omega_c); omega_c

theorem g_ly {C : Nat} {q : Core} (h : G C q) (hf : q.ev_ly ≤ (next_mem_event q).1) (hc : q.ev_ly.toNat ≤ C) :
    G C (FrameLaw.lyStep q) ∧ (FrameLaw.lyStep q).ly_time.toNat = q.ly_time.toNat + 456 * stepN q ∧
      stepN (FrameLaw.lyStep q) = stepN q := by
  obtain ⟨_, _, hmin⟩ := FrameLaw.next_mem_spec q
  have hf' := UInt64.le_iff_toNat_le.mp hf
  have ht : q.ev_ly.toNat = q.ly_time.toNat := by rw [h.sync]
  have htop := h.top; have hroom := h.room; have hfar := h.far; have hle := h.le
  have hss := stepN_cases q
  obtain ⟨c', h1, h2, h3, h4⟩ := lyStep_ch q h.ch (by omega_c)
  have e : FrameLaw.lyStep q = CatchUp.lyStep q := by unfold FrameLaw.lyStep CatchUp.lyStep; rfl
  rw [← e] at c' h1 h2 h3 h4
  obtain ⟨_, _, _, _, _, hno, hrun, _⟩ := upd_fwd q q.ev_ly h.r717 h.bnd (by have := h.lo; omega_c) h.neg
    (by omega_c) (by omega_c) (by omega_c) h.ly h.big (by omega_c) h.par
  have hlo : -(2 ^ 30) ≤ (FrameLaw.lyStep q).cycles.toInt := by
    rw [lyStep_cy]; exact upd_lo q q.ev_ly h.lo hno hrun
  have hs : stepN (FrameLaw.lyStep q) = stepN q := by unfold stepN; rw [h4]
  obtain ⟨k1, k2⟩ := lyStep_keep q
  refine ⟨⟨c'.r717, c'.bnd, c'.neg, hlo, c'.sync, c'.ly, c'.big, c'.par, c'.le, c'.far, by omega_c, hroom,
    by rw [k1]; exact h.sz, by rw [evAt_of_ev k1, k2]; exact h.lyc, ?_, fun i hi => ?_⟩, h3, hs⟩
  · rw [h3, hs, evAt_of_ev k1]; have := hmin 3 (by decide); omega_c
  · rw [evAt_of_ev k1]; have := hmin i hi; omega_c

theorem g_mem {C : Nat} {q : Core} (h : G C q) (idx : Nat) (t : UInt64) (hidx : idx < 8) (hev : q.evAt idx = t)
    (hmin : ∀ j, j < 8 → t.toNat ≤ (q.evAt j).toNat) (hf' : t.toNat < q.ev_ly.toNat) (hc : t.toNat ≤ C) :
    G C (mem_event (Render.update q t) idx t) ∧ (mem_event (Render.update q t) idx t).ly_time = q.ly_time ∧
      stepN (mem_event (Render.update q t) idx t) = stepN q ∧
      (∀ i < 8, t.toNat < ((mem_event (Render.update q t) idx t).evAt i).toNat ∨
        (mem_event (Render.update q t) idx t).evAt i = q.evAt i) ∧
      t.toNat < ((mem_event (Render.update q t) idx t).evAt idx).toNat := by
  have ht : q.ev_ly.toNat = q.ly_time.toNat := by rw [h.sync]
  rw [ht] at hf'
  have htop := h.top; have hroom := h.room; have hfar := h.far; have hle := h.le
  have hss := stepN_cases q
  have hnt : q.now.toNat ≤ t.toNat := by rw [← hev]; exact h.evs idx hidx
  obtain ⟨_, hn, hb1, hb2, hneg, hno, hrun, hbnd⟩ := upd_fwd q t h.r717 h.bnd (by have := h.lo; omega_c) h.neg
    hnt (by omega_c) (by omega_c) h.ly h.big (by omega_c) h.par
  have hlor := upd_lo q t h.lo hno hrun
  have v := Render.update_lcdView q t
  have eT : (Render.update q t).ly_time = q.ly_time := congrArg LcdView.ly_time v
  have eL : (Render.update q t).ly = q.ly := congrArg LcdView.ly v
  have eD : (Render.update q t).ds = q.ds := congrArg LcdView.ds v
  have eR : (Render.update q t).r717_pixels = q.r717_pixels := congrArg LcdView.r717_pixels v
  have eE : (Render.update q t).ev = q.ev := congrArg LcdView.ev v
  have eC : (Render.update q t).lyc_time = q.lyc_time := congrArg LcdView.lyc_time v
  have eY : (Render.update q t).ev_ly = q.ev_ly := congrArg LcdView.ev_ly v
  have hlyev : q.evAt 3 = t → q.ly_time.toNat ≤ t.toNat + 456 * stepN q := by
    intro e; have := h.lyev; rw [e] at this; exact this
  have hpar := h.par
  generalize Render.update q t = r at hn hb1 hb2 hneg hno hrun hbnd hlor eT eL eD eR eE eC eY ⊢
  have hs : stepN r = stepN q := by unfold stepN; rw [eD]
  have hnr : r.now.toNat ≤ t.toNat ∧ t.toNat < r.now.toNat + stepN q := by
    rw [hn]; generalize stepN q * budget q t = m at hb1 hb2 ⊢; omega_c
  have K : Loc r t :=
    ⟨⟨⟨by rw [eR]; exact h.r717, by rw [eT]; omega_c, by rw [eT]; omega_c, by rw [eL]; exact h.ly,
      by rw [hs, eT]; exact h.big, by rw [eT]; omega_c⟩, hbnd, hneg, hlor, by rw [hs]; exact hnr.2, by omega_c,
      by rw [eE]; exact h.sz⟩, by rw [eL]; exact h.ly, by rw [evAt_of_ev eE, eC]; exact h.lyc,
      fun e => by rw [eT, hs]; exact hlyev (by rw [← evAt_of_ev eE]; exact e)⟩
  obtain ⟨S1, S2, S3, S4⟩ := evs_loc r idx t K hidx (by rw [evAt_of_ev eE]; exact hev) (by rw [eT]; exact hf')
  have S5 : idx ≠ 3 → (mem_event r idx t).evAt 3 = q.evAt 3 := fun h3 =>
    (loc_slot3 r idx t K hidx (by rw [evAt_of_ev eE]; exact hev) (by rw [eT]; exact hf') h3).trans (evAt_of_ev eE 3)
  have k := mem_event_ctl r idx t hidx
  have n' := GoodKeeps.mem_event_now r idx t
  have cy' := GoodKeeps.mem_event_cycles r idx t
  have b' := GoodKeeps.mem_event_bnd r idx t hbnd
  have r' := bk_mem_r717 r idx t
  have l' := bk_mem_ly r idx t
  have t' : (mem_event r idx t).ly_time = r.ly_time := congrArg Ctl.ly_time k
  have y' : (mem_event r idx t).ev_ly = r.ev_ly := congrArg Ctl.ev_ly k
  have d' : (mem_event r idx t).ds = r.ds := congrArg Ctl.ds k
  have hs' : stepN (mem_event r idx t) = stepN q := by unfold stepN; rw [d', eD]
  have hall : ∀ i < 8, t.toNat < ((mem_event r idx t).evAt i).toNat ∨ (mem_event r idx t).evAt i = q.evAt i :=
    fun i hi => by
      rcases S1 i hi with x | x
      · exact Or.inl x
      · exact Or.inr (x.trans (evAt_of_ev eE i))
  generalize mem_event r idx t = q' at S1 S2 S3 S4 S5 n' cy' b' r' l' t' y' d' hs' hall ⊢
  refine ⟨⟨by rw [r', eR]; exact h.r717, b', by rw [cy']; exact hneg, by rw [cy']; exact hlor,
    by rw [y', t', eY, eT]; exact h.sync, by rw [l', eL]; exact h.ly, by rw [hs', t', eT]; exact h.big, fun hd => ?_,
    by rw [n', t', eT]; omega_c, by rw [n', t', eT]; omega_c, by rw [t', eT]; exact htop, hroom, S4, S3,
    ?_, fun i hi => ?_⟩, by rw [t', eT], hs', hall, S2⟩
  · rw [d', eD] at hd
    have h2 : stepN q = 2 := by unfold stepN; rw [hd]; rfl
    have := hpar hd
    rw [n', t', eT, hn, h2]; omega_c
  · rw [t', eT, hs']
    by_cases h3 : idx = 3
    · subst h3
      have hl := hlyev hev
      rcases hall 3 (by decide) with x | x
      · omega_c
      · rw [x]; exact h.lyev
    · rw [S5 h3]; exact h.lyev
  · rw [n']
    rcases hall i hi with x | x
    · omega_c
    · rw [x]; have := hmin i hi; omega_c

/-! ## The count -/

/-- LY events still due up to `C`. -/
def Lleft (C : Nat) (q : Core) : Nat :=
  if q.ly_time.toNat ≤ C then (C - q.ly_time.toNat) / (456 * stepN q) + 1 else 0

/-- Memory events due at `lo`. -/
def cs (q : Core) (lo : Nat) : Nat :=
  (if (q.evAt 0).toNat = lo then 1 else 0) + (if (q.evAt 1).toNat = lo then 1 else 0) +
  (if (q.evAt 2).toNat = lo then 1 else 0) + (if (q.evAt 3).toNat = lo then 1 else 0) +
  (if (q.evAt 4).toNat = lo then 1 else 0) + (if (q.evAt 5).toNat = lo then 1 else 0) +
  (if (q.evAt 6).toNat = lo then 1 else 0) + (if (q.evAt 7).toNat = lo then 1 else 0)

theorem cs_le (q : Core) (lo : Nat) : cs q lo ≤ 8 := by
  unfold cs
  repeat' split
  all_goals omega_c

theorem settle_go (C : Nat) (c : UInt64) (hcC : c.toNat = C) :
    ∀ (n : Nat) (q : Core) (lo : Nat), G C q → (∀ i < 8, lo ≤ (q.evAt i).toNat) →
      Lleft C q + 10 * (C + 1 - lo) + cs q lo < n → c.toNat < (evmin (update_loop n q c)).toNat := by
  intro n
  induction n with
  | zero => intro q lo _ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro q lo h hlo hm
    obtain ⟨hidx, hev, hmin⟩ := FrameLaw.next_mem_spec q
    by_cases hf : q.ev_ly ≤ (next_mem_event q).1
    · have hf' := UInt64.le_iff_toNat_le.mp hf
      by_cases hct : c < q.ev_ly
      · rw [FrameLaw.loop_stop n q c (by rw [if_pos hf]; exact hct)]
        have hc' := UInt64.lt_iff_toNat_lt.mp hct
        exact evmin_ge q _ hc' (fun i hi => by have := hmin i hi; omega_c)
      · rw [FrameLaw.loop_ly n q c hf hct]
        have hc' : q.ev_ly.toNat ≤ c.toNat := by
          have := mt UInt64.lt_iff_toNat_lt.mpr hct; omega_c
        obtain ⟨G', hlt, hs⟩ := g_ly h hf (by omega_c)
        have ht : q.ev_ly.toNat = q.ly_time.toNat := by rw [h.sync]
        refine ih _ lo G' (fun i hi => by rw [lyStep_ev]; exact hlo i hi) ?_
        have e1 : cs (FrameLaw.lyStep q) lo = cs q lo := by
          unfold cs
          rw [lyStep_ev q 0, lyStep_ev q 1, lyStep_ev q 2, lyStep_ev q 3, lyStep_ev q 4, lyStep_ev q 5,
            lyStep_ev q 6, lyStep_ev q 7]
        have e2 : Lleft C (FrameLaw.lyStep q) + 1 = Lleft C q := by
          unfold Lleft
          rw [hlt, hs]
          rcases stepN_cases q with x | x <;> rw [x] <;> split <;> split <;> omega_c
        omega_c
    · have hf' : (next_mem_event q).1.toNat < q.ev_ly.toNat := by
        have := mt UInt64.le_iff_toNat_le.mpr hf; omega_c
      by_cases hct : c < (next_mem_event q).1
      · rw [FrameLaw.loop_stop n q c (by rw [if_neg hf]; exact hct)]
        have hc' := UInt64.lt_iff_toNat_lt.mp hct
        exact evmin_ge q _ (by omega_c) (fun i hi => by have := hmin i hi; omega_c)
      · rw [FrameLaw.loop_mem n q c hf hct]
        have hc' : (next_mem_event q).1.toNat ≤ c.toNat := by
          have := mt UInt64.lt_iff_toNat_lt.mpr hct; omega_c
        generalize (next_mem_event q).1 = t at hev hmin hf' hc' ⊢
        generalize (next_mem_event q).2 = idx at hidx hev ⊢
        obtain ⟨G', hly', hs', hall, hself⟩ := g_mem h idx t hidx hev hmin hf' (by omega_c)
        generalize mem_event (Render.update q t) idx t = q' at G' hly' hs' hall hself ⊢
        have hlt : lo ≤ t.toNat := by have := hlo idx hidx; rw [hev] at this; exact this
        refine ih q' t.toNat G' (fun i hi => ?_) ?_
        · rcases hall i hi with x | x
          · omega_c
          · rw [x]; exact hmin i hi
        · have I : ∀ i < 8, (if (q'.evAt i).toNat = t.toNat then 1 else 0) ≤
              (if (q.evAt i).toNat = t.toNat then 1 else (0 : Nat)) := fun i hi =>
            FrameLaw.indicator_le _ _ _ (fun e => by
              rcases hall i hi with x | x
              · omega_c
              · rw [← x]; exact e)
          have J : (if (q'.evAt idx).toNat = t.toNat then 1 else 0) + 1 ≤
              (if (q.evAt idx).toNat = t.toNat then 1 else (0 : Nat)) :=
            FrameLaw.indicator_lt _ _ _ (by omega_c) (by rw [hev])
          have hc : cs q' t.toNat + 1 ≤ cs q t.toNat := by
            unfold cs
            have I0 := I 0 (by decide); have I1 := I 1 (by decide); have I2 := I 2 (by decide)
            have I3 := I 3 (by decide); have I4 := I 4 (by decide); have I5 := I 5 (by decide)
            have I6 := I 6 (by decide); have I7 := I 7 (by decide)
            have hcases : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 := by
              comega
            rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega_c
          have hL : Lleft C q' = Lleft C q := by unfold Lleft; rw [hly', hs']
          have h8 := cs_le q' t.toNat
          by_cases e : t.toNat = lo
          · rw [e] at hc ⊢; omega_c
          · omega_c

/-! ## `Calls.settle` -/

/-- **`catch_up`'s event loop settles** within its fuel, from the timing `Tm` gives at the start
state. -/
theorem settle_of (p : Core) (n s : Nat) (Q : Quiet p n s) (H : Ch p) (hroom : p.ly_time.toNat < 2 ^ 60 + 2 ^ 20)
    (hlo : -(2 ^ 30) ≤ p.cycles.toInt) (hsz : p.ev.size = 8) (hlyc : p.evAt 3 = p.lyc_time)
    (hlyev : p.ly_time.toNat ≤ (p.evAt 3).toNat + 456 * stepN p)
    (hevs : ∀ i < 8, p.now.toNat ≤ (p.evAt i).toNat) :
    ∀ f, 10000 ≤ f → update_loop f p (dotT p s n) = update_loop 10000 p (dotT p s n) := by
  have hsn : s = stepN p := Q.step
  have hs2 : s = 1 ∨ s = 2 := hsn ▸ stepN_cases p
  have hn20 := Q.short
  have hw := Q.wrap
  have hsn2 : s * n ≤ 2 * n := Nat.mul_le_mul_right n (by omega_c)
  have ht : (dotT p s n).toNat = p.cc.toNat + s * n := by
    show (p.cc + (s * n).toUInt64).toNat = _
    simp only [Nat.toUInt64_eq, UInt64.toNat_add, UInt64.toNat_ofNat']
    omega_c
  have hsync : p.ev_ly.toNat = p.ly_time.toNat := by rw [H.sync]
  have hahead := Q.ahead
  have hsoon := Q.soon
  intro f hf
  refine loop_fix _ 10000 p ?_ f hf
  refine settle_go (p.cc.toNat + s * n) _ ht 10000 p (p.cc.toNat + (n - 1) * s + 1)
    ⟨H.r717, H.bnd, H.neg, hlo, H.sync, H.ly, H.big, H.par, H.le, H.far, by omega_c, by omega_c, hsz, hlyc,
      hlyev, hevs⟩ (fun i hi => by have := Q.ev i (by rw [ne8]; exact hi); omega_c) ?_
  have h8 := cs_le p (p.cc.toNat + (n - 1) * s + 1)
  unfold Lleft
  rw [← hsn]
  rcases hs2 with rfl | rfl <;> split <;> omega_c

/-- **`Calls`** with the settle clause discharged. -/
theorem calls_full (p : Core) (n s : Nat) (Q : Quiet p n s) (H : Ch p) (hroom : p.ly_time.toNat < 2 ^ 60 + 2 ^ 20)
    (hlo : -(2 ^ 30) ≤ p.cycles.toInt) (hsz : p.ev.size = 8) (hlyc : p.evAt 3 = p.lyc_time)
    (hlyev : p.ly_time.toNat ≤ (p.evAt 3).toNat + 456 * stepN p)
    (hevs : ∀ i < 8, p.now.toNat ≤ (p.evAt i).toNat) : Calls p n s :=
  calls_of p n s Q H hroom (settle_of p n s Q H hroom hlo hsz hlyc hlyev hevs)

end Ratboy.Ppu.CallsSettle
