/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.GoodPpu
import RatboyModel.Ppu.FrameLaw
import RatboyModel.Ppu.PredictPos
import RatboyModel.Ppu.GoodIrq
/-! # The event loop's memory events look forward, and the loop ends
`evs_step`: every memory event leaves each slot after its own time or unchanged (the mode-0 and HDMA
slots, which the predictor writes, by `PredictPos.predict_gt`); the event's own slot always moves
after its time. `loop_ends`: so the event loop of a dot runs out of due events (at most 29 steps)
long before its fuel of 10000. Together they discharge the two event-loop hypotheses of
`GoodPpu.good_afterDot` (`good_afterDot'`). -/

namespace Ratboy.Ppu.LoopEnds
open Ratboy.Gb Ratboy.Ppu Ratboy.Ppu.Lcd Ratboy.Ppu.CatchUp Ratboy.Ppu.GoodDot Ratboy.Ppu.GoodKeeps

/-! ## States a prediction is made from -/

/-- `s` has `q`'s renderer fields and line timing. -/
structure Rel (q s : Core) : Prop where
  pres : Pres q s
  r717 : s.r717_pixels = q.r717_pixels
  ly : s.ly = q.ly
  ly_time : s.ly_time = q.ly_time
  ds : s.ds = q.ds

theorem Rel.refl (q : Core) : Rel q q := ⟨Pres.refl q, rfl, rfl, rfl, rfl⟩

theorem Rel.of_view {q s s' : Core} (h : Rel q s) (p : Pres s s') (v : FrameLaw.view s' = FrameLaw.view s)
    (r : s'.r717_pixels = s.r717_pixels) : Rel q s' :=
  ⟨h.pres.trans p, r.trans h.r717, (congrArg FrameLaw.View.ly v).trans h.ly,
    (congrArg FrameLaw.View.ly_time v).trans h.ly_time, (congrArg FrameLaw.View.ds v).trans h.ds⟩

theorem Rel.set {q s : Core} (h : Rel q s) (i : Nat) (v : UInt64) : Rel q (set_ev s i v) :=
  ⟨set_cong h.pres i v, h.r717, h.ly, h.ly_time, h.ds⟩

theorem Rel.nm {q s : Core} (h : Rel q s) (v : UInt64) : Rel q { s with next_m0_time := v } :=
  ⟨nm_cong h.pres v, h.r717, h.ly, h.ly_time, h.ds⟩

theorem Rel.pred {q s : Core} (h : Rel q s) (x : UInt32) : Rel q (Predict.predicted_next_xpos_time s x).1 :=
  h.of_view (predicted_pres s x) (FrameLaw.predict_view s x)
    (congrArg LcdView.r717_pixels (Predict.predicted_next_xpos_time_lcdView s x))

/-- What a memory event at `t` needs of the state it starts from. -/
structure At (q : Core) (t : UInt64) : Prop where
  hp : PredictPos.HP q
  bnd : RunBounds.Bnd q
  neg : q.cycles.toInt < 0
  lo : -(2 ^ 30) ≤ q.cycles.toInt
  now : t.toNat < q.now.toNat + stepN q
  top : t.toNat < 2 ^ 62
  sz : q.ev.size = 8

/-- **A prediction from a related state lies after `t`.** -/
theorem pred_after {q s : Core} {t : UInt64} (A : At q t) (hR : Rel q s) (x : UInt32) (hx : x = 166 ∨ x = 167) :
    t.toNat < (Predict.predicted_next_xpos_time s x).2.toNat := by
  have e1 : s.now = q.now := rp_nw hR.pres.ren
  have e2 : s.cycles = q.cycles := rp_cy hR.pres.ren
  have hp := A.hp
  have hps : PredictPos.HP s :=
    ⟨by rw [hR.r717]; exact hp.r717, by rw [e1, hR.ly_time]; exact hp.le,
      by rw [e1, hR.ly_time]; exact hp.far, by rw [hR.ly]; exact hp.ly,
      by rw [hR.ly_time]; unfold CatchUp.stepN; rw [hR.ds]; exact hp.big, by rw [hR.ly_time]; exact hp.top⟩
  have k := PredictPos.predict_gt s x hps (GoodKeeps.Bnd.pres A.bnd hR.pres) (by rw [e2]; exact A.neg)
    (by rw [e2]; exact A.lo) hx
  have hs : stepN s = stepN q := by unfold stepN; rw [hR.ds]
  have := A.now
  rw [e1, hs] at k
  omega

/-! ## The mode-0 and HDMA slots -/

/-- Slots 5 and 7 of `b` are after `t` or as in `a`. -/
def Fwd (t : UInt64) (a b : Core) : Prop :=
  ∀ j, j = 5 ∨ j = 7 → t.toNat < (b.evAt j).toNat ∨ b.evAt j = a.evAt j

theorem Fwd.refl (t : UInt64) (a : Core) : Fwd t a a := fun _ _ => Or.inr rfl

theorem Fwd.trans {t : UInt64} {a b c : Core} (h : Fwd t a b) (k : Fwd t b c) : Fwd t a c := by
  intro j hj
  rcases k j hj with x | x
  · exact Or.inl x
  · rw [x]; exact h j hj

theorem Fwd.of_ev {t : UInt64} {a b : Core} (h : b.ev = a.ev) : Fwd t a b :=
  fun j _ => Or.inr (evAt_of_ev h j)

/-- Writing a later time into slot `i` of a copy of `a`'s slots. -/
theorem fwd_set {t : UInt64} {a b : Core} (h : b.ev = a.ev) (i : Nat) (v : UInt64) (hv : t.toNat < v.toNat) :
    Fwd t a (set_ev b i v) := by
  intro j _
  rw [FrameLaw.evAt_set]
  split
  · exact Or.inl hv
  · exact Or.inr (evAt_of_ev h j)

theorem pred_ev (s : Core) (x : UInt32) : (Predict.predicted_next_xpos_time s x).1.ev = s.ev :=
  congrArg FrameLaw.View.ev (FrameLaw.predict_view s x)

theorem m3m0_fwd {q s : Core} {t : UInt64} (A : At q t) (hR : Rel q s) :
    Fwd t s (FrameLaw.m3m0 s) ∧ Rel q (FrameLaw.m3m0 s) := by
  unfold FrameLaw.m3m0
  split
  · exact ⟨fwd_set (pred_ev s 166) 7 _ (pred_after A hR 166 (Or.inl rfl)), (hR.pred 166).set _ _⟩
  · exact ⟨Fwd.refl t s, hR⟩

theorem m3hdma_fwd {q s : Core} {t : UInt64} (A : At q t) (hR : Rel q s) :
    Fwd t s (FrameLaw.m3hdma s) ∧ Rel q (FrameLaw.m3hdma s) := by
  unfold FrameLaw.m3hdma
  split
  · exact ⟨fwd_set (pred_ev s 167) 5 _ (pred_after A hR 167 (Or.inr rfl)), ((hR.pred 167).nm _).set _ _⟩
  · exact ⟨Fwd.refl t s, hR⟩

theorem mode3_fwd {q s : Core} {t : UInt64} (A : At q t) (hR : Rel q s) :
    Fwd t s (mode3_cycles_change s) ∧ Rel q (mode3_cycles_change s) := by
  rw [FrameLaw.mode3_eq]
  have h0 := hR.nm 0
  obtain ⟨f1, r1⟩ := m3m0_fwd A h0
  obtain ⟨f2, r2⟩ := m3hdma_fwd A r1
  exact ⟨((Fwd.of_ev rfl).trans f1).trans f2, r2⟩

theorem disabled_gt {t : UInt64} (h : t.toNat < 2 ^ 62) : t.toNat < DISABLED.toNat := by
  rw [FrameLaw.disabled_toNat]; omega

/-- **`StepOK`**: a memory event moves slots 5 and 7 after its time, or (another event) leaves
them. -/
theorem mem57 {q : Core} {t : UInt64} (A : At q t) (idx : Nat) (hi : idx < 8) :
    FrameLaw.StepOK q idx t := by
  intro j hj
  have j5 : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 3 ∧ j ≠ 4 ∧ j ≠ 6 := by
    rcases hj with rfl | rfl <;> exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hcases : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 := by
    comega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- one-shot STAT
    refine Or.inr ⟨fun e => j5.1 e, ?_⟩
    show (set_ev (flag_irq q 2 0) 0 DISABLED).evAt j = q.evAt j
    rw [FrameLaw.evAt_set, if_neg (fun h => j5.1 h.1.symm)]; rfl
  · -- one-shot WY2
    show t.toNat < ((set_ev (mode3_cycles_change { q with wy2 := q.wy }) 1 DISABLED).evAt j).toNat ∨
      (j ≠ 1 ∧ (set_ev (mode3_cycles_change { q with wy2 := q.wy }) 1 DISABLED).evAt j = q.evAt j)
    rw [FrameLaw.evAt_set, if_neg (fun h => j5.2.1 h.1.symm)]
    have R : Rel q { q with wy2 := q.wy } := ⟨wy_cong (Pres.refl q) _, rfl, rfl, rfl, rfl⟩
    rcases (mode3_fwd A R).1 j hj with x | x
    · exact Or.inl x
    · exact Or.inr ⟨j5.2.1, x⟩
  · -- mode 1
    refine Or.inr ⟨fun e => j5.2.2.1 e, ?_⟩
    let r := Irqs.ms_do_m1 q q.stat_reg
    let a := flag_irq r.1 (if r.2 then 3 else 1) t
    show (set_ev a 2 (t + Render.shl_ds a FRAME_CYCLES)).evAt j = q.evAt j
    rw [FrameLaw.evAt_set, if_neg (fun h => j5.2.2.1 h.1.symm)]; rfl
  · -- LYC
    refine Or.inr ⟨fun e => j5.2.2.2.1 e, ?_⟩
    let r := Irqs.lyc_do_event q
    let a := if r.2 then flag_irq r.1 2 t else r.1
    show (set_ev a 3 a.lyc_time).evAt j = q.evAt j
    rw [FrameLaw.evAt_set, if_neg (fun h => j5.2.2.2.1 h.1.symm)]
    show (if r.2 then flag_irq r.1 2 t else r.1).evAt j = q.evAt j
    split <;> rfl
  · -- sprite map
    show t.toNat < ((mode3_cycles_change (set_ev (Sprites.do_event q t).1 4 (Sprites.do_event q t).2)).evAt j).toNat ∨
      (j ≠ 4 ∧ (mode3_cycles_change (set_ev (Sprites.do_event q t).1 4 (Sprites.do_event q t).2)).evAt j = q.evAt j)
    have h1 := FrameLaw.sprites_view q t
    have h2 := Sprites.do_event_lcdView q t
    have h3 := do_cong (Pres.refl q) t
    generalize Sprites.do_event q t = d at h1 h2 h3 ⊢
    have hr : d.1.r717_pixels = q.r717_pixels := congrArg LcdView.r717_pixels h2
    have R : Rel q d.1 := (Rel.refl q).of_view h3 h1 hr
    rcases (mode3_fwd A (R.set 4 d.2)).1 j hj with x | x
    · exact Or.inl x
    · refine Or.inr ⟨j5.2.2.2.2.1, ?_⟩
      rw [x, FrameLaw.evAt_set, if_neg (fun h => j5.2.2.2.2.1 h.1.symm)]
      exact FrameLaw.evAt_of_view h1 j
  · -- HDMA
    let s := flag_hdma_video q
    have hv : FrameLaw.view s = FrameLaw.view q := by
      show FrameLaw.view (flag_hdma_video q) = _
      unfold flag_hdma_video; split <;> rfl
    have hr : s.r717_pixels = q.r717_pixels := by
      show (flag_hdma_video q).r717_pixels = _
      unfold flag_hdma_video; split <;> rfl
    have R : Rel q s := (Rel.refl q).of_view (flagh_cong (Pres.refl q)) hv hr
    show t.toNat < ((set_ev { (Predict.predicted_next_xpos_time s 167).1 with
        next_m0_time := (Predict.predicted_next_xpos_time s 167).2 } 5
        (Predict.predicted_next_xpos_time s 167).2).evAt j).toNat ∨
      (j ≠ 5 ∧ (set_ev { (Predict.predicted_next_xpos_time s 167).1 with
        next_m0_time := (Predict.predicted_next_xpos_time s 167).2 } 5
        (Predict.predicted_next_xpos_time s 167).2).evAt j = q.evAt j)
    have hsz : (Predict.predicted_next_xpos_time s 167).1.ev.size = 8 := by
      rw [pred_ev, show s.ev = q.ev from congrArg FrameLaw.View.ev hv]; exact A.sz
    rcases hj with rfl | rfl
    · left
      rw [FrameLaw.evAt_set, if_pos ⟨rfl, by rw [show ({ (Predict.predicted_next_xpos_time s 167).1 with
        next_m0_time := (Predict.predicted_next_xpos_time s 167).2 } : Core).ev.size = 8 from hsz]; decide⟩]
      exact pred_after A R 167 (Or.inr rfl)
    · right
      refine ⟨by decide, ?_⟩
      rw [FrameLaw.evAt_set, if_neg (fun h => absurd h.1 (by decide))]
      show (Predict.predicted_next_xpos_time s 167).1.evAt 7 = q.evAt 7
      rw [evAt_of_ev (pred_ev s 167)]
      exact FrameLaw.evAt_of_view hv 7
  · -- mode 2
    refine Or.inr ⟨fun e => j5.2.2.2.2.2 e, ?_⟩
    let ly := if q.ev_ly - t < 16 then inc_ly q.ly else q.ly
    let r := Irqs.ms_do_m2 q ly q.stat_reg q.lyc_src
    let a := if r.2 then flag_irq r.1 2 t else r.1
    let next : UInt64 :=
      if a.stat_reg &&& 0x08 == 0 then
        if ly == 0 then 456 - 2 else if ly == 144 then 456 + 456 * 9 + 2 else 456
      else FRAME_CYCLES
    show (set_ev a 6 (t + Render.shl_ds a next)).evAt j = q.evAt j
    rw [FrameLaw.evAt_set, if_neg (fun h => j5.2.2.2.2.2 h.1.symm)]
    show (if r.2 then flag_irq r.1 2 t else r.1).evAt j = q.evAt j
    split <;> rfl
  · -- mode 0
    let r := Irqs.ms_do_m0 q q.ly q.stat_reg q.lyc_src
    let a := if r.2 then flag_irq r.1 2 t else r.1
    have hv : FrameLaw.view a = FrameLaw.view q := by
      show FrameLaw.view (if r.2 then flag_irq r.1 2 t else r.1) = _
      split <;> rfl
    have hr : a.r717_pixels = q.r717_pixels := by
      show (if r.2 then flag_irq r.1 2 t else r.1).r717_pixels = _
      split <;> rfl
    have R : Rel q a :=
      (Rel.refl q).of_view (ite_pres (flag_cong (ms0_cong (Pres.refl q) _ _ _) _ _) (ms0_cong (Pres.refl q) _ _ _))
        hv hr
    have haz : a.ev.size = 8 := by rw [show a.ev = q.ev from congrArg FrameLaw.View.ev hv]; exact A.sz
    show t.toNat < ((if a.stat_reg &&& 0x08 != 0 then
        set_ev (Predict.predicted_next_xpos_time a 166).1 7 (Predict.predicted_next_xpos_time a 166).2
      else set_ev a 7 DISABLED).evAt j).toNat ∨
      (j ≠ 7 ∧ (if a.stat_reg &&& 0x08 != 0 then
        set_ev (Predict.predicted_next_xpos_time a 166).1 7 (Predict.predicted_next_xpos_time a 166).2
      else set_ev a 7 DISABLED).evAt j = q.evAt j)
    rcases hj with rfl | rfl
    · right
      refine ⟨by decide, ?_⟩
      split
      · rw [FrameLaw.evAt_set, if_neg (fun h => absurd h.1 (by decide)), evAt_of_ev (pred_ev a 166)]
        exact FrameLaw.evAt_of_view hv 5
      · rw [FrameLaw.evAt_set, if_neg (fun h => absurd h.1 (by decide))]
        exact FrameLaw.evAt_of_view hv 5
    · left
      split
      · rw [FrameLaw.evAt_set, if_pos ⟨rfl, by rw [pred_ev, haz]; decide⟩]
        exact pred_after A R 166 (Or.inl rfl)
      · rw [FrameLaw.evAt_set, if_pos ⟨rfl, by rw [haz]; decide⟩]
        exact disabled_gt A.top

/-! ## One memory event -/

theorem ne8 : NUM_EVENTS = 8 := rfl

theorem S_eq (q : Core) : FrameLaw.S q = stepN q := rfl

/-- `At` from the loop invariant. -/
theorem at_of {c : UInt64} {B : Nat} {q : Core} {t : UInt64} (L : LI c B q) (htc : t.toNat ≤ c.toNat)
    (hn : t.toNat < q.now.toNat + stepN q) : At q t := by
  have h1 := L.soon; have h2 := L.b2; have h3 := L.lead; have h4 := L.room; have h5 := L.cyc_lo
  exact ⟨⟨L.r717, L.nowly, by omega, L.ly, L.big, by omega⟩, L.bnd, L.neg, by omega, hn, by omega, L.sz⟩

/-- What a memory event at `t` needs of its state, beyond `At`. -/
structure Loc (q : Core) (t : UInt64) : Prop extends At q t where
  ly : q.ly.toNat < 154
  lyc : q.evAt 3 = q.lyc_time
  /-- only the LYC slot needs the LY event within a line of it -/
  lyev : q.evAt 3 = t → q.ly_time.toNat ≤ t.toNat + 456 * stepN q

/-- **A memory event looks forward**: each slot ends after `t` or unchanged, and the event's own
slot after `t`. -/
theorem evs_loc (q : Core) (idx : Nat) (t : UInt64) (K : Loc q t) (hi : idx < 8) (he : q.evAt idx = t)
    (htl : t.toNat < q.ly_time.toNat) :
    (∀ i < 8, t.toNat < ((mem_event q idx t).evAt i).toNat ∨ (mem_event q idx t).evAt i = q.evAt i) ∧
      t.toNat < ((mem_event q idx t).evAt idx).toNat ∧
      (mem_event q idx t).evAt 3 = (mem_event q idx t).lyc_time ∧ (mem_event q idx t).ev.size = 8 := by
  have A := K.toAt
  have ht := A.top
  have E := FrameLaw.mem_event_eff q idx t hi A.sz he K.lyc K.ly (by omega) htl
    (fun h3 => by subst h3; have hl := K.lyev he; rw [S_eq]; omega)
  have M := mem57 A idx hi
  have hself : t.toNat < ((mem_event q idx t).evAt idx).toNat := by
    by_cases h5 : idx = 5
    · rcases M idx (Or.inl h5) with x | x
      · exact x
      · exact absurd rfl x.1
    · by_cases h7 : idx = 7
      · rcases M idx (Or.inr h7) with x | x
        · exact x
        · exact absurd rfl x.1
      · exact E.self h5 h7
  refine ⟨fun i _ => ?_, hself, E.lyc, E.size.trans A.sz⟩
  by_cases h57 : i = 5 ∨ i = 7
  · rcases M i h57 with x | x
    · exact Or.inl x
    · exact Or.inr x.2
  · by_cases hii : i = idx
    · rw [hii]; exact Or.inl hself
    · exact Or.inr (E.other i hii (fun e => h57 (Or.inl e)) (fun e => h57 (Or.inr e)))

/-- A memory event at another slot leaves the LYC slot alone. -/
theorem loc_slot3 (q : Core) (idx : Nat) (t : UInt64) (K : Loc q t) (hi : idx < 8) (he : q.evAt idx = t)
    (htl : t.toNat < q.ly_time.toNat) (h3 : idx ≠ 3) : (mem_event q idx t).evAt 3 = q.evAt 3 := by
  have A := K.toAt
  have ht := A.top
  have E := FrameLaw.mem_event_eff q idx t hi A.sz he K.lyc K.ly (by omega) htl
    (fun e => absurd e h3)
  exact E.other 3 (Ne.symm h3) (by decide) (by decide)

/-- `evs_loc` under the loop invariant. -/
theorem evs_strong {c : UInt64} {B : Nat} (q : Core) (idx : Nat) (t : UInt64) (L : LI c B q)
    (hi : idx < NUM_EVENTS) (he : q.evAt idx = t) (htc : t.toNat ≤ c.toNat) (htl : t.toNat < q.ly_time.toNat)
    (hn : t.toNat < q.now.toNat + stepN q) :
    (∀ i < NUM_EVENTS, t.toNat < ((mem_event q idx t).evAt i).toNat ∨ (mem_event q idx t).evAt i = q.evAt i) ∧
      t.toNat < ((mem_event q idx t).evAt idx).toNat ∧
      (mem_event q idx t).evAt 3 = (mem_event q idx t).lyc_time ∧ (mem_event q idx t).ev.size = 8 := by
  rw [ne8] at hi ⊢
  exact evs_loc q idx t ⟨at_of L htc hn, L.ly, L.lyc, fun h => h ▸ L.lyev⟩ hi he htl

/-- **`EvsStep`** (the first event-loop hypothesis of `good_afterDot`), for every target and bound. -/
theorem evs_step (c : UInt64) (B : Nat) : GoodPpu.EvsStep c B := by
  intro q idx t L hi he htc htl _ _ hn
  obtain ⟨a, _, b, d⟩ := evs_strong q idx t L hi he htc htl hn
  refine ⟨a, b, d, fun h3 => ?_⟩
  rw [ne8] at hi
  exact loc_slot3 q idx t ⟨at_of L htc hn, L.ly, L.lyc, fun h => h ▸ L.lyev⟩ hi he htl h3

/-! ## The loop ends -/

theorem evmin_ge (q : Core) (m : Nat) (h1 : m ≤ q.ev_ly.toNat) (h2 : ∀ i < 8, m ≤ (q.evAt i).toNat) :
    m ≤ (evmin q).toNat := by
  rcases (go_le q NUM_EVENTS 0 q.ev_ly).2.2 with e | ⟨j, _, hj, e⟩
  · unfold evmin; rw [e]; exact h1
  · have hj' : j < 8 := by rw [ne8] at hj; omega
    unfold evmin; rw [e]; exact h2 j hj'

theorem lyStep_ev (q : Core) (j : Nat) : (FrameLaw.lyStep q).evAt j = q.evAt j := by
  have hv := FrameLaw.render_view q q.ev_ly
  unfold FrameLaw.lyStep
  generalize Render.update q q.ev_ly = r at hv ⊢
  exact (show ({ Lycnt.ly_event r with ev_ly := (Lycnt.ly_event r).ly_time } : Core).evAt j = r.evAt j
    from rfl).trans (FrameLaw.evAt_of_view hv j)

theorem lyStep_lt (q : Core) (h : q.ly_time.toNat < 2 ^ 62) :
    (FrameLaw.lyStep q).ly_time.toNat = q.ly_time.toNat + 456 * stepN q := by
  have hv := FrameLaw.render_view q q.ev_ly
  unfold FrameLaw.lyStep
  generalize Render.update q q.ev_ly = r at hv ⊢
  have e1 : r.ly_time = q.ly_time := (FrameLaw.Same.of_view hv).ly_time
  have e2 : r.ds = q.ds := (FrameLaw.Same.of_view hv).ds
  show (r.ly_time + Lycnt.line_time r).toNat = _
  rw [e1, UInt64.toNat_add]
  unfold Lycnt.line_time stepN
  rw [e2]
  cases q.ds
  · simp only [Bool.false_eq_true, if_false]; show (_ + 456) % _ = _; omega
  · simp only [if_true]; show (_ + 912) % _ = _; omega

/-- The measure: events due at the lower bound `lo`, and the clock units from `lo` to `c`. -/
theorem ends_go {c : UInt64} {B : Nat} (ms : MemStep c B) :
    ∀ (n : Nat) (q : Core) (lo : Nat), LI c B q → lo ≤ q.ly_time.toNat → (∀ i < 8, lo ≤ (q.evAt i).toNat) →
      10 * (c.toNat + 1 - lo) + FrameLaw.cnt q lo < n → c.toNat < (evmin (update_loop n q c)).toNat := by
  intro n
  induction n with
  | zero => intro q lo _ _ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro q lo L hly hlo hm
    obtain ⟨hidx, hev, hmin⟩ := FrameLaw.next_mem_spec q
    have hro := L.room
    have hevly := L.evly
    have hsoon := L.soon; have hb2 := L.b2
    by_cases hf : q.ev_ly ≤ (next_mem_event q).1
    · have hf' := UInt64.le_iff_toNat_le.mp hf
      by_cases hct : c < q.ev_ly
      · rw [FrameLaw.loop_stop n q c (by rw [if_pos hf]; exact hct)]
        have hc' := UInt64.lt_iff_toNat_lt.mp hct
        exact evmin_ge q _ hc' (fun i hi => by have := hmin i hi; omega)
      · rw [FrameLaw.loop_ly n q c hf hct]
        have hc' : q.ev_ly.toNat ≤ c.toNat := by
          have := mt UInt64.lt_iff_toNat_lt.mpr hct; omega
        have L' : LI c B (FrameLaw.lyStep q) := by
          have := loop_inv c B ms 1 q L
          rwa [FrameLaw.loop_ly 0 q c hf hct] at this
        rw [hevly] at hf' hc'
        have hlt := lyStep_lt q (by omega)
        have hss := stepN_cases q
        refine ih _ q.ly_time.toNat L' (by omega) (fun i hi => by rw [lyStep_ev]; have := hmin i hi; omega) ?_
        have hc : FrameLaw.cnt (FrameLaw.lyStep q) q.ly_time.toNat + 1 ≤ FrameLaw.cnt q q.ly_time.toNat := by
          unfold FrameLaw.cnt
          rw [lyStep_ev q 0, lyStep_ev q 1, lyStep_ev q 2, lyStep_ev q 3, lyStep_ev q 4, lyStep_ev q 5,
            lyStep_ev q 6, lyStep_ev q 7, if_neg (by omega), if_pos rfl]
          omega
        have h9 := FrameLaw.cnt_le (FrameLaw.lyStep q) q.ly_time.toNat
        by_cases e : q.ly_time.toNat = lo
        · rw [e] at hc ⊢; omega
        · omega
    · have hf' : (next_mem_event q).1.toNat < q.ev_ly.toNat := by
        have := mt UInt64.le_iff_toNat_le.mpr hf; omega
      by_cases hct : c < (next_mem_event q).1
      · rw [FrameLaw.loop_stop n q c (by rw [if_neg hf]; exact hct)]
        have hc' := UInt64.lt_iff_toNat_lt.mp hct
        exact evmin_ge q _ (by omega) (fun i hi => by have := hmin i hi; omega)
      · rw [FrameLaw.loop_mem n q c hf hct]
        have hc' : (next_mem_event q).1.toNat ≤ c.toNat := by
          have := mt UInt64.lt_iff_toNat_lt.mpr hct; omega
        have L' : LI c B (mem_event (Render.update q (next_mem_event q).1) (next_mem_event q).2
            (next_mem_event q).1) := by
          have := loop_inv c B ms 1 q L
          rwa [FrameLaw.loop_mem 0 q c hf hct] at this
        generalize (next_mem_event q).1 = t at hev hmin hf' hc' L' ⊢
        generalize (next_mem_event q).2 = idx at hidx hev L' ⊢
        rw [hevly] at hf'
        have hnt : q.now.toNat ≤ t.toNat := by rw [← hev]; exact L.evs _ (by rw [ne8]; exact hidx)
        obtain ⟨Lr, hk, hn1, hn2, _⟩ := li_update L t hnt (by omega) hc'
          (fun i hi => hmin i (by rw [ne8] at hi; exact hi))
        obtain ⟨_, e2, _, e4, e5, _, _, _⟩ := kept_fields hk
        have hs : stepN (Render.update q t) = stepN q := by unfold stepN; rw [e5]
        have S := evs_strong (Render.update q t) idx t Lr (by rw [ne8]; exact hidx)
          (by rw [evAt_of_ev e4]; exact hev) hc' (by rw [e2]; exact hf') (by rw [hs]; exact hn2)
        have hly' : (mem_event (Render.update q t) idx t).ly_time = q.ly_time := by
          rw [← e2]; exact congrArg Ctl.ly_time (mem_event_ctl _ idx t hidx)
        generalize mem_event (Render.update q t) idx t = q' at S L' hly' ⊢
        have hall : ∀ i < 8, t.toNat < (q'.evAt i).toNat ∨ q'.evAt i = q.evAt i := fun i hi => by
          rcases S.1 i (by rw [ne8]; exact hi) with x | x
          · exact Or.inl x
          · exact Or.inr (x.trans (evAt_of_ev e4 i))
        have hlt : lo ≤ t.toNat := by have := hlo idx hidx; rw [hev] at this; exact this
        refine ih q' t.toNat L' (by rw [hly']; omega) (fun i hi => ?_) ?_
        · rcases hall i hi with x | x
          · omega
          · rw [x]; exact hmin i hi
        · have I : ∀ i < 8, (if (q'.evAt i).toNat = t.toNat then 1 else 0) ≤
              (if (q.evAt i).toNat = t.toNat then 1 else (0 : Nat)) := fun i hi =>
            FrameLaw.indicator_le _ _ _ (fun e => by
              rcases hall i hi with x | x
              · omega
              · rw [← x]; exact e)
          have J : (if (q'.evAt idx).toNat = t.toNat then 1 else 0) + 1 ≤
              (if (q.evAt idx).toNat = t.toNat then 1 else (0 : Nat)) :=
            FrameLaw.indicator_lt _ _ _ (by have := S.2.1; omega) (by rw [hev])
          have hc : FrameLaw.cnt q' t.toNat + 1 ≤ FrameLaw.cnt q t.toNat := by
            unfold FrameLaw.cnt
            rw [hly']
            have I0 := I 0 (by decide); have I1 := I 1 (by decide); have I2 := I 2 (by decide)
            have I3 := I 3 (by decide); have I4 := I 4 (by decide); have I5 := I 5 (by decide)
            have I6 := I 6 (by decide); have I7 := I 7 (by decide)
            have hcases : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 := by
              comega
            rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          have h9 := FrameLaw.cnt_le q' t.toNat
          by_cases e : t.toNat = lo
          · rw [e] at hc ⊢; omega
          · omega

/-- **The event loop ends** (the second event-loop hypothesis of `good_afterDot`): from any state
with the loop invariant `LI c B`, all events up to `c` are run within the fuel. -/
theorem loop_ends {c : UInt64} {B : Nat} (q : Core) (L : LI c B q) :
    c.toNat < (evmin (update_loop 10000 q c)).toNat :=
  ends_go (GoodPpu.memStep_of c B (evs_step c B)) 10000 q q.now.toNat L L.nowly
    (fun i hi => L.evs i (by rw [ne8]; exact hi))
    (by have := L.lead; have := FrameLaw.cnt_le q q.now.toNat; omega)

open Ratboy.Quick.Behind in
/-- **A dot keeps `Good`**, with the event-loop hypotheses discharged. -/
theorem good_afterDot' (u : Unit) (g : GoodPpu.Good u) (room' : u.ppu.cc.toNat + 2 < ROOM) :
    GoodPpu.Good (afterDot u) ∧ ((u.ppu.lcdc &&& 0x80 == 0) = false → Settled (afterDot u).ppu.toCore) := by
  refine GoodPpu.good_afterDot u g room' (fun _ => evs_step _ _) (fun l _ => ?_)
  obtain ⟨U, C⟩ := g
  have hR : ROOM ≤ 2 ^ 60 := Nat.le_refl _
  have Cc := C (by omega)
  exact loop_ends _ (li_dotIn u.ppu.toCore U.r717 U.bnd U.ly (U.evly l) (Cc.tm l) (by omega)).1

end Ratboy.Ppu.LoopEnds

namespace Ratboy.Ppu.GoodPpu
open Ratboy.Gb Ratboy.Ppu Ratboy.Ppu.CatchUp Ratboy.Ppu.GoodDot Ratboy.Quick.Behind

/-- `irq_lines` changes only the interrupt fields: `Good` before it, from `Good` after it. -/
theorem good_of_irq_lines (w : Unit) (g : Good (DmaPpu.irq_lines w).1) (hi : GoodIrq.IrqOk w.ppu.toCore) :
    Good w := by
  obtain ⟨U, C⟩ := g
  exact ⟨⟨U.r717, U.pend, U.ly, U.evly, Refreshed.of_eq U.refreshed rfl rfl rfl,
      U.bnd.congr rfl rfl rfl rfl rfl rfl rfl, hi⟩,
    fun r => let k := C r; ⟨fun l => (k.tm l).congr rfl rfl rfl rfl rfl rfl rfl,
      M1Near.congr k.m1 rfl rfl rfl, PipeOk.congr k.pipe rfl rfl rfl rfl, k.dsc, Fal.congr k.fal rfl rfl rfl rfl⟩⟩

/-- **A dot keeps `Good`** (without taking the interrupt lines). -/
theorem good_dot (u : Unit) (g : Good u) (room : u.ppu.cc.toNat + 2 < ROOM) : Good (DmaPpu.dot u) := by
  have hi : GoodIrq.IrqOk (DmaPpu.dot u).ppu.toCore := by
    show GoodIrq.IrqOk (Ppu.dot u.ppu u.video).1.toCore
    rw [dot_toCore]; exact GoodIrq.ik_dot_core g.1.irq u.video
  exact good_of_irq_lines _ (LoopEnds.good_afterDot' u g room).1 hi

end Ratboy.Ppu.GoodPpu
