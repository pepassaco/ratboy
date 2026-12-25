/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.CatchUp
import RatboyModel.Ppu.EvLcd
/-! # `catch_up n` is `n` dots, with quick's hypothesis

Quick (`dots_to_event`) lets `catch_up` run while the first `n - 1` dots are before every event of
`ev[0..8]`; LY events (`ev_ly`) may fall anywhere, and the last dot may hit anything.

The model runs `Render.update` up to each event time before the event (`update_loop`), so the only
fact needed about the dots' extra renderer calls is that the renderer splits (`render_split`, from
`runs_split`): after `k` dots the core is `Render.update q a_k`, where `q` is the start state with
the LY events up to the clock `a_k` run. No separate commutation of `ly_event` with the renderer is
needed. `cc` and `ev_next` are read by nothing under the events (`Ev*.lean`, `setE`). -/

namespace Ratboy.Ppu.CatchUp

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
open Ratboy.Ppu Ratboy.Ppu.Ppu Ratboy.Ppu.Render

/-! ## The renderer splits -/

/-- The budget `Render.update s t` adds. -/
def budget (s : Core) (t : UInt64) : Nat := (t - s.now).toNat / stepN s

/-- The per-state run of `Render.update s t` stops within `run`'s fuel and in range. -/
def RunOk (s : Core) (t : UInt64) : Prop :=
  ∃ N r, N ≤ 100000 ∧ Runs (-(2 ^ 61)) (budget s t)
    (A s.cc (if (A s.cc s.fb_line (budget s t) s).cycles ≥ 0 then s.ly else s.fb_line) (budget s t) s) N r

/-- The fast paths agree with the per-state machine in the run of `Render.update s t`. -/
def FastUpd (s : Core) (t : UInt64) : Prop := FastRun (runIn s t)

/-- What a renderer call needs: the clock is behind `t`, and not by much. -/
structure Near (s : Core) (t : UInt64) : Prop where
  pixels : s.r717_pixels = false
  le : s.now.toNat ≤ t.toNat
  close : t.toNat - s.now.toNat < 2 ^ 31

theorem sub_now {s : Core} {t : UInt64} (h : s.now.toNat ≤ t.toNat) :
    (t - s.now).toNat = t.toNat - s.now.toNat :=
  UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h)

theorem budget_lt {s : Core} {t : UInt64} (h : Near s t) : budget s t < 2 ^ 31 := by
  unfold budget
  rw [sub_now h.le]
  have := h.close
  exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) this

theorem upd_form (s : Core) (t : UInt64) (h : Near s t) :
    Render.update s t = (if (A s.cc s.fb_line (budget s t) s).cycles ≥ 0
      then Render.run (A s.cc s.ly (budget s t) s) else A s.cc s.fb_line (budget s t) s)
    ∧ runIn s t = A s.cc s.ly (budget s t) s := by
  refine update_eq s t (budget s t) ?_ rfl
  have := h.close
  rw [sub_now h.le]; omega_c

/-- `Render.update` is the per-state run, given the fast paths. -/
theorem upd_runs (s : Core) (t : UInt64) (h : Near s t) (R : RunOk s t) (F : FastUpd s t) :
    ∃ N r, N ≤ 100000 ∧ Runs (-(2 ^ 61)) (budget s t)
      (A s.cc (if (A s.cc s.fb_line (budget s t) s).cycles ≥ 0 then s.ly else s.fb_line)
        (budget s t) s) N r ∧ Render.update s t = r := by
  obtain ⟨N, r, hN, hr⟩ := R
  have u := upd_form s t h
  unfold FastUpd at F
  rw [u.2] at F
  exact ⟨N, r, hN, hr, update_runs u.1 hr h.pixels F (Nat.le_refl _) hN⟩

/-- **The renderer splits**: updating to `a` and then to `t` is updating to `t`. -/
theorem render_split (s : Core) (a t : UInt64) (h : Near s t) (ha : s.now.toNat ≤ a.toNat)
    (hat : a.toNat ≤ t.toNat) (R : RunOk s t) (Fa : FastUpd s a) (Ft : FastUpd s t)
    (Fat : FastUpd (Render.update s a) t) :
    Render.update (Render.update s a) t = Render.update s t := by
  have hs := stepN_cases s
  have hna : Near s a := ⟨h.pixels, ha, by have := h.close; omega_c⟩
  have hb2 := budget_lt h
  have hb12 : budget s a ≤ budget s t := by
    unfold budget
    rw [sub_now ha, sub_now h.le]
    exact Nat.div_le_div_right (by omega_c)
  obtain ⟨N, r2, hN, hr2, e2⟩ := upd_runs s t h R Ft
  -- abbreviations
  generalize hc1 : budget s a = c1 at hb12
  generalize hc2 : budget s t = c2 at hb12 hb2 hr2
  obtain ⟨d, hd⟩ : ∃ d, c2 = c1 + d := ⟨c2 - c1, by omega_c⟩
  have hAA : ∀ y y1 : UInt8, A s.cc y c2 s = A s.cc y d (A s.cc y1 c1 s) := by
    intro y y1
    rw [A_A _ _ _ _ _ _ _ (by omega_c), hd]
  have e := hr2
  rw [hAA _ (if (A s.cc s.fb_line c1 s).cycles ≥ 0 then s.ly else s.fb_line)] at e
  obtain ⟨r1, m1, m2, hm1, h1, hm2, h2⟩ := runs_split e _ _ d _ rfl (by omega_c)
    (show (A s.cc _ c1 s).r717_pixels = false from h.pixels) (by omega_c) (by omega_c) (by omega_c)
  have ed : c2 - d = c1 := by omega_c
  rw [ed] at h1
  -- the first update
  have u1 := upd_form s a hna
  rw [hc1] at u1
  have F1 : FastRun (A s.cc s.ly c1 s) := by
    have := Fa; unfold FastUpd at this; rwa [u1.2] at this
  have e1 : Render.update s a = r1 :=
    update_runs u1.1 h1 h.pixels F1 (show m1 ≤ N by exact hm1) hN
  rw [e1] at Fat ⊢
  have kp := h1.keeps (show (A s.cc _ c1 s).r717_pixels = false from h.pixels)
  have hv := congrArg Kept.view kp.1
  have vcc : r1.cc = s.cc := congrArg LcdView.cc hv
  have vds : r1.ds = s.ds := congrArg LcdView.ds hv
  have vly : r1.ly = s.ly := congrArg LcdView.ly hv
  have vr : r1.r717_pixels = false := (congrArg LcdView.r717_pixels hv).trans h.pixels
  have vfb : r1.fb_line = (if (A s.cc s.fb_line c1 s).cycles ≥ 0 then s.ly else s.fb_line) := kp.2.2
  have hst : stepN r1 = stepN s := by unfold stepN; rw [vds]
  have vnow : r1.now.toNat = s.now.toNat + stepN s * c1 := by
    have e0 : r1.now = s.now + shl_ds s c1.toUInt64 := kp.2.1
    have hc : stepN s * c1 ≤ a.toNat - s.now.toNat := by
      rw [← hc1]; unfold budget; rw [sub_now ha]; exact Nat.mul_div_le _ _
    have ec : c1.toUInt64.toNat = c1 := by
      simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by omega_c)
    have := a.toNat_lt
    rw [e0]
    unfold shl_ds stepN at *
    cases hds : s.ds <;> simp only [hds, Bool.false_eq_true, if_false, if_true, UInt64.toNat_add, ec] at hc ⊢ <;>
      omega_c
  have hnow : r1.now.toNat ≤ t.toNat ∧ (t - r1.now).toNat = t.toNat - s.now.toNat - stepN s * c1 := by
    have hc : stepN s * c1 ≤ a.toNat - s.now.toNat := by
      rw [← hc1]; unfold budget; rw [sub_now ha]; exact Nat.mul_div_le _ _
    have hle : r1.now.toNat ≤ t.toNat := by omega_c
    refine ⟨hle, ?_⟩
    rw [sub_now hle, vnow]; omega_c
  have hbr : budget r1 t = d := by
    unfold budget
    rw [hst, hnow.2]
    have : budget s t = c2 := hc2
    unfold budget at this
    rw [sub_now h.le] at this
    rw [Nat.sub_mul_div, this, hd, Nat.add_sub_cancel_left]
  have hn1 : Near r1 t := ⟨vr, hnow.1, by rw [← sub_now hnow.1, hnow.2]; have := h.close; omega_c⟩
  have u2 := upd_form r1 t hn1
  rw [hbr, vcc, vly, vfb] at u2
  have F2 : FastRun (A s.cc s.ly d r1) := by
    have := Fat; unfold FastUpd at this; rwa [u2.2] at this
  rw [u2.1, e2]
  by_cases hq : (A s.cc s.fb_line c1 s).cycles ≥ 0
  case pos =>
    have hq2 : (A s.cc s.fb_line c2 s).cycles ≥ 0 := by
      have hst := hr2.start (by omega_c)
      rw [hAA _ s.ly] at hst
      have := cycles_of_A _ _ d _ (by omega_c) hst.1 hst.2
      have e3 : (A s.cc s.ly c1 s).cycles = (A s.cc s.fb_line c1 s).cycles := rfl
      rw [e3] at this
      have h0 := (ge0 _).mp hq
      have e4 : (A s.cc s.fb_line c2 s).cycles = (A s.cc s.ly d (A s.cc s.ly c1 s)).cycles := by
        rw [← hAA]; rfl
      change _ = (A s.cc s.ly d (A s.cc s.ly c1 s)).cycles.toInt - (d : Int) at this
      exact (ge0 _).mpr (by rw [e4]; omega_c)
    rw [if_pos hq2] at h2
    simp only [if_pos hq]
    by_cases hc : (A s.cc s.ly d r1).cycles ≥ 0
    · rw [if_pos hc]; exact run_eq h2 vr F2 (by omega_c)
    · rw [if_neg hc]
      have hlt : (A s.cc s.ly d r1).cycles.toInt < 0 := by
        have := mt (ge0 _).mpr hc; omega_c
      have := h2.sloop.1
      rwa [sloop_halted _ _ hlt] at this
  case neg =>
    simp only [if_neg hq]
    have hlt : (A s.cc s.fb_line c1 s).cycles.toInt < 0 := by
      have := mt (ge0 _).mpr hq; omega_c
    have er : A s.cc s.fb_line c1 s = r1 := by
      have := h1.sloop.1
      rw [if_neg hq] at this
      rwa [sloop_halted _ _ hlt] at this
    have eA : ∀ y : UInt8, A s.cc y d r1 = A s.cc y c2 s := by
      intro y; rw [hAA y s.fb_line, er]
    simp only [eA]
    by_cases hc : (A s.cc s.fb_line c2 s).cycles ≥ 0
    · rw [if_pos hc] at hr2 ⊢
      have F3 : FastRun (A s.cc s.ly c2 s) := by rw [← eA]; exact F2
      exact run_eq hr2 h.pixels F3 (by omega_c)
    · rw [if_neg hc] at hr2 ⊢
      have hlt2 : (A s.cc s.fb_line c2 s).cycles.toInt < 0 := by
        have := mt (ge0 _).mpr hc; omega_c
      have := hr2.sloop.1
      rwa [sloop_halted _ _ hlt2] at this

/-! ## The events -/

attribute [local irreducible] Render.update

/-- The earliest event: `refresh_ev_next`'s value. -/
def evmin (q : Core) : UInt64 := refresh_ev_next_go q NUM_EVENTS 0 q.ev_ly

theorem go_le (q : Core) : ∀ (n i : Nat) (m : UInt64),
    (refresh_ev_next_go q n i m).toNat ≤ m.toNat ∧
    (∀ j, i ≤ j → j < i + n → (refresh_ev_next_go q n i m).toNat ≤ (q.evAt j).toNat) ∧
    (refresh_ev_next_go q n i m = m ∨ ∃ j, i ≤ j ∧ j < i + n ∧ refresh_ev_next_go q n i m = q.evAt j) := by
  intro n
  induction n with
  | zero => intro i m; exact ⟨Nat.le_refl _, fun j h1 h2 => by omega_c, Or.inl rfl⟩
  | succ n ih =>
    intro i m
    simp only [refresh_ev_next_go]
    have I := ih (i + 1) (if q.evAt i < m then q.evAt i else m)
    have hm : (if q.evAt i < m then q.evAt i else m).toNat ≤ m.toNat ∧
        (if q.evAt i < m then q.evAt i else m).toNat ≤ (q.evAt i).toNat := by
      split
      · rename_i h; have := UInt64.lt_iff_toNat_lt.mp h; omega_c
      · rename_i h; have := mt UInt64.lt_iff_toNat_lt.mpr h; omega_c
    refine ⟨by omega_c, ?_, ?_⟩
    · intro j h1 h2
      by_cases hj : j = i
      · subst hj; omega_c
      · exact I.2.1 j (by omega_c) (by omega_c)
    · rcases I.2.2 with h | ⟨j, h1, h2, h3⟩
      · rw [h]
        split
        · exact Or.inr ⟨i, by omega_c, by omega_c, rfl⟩
        · exact Or.inl rfl
      · exact Or.inr ⟨j, by omega_c, by omega_c, h3⟩

theorem nme_le (q : Core) : ∀ (n i : Nat) (best : UInt64) (x : Nat),
    (Lcd.next_mem_event_go q n i best x).1.toNat ≤ best.toNat ∧
    (∀ j, i ≤ j → j < i + n → (Lcd.next_mem_event_go q n i best x).1.toNat ≤ (q.evAt j).toNat) ∧
    ((Lcd.next_mem_event_go q n i best x).1 = best ∨
      ∃ j, i ≤ j ∧ j < i + n ∧ (Lcd.next_mem_event_go q n i best x).1 = q.evAt j) := by
  intro n
  induction n with
  | zero => intro i b x; exact ⟨Nat.le_refl _, fun j h1 h2 => by omega_c, Or.inl rfl⟩
  | succ n ih =>
    intro i b x
    simp only [Lcd.next_mem_event_go]
    split
    · rename_i h
      have h' := UInt64.le_iff_toNat_le.mp h
      have I := ih (i + 1) (q.evAt i) i
      refine ⟨by omega_c, ?_, ?_⟩
      · intro j h1 h2
        by_cases hj : j = i
        · subst hj; exact I.1
        · exact I.2.1 j (by omega_c) (by omega_c)
      · rcases I.2.2 with g | ⟨j, h1, h2, h3⟩
        · exact Or.inr ⟨i, by omega_c, by omega_c, g⟩
        · exact Or.inr ⟨j, by omega_c, by omega_c, h3⟩
    · rename_i h
      have h' := mt UInt64.le_iff_toNat_le.mpr h
      have I := ih (i + 1) b x
      refine ⟨I.1, ?_, ?_⟩
      · intro j h1 h2
        by_cases hj : j = i
        · subst hj; omega_c
        · exact I.2.1 j (by omega_c) (by omega_c)
      · rcases I.2.2 with g | ⟨j, h1, h2, h3⟩
        · exact Or.inl g
        · exact Or.inr ⟨j, by omega_c, by omega_c, h3⟩

/-- `update_loop`'s `t`. -/
theorem loop_time (q : Core) :
    (if q.ev_ly ≤ (Lcd.next_mem_event q).1 then q.ev_ly else (Lcd.next_mem_event q).1) = evmin q := by
  have M := nme_le q NUM_EVENTS 0 DISABLED 0
  have E := go_le q NUM_EVENTS 0 q.ev_ly
  have hd : DISABLED.toNat = 2 ^ 64 - 1 := rfl
  have hly := q.ev_ly.toNat_lt
  change (Lcd.next_mem_event q).1.toNat ≤ DISABLED.toNat ∧
    (∀ j, 0 ≤ j → j < 0 + NUM_EVENTS → (Lcd.next_mem_event q).1.toNat ≤ (q.evAt j).toNat) ∧
    ((Lcd.next_mem_event q).1 = DISABLED ∨ ∃ j, 0 ≤ j ∧ j < 0 + NUM_EVENTS ∧
      (Lcd.next_mem_event q).1 = q.evAt j) at M
  change (evmin q).toNat ≤ q.ev_ly.toNat ∧
    (∀ j, 0 ≤ j → j < 0 + NUM_EVENTS → (evmin q).toNat ≤ (q.evAt j).toNat) ∧
    (evmin q = q.ev_ly ∨ ∃ j, 0 ≤ j ∧ j < 0 + NUM_EVENTS ∧ evmin q = q.evAt j) at E
  apply UInt64.toNat_inj.mp
  split
  · rename_i h
    have h' := UInt64.le_iff_toNat_le.mp h
    rcases E.2.2 with g | ⟨j, h1, h2, g⟩
    · rw [g]
    · have := M.2.1 j h1 h2
      rw [g] at E ⊢
      omega_c
  · rename_i h
    have h' := mt UInt64.le_iff_toNat_le.mpr h
    rcases M.2.2 with g | ⟨j, h1, h2, g⟩
    · rw [g, hd] at h'; omega_c
    · have a := E.2.1 j h1 h2
      rw [← g] at a
      rcases E.2.2 with k | ⟨i, i1, i2, k⟩
      · rw [k] at a; omega_c
      · have := M.2.1 i i1 i2
        rw [← k] at this
        omega_c

/-- The event `update_loop` runs from `q`, applied to the rendered state. -/
def ev1 (q x : Core) : Core :=
  if q.ev_ly ≤ (Lcd.next_mem_event q).1 then
    { Lycnt.ly_event x with ev_ly := (Lycnt.ly_event x).ly_time }
  else Lcd.mem_event x (Lcd.next_mem_event q).2 (evmin q)

theorem loop_succ (f : Nat) (q : Core) (c : UInt64) : Lcd.update_loop (f + 1) q c =
    if c < evmin q then q else Lcd.update_loop f (ev1 q (Render.update q (evmin q))) c := by
  rw [← loop_time q]
  unfold ev1
  rw [← loop_time q]
  simp only [Lcd.update_loop, decide_eq_true_eq]

/-- The same events and the same rendered state give the same loop. -/
theorem loop_congr (f : Nat) (w q : Core) (c : UInt64) (hev : w.ev = q.ev) (hly : w.ev_ly = q.ev_ly)
    (hc : ¬ c < evmin q) (hr : Render.update w (evmin q) = Render.update q (evmin q)) :
    Lcd.update_loop (f + 1) w c = Lcd.update_loop (f + 1) q c := by
  have hat : ∀ i, w.evAt i = q.evAt i := by intro i; unfold Core.evAt; rw [hev]
  have h1 : ∀ n i m, refresh_ev_next_go w n i m = refresh_ev_next_go q n i m := by
    intro n
    induction n with
    | zero => intro _ _; rfl
    | succ n ih => intro i m; simp only [refresh_ev_next_go, hat, ih]
  have h2 : ∀ n i b x, Lcd.next_mem_event_go w n i b x = Lcd.next_mem_event_go q n i b x := by
    intro n
    induction n with
    | zero => intro _ _ _; rfl
    | succ n ih => intro i b x; simp only [Lcd.next_mem_event_go, hat, ih]
  have hm : evmin w = evmin q := by unfold evmin; rw [h1, hly]
  have hn : Lcd.next_mem_event w = Lcd.next_mem_event q := h2 _ _ _ _
  have he : ∀ x, ev1 w x = ev1 q x := by intro x; unfold ev1; rw [hn, hly, hm]
  rw [loop_succ, loop_succ, hm, if_neg hc, if_neg hc, hr, he]

/-! ## `cc` and `ev_next` are not read -/

theorem evmin_setE (b : UInt64 × UInt64) (q : Core) : evmin (setE b q) = evmin q := by
  have h : ∀ n i m, refresh_ev_next_go (setE b q) n i m = refresh_ev_next_go q n i m := by
    intro n
    induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro i m
      simp only [refresh_ev_next_go]
      rw [show (setE b q).evAt i = q.evAt i from rfl, ih]
  exact h _ _ _

theorem ev1_setE (b : UInt64 × UInt64) (q x : Core) : ev1 (setE b q) (setE b x) = setE b (ev1 q x) := by
  unfold ev1
  rw [evmin_setE, Lcd.next_mem_event_evn, show (setE b q).ev_ly = q.ev_ly from rfl]
  split
  · rw [Lycnt.ly_event_evn]; rfl
  · rw [Lcd.mem_event_evn]

theorem loop_setE (b : UInt64 × UInt64) (c : UInt64) : ∀ (f : Nat) (q : Core),
    Lcd.update_loop f (setE b q) c = setE b (Lcd.update_loop f q c) := by
  intro f
  induction f with
  | zero => intro q; rfl
  | succ f ih =>
    intro q
    rw [loop_succ, loop_succ, evmin_setE, Render.update_evn, ev1_setE, ih]
    split <;> rfl

attribute [local irreducible] evmin refresh_ev_next_go

/-! ## The LY events -/

/-- One LY event, with the renderer run up to it. -/
def lyStep (q : Core) : Core :=
  { Lycnt.ly_event (Render.update q q.ev_ly) with
    ev_ly := (Lycnt.ly_event (Render.update q q.ev_ly)).ly_time }

/-- `k` LY events. -/
def lyN : Nat → Core → Core
  | 0, p => p
  | k + 1, p => lyStep (lyN k p)

/-- The fields a chain of LY events leaves alone. -/
structure Same (p q : Core) : Prop where
  ev : q.ev = p.ev
  lcdc : q.lcdc = p.lcdc
  ds : q.ds = p.ds
  ev_next : q.ev_next = p.ev_next
  pixels : q.r717_pixels = p.r717_pixels
  hblank : q.hblank_edge = p.hblank_edge
  vblank : q.vblank_edge = p.vblank_edge
  pend : p.r717_pixels = false → q.pend_n = p.pend_n
  cc : q.cc = p.cc

theorem Same.refl (p : Core) : Same p p := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩

theorem Same.trans {p q r : Core} (a : Same p q) (b : Same q r) : Same p r :=
  ⟨b.ev.trans a.ev, b.lcdc.trans a.lcdc, b.ds.trans a.ds, b.ev_next.trans a.ev_next,
   b.pixels.trans a.pixels, b.hblank.trans a.hblank, b.vblank.trans a.vblank,
   fun h => (b.pend (a.pixels.trans h)).trans (a.pend h), b.cc.trans a.cc⟩

theorem Same.update (q : Core) (t : UInt64) : Same q (Render.update q t) := by
  have v := update_lcdView q t
  exact ⟨congrArg LcdView.ev v, congrArg LcdView.lcdc v, congrArg LcdView.ds v,
    congrArg LcdView.ev_next v, congrArg LcdView.r717_pixels v, congrArg LcdView.hblank_edge v,
    congrArg LcdView.vblank_edge v, fun h => (update_pend q t h).1, congrArg LcdView.cc v⟩

theorem Same.lyStep (q : Core) : Same q (lyStep q) :=
  (Same.update q q.ev_ly).trans
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩

theorem Same.lyN (p : Core) (k : Nat) : Same p (lyN k p) := by
  induction k with
  | zero => exact .refl p
  | succ k ih => exact ih.trans (.lyStep _)

theorem lyN_ev_ly (p : Core) (hsync : p.ev_ly = p.ly_time) (k : Nat) :
    (lyN k p).ev_ly = (lyN k p).ly_time ∧
    ((lyN k p).ev_ly).toNat = (p.ev_ly.toNat + k * (456 * stepN p)) % 2 ^ 64 := by
  induction k with
  | zero =>
    refine ⟨hsync, ?_⟩
    have := p.ev_ly.toNat_lt
    show p.ev_ly.toNat = _
    omega_c
  | succ k ih =>
    refine ⟨rfl, ?_⟩
    have S := Same.lyN p k
    have v := update_lcdView (lyN k p) (lyN k p).ev_ly
    have et : (Render.update (lyN k p) (lyN k p).ev_ly).ly_time = (lyN k p).ly_time :=
      congrArg LcdView.ly_time v
    have ed : (Render.update (lyN k p) (lyN k p).ev_ly).ds = p.ds := (congrArg LcdView.ds v).trans S.ds
    have e : (lyN (k + 1) p).ev_ly = (lyN k p).ev_ly + (if p.ds then 912 else 456) := by
      show (Render.update (lyN k p) (lyN k p).ev_ly).ly_time
        + Lycnt.line_time _ = _
      rw [et, ← ih.1]
      congr 1
      show (if (Render.update (lyN k p) (lyN k p).ev_ly).ds then (912 : UInt64) else 456) = _
      rw [ed]
    rw [e, UInt64.toNat_add, ih.2]
    have : (if p.ds then (912 : UInt64) else 456).toNat = 456 * stepN p := by
      unfold stepN; cases p.ds <;> rfl
    rw [this, Nat.add_mul, Nat.one_mul]
    omega_c

/-! ## Rewinding the renderer -/

theorem toInt_big (x : UInt64) (h : 2 ^ 63 ≤ x.toNat) : x.toInt64.toInt = (x.toNat : Int) - 2 ^ 64 := by
  show x.toBitVec.toInt = _
  rw [BitVec.toInt_eq_toNat_cond]
  have : x.toBitVec.toNat = x.toNat := rfl
  rw [this, if_neg (by omega)]
  rfl

/-- **Rewinding.** Without double speed, updating the renderer to a clock just behind `now`
(at rest) and then to `t` is updating to `t`. -/
theorem update_back (q : Core) (a t : UInt64) (hds : q.ds = false) (hn : q.cycles.toInt < 0)
    (hl : -(2 ^ 62) ≤ q.cycles.toInt) (ha : a.toNat < q.now.toNat) (ha2 : q.now.toNat ≤ a.toNat + 2) :
    Render.update (Render.update q a) t = Render.update q t := by
  have hd : (a - q.now).toInt64.toInt = (a.toNat : Int) - q.now.toNat := by
    have e : (a - q.now).toNat = 2 ^ 64 - (q.now.toNat - a.toNat) := by
      rw [UInt64.toNat_sub]; have := q.now.toNat_lt; omega
    rw [toInt_big _ (by omega), e]; omega
  have hneg : ¬ (q.cycles + (a - q.now).toInt64 ≥ 0) := by
    intro h
    have h2 := (ge0 _).mp h
    rw [Int64.toInt_add, Int.bmod_eq_of_le] at h2 <;> omega
  have e1 : Render.update q a = { q with now := a, cycles := q.cycles + (a - q.now).toInt64 } := by
    unfold Render.update
    simp only [hds, Bool.false_eq_true, if_false, shl_ds]
    rw [if_neg hneg]
    have : q.now + (a - q.now).toInt64.toUInt64 = a := by
      show q.now + (a - q.now) = a
      rw [UInt64.add_comm, UInt64.sub_add_cancel]
    rw [this]
  rw [e1]
  unfold Render.update
  simp only [hds, Bool.false_eq_true, if_false, shl_ds]
  have h1 : a + (t - a).toInt64.toUInt64 = q.now + (t - q.now).toInt64.toUInt64 := by
    show a + (t - a) = q.now + (t - q.now)
    rw [UInt64.add_comm a, UInt64.sub_add_cancel, UInt64.add_comm q.now, UInt64.sub_add_cancel]
  have h2 : q.cycles + (a - q.now).toInt64 + (t - a).toInt64 = q.cycles + (t - q.now).toInt64 := by
    rw [Int64.add_assoc]
    congr 1
    show (a - q.now + (t - a)).toInt64 = _
    congr 1
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_add, UInt64.toNat_sub]
    have := q.now.toNat_lt; have := a.toNat_lt; have := t.toNat_lt
    omega
  rw [h1, h2]

theorem u64_of_i64 (x : Int64) : (x.toUInt64.toNat : Int) = x.toInt % 2 ^ 64 := by
  have h := BitVec.toInt_eq_toNat_bmod x.toBitVec
  have hlt := x.toBitVec.isLt
  show (x.toBitVec.toNat : Int) = x.toBitVec.toInt % 2 ^ 64
  rw [h]; unfold Int.bmod; dsimp only; split <;> omega_c

theorem i64_lo (x : Int64) : -(2 ^ 63) ≤ x.toInt := by
  have h := BitVec.toInt_eq_toNat_bmod x.toBitVec
  have hlt := x.toBitVec.isLt
  show -(2 ^ 63) ≤ x.toBitVec.toInt
  rw [h]; unfold Int.bmod; dsimp only; split <;> omega_c

theorem i64_hi (x : Int64) : x.toInt < 2 ^ 63 := by
  have h := BitVec.toInt_eq_toNat_bmod x.toBitVec
  have hlt := x.toBitVec.isLt
  show x.toBitVec.toInt < 2 ^ 63
  rw [h]; unfold Int.bmod; dsimp only; split <;> omega_c

theorem i64_shr1 (x : Int64) : (x >>> 1).toInt = x.toInt / 2 := by
  have e : (x >>> 1).toBitVec = BitVec.ofInt 64 (x.toInt >>> (1 : Nat)) := by
    rw [Int64.toBitVec_shiftRight]; rfl
  have hx := i64_lo x
  have hx' := i64_hi x
  show (x >>> 1).toBitVec.toInt = _
  rw [e, BitVec.toInt_ofInt, Int.shiftRight_eq_div_pow]
  unfold Int.bmod; dsimp only
  split <;> omega_c

/-- The signed difference `x - now` of two clocks within `2^62`. -/
theorem diff_toInt (x n : UInt64) (h1 : (x.toNat : Int) - n.toNat < 2 ^ 62)
    (h2 : -(2 ^ 62) < (x.toNat : Int) - n.toNat) : (x - n).toInt64.toInt = (x.toNat : Int) - n.toNat := by
  show (x - n).toBitVec.toInt = _
  rw [BitVec.toInt_eq_toNat_bmod]
  have : (x - n).toBitVec.toNat = (x - n).toNat := rfl
  rw [this, UInt64.toNat_sub]
  have := x.toNat_lt; have := n.toNat_lt
  unfold Int.bmod; dsimp only
  split <;> omega_c

/-- `Render.update` with its budget named. -/
theorem upd_named (p : Core) (t : UInt64) (b : Int64)
    (hb : (if p.ds then (t - p.now).toInt64 >>> 1 else (t - p.now).toInt64) = b) :
    Render.update p t = if p.cycles + b ≥ 0 then
      Render.run { p with now := p.now + Render.shl_ds p b.toUInt64, cycles := p.cycles + b, fb_line := p.ly }
      else { p with now := p.now + Render.shl_ds p b.toUInt64, cycles := p.cycles + b } := by
  unfold Render.update
  simp only []
  rw [hb]

theorem bud_toInt (p : Core) (t : UInt64) (h1 : (t.toNat : Int) - p.now.toNat < 2 ^ 62)
    (h2 : -(2 ^ 62) < (t.toNat : Int) - p.now.toNat) :
    (if p.ds then (t - p.now).toInt64 >>> 1 else (t - p.now).toInt64).toInt =
      ((t.toNat : Int) - p.now.toNat) / (if p.ds then 2 else 1) := by
  have d := diff_toInt t p.now h1 h2
  cases p.ds
  · simp only [Bool.false_eq_true, if_false, d, Int.ediv_one]
  · simp only [if_true, i64_shr1, d]

theorem shl_toNat' (p : Core) (n : UInt64) (b : Int64)
    (h0 : 0 ≤ (n.toNat : Int) + (if p.ds then 2 else 1) * b.toInt)
    (h3 : (n.toNat : Int) + (if p.ds then 2 else 1) * b.toInt < 2 ^ 64) :
    ((n + Render.shl_ds p b.toUInt64).toNat : Int) = n.toNat + (if p.ds then 2 else 1) * b.toInt := by
  have u := u64_of_i64 b
  have hn := n.toNat_lt
  have hb1 := i64_lo b
  have hb2 := i64_hi b
  unfold Render.shl_ds
  cases hd : p.ds
  · simp only [hd, Bool.false_eq_true, if_false] at h0 h3 ⊢
    rw [UInt64.toNat_add]; omega_c
  · simp only [hd, if_true] at h0 h3 ⊢
    rw [UInt64.toNat_add, UInt64.toNat_add]; omega_c

/-- **Rewinding**, at either speed: updating the renderer (at rest) to a clock at most 8 behind
`now` and then to `t` is updating to `t`. -/
theorem update_back' (q : Core) (a t : UInt64) (hn : q.cycles.toInt < 0)
    (hl : -(2 ^ 62) ≤ q.cycles.toInt) (ha : a.toNat < q.now.toNat) (ha2 : q.now.toNat ≤ a.toNat + 8)
    (ha0 : 1 ≤ a.toNat) (ht1 : (t.toNat : Int) - q.now.toNat < 2 ^ 60) (ht2 : -(2 ^ 60) < (t.toNat : Int) - q.now.toNat) :
    Render.update (Render.update q a) t = Render.update q t := by
  have hnl := q.now.toNat_lt
  have hS : (if q.ds then (2 : Int) else 1) = 1 ∨ (if q.ds then (2 : Int) else 1) = 2 := by
    cases q.ds
    · exact Or.inl rfl
    · exact Or.inr rfl
  generalize hb1 : (if q.ds then (a - q.now).toInt64 >>> 1 else (a - q.now).toInt64) = b1
  have e1 := bud_toInt q a (by omega_c) (by omega_c)
  rw [hb1] at e1
  generalize hbd : (if q.ds then (t - q.now).toInt64 >>> 1 else (t - q.now).toInt64) = bd
  have ed := bud_toInt q t (by omega_c) (by omega_c)
  rw [hbd] at ed
  have b1a : -8 ≤ b1.toInt := by
    cases hd : q.ds <;> simp only [hd, Bool.false_eq_true, if_false, if_true, Int.ediv_one] at e1 <;> omega_c
  have b1b : b1.toInt < 0 := by
    cases hd : q.ds <;> simp only [hd, Bool.false_eq_true, if_false, if_true, Int.ediv_one] at e1 <;> omega_c
  have b1c : (if q.ds then (2 : Int) else 1) * b1.toInt ≤ 0 := by
    cases hd : q.ds <;> simp only [hd, Bool.false_eq_true, if_false, if_true, Int.ediv_one] at e1 ⊢ <;> omega_c
  have b1d : (a.toNat : Int) - q.now.toNat - 1 ≤ (if q.ds then (2 : Int) else 1) * b1.toInt := by
    cases hd : q.ds <;> simp only [hd, Bool.false_eq_true, if_false, if_true, Int.ediv_one] at e1 ⊢ <;> omega_c
  have hc1 : ¬ (q.cycles + b1 ≥ 0) := by
    intro h
    have h2 := (ge0 _).mp h
    rw [Int64.toInt_add, Int.bmod_eq_of_le] at h2 <;> omega_c
  rw [upd_named q a b1 hb1, if_neg hc1]
  generalize hN1 : q.now + Render.shl_ds q b1.toUInt64 = N1
  have nN1 : (N1.toNat : Int) = q.now.toNat + (if q.ds then 2 else 1) * b1.toInt := by
    rw [← hN1]
    exact shl_toNat' q q.now b1 (by omega_c) (by omega_c)
  generalize hq1 : ({ q with now := N1, cycles := q.cycles + b1 } : Core) = q1
  have d1 : q1.ds = q.ds := by rw [← hq1]
  have n1 : q1.now = N1 := by rw [← hq1]
  generalize hb2 : (if q1.ds then (t - q1.now).toInt64 >>> 1 else (t - q1.now).toInt64) = b2
  have e2 := bud_toInt q1 t (by rw [n1, nN1]; omega_c) (by rw [n1, nN1]; omega_c)
  rw [hb2, n1, nN1, d1] at e2
  have hsum : b1 + b2 = bd := by
    apply Int64.toInt.inj
    rw [Int64.toInt_add, Int.bmod_eq_of_le] <;>
      (rcases hS with h | h <;> simp only [h] at e1 e2 ed ⊢ <;> omega_c)
  rw [upd_named q1 t b2 hb2, upd_named q t bd hbd]
  have hC : q1.cycles + b2 = q.cycles + bd := by
    rw [← hq1, ← hsum]; show q.cycles + b1 + b2 = _; rw [Int64.add_assoc]
  have hN : q1.now + Render.shl_ds q1 b2.toUInt64 = q.now + Render.shl_ds q bd.toUInt64 := by
    have hs1 : Render.shl_ds q1 = Render.shl_ds q := by funext x; unfold Render.shl_ds; rw [d1]
    rw [hs1, n1, ← hN1, ← hsum, Int64.toUInt64_add]
    show q.now + Render.shl_ds q b1.toUInt64 + Render.shl_ds q b2.toUInt64 =
      q.now + Render.shl_ds q (b1.toUInt64 + b2.toUInt64)
    unfold Render.shl_ds
    cases q.ds
    · simp only [Bool.false_eq_true, if_false]; rw [UInt64.add_assoc]
    · simp only [if_true]
      apply UInt64.toNat_inj.mp
      simp only [UInt64.toNat_add]
      omega_c
  rw [hC]
  have hr : ({ q1 with now := q1.now + Render.shl_ds q1 b2.toUInt64, cycles := q.cycles + bd } : Core) =
      { q with now := q.now + Render.shl_ds q bd.toUInt64, cycles := q.cycles + bd } := by
    rw [hN, ← hq1]
  have hr2 : ({ q1 with now := q1.now + Render.shl_ds q1 b2.toUInt64, cycles := q.cycles + bd, fb_line := q1.ly } : Core) =
      { q with now := q.now + Render.shl_ds q bd.toUInt64, cycles := q.cycles + bd, fb_line := q.ly } := by
    rw [hN, ← hq1]
  rw [hr, hr2]

/-! ## `catch_up` is `n` dots -/

/-- quick's situation: LCD on, the state as a dot leaves it, and the first `n - 1` dots before
every event of `ev[0..8]` (`n ≤ dots_to_event`). LY events may fall anywhere. -/
structure Quiet (p : Core) (n s : Nat) : Prop where
  lcd : ¬ p.lcdc &&& 0x80 = 0
  step : s = stepN p
  ev : ∀ i < NUM_EVENTS, p.cc.toNat + (n - 1) * s < (p.evAt i).toNat
  r717 : p.r717_pixels = false
  pend : p.pend_n = 0
  sync : p.ev_ly = p.ly_time
  cache : p.ev_next = evmin p
  /-- the next LY event is not before the clock (it is at it right after leaving double speed) -/
  ahead : p.cc.toNat ≤ p.ev_ly.toNat
  soon : p.ev_ly.toNat ≤ p.cc.toNat + 1000
  /-- the renderer may be up to 2 ahead of `cc` (quick skips right after a `sync_ahead`) -/
  lag : p.now.toNat ≤ p.cc.toNat + RLAG
  /-- but not past the next LY event -/
  lagly : p.now.toNat ≤ p.ev_ly.toNat
  /-- the renderer is at rest -/
  neg : p.cycles.toInt < 0
  lo : -(2 ^ 62) ≤ p.cycles.toInt
  near : p.cc.toNat - p.now.toNat < 2 ^ 20
  short : n < 2 ^ 20
  wrap : p.cc.toNat < 2 ^ 63

/-- The clock of dot `k`. -/
def dotT (p : Core) (s k : Nat) : UInt64 := p.cc + (s * k).toUInt64

/-- The LY events up to clock `a`. -/
def lyCount (p : Core) (s : Nat) (a : UInt64) : Nat :=
  if a.toNat < p.ev_ly.toNat then 0 else (a.toNat - p.ev_ly.toNat) / (456 * s) + 1

/-- What the renderer calls of `catch_up` and of the dots are assumed to satisfy. -/
structure Calls (p : Core) (n s : Nat) : Prop where
  /-- the renderer run up to each LY event -/
  ly : ∀ j, j < lyCount p s (dotT p s n) →
    RunOk (lyN j p) (lyN j p).ev_ly ∧ FastUpd (lyN j p) (lyN j p).ev_ly
  /-- the run each dot after the first starts, and the run it replaces -/
  dot : ∀ k, 0 < k → k < n → p.now.toNat ≤ (dotT p s k).toNat →
    let q := lyN (lyCount p s (dotT p s k)) p
    let t := if dotT p s (k + 1) < evmin q then dotT p s (k + 1) else evmin q
    RunOk q t ∧ FastUpd q (dotT p s k) ∧ FastUpd q t ∧ FastUpd (Render.update q (dotT p s k)) t
  /-- `catch_up`'s event loop ends within its fuel -/
  settle : ∀ f, 10000 ≤ f →
    Lcd.update_loop f p (dotT p s n) = Lcd.update_loop 10000 p (dotT p s n)

theorem dot_on (c : Core) (s : Nat) (hs : (if c.ds then (2 : UInt64) else 1) = s.toUInt64)
    (hl : ¬ c.lcdc &&& 0x80 = 0) (a : UInt64) (ha : a = c.cc + s.toUInt64) :
    (dot_core c Video.new).1 =
      (flush (if a < c.ev_next then Render.update (setE (a, c.ev_next) (noEdges c)) a
        else refresh_ev_next (Lcd.update (setE (a, c.ev_next) (noEdges c)) a)) Video.new).1 := by
  have hl' : (c.lcdc &&& 0x80 == 0) = false := by simpa using hl
  subst ha
  unfold dot_core
  simp only [hs, hl', Bool.false_eq_true, if_false]
  rfl

theorem flush_zero (x : Core) (h : x.pend_n = 0) : (flush x Video.new).1 = x := by
  rw [flush_idle x _ h]

theorem refresh_setE (c v : UInt64) (x : Core) :
    refresh_ev_next (setE (c, v) x) = setE (c, evmin x) x := by
  have h : ∀ z : Core, refresh_ev_next z = { z with ev_next := evmin z } := by
    intro z; unfold evmin refresh_ev_next; rfl
  rw [h, evmin_setE]
  rfl

theorem setE_self (q : Core) : setE (q.cc, q.ev_next) q = q := rfl

/-- `update_loop`'s next time is the LY event while the memory events are later. -/
theorem ly_first (q : Core) (a : UInt64) (hly : q.ev_ly.toNat ≤ a.toNat)
    (hmem : ∀ i < NUM_EVENTS, a.toNat < (q.evAt i).toNat) :
    evmin q = q.ev_ly ∧ q.ev_ly ≤ (Lcd.next_mem_event q).1 := by
  have h2 : q.ev_ly ≤ (Lcd.next_mem_event q).1 := by
    have M := (nme_le q NUM_EVENTS 0 DISABLED 0).2.2
    change (Lcd.next_mem_event q).1 = DISABLED ∨ ∃ j, 0 ≤ j ∧ j < 0 + NUM_EVENTS ∧
      (Lcd.next_mem_event q).1 = q.evAt j at M
    rw [UInt64.le_iff_toNat_le]
    rcases M with h | ⟨j, _, hj, h⟩
    · rw [h]
      have := q.ev_ly.toNat_lt
      have hd : DISABLED.toNat = 2 ^ 64 - 1 := rfl
      omega_c
    · rw [h]
      have := hmem j (by omega_c)
      omega_c
  refine ⟨?_, h2⟩
  rw [← loop_time, if_pos h2]

theorem evmin_after (q : Core) (a : UInt64) (hly : a.toNat < q.ev_ly.toNat)
    (hmem : ∀ i < NUM_EVENTS, a.toNat < (q.evAt i).toNat) : a.toNat < (evmin q).toNat := by
  have E := (go_le q NUM_EVENTS 0 q.ev_ly).2.2
  unfold evmin
  rcases E with h | ⟨j, _, hj, h⟩
  · rw [h]; exact hly
  · rw [h]; exact hmem j (by omega_c)

theorem evmin_le_ly (q : Core) : (evmin q).toNat ≤ q.ev_ly.toNat := by
  unfold evmin; exact (go_le q NUM_EVENTS 0 q.ev_ly).1

theorem evmin_congr (w q : Core) (hev : w.ev = q.ev) (hly : w.ev_ly = q.ev_ly) : evmin w = evmin q := by
  have h : ∀ n i m, refresh_ev_next_go w n i m = refresh_ev_next_go q n i m := by
    intro n
    induction n with
    | zero => intro _ _; simp only [refresh_ev_next_go]
    | succ n ih =>
      intro i m
      have : w.evAt i = q.evAt i := by unfold Core.evAt; rw [hev]
      simp only [refresh_ev_next_go, this, ih]
  unfold evmin
  rw [h, hly]

theorem update_evs (q : Core) (t : UInt64) :
    (Render.update q t).ev = q.ev ∧ (Render.update q t).ev_ly = q.ev_ly := by
  have v := update_lcdView q t
  exact ⟨congrArg LcdView.ev v, congrArg LcdView.ev_ly v⟩

/-- **One dot.** From a state `w` whose renderer is interchangeable with `q`'s up to the next
time it is run, the dot is `q`'s event loop and the renderer up to the dot's clock. -/
theorem dot_gen (q w : Core) (s : Nat) (x a : UInt64) (ha : a = x + s.toUInt64)
    (hs : (if q.ds then (2 : UInt64) else 1) = s.toUInt64) (hl : ¬ q.lcdc &&& 0x80 = 0)
    (S : Same q w) (hevly : w.ev_ly = q.ev_ly) (hr : q.r717_pixels = false)
    (hh : q.hblank_edge = false) (hv : q.vblank_edge = false)
    (hsp : Render.update w (if a < evmin q then a else evmin q)
      = Render.update q (if a < evmin q then a else evmin q)) :
    (dot_core (setE (x, evmin q) w) Video.new).1
      = (flush (setE (a, evmin (Lcd.update_loop 10000 q a))
          (Render.update (Lcd.update_loop 10000 q a) a)) Video.new).1 := by
  have wr : w.r717_pixels = false := S.pixels.trans hr
  rw [dot_on (setE (x, evmin q) w) s (by rw [show (setE (x, evmin q) w).ds = q.ds from S.ds]; exact hs)
    (by rw [show (setE (x, evmin q) w).lcdc = q.lcdc from S.lcdc]; exact hl) a ha]
  have ez : setE (a, (setE (x, evmin q) w).ev_next) (noEdges (setE (x, evmin q) w))
      = setE (a, evmin q) w := by
    have e0 : noEdges (setE (x, evmin q) w) = setE (x, evmin q) w :=
      noEdges_eq (setE (x, evmin q) w) (show w.hblank_edge = false from S.hblank.trans hh)
        (show w.vblank_edge = false from S.vblank.trans hv)
    rw [e0]
    rfl
  rw [ez, show (setE (x, evmin q) w).ev_next = evmin q from rfl]
  by_cases hc : a < evmin q
  · rw [if_pos hc]
    have el : Lcd.update_loop 10000 q a = q := by
      rw [show (10000 : Nat) = 9999 + 1 from rfl, loop_succ, if_pos hc]
    rw [if_pos hc] at hsp
    rw [el, Render.update_evn, hsp]
  · rw [if_neg hc]
    rw [if_neg hc] at hsp
    have e1 : Lcd.update (setE (a, evmin q) w) a
        = setE (a, evmin q) (Render.update (Lcd.update_loop 10000 q a) a) := by
      have hl' : ((setE (a, evmin q) w).lcdc &&& 0x80 == 0) = false := by
        rw [show (setE (a, evmin q) w).lcdc = q.lcdc from S.lcdc]; simpa using hl
      have el : Lcd.update_loop 10000 w a = Lcd.update_loop 10000 q a :=
        loop_congr 9999 w q a S.ev hevly hc hsp
      unfold Lcd.update
      rw [hl']
      show Render.update (Lcd.update_loop 10000 (setE (a, evmin q) w) a) a = _
      rw [loop_setE, Render.update_evn, el]
    rw [e1, refresh_setE]
    have e2 : evmin (Render.update (Lcd.update_loop 10000 q a) a) = evmin (Lcd.update_loop 10000 q a) :=
      evmin_congr _ _ (update_evs _ a).1 (update_evs _ a).2
    rw [e2]

/-- **`catch_up n` is `n` dots** on the core, under quick's hypothesis. -/
theorem quiet_core (p : Core) (n s : Nat) (hn : 0 < n) (hh : p.hblank_edge = false)
    (hv : p.vblank_edge = false) (Q : Quiet p n s) (C : Calls p n s) (v : Video) :
    (dot_core (skipped p n) v).1 = cdots n p := by
  have hsn : s = stepN p := Q.step
  have hs2 : s = 1 ∨ s = 2 := hsn ▸ stepN_cases p
  have hn20 := Q.short
  have hw := Q.wrap
  have hsn2 : s * n ≤ 2 * n := Nat.mul_le_mul_right n (by omega_c)
  -- clocks
  have ht : ∀ k, k ≤ n → (dotT p s k).toNat = p.cc.toNat + s * k := by
    intro k hk
    have : s * k ≤ s * n := Nat.mul_le_mul_left s hk
    show (p.cc + (s * k).toUInt64).toNat = _
    simp only [Nat.toUInt64_eq, UInt64.toNat_add, UInt64.toNat_ofNat']
    omega_c
  have htlt : ∀ k, k < n → dotT p s k < dotT p s (k + 1) := by
    intro k hk
    rw [UInt64.lt_iff_toNat_lt, ht k (by omega_c), ht (k + 1) hk, Nat.mul_add]
    omega_c
  have htsucc : ∀ k, k < n → dotT p s k + s.toUInt64 = dotT p s (k + 1) := by
    intro k hk
    apply UInt64.toNat_inj.mp
    have h1 := ht k (by omega_c)
    have h2 := ht (k + 1) hk
    have h3 : s * (k + 1) = s * k + s := by rw [Nat.mul_add, Nat.mul_one]
    have h4 : s * (k + 1) ≤ s * n := Nat.mul_le_mul_left s hk
    have h5 : s.toUInt64.toNat = s := by
      simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by omega_c)
    rw [UInt64.toNat_add, h1, h2, h5]
    omega_c
  -- the LY chain
  have L : 456 * stepN p = 456 * s := by rw [hsn]
  have hev_ly : ∀ j, j ≤ 10000 → (lyN j p).ev_ly.toNat = p.ev_ly.toNat + j * (456 * s) := by
    intro j hj
    rw [(lyN_ev_ly p Q.sync j).2, L]
    have := Q.soon
    apply Nat.mod_eq_of_lt
    have : j * (456 * s) ≤ 10000 * 912 := Nat.mul_le_mul hj (by omega_c)
    omega_c
  have hcount : ∀ a : UInt64, a.toNat ≤ p.cc.toNat + s * n → lyCount p s a ≤ 6000 := by
    intro a ha
    unfold lyCount
    split
    · omega_c
    · have h1 : a.toNat - p.ev_ly.toNat ≤ 2 * 2 ^ 20 := by
        have := Q.ahead
        have : p.cc.toNat ≤ p.ev_ly.toNat := this
        omega_c
      have h2 : (a.toNat - p.ev_ly.toNat) / (456 * s) ≤ 2 * 2 ^ 20 / 456 :=
        Nat.le_trans (Nat.div_le_div_left (by omega_c) (by omega_c)) (Nat.div_le_div_right h1)
      omega_c
  -- after `lyCount a` events, the next LY event is after `a`, the previous one is not
  have hafter : ∀ a : UInt64, a.toNat ≤ p.cc.toNat + s * n →
      a.toNat < (lyN (lyCount p s a) p).ev_ly.toNat ∧
      ∀ j, j < lyCount p s a → (lyN j p).ev_ly.toNat ≤ a.toNat := by
    intro a ha
    have hc := hcount a ha
    have hL : 0 < 456 * s := by omega_c
    rw [hev_ly _ (by omega_c)]
    unfold lyCount at hc ⊢
    split
    · rename_i h
      exact ⟨by show a.toNat < p.ev_ly.toNat + 0 * (456 * s); omega_c, fun j hj => by omega_c⟩
    · rename_i h
      rw [if_neg h] at hc
      have h' : p.ev_ly.toNat ≤ a.toNat := Nat.le_of_not_lt h
      refine ⟨?_, ?_⟩
      · have := Nat.lt_div_mul_add (a := a.toNat - p.ev_ly.toNat) hL
        show a.toNat < p.ev_ly.toNat + _
        rw [Nat.add_mul, Nat.one_mul]
        omega_c
      · intro j hj
        rw [hev_ly j (by omega_c)]
        have : j * (456 * s) ≤ (a.toNat - p.ev_ly.toNat) / (456 * s) * (456 * s) :=
          Nat.mul_le_mul_right _ (by omega_c)
        have := Nat.div_mul_le_self (a.toNat - p.ev_ly.toNat) (456 * s)
        show p.ev_ly.toNat + _ ≤ _
        omega_c
  have hmono : ∀ a b : UInt64, a.toNat ≤ b.toNat → lyCount p s a ≤ lyCount p s b := by
    intro a b h
    unfold lyCount
    split
    · omega_c
    · rw [if_neg (by omega_c)]
      exact Nat.add_le_add_right (Nat.div_le_div_right (by omega_c)) 1
  -- the clock of the renderer along the chain
  have hnow : ∀ j, j ≤ lyCount p s (dotT p s n) →
      (lyN j p).now.toNat ≤ p.cc.toNat + s * n + 8 ∧
      (j = 0 → (lyN j p).now = p.now) ∧
      (0 < j → (lyN (j - 1) p).ev_ly.toNat ≤ (lyN j p).now.toNat + 1 ∧
        (lyN j p).now.toNat ≤ (lyN (j - 1) p).ev_ly.toNat) := by
    intro j
    induction j with
    | zero =>
      intro _
      have := Q.lag
      have : p.now.toNat ≤ p.cc.toNat + 8 := this
      exact ⟨by show p.now.toNat ≤ _; omega_c, fun _ => rfl, fun h => by omega_c⟩
    | succ j ih =>
      intro hj
      have I := ih (by omega_c)
      have hA := (hafter (dotT p s n) (by rw [ht n (Nat.le_refl _)]; exact Nat.le_refl _)).2 j (by omega_c)
      rw [ht n (Nat.le_refl _)] at hA
      have hc := hcount (dotT p s n) (by rw [ht n (Nat.le_refl _)]; exact Nat.le_refl _)
      have S := Same.lyN p j
      -- the clock is behind the next LY event
      have hle : (lyN j p).now.toNat ≤ (lyN j p).ev_ly.toNat ∧
          (lyN j p).ev_ly.toNat - (lyN j p).now.toNat < 2 ^ 31 := by
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · subst h0
          have := Q.lagly
          have : p.now.toNat ≤ p.ev_ly.toNat := this
          have := Q.ahead
          have : p.cc.toNat ≤ p.ev_ly.toNat := this
          have := Q.soon
          have : p.ev_ly.toNat ≤ p.cc.toNat + 1000 := this
          have := Q.near
          have : p.cc.toNat - p.now.toNat < 2 ^ 20 := this
          show p.now.toNat ≤ p.ev_ly.toNat ∧ p.ev_ly.toNat - p.now.toNat < 2 ^ 31
          omega_c
        · have h := (I.2.2 h0)
          have e1 := hev_ly (j - 1) (by omega_c)
          have e2 := hev_ly j (by omega_c)
          have e3 : j * (456 * s) = (j - 1) * (456 * s) + 456 * s := by
            conv => lhs; rw [show j = j - 1 + 1 by omega_c]
            rw [Nat.add_mul, Nat.one_mul]
          omega_c
      have hN : Near (lyN j p) (lyN j p).ev_ly :=
        ⟨S.pixels.trans Q.r717, hle.1, hle.2⟩
      obtain ⟨R, F⟩ := C.ly j (by omega_c)
      obtain ⟨N, r, _, hr, er⟩ := upd_runs _ _ hN R F
      have kp := hr.keeps (show (A _ _ _ (lyN j p)).r717_pixels = false from hN.pixels)
      have e : (lyN (j + 1) p).now = (lyN j p).now
          + shl_ds (lyN j p) (budget (lyN j p) (lyN j p).ev_ly).toUInt64 := by
        show (Render.update (lyN j p) (lyN j p).ev_ly).now = _
        rw [er]; exact kp.2.1
      have hb := budget_lt hN
      have eb : (budget (lyN j p) (lyN j p).ev_ly).toUInt64.toNat
          = budget (lyN j p) (lyN j p).ev_ly := by
        simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
        exact Nat.mod_eq_of_lt (by omega_c)
      have hst : stepN (lyN j p) = s := by rw [hsn]; unfold stepN; rw [S.ds]
      have hq : budget (lyN j p) (lyN j p).ev_ly
          = ((lyN j p).ev_ly.toNat - (lyN j p).now.toNat) / s := by
        unfold budget; rw [sub_now hle.1, hst]
      have hlt := (lyN j p).ev_ly.toNat_lt
      have hnew : (lyN (j + 1) p).now.toNat
          = (lyN j p).now.toNat + s * budget (lyN j p) (lyN j p).ev_ly := by
        have hm : s * budget (lyN j p) (lyN j p).ev_ly
            ≤ (lyN j p).ev_ly.toNat - (lyN j p).now.toNat := by
          rw [hq]; exact Nat.mul_div_le _ _
        rw [e]
        unfold shl_ds
        have hds : (lyN j p).ds = p.ds := S.ds
        have hs' : s = if p.ds then 2 else 1 := hsn
        rw [hds]
        cases hd : p.ds <;> simp only [hd, Bool.false_eq_true, if_false, if_true] at hs' ⊢ <;>
          simp only [UInt64.toNat_add, eb] <;> subst hs' <;> omega_c
      have hbound : (lyN j p).ev_ly.toNat ≤ (lyN (j + 1) p).now.toNat + 1 ∧
          (lyN (j + 1) p).now.toNat ≤ (lyN j p).ev_ly.toNat := by
        rw [hnew, hq]
        rcases hs2 with h | h <;> rw [h] <;> omega_c
      exact ⟨by omega_c, fun h => absurd h (Nat.succ_ne_zero j), fun _ => by simpa using hbound⟩
  -- a state of the chain is behind every clock after its last event
  have hnear : ∀ (a t : UInt64), a.toNat ≤ p.cc.toNat + s * n → (s ≤ a.toNat - p.cc.toNat) →
      a.toNat ≤ t.toNat → t.toNat ≤ (lyN (lyCount p s a) p).ev_ly.toNat →
      p.now.toNat ≤ a.toNat →
      Near (lyN (lyCount p s a) p) t ∧
        (lyN (lyCount p s a) p).now.toNat ≤ a.toNat := by
    intro a t ha has hat htl hpa
    have S := Same.lyN p (lyCount p s a)
    have hA := hafter a ha
    have hmn := hmono a (dotT p s n) (by rw [ht n (Nat.le_refl _)]; exact ha)
    have hN := hnow _ hmn
    have hc := hcount a ha
    have hle : (lyN (lyCount p s a) p).now.toNat ≤ a.toNat ∧
        (lyN (lyCount p s a) p).ev_ly.toNat
          - (lyN (lyCount p s a) p).now.toNat < 2 ^ 31 := by
      rcases Nat.eq_zero_or_pos (lyCount p s a) with h0 | h0
      · rw [h0]
        have := Q.soon
        have : p.ev_ly.toNat ≤ p.cc.toNat + 1000 := this
        have := Q.near
        have : p.cc.toNat - p.now.toNat < 2 ^ 20 := this
        show p.now.toNat ≤ a.toNat ∧ p.ev_ly.toNat - p.now.toNat < 2 ^ 31
        omega_c
      · have h := hN.2.2 h0
        have hp := hA.2 (lyCount p s a - 1) (by omega_c)
        have e1 := hev_ly (lyCount p s a - 1) (by omega_c)
        have e2 := hev_ly (lyCount p s a) (by omega_c)
        have e3 : lyCount p s a * (456 * s)
            = (lyCount p s a - 1) * (456 * s) + 456 * s := by
          conv => lhs; rw [show lyCount p s a = lyCount p s a - 1 + 1 by omega_c]
          rw [Nat.add_mul, Nat.one_mul]
        omega_c
    exact ⟨⟨S.pixels.trans Q.r717, by omega_c, by omega_c⟩, hle.1⟩
  have hds : ∀ q : Core, q.ds = p.ds → (if q.ds then (2 : UInt64) else 1) = s.toUInt64 := by
    intro q h; rw [h, hsn]; exact step_eq p
  -- a state of the chain is behind every clock after its last event
  -- the chain inside `update_loop`: LY events only, up to `a`
  have hloop : ∀ (a c : UInt64), a.toNat ≤ c.toNat → a.toNat ≤ p.cc.toNat + s * n →
      (∀ i < NUM_EVENTS, a.toNat < (p.evAt i).toNat) → ∀ f,
      Lcd.update_loop (lyCount p s a + f) p c = Lcd.update_loop f (lyN (lyCount p s a) p) c := by
    intro a c hac ha hmem f
    have hA := hafter a ha
    have step : ∀ j, j < lyCount p s a → ∀ g,
        Lcd.update_loop (g + 1) (lyN j p) c = Lcd.update_loop g (lyN (j + 1) p) c := by
      intro j hj g
      have hle := hA.2 j hj
      have hm : ∀ i < NUM_EVENTS, a.toNat < ((lyN j p).evAt i).toNat := by
        intro i hi
        have : (lyN j p).evAt i = p.evAt i := by unfold Core.evAt; rw [(Same.lyN p j).ev]
        rw [this]; exact hmem i hi
      obtain ⟨e1, e2⟩ := ly_first _ a hle hm
      have hc : ¬ c < evmin (lyN j p) := by
        rw [e1, UInt64.lt_iff_toNat_lt]; omega_c
      rw [loop_succ, if_neg hc, e1]
      unfold ev1
      rw [if_pos e2]
      rfl
    have all : ∀ d j, j + d = lyCount p s a →
        Lcd.update_loop (d + f) (lyN j p) c = Lcd.update_loop f (lyN (lyCount p s a) p) c := by
      intro d
      induction d with
      | zero => intro j hj; rw [Nat.zero_add, show j = lyCount p s a by omega_c]
      | succ d ih =>
        intro j hj
        rw [show d + 1 + f = (d + f) + 1 by omega_c, step j (by omega_c), ih (j + 1) (by omega_c)]
    exact all _ 0 (by omega_c)
  -- the memory events are after the first `n - 1` dots
  have hmem : ∀ k, k < n → ∀ i < NUM_EVENTS, (dotT p s k).toNat < (p.evAt i).toNat := by
    intro k hk i hi
    rw [ht k (by omega_c)]
    have h1 := Q.ev i hi
    have h2 : s * k ≤ (n - 1) * s := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right s (by omega_c)
    omega_c
  -- the events the state after `k` dots has seen: none before the first dot
  obtain ⟨lc, hlc0, hlc⟩ : ∃ lc : Nat → Nat, lc 0 = 0 ∧ ∀ k, 0 < k → lc k = lyCount p s (dotT p s k) :=
    ⟨fun k => if k = 0 then 0 else lyCount p s (dotT p s k), rfl, fun k hk => if_neg (by omega_c)⟩
  -- the renderer splits at every dot after the first
  have hsplit : ∀ k, 0 < k → k < n →
      Render.update (Render.update (lyN (lyCount p s (dotT p s k)) p) (dotT p s k))
        (if dotT p s (k + 1) < evmin (lyN (lyCount p s (dotT p s k)) p) then dotT p s (k + 1)
          else evmin (lyN (lyCount p s (dotT p s k)) p))
      = Render.update (lyN (lyCount p s (dotT p s k)) p)
        (if dotT p s (k + 1) < evmin (lyN (lyCount p s (dotT p s k)) p) then dotT p s (k + 1)
          else evmin (lyN (lyCount p s (dotT p s k)) p)) := by
    intro k hk0 hk
    have hak : (dotT p s k).toNat ≤ p.cc.toNat + s * n := by
      rw [ht k (by omega_c)]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left s (by omega_c)) _
    by_cases hpa : p.now.toNat ≤ (dotT p s k).toNat
    case neg =>
      -- the renderer is ahead of this dot (at most `RLAG`): no LY event yet, and a rewind
      have hk1 : (dotT p s k).toNat = p.cc.toNat + s * k := ht k (by omega_c)
      have hk2 : (dotT p s (k + 1)).toNat = p.cc.toNat + s * (k + 1) := ht (k + 1) (by omega_c)
      have hsk1 : s * 1 ≤ s * k := Nat.mul_le_mul_left s hk0
      have hsk2 : s * (k + 1) = s * k + s := by rw [Nat.mul_add, Nat.mul_one]
      have hlag : p.now.toNat ≤ p.cc.toNat + 8 := Q.lag
      have hlagly := Q.lagly
      have hc0 : lyCount p s (dotT p s k) = 0 := by
        unfold lyCount
        split
        · rfl
        · exfalso; omega_c
      rw [hc0]
      have hm0 : ∀ i < NUM_EVENTS, (dotT p s k).toNat < ((lyN 0 p).evAt i).toNat := hmem k hk
      have he0 := evmin_after (lyN 0 p) (dotT p s k) (by show _ < p.ev_ly.toNat; omega_c) hm0
      have htt : (dotT p s k).toNat ≤ (if dotT p s (k + 1) < evmin (lyN 0 p) then dotT p s (k + 1)
          else evmin (lyN 0 p)).toNat ∧ (if dotT p s (k + 1) < evmin (lyN 0 p) then dotT p s (k + 1)
          else evmin (lyN 0 p)).toNat ≤ (dotT p s (k + 1)).toNat := by
        split
        · exact ⟨by omega_c, Nat.le_refl _⟩
        · rename_i h
          exact ⟨by omega_c, by have := mt UInt64.lt_iff_toNat_lt.mpr h; omega_c⟩
      exact update_back' p _ _ Q.neg Q.lo (by omega_c) (by omega_c) (by omega_c)
        (by have := htt.1; have := htt.2; omega_c)
        (by have := htt.1; have := htt.2; omega_c)
    have C' := C.dot k hk0 hk hpa
    simp only at C'
    have S := Same.lyN p (lyCount p s (dotT p s k))
    have hm : ∀ i < NUM_EVENTS, (dotT p s k).toNat < ((lyN (lyCount p s (dotT p s k)) p).evAt i).toNat := by
      intro i hi
      have : (lyN (lyCount p s (dotT p s k)) p).evAt i = p.evAt i := by unfold Core.evAt; rw [S.ev]
      rw [this]; exact hmem k hk i hi
    have h1 := (hafter _ hak).1
    have h2 := evmin_after _ _ h1 hm
    have h3 := evmin_le_ly (lyN (lyCount p s (dotT p s k)) p)
    revert C' h1 h2 h3
    generalize hq : lyN (lyCount p s (dotT p s k)) p = q
    intro C' h1 h2 h3
    obtain ⟨R, Fa, Ft, Fat⟩ := C'
    revert R Ft Fat
    generalize htt : (if dotT p s (k + 1) < evmin q then dotT p s (k + 1) else evmin q) = t
    intro R Ft Fat
    have h4 := UInt64.lt_iff_toNat_lt.mp (htlt k hk)
    have hat : (dotT p s k).toNat ≤ t.toNat := by
      rw [← htt]; split <;> omega_c
    have htl : t.toNat ≤ q.ev_ly.toNat := by
      rw [← htt]; split
      · rename_i h; have := UInt64.lt_iff_toNat_lt.mp h; omega_c
      · exact h3
    have hsk : s ≤ (dotT p s k).toNat - p.cc.toNat := by
      rw [ht k (by omega_c)]
      have : s * 1 ≤ s * k := Nat.mul_le_mul_left s hk0
      omega_c
    have N := hnear (dotT p s k) t hak hsk hat (by rw [hq]; exact htl) hpa
    rw [hq] at N
    exact render_split q _ t N.1 N.2 hat R Fa Ft Fat
  -- the event loop from the chain, run to a later clock
  have hchain : ∀ (a c : UInt64), a.toNat ≤ c.toNat → c.toNat ≤ p.cc.toNat + s * n →
      (∀ i < NUM_EVENTS, a.toNat < (p.evAt i).toNat) →
      (∀ i < NUM_EVENTS, c.toNat < (p.evAt i).toNat) →
      Lcd.update_loop 10000 (lyN (lyCount p s a) p) c = lyN (lyCount p s c) p := by
    intro a c hac hc hma hmc
    have m1 := hmono a c hac
    have m2 := hcount c hc
    rw [← hloop a c hac (by omega_c) hma 10000,
      show lyCount p s a + 10000 = lyCount p s c + (lyCount p s a + 10000 - lyCount p s c) by omega_c,
      hloop c c (Nat.le_refl _) hc hmc]
    have hm : ∀ i < NUM_EVENTS, c.toNat < ((lyN (lyCount p s c) p).evAt i).toNat := by
      intro i hi
      have : (lyN (lyCount p s c) p).evAt i = p.evAt i := by
        unfold Core.evAt; rw [(Same.lyN p _).ev]
      rw [this]; exact hmc i hi
    have h2 := evmin_after _ _ (hafter c hc).1 hm
    rw [show lyCount p s a + 10000 - lyCount p s c
      = (lyCount p s a + 10000 - lyCount p s c - 1) + 1 by omega_c, loop_succ,
      if_pos (UInt64.lt_iff_toNat_lt.mpr h2)]
  -- the same from the start, whatever is due at the clock
  have hfirst : ∀ (c : UInt64), c.toNat ≤ p.cc.toNat + s * n →
      (∀ i < NUM_EVENTS, c.toNat < (p.evAt i).toNat) →
      Lcd.update_loop 10000 p c = lyN (lyCount p s c) p := by
    intro c hc hmc
    have m2 := hcount c hc
    have h := hloop c c (Nat.le_refl _) hc hmc (10000 - lyCount p s c)
    rw [show lyCount p s c + (10000 - lyCount p s c) = 10000 by omega_c] at h
    have hm : ∀ i < NUM_EVENTS, c.toNat < ((lyN (lyCount p s c) p).evAt i).toNat := by
      intro i hi
      have : (lyN (lyCount p s c) p).evAt i = p.evAt i := by
        unfold Core.evAt; rw [(Same.lyN p _).ev]
      rw [this]; exact hmc i hi
    have h2 := evmin_after _ _ (hafter c hc).1 hm
    rw [h, show 10000 - lyCount p s c = (10000 - lyCount p s c - 1) + 1 by omega_c, loop_succ,
      if_pos (UInt64.lt_iff_toNat_lt.mpr h2)]
  -- one dot from the state after `k < n` dots
  have onedot : ∀ k, k < n → ∀ w, w.ev_ly = (lyN (lc k) p).ev_ly →
      Same (lyN (lc k) p) w → (k = 0 → w = p) →
      (0 < k → w = Render.update (lyN (lc k) p) (dotT p s k)) →
      (dot_core (setE (dotT p s k, evmin (lyN (lc k) p)) w) Video.new).1
        = (flush (setE (dotT p s (k + 1),
              evmin (Lcd.update_loop 10000 (lyN (lc k) p) (dotT p s (k + 1))))
            (Render.update (Lcd.update_loop 10000 (lyN (lc k) p) (dotT p s (k + 1)))
              (dotT p s (k + 1)))) Video.new).1 := by
    intro k hk w hly S h0 h1
    have Sq := Same.lyN p (lc k)
    refine dot_gen _ w s _ _ (htsucc k hk).symm (hds _ Sq.ds)
      (by rw [Sq.lcdc]; exact Q.lcd) S hly (Sq.pixels.trans Q.r717) (Sq.hblank.trans hh)
      (Sq.vblank.trans hv) ?_
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · subst hk0
      rw [h0 rfl, hlc0]
      rfl
    · have := hsplit k hk0 hk
      rw [← hlc k hk0, ← h1 hk0] at this
      exact this
  -- the state after `k < n` dots
  have inv : ∀ k, k < n → ∃ w, cdots k p
        = setE (dotT p s k, evmin (lyN (lc k) p)) w ∧
      w.ev_ly = (lyN (lc k) p).ev_ly ∧
      Same (lyN (lc k) p) w ∧
      (k = 0 → w = p) ∧
      (0 < k → w = Render.update (lyN (lc k) p) (dotT p s k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have e0 : dotT p s 0 = p.cc := by
        show p.cc + (s * 0).toUInt64 = p.cc
        rw [Nat.mul_zero]
        exact UInt64.add_zero _
      refine ⟨p, ?_, ?_, ?_, fun _ => rfl, fun h => absurd h (Nat.lt_irrefl 0)⟩
      · rw [hlc0, e0]
        show p = setE (p.cc, evmin p) p
        rw [← Q.cache]
        rfl
      · rw [hlc0]; rfl
      · rw [hlc0]; exact Same.refl p
    | succ k ih =>
      intro hk
      obtain ⟨w, e, hly, S, h0, h1⟩ := ih (by omega_c)
      have hc : (dotT p s (k + 1)).toNat ≤ p.cc.toNat + s * n := by
        rw [ht (k + 1) (by omega_c)]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left s (by omega_c)) _
      have h4 := UInt64.lt_iff_toNat_lt.mp (htlt k (by omega_c))
      have el : Lcd.update_loop 10000 (lyN (lc k) p) (dotT p s (k + 1)) = lyN (lc (k + 1)) p := by
        rw [hlc (k + 1) (Nat.succ_pos k)]
        rcases Nat.eq_zero_or_pos k with hk0 | hk0
        · subst hk0
          rw [hlc0]
          exact hfirst _ hc (hmem _ hk)
        · rw [hlc k hk0]
          exact hchain (dotT p s k) (dotT p s (k + 1)) (by omega_c) hc (hmem k (by omega_c))
            (hmem (k + 1) hk)
      have S' := Same.lyN p (lc (k + 1))
      have Su := Same.update (lyN (lc (k + 1)) p) (dotT p s (k + 1))
      refine ⟨Render.update (lyN (lc (k + 1)) p) (dotT p s (k + 1)), ?_,
        (update_evs _ _).2, Su, fun h => absurd h (Nat.succ_ne_zero k), fun _ => rfl⟩
      rw [cdots_succ, e, onedot k (by omega_c) w hly S h0 h1, el]
      exact flush_zero _ ((Su.pend (S'.pixels.trans Q.r717)).trans ((S'.pend Q.r717).trans Q.pend))
  -- `catch_up`'s dot
  have hlast : n - 1 < n := by omega_c
  have en : n - 1 + 1 = n := by omega_c
  have hsk : skipped p n = setE (dotT p s (n - 1), evmin p) p := by
    have hl : (p.lcdc &&& 0x80 == 0) = false := by simpa using Q.lcd
    have e : (if p.ds then (2 : UInt64) else 1) * (n.toUInt64 - 1) = (s * (n - 1)).toUInt64 := by
      have h := skip_eq p (n - 1)
      rw [en, ← hsn, Nat.mul_comm (n - 1)] at h
      exact h
    rw [← Q.cache]
    simp only [skipped, e, hl, Bool.false_eq_true, if_false]
    rfl
  have first : (dot_core (skipped p n) Video.new).1
      = (flush (setE (dotT p s n, evmin (Lcd.update_loop 10000 p (dotT p s n)))
          (Render.update (Lcd.update_loop 10000 p (dotT p s n)) (dotT p s n))) Video.new).1 := by
    rw [hsk]
    have h := dot_gen p p s (dotT p s (n - 1)) (dotT p s n)
      (by have := htsucc (n - 1) hlast; rw [en] at this; exact this.symm) (hds p rfl) Q.lcd
      (Same.refl p) rfl Q.r717 hh hv rfl
    exact h
  obtain ⟨w, e, hly, S, h0, h1⟩ := inv (n - 1) hlast
  have second := onedot (n - 1) hlast w hly S h0 h1
  rw [en] at second
  have ec : cdots n p = (dot_core (cdots (n - 1) p) Video.new).1 := by
    have := cdots_succ (n - 1) p
    rwa [en] at this
  -- the two event loops agree
  have same : Lcd.update_loop 10000 (lyN (lc (n - 1)) p) (dotT p s n)
      = Lcd.update_loop 10000 p (dotT p s n) := by
    rcases Nat.eq_zero_or_pos (n - 1) with h0' | h0'
    · rw [h0', hlc0]; rfl
    rw [hlc _ h0']
    have h4 := UInt64.lt_iff_toNat_lt.mp (htlt (n - 1) hlast)
    rw [en] at h4
    have hak : (dotT p s (n - 1)).toNat ≤ p.cc.toNat + s * n := by
      rw [ht (n - 1) (by omega_c)]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left s (by omega_c)) _
    rw [← hloop (dotT p s (n - 1)) (dotT p s n) (by omega_c) hak (hmem (n - 1) hlast) 10000]
    exact C.settle _ (by omega_c)
  have fin : cdots n p
      = (flush (setE (dotT p s n, evmin (Lcd.update_loop 10000 p (dotT p s n)))
          (Render.update (Lcd.update_loop 10000 p (dotT p s n)) (dotT p s n))) Video.new).1 :=
    (ec.trans (congrArg (fun z => (dot_core z Video.new).1) e)).trans (second.trans
      (congrArg (fun q => (flush (setE (dotT p s n, evmin q) (Render.update q (dotT p s n)))
        Video.new).1) same))
  exact (dot_core_fst _ v Video.new).trans (first.trans fin.symm)

/-- The timing core with the edge flags cleared (`dot` clears them first). -/
theorem cdots_noEdges (n : Nat) (hn : 0 < n) (c : Core) : cdots n c = cdots n (noEdges c) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega_c⟩
  show cdots k (dot_core c Video.new).1 = cdots k (dot_core (noEdges c) Video.new).1
  have : dot_core c Video.new = dot_core (noEdges c) Video.new := rfl
  rw [this]

/-- **`catch_up n` is `n` dots**, under quick's hypothesis (`n ≤ dots_to_event`, LCD on). -/
theorem catch_up_quiet (p : Ppu) (n : Nat) (v : Video) (s : Nat) (hn : 0 < n)
    (Q : Quiet (noEdges p.toCore) n s) (C : Calls (noEdges p.toCore) n s) :
    (catch_up p n.toUInt64 v).1.toCore = (dots n p v).1.toCore := by
  have h20 : n < 2 ^ 20 := Q.short
  rw [catch_up_core p n v hn (by omega_c), dots_toCore, cdots_noEdges n hn p.toCore,
    ← quiet_core (noEdges p.toCore) n s hn rfl rfl Q C Video.new]
  have hl : (p.lcdc &&& 0x80 == 0) = false := by
    have := Q.lcd
    simpa [noEdges] using this
  have e : dot_core (skipped p.toCore n) Video.new = dot_core (skipped (noEdges p.toCore) n) Video.new := by
    have h : skipped (noEdges p.toCore) n = noEdges (skipped p.toCore n) := by
      unfold skipped noEdges
      simp only [hl, Bool.false_eq_true, if_false]
    rw [h]
    rfl
  rw [e]

/-- One dot needs no hypothesis (quick's case `best ≤ cc`, or an interrupt pending). -/
theorem catch_up_one (p : Ppu) (v : Video) :
    (catch_up p (1 : Nat).toUInt64 v).1.toCore = (dots 1 p v).1.toCore := by
  rw [catch_up_core p 1 v (by omega_c) (by omega_c), dots_toCore]
  show _ = (dot_core p.toCore Video.new).1
  have e : skipped p.toCore 1 = p.toCore := by
    have z : ∀ c : Bool, (if c then (2 : UInt64) else 1) * ((1 : Nat).toUInt64 - 1) = 0 := by
      intro c; cases c <;> rfl
    unfold skipped
    simp only [z, UInt64.add_zero]
    split <;> rfl
  rw [e]

/-- LCD off with quick's bound (`n ≤ dots_to_event`): only the first `n - 1` dots need stay inside
the frame; the last one may end it. -/
theorem catch_up_off_quiet (p : Ppu) (n : Nat) (v : Video) (hn : 0 < n) (hn' : n < 2 ^ 32)
    (hl : p.lcdc &&& 0x80 = 0)
    (hf : p.off_cycles.toNat + (n - 1) * stepN p.toCore < frameN p.toCore) :
    (catch_up p n.toUInt64 v).1.toCore = (dots n p v).1.toCore := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega_c⟩
  cases k with
  | zero => exact catch_up_one p v
  | succ k =>
    rw [catch_up_core p _ v hn (by omega_c), dots_toCore, cdots_succ]
    have hf' : p.off_cycles.toNat + (k + 1) * stepN p.toCore < frameN p.toCore := by
      simpa using hf
    rw [cdots_off k p.toCore hl hf']
    have hsk : skipped p.toCore (k + 1 + 1) =
        { p.toCore with cc := p.cc + ((k + 1) * stepN p.toCore).toUInt64,
                        off_cycles := p.off_cycles + ((k + 1) * stepN p.toCore).toUInt64 } := by
      simp only [skipped, skip_eq, hl, u8_beq_refl (0 : UInt8), if_true]
    have h : dot_core (skipped p.toCore (k + 1 + 1)) Video.new
        = dot_core (offAfter p.toCore (k + 1)) Video.new := by
      rw [hsk]
      rfl
    rw [h]

end Ratboy.Ppu.CatchUp
