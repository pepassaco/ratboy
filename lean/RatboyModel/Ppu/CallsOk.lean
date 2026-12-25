/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.CatchUpQ
import RatboyModel.Ppu.GoodCall
import RatboyModel.Ppu.LcdTheorems
/-! # `CatchUp.Calls` from the line timing

`catch_up_quiet` assumes `Calls`: every renderer call of `catch_up` and of the dots stops within its
fuel and agrees with its fast paths. Here they follow from the state's timing (`Ch`: renderer at
rest, behind the LY event by at most 1000 clocks, LY counter in range) by `runOk_timing` and
`RunBounds.fastOk`, along the chain of LY events `lyN`. -/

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

/-- The fast paths agree with the per-state machine from any state with `Bnd`. -/
theorem fastUpd_of (s : Core) (t : UInt64) (hr : s.r717_pixels = false) (hb : RunBounds.Bnd s) :
    FastUpd s t := by
  intro j
  exact RunBounds.fastOk (RunBounds.sloop_good j (runIn s t)
    (show RunBounds.Bnd (runIn s t) from hb.congr rfl rfl rfl rfl rfl rfl rfl)).1
    (sloop_r717 j _ (show (runIn s t).r717_pixels = false from hr))

/-- What a state of the LY chain satisfies. -/
structure Ch (q : Core) : Prop where
  r717 : q.r717_pixels = false
  bnd : RunBounds.Bnd q
  neg : q.cycles.toInt < 0
  lo : -(2 ^ 60) ≤ q.cycles.toInt
  sync : q.ev_ly = q.ly_time
  ly : q.ly.toNat < 154
  big : 6 * CatchUp.stepN q ≤ q.ly_time.toNat
  par : q.ds = true → q.now.toNat % 2 = q.ly_time.toNat % 2
  le : q.now.toNat ≤ q.ly_time.toNat
  far : q.ly_time.toNat ≤ q.now.toNat + 1000

/-- A renderer call from a chain state to a clock between its renderer clock and its LY event. -/
theorem Ch.call {q : Core} (h : Ch q) (t : UInt64) (h1 : q.now.toNat ≤ t.toNat)
    (h2 : t.toNat ≤ q.ly_time.toNat) (hb : q.ly_time.toNat < 2 ^ 61) : RunOk q t ∧ FastUpd q t :=
  ⟨runOk_timing q t h.r717 h.lo h.neg h1 h2 (by have := h.far; omega_c) h.ly h.big hb h.par,
    fastUpd_of q t h.r717 h.bnd⟩

/-- The state after an LY event, from the rendered state. -/
def lyFin (u : Core) : Core := { Lycnt.ly_event u with ev_ly := (Lycnt.ly_event u).ly_time }

theorem lyStep_eq (q : Core) : lyStep q = lyFin (Render.update q q.ev_ly) := rfl

/-- One LY event keeps `Ch`; the renderer ends within one step before the event. -/
theorem lyStep_ch (q : Core) (h : Ch q) (hb : q.ly_time.toNat + 912 < 2 ^ 61) :
    Ch (lyStep q) ∧ q.ly_time.toNat < (lyStep q).now.toNat + stepN q ∧
    (lyStep q).now.toNat ≤ q.ly_time.toNat ∧
    (lyStep q).ly_time.toNat = q.ly_time.toNat + 456 * stepN q ∧ (lyStep q).ds = q.ds := by
  have ht : q.ev_ly.toNat = q.ly_time.toNat := by rw [h.sync]
  have hle := h.le
  have hfar := h.far
  obtain ⟨_, hn, hb1, hb2, hneg, hno, hrun, hbnd⟩ := upd_fwd q q.ev_ly h.r717 h.bnd h.lo h.neg
    (by omega_c) (by omega_c) (by omega_c) h.ly h.big (by omega_c) h.par
  have v := update_lcdView q q.ev_ly
  have eT : (Render.update q q.ev_ly).ly_time = q.ly_time := congrArg LcdView.ly_time v
  have eL : (Render.update q q.ev_ly).ly = q.ly := congrArg LcdView.ly v
  have eD : (Render.update q q.ev_ly).ds = q.ds := congrArg LcdView.ds v
  have eR : (Render.update q q.ev_ly).r717_pixels = q.r717_pixels := congrArg LcdView.r717_pixels v
  have hly := LcdTheorems.ly_event_ly_toNat (Render.update q q.ev_ly) (by rw [eL]; exact h.ly)
  rw [lyStep_eq]
  generalize Render.update q q.ev_ly = u at hn hb1 hb2 hneg hno hrun hbnd eT eL eD eR hly
  have hB : RunBounds.Bnd (lyFin u) := hbnd.congr rfl rfl rfl rfl rfl rfl rfl
  have fN : (lyFin u).now = u.now := rfl
  have fC : (lyFin u).cycles = u.cycles := rfl
  have fT : (lyFin u).ly_time = u.ly_time + Lycnt.line_time u := rfl
  have fL : (lyFin u).ly = (Lycnt.ly_event u).ly := rfl
  have fD : (lyFin u).ds = u.ds := rfl
  have fR : (lyFin u).r717_pixels = u.r717_pixels := rfl
  have fE : (lyFin u).ev_ly = (lyFin u).ly_time := rfl
  rw [← fL] at hly
  have hs := stepN_cases q
  have hlt : (lyFin u).ly_time.toNat = q.ly_time.toNat + 456 * stepN q := by
    rw [fT, UInt64.toNat_add, eT]
    have : (Lycnt.line_time u).toNat = 456 * stepN q := by
      unfold Lycnt.line_time stepN; rw [eD]; cases q.ds <;> rfl
    rw [this]; omega_c
  have hds : (lyFin u).ds = q.ds := fD.trans eD
  have hbg := h.big
  have hlo : -(2 ^ 60) ≤ u.cycles.toInt := by
    have := h.lo
    by_cases hc : q.cycles.toInt + budget q q.ev_ly < 0
    · rw [hno hc]; omega_c
    · have := hrun (by omega_c); omega_c
  refine ⟨⟨fR.trans (eR.trans h.r717), hB, by rw [fC]; exact hneg, by rw [fC]; exact hlo,
    fE, by omega_c, by
      rw [show CatchUp.stepN (lyFin u) = CatchUp.stepN q by unfold CatchUp.stepN; rw [hds]]; omega_c, ?_, ?_, ?_⟩, ?_, ?_, hlt, hds⟩
  · intro hd
    rw [hds] at hd
    have h2 : stepN q = 2 := by unfold stepN; rw [hd]; rfl
    have := h.par hd
    rw [hlt, fN, hn, h2]; omega_c
  · rw [hlt, fN, hn]; omega_c
  · rw [hlt, fN, hn]; rcases hs with x | x <;> rw [x] at hb2 ⊢ <;> omega_c
  · rw [fN, hn]; omega_c
  · rw [fN, hn]; omega_c

/-- The chain of LY events keeps `Ch`. -/
theorem lyN_ch (p : Core) (h : Ch p) : ∀ j, p.ly_time.toNat + 912 * j + 912 < 2 ^ 61 →
    Ch (lyN j p) ∧ (lyN j p).ly_time.toNat = p.ly_time.toNat + j * (456 * stepN p) ∧
    (lyN j p).ds = p.ds ∧ (0 < j → (lyN j p).now.toNat ≤ p.ly_time.toNat + (j - 1) * (456 * stepN p)) := by
  intro j
  induction j with
  | zero => intro _; exact ⟨h, by show p.ly_time.toNat = _; omega_c, rfl, fun h => absurd h (Nat.lt_irrefl 0)⟩
  | succ j ih =>
    intro hb
    obtain ⟨c, e, d, _⟩ := ih (by omega_c)
    have hs : stepN (lyN j p) = stepN p := by unfold stepN; rw [d]
    have hs2 := stepN_cases p
    have hj : j * (456 * stepN p) ≤ 912 * j := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right j (by rcases hs2 with x | x <;> rw [x] <;> omega_c)
    obtain ⟨c', _, hn, e', d'⟩ := lyStep_ch (lyN j p) c (by omega_c)
    refine ⟨c', ?_, d'.trans d, fun _ => ?_⟩
    · show (lyStep (lyN j p)).ly_time.toNat = _
      rw [e', e, hs, Nat.add_mul, Nat.one_mul]; omega_c
    · show (lyStep (lyN j p)).now.toNat ≤ _
      rw [show j + 1 - 1 = j by omega_c, ← e]; exact hn

theorem le_evmin (q : Core) (x : Nat) (h1 : x ≤ q.ev_ly.toNat)
    (h2 : ∀ i < NUM_EVENTS, x ≤ (q.evAt i).toNat) : x ≤ (evmin q).toNat := by
  rcases (go_le q NUM_EVENTS 0 q.ev_ly).2.2 with e | ⟨j, _, hj, e⟩
  · unfold evmin; rw [e]; exact h1
  · unfold evmin; rw [e]; exact h2 j (by omega_c)

/-- **`Calls.ly` and `Calls.dot`** from `Ch` at the start state. -/
theorem calls_ly_dot (p : Core) (n s : Nat) (Q : Quiet p n s) (H : Ch p) (hroom : p.ly_time.toNat < 2 ^ 60 + 2 ^ 20) :
    (∀ j, j < lyCount p s (dotT p s n) →
      RunOk (lyN j p) (lyN j p).ev_ly ∧ FastUpd (lyN j p) (lyN j p).ev_ly) ∧
    (∀ k, 0 < k → k < n → p.now.toNat ≤ (dotT p s k).toNat →
      let q := lyN (lyCount p s (dotT p s k)) p
      let t := if dotT p s (k + 1) < evmin q then dotT p s (k + 1) else evmin q
      RunOk q t ∧ FastUpd q (dotT p s k) ∧ FastUpd q t ∧ FastUpd (Render.update q (dotT p s k)) t) := by
  have hsn : s = stepN p := Q.step
  have hs2 : s = 1 ∨ s = 2 := hsn ▸ stepN_cases p
  have hn20 := Q.short
  have hw := Q.wrap
  have hsync : p.ev_ly.toNat = p.ly_time.toNat := by rw [H.sync]
  have hsn2 : s * n ≤ 2 * n := Nat.mul_le_mul_right n (by omega_c)
  have ht : ∀ k, k ≤ n → (dotT p s k).toNat = p.cc.toNat + s * k := by
    intro k hk
    have : s * k ≤ s * n := Nat.mul_le_mul_left s hk
    show (p.cc + (s * k).toUInt64).toNat = _
    simp only [Nat.toUInt64_eq, UInt64.toNat_add, UInt64.toNat_ofNat']
    omega_c
  have hahead := Q.ahead
  have hsoon := Q.soon
  -- the number of LY events up to a clock of the window
  have hcount : ∀ a : UInt64, a.toNat ≤ p.cc.toNat + s * n → lyCount p s a ≤ 6000 ∧
      (0 < lyCount p s a → p.ev_ly.toNat + (lyCount p s a - 1) * (456 * s) ≤ a.toNat) := by
    intro a ha
    unfold lyCount
    split
    · exact ⟨by omega_c, fun h => absurd h (Nat.lt_irrefl 0)⟩
    · rename_i hlt
      have h1 : a.toNat - p.ev_ly.toNat ≤ 2 * 2 ^ 20 := by omega_c
      have h2 : (a.toNat - p.ev_ly.toNat) / (456 * s) ≤ 2 * 2 ^ 20 / 456 :=
        Nat.le_trans (Nat.div_le_div_left (by omega_c) (by omega_c)) (Nat.div_le_div_right h1)
      refine ⟨by omega_c, fun _ => ?_⟩
      have := Nat.div_mul_le_self (a.toNat - p.ev_ly.toNat) (456 * s)
      rw [Nat.add_sub_cancel]
      omega_c
  have hchain : ∀ j, j ≤ 6000 → Ch (lyN j p) ∧
      (lyN j p).ly_time.toNat = p.ly_time.toNat + j * (456 * s) ∧
      (0 < j → (lyN j p).now.toNat ≤ p.ly_time.toNat + (j - 1) * (456 * s)) := by
    intro j hj
    have := lyN_ch p H j (by omega_c)
    rw [← hsn] at this
    exact ⟨this.1, this.2.1, this.2.2.2⟩
  have hbig : ∀ j, j ≤ 6000 → (lyN j p).ly_time.toNat < 2 ^ 61 := by
    intro j hj
    rw [(hchain j hj).2.1]
    have : j * (456 * s) ≤ 6000 * 912 := Nat.mul_le_mul hj (by omega_c)
    omega_c
  have hevly : ∀ j, (lyN j p).ev_ly = (lyN j p).ly_time := fun j => (lyN_ev_ly p H.sync j).1
  refine ⟨fun j hj => ?_, fun k hk0 hk hpa => ?_⟩
  · have hc := (hcount (dotT p s n) (by rw [ht n (Nat.le_refl _)]; exact Nat.le_refl _)).1
    have C := (hchain j (by omega_c)).1
    rw [hevly]
    exact C.call _ C.le (Nat.le_refl _) (hbig j (by omega_c))
  · have hak : (dotT p s k).toNat ≤ p.cc.toNat + s * n := by
      rw [ht k (by omega_c)]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left s (by omega_c)) _
    have hk1 := ht k (by omega_c)
    have hk2 := ht (k + 1) hk
    have hsk1 : s * 1 ≤ s * k := Nat.mul_le_mul_left s hk0
    have hsk2 : s * (k + 1) = s * k + s := by rw [Nat.mul_add, Nat.mul_one]
    have hskn : s * k ≤ (n - 1) * s := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right s (by omega_c)
    obtain ⟨hc6, hcl⟩ := hcount _ hak
    generalize hm : lyCount p s (dotT p s k) = m at hc6 hcl
    obtain ⟨C, hT, hN⟩ := hchain m hc6
    have S := Same.lyN p m
    -- the renderer clock of `q` is behind every event and the next dot
    have hev : ∀ i < NUM_EVENTS, p.cc.toNat + s * k < ((lyN m p).evAt i).toNat := by
      intro i hi
      have : (lyN m p).evAt i = p.evAt i := by unfold Core.evAt; rw [S.ev]
      rw [this]; have := Q.ev i hi; omega_c
    have hnq : (lyN m p).now.toNat ≤ p.cc.toNat + s * k + 1 ∧
        (lyN m p).now.toNat ≤ p.cc.toNat + s * (k + 1) := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0
        show p.now.toNat ≤ _ ∧ p.now.toNat ≤ _
        omega_c
      · have := hN h0; have := hcl h0; omega_c
    have hnev : (lyN m p).now.toNat ≤ (evmin (lyN m p)).toNat := by
      refine le_evmin _ _ (by rw [hevly]; exact C.le) (fun i hi => ?_)
      have := hev i hi
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0
        show p.now.toNat ≤ _
        omega_c
      · omega_c
    have hmly : (evmin (lyN m p)).toNat ≤ (lyN m p).ly_time.toNat := by
      rw [← hevly]; exact evmin_le_ly _
    simp only
    have htt : (lyN m p).now.toNat ≤ (if dotT p s (k + 1) < evmin (lyN m p) then dotT p s (k + 1)
        else evmin (lyN m p)).toNat ∧ (if dotT p s (k + 1) < evmin (lyN m p) then dotT p s (k + 1)
        else evmin (lyN m p)).toNat ≤ (lyN m p).ly_time.toNat := by
      split
      · rename_i h; have := UInt64.lt_iff_toNat_lt.mp h; omega_c
      · exact ⟨hnev, hmly⟩
    have Cq := C.call _ htt.1 htt.2 (hbig m hc6)
    refine ⟨Cq.1, fastUpd_of _ _ C.r717 C.bnd, Cq.2, fastUpd_of _ _ ?_ (RunBounds.update_bnd _ _ C.bnd)⟩
    exact (Same.update _ _).pixels.trans C.r717

/-- **`Calls`** from `Ch` at the start state and the event loop's settling. -/
theorem calls_of (p : Core) (n s : Nat) (Q : Quiet p n s) (H : Ch p) (hroom : p.ly_time.toNat < 2 ^ 60 + 2 ^ 20)
    (settle : ∀ f, 10000 ≤ f → Lcd.update_loop f p (dotT p s n) = Lcd.update_loop 10000 p (dotT p s n)) :
    Calls p n s :=
  have A := calls_ly_dot p n s Q H hroom
  ⟨A.1, A.2, settle⟩

end Ratboy.Ppu.CatchUp
