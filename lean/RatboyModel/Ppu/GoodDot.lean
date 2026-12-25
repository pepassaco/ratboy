/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.GoodCall
import RatboyModel.Ppu.QuickLaws
import RatboyModel.Ppu.QuickObs
/-! The renderer at rest through an event loop: the invariant `LI c` (target clock `c`) is kept
by every step of `Lcd.update_loop` (renderer call to the event, then the LY event or a memory event),
given that a memory event schedules nothing before its own time (`MemStep`). -/

namespace Ratboy.Ppu.GoodDot
open Ratboy.Ppu Ratboy.Ppu.CatchUp

theorem kept_fields {p q : Core} (h : q.kept = p.kept) :
    q.ly = p.ly ∧ q.ly_time = p.ly_time ∧ q.ev_ly = p.ev_ly ∧ q.ev = p.ev ∧ q.ds = p.ds ∧
      q.cc = p.cc ∧ q.r717_pixels = p.r717_pixels ∧ q.lcdc = p.lcdc := by
  have v := congrArg Kept.view h
  exact ⟨congrArg LcdView.ly v, congrArg LcdView.ly_time v, congrArg LcdView.ev_ly v,
    congrArg LcdView.ev v, congrArg LcdView.ds v, congrArg LcdView.cc v,
    congrArg LcdView.r717_pixels v, congrArg LcdView.lcdc v⟩

theorem evAt_of_ev {p q : Core} (h : q.ev = p.ev) (i : Nat) : q.evAt i = p.evAt i := by
  unfold Core.evAt; rw [h]

/-- The loop invariant for target clock `c`. -/
structure LI (c : UInt64) (B : Nat) (p : Core) : Prop where
  r717 : p.r717_pixels = false
  bnd : RunBounds.Bnd p
  ly : p.ly.toNat < 154
  evly : p.ev_ly = p.ly_time
  neg : p.cycles.toInt < 0
  lo : (p.now.toNat : Int) - stepN p * p.cycles.toInt + 456 * stepN p + 8 ≤ B + 2 ^ 20
  lag : p.now.toNat ≤ c.toNat + 8
  lead : c.toNat ≤ p.now.toNat + 16
  nowly : p.now.toNat ≤ p.ly_time.toNat
  soon : p.ly_time.toNat ≤ B
  big : 6 * CatchUp.stepN p ≤ p.ly_time.toNat
  par : p.ds = true → p.now.toNat % 2 = p.ly_time.toNat % 2
  evs : ∀ i < NUM_EVENTS, p.now.toNat ≤ (p.evAt i).toNat
  room : c.toNat < 2 ^ 60
  /-- the LYC slot holds `lyc_time` -/
  lyc : p.evAt 3 = p.lyc_time
  /-- the bound on `ly_time` leaves room for one more line after `c` -/
  b1 : c.toNat + 456 * stepN p ≤ B
  b2 : B ≤ c.toNat + 920
  sz : p.ev.size = 8
  /-- no slot is more than a line before the LY event -/
  lyev : p.ly_time.toNat ≤ (p.evAt 3).toNat + 456 * stepN p
  /-- at single speed the LY event stays within `B - 6` (the entry bound) or a line after `c` -/
  soon1 : p.ds = false → p.ly_time.toNat + 6 ≤ B ∨ p.ly_time.toNat ≤ c.toNat + 456
  /-- the renderer's next action is near the unit's clock, in proportion to the dot length (this is
  what a speed switch keeps), and the target is near the unit's clock -/
  cyc : c.toNat ≤ p.cc.toNat + 16 ∧ (p.now.toNat : Int) - stepN p * p.cycles.toInt ≤ p.cc.toNat + 2 ^ 18 * stepN p
  /-- at double speed the unit's clock is on the dot grid -/
  cpar : p.ds = true → p.cc.toNat % 2 = p.ly_time.toNat % 2

theorem kept_lyc {p q : Core} (h : q.kept = p.kept) : q.lyc_time = p.lyc_time :=
  congrArg LcdView.lyc_time (congrArg Kept.view h)

theorem LI.cyc_lo {c : UInt64} {B : Nat} {p : Core} (h : LI c B p) : -(2 ^ 21) ≤ p.cycles.toInt := by
  have h1 := h.lo; have h2 := h.lead; have h3 := h.lag; have h4 := h.b2
  rcases stepN_cases p with e | e <;> rw [e] at h1 <;> push_cast at h1 <;> omega

/-- A forward renderer call to `t ≤ c`, `t` at most the LY event and every event. -/
theorem li_update {c : UInt64} {B : Nat} {q : Core} (h : LI c B q) (t : UInt64) (ht : q.now.toNat ≤ t.toNat)
    (htl : t.toNat ≤ q.ly_time.toNat) (htc : t.toNat ≤ c.toNat)
    (hev : ∀ i < NUM_EVENTS, t.toNat ≤ (q.evAt i).toNat) :
    LI c B (Render.update q t) ∧ (Render.update q t).kept = q.kept ∧
      (Render.update q t).now.toNat ≤ t.toNat ∧ t.toNat < (Render.update q t).now.toNat + stepN q ∧
      q.now.toNat ≤ (Render.update q t).now.toNat := by
  have hcl := h.cyc_lo
  have hsn := h.soon; have hle := h.lead; have hro := h.room; have hb2 := h.b2
  obtain ⟨hk, hn, hb1, hb2, hneg, hnr, hr, hbnd⟩ := upd_fwd q t h.r717 h.bnd (by omega) h.neg ht htl
    (by omega) h.ly h.big (by omega) h.par
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, _⟩ := kept_fields hk
  have hs : stepN (Render.update q t) = stepN q := by unfold stepN; rw [e5]
  have hlo := h.lo; have hb1' := h.b1
  have hss := stepN_cases q
  have hnn : q.now.toNat ≤ (Render.update q t).now.toNat := by rw [hn]; exact Nat.le_add_right _ _
  have hnt : (Render.update q t).now.toNat ≤ t.toNat := by
    rw [hn]; generalize stepN q * budget q t = m at hb1 ⊢; clear hlo hss hcl hnr hr hb2 hn hnn; omega
  have hlt : t.toNat < (Render.update q t).now.toNat + stepN q := by
    rw [hn]; generalize stepN q * budget q t = m at hb2 ⊢; clear hlo hss hcl hnr hr hb1 hn hnn hnt; omega
  clear hb1 hb2
  refine ⟨⟨by rw [e7]; exact h.r717, hbnd, by rw [e1]; exact h.ly, by rw [e3, e2]; exact h.evly, hneg,
    ?_, by omega, by omega, by rw [e2]; omega, by rw [e2]; exact h.soon,
    by rw [hs, e2]; exact h.big, ?_, fun i hi => ?_, h.room, by rw [evAt_of_ev e4, kept_lyc hk]; exact h.lyc, by rw [hs]; exact h.b1, h.b2,
    by rw [e4]; exact h.sz, by rw [e2, evAt_of_ev e4, hs]; exact h.lyev,
    fun hd => by rw [e2]; rw [e5] at hd; exact h.soon1 hd, ⟨by rw [e6]; exact h.cyc.1, ?_⟩,
    fun hd => by rw [e6, e2]; rw [e5] at hd; exact h.cpar hd⟩,
    hk, hnt, hlt, hnn⟩
  · rw [hs]
    by_cases hc : q.cycles.toInt + budget q t < 0
    · rw [hnr hc, hn]; push_cast; rw [Int.mul_add]; omega
    · have := hr (by omega)
      rcases hss with e | e <;> rw [e] <;> push_cast <;> omega
  · intro hd
    rw [e5] at hd
    have h2 : stepN q = 2 := by unfold stepN; rw [hd]; rfl
    rw [e2, hn, h2, ← h.par hd]; omega
  · rw [evAt_of_ev e4]; have := hev i hi; omega
  · rw [hs, e6]
    have hcy := h.cyc
    by_cases hc : q.cycles.toInt + budget q t < 0
    · rw [hnr hc, hn]; have h2 := hcy.2; push_cast; rw [Int.mul_add]; omega
    · have := hr (by omega)
      have h1 := hcy.1
      rcases hss with e | e <;> rw [e] <;> push_cast <;> omega

theorem ly_event_lt (q : Core) (h : q.ly.toNat < 154) : (Lycnt.ly_event q).ly.toNat < 154 := by
  show (if (q.ly + 1).toUInt64 == LINES_PER_FRAME then 0 else q.ly + 1).toNat < 154
  split
  · decide
  · rename_i hne
    have e : (q.ly + 1).toNat = q.ly.toNat + 1 := by
      rw [UInt8.toNat_add]; show (_ + 1) % 256 = _; omega
    have : (q.ly + 1).toNat ≠ 154 := by
      intro e'
      apply hne
      have : (q.ly + 1).toUInt64 = LINES_PER_FRAME := by
        apply UInt64.toNat_inj.mp; rw [UInt8.toNat_toUInt64, e']; rfl
      rw [this]; exact decide_eq_true rfl
    omega

/-- `LI c` after a step that moves `ly_time` by one line and keeps the clock and renderer. -/
theorem LI.line {c : UInt64} {B : Nat} {q : Core} (h : LI c B q) (r : Core) (e1 : r.now = q.now) (e2 : r.cycles = q.cycles)
    (e3 : r.ds = q.ds) (e4 : r.ev = q.ev) (e5 : r.r717_pixels = q.r717_pixels) (hb : RunBounds.Bnd r)
    (hly : r.ly.toNat < 154) (hevly : r.ev_ly = r.ly_time) (e6 : r.lyc_time = q.lyc_time)
    (hlt : r.ly_time.toNat = q.ly_time.toNat + 456 * stepN q) (htc : q.ly_time.toNat ≤ c.toNat)
    (hev : ∀ i < NUM_EVENTS, q.ly_time.toNat ≤ (q.evAt i).toNat) (ecc : r.cc = q.cc) : LI c B r := by
  have hs : stepN r = stepN q := by unfold stepN; rw [e3]
  have hss := stepN_cases q
  have hl := h.lo; have hn := h.nowly; have hbg := h.big; have hb1 := h.b1
  refine ⟨by rw [e5]; exact h.r717, hb, hly, hevly, by rw [e2]; exact h.neg, by rw [e1, e2, hs]; exact hl,
    by rw [e1]; exact h.lag, by rw [e1]; exact h.lead, by rw [e1, hlt]; omega,
    by rw [hlt]; rcases hss with e | e <;> rw [e] <;> omega, by rw [hlt]; omega, fun hd => ?_,
    fun i hi => by rw [e1, evAt_of_ev e4]; exact Nat.le_trans h.nowly (hev i hi), h.room,
    by rw [evAt_of_ev e4, e6]; exact h.lyc, by rw [hs]; exact h.b1, h.b2, by rw [e4]; exact h.sz,
    by rw [hlt, evAt_of_ev e4, hs]; have := hev 3 (by decide); omega,
    fun hd => Or.inr (by
      have h1 : stepN q = 1 := by unfold stepN; rw [← e3, hd]; rfl
      rw [hlt, h1]; omega), by rw [e1, e2, ecc, hs]; exact h.cyc, fun hd => by
      rw [e3] at hd
      have h2 : stepN q = 2 := by unfold stepN; rw [hd]; rfl
      rw [ecc, hlt, h2]; have := h.cpar hd; omega⟩
  rw [e3] at hd
  have h2 : stepN q = 2 := by unfold stepN; rw [hd]; rfl
  rw [e1, hlt, h2]; have := h.par hd; omega

/-- The LY event, right after the renderer call to it. -/
theorem li_ly {c : UInt64} {B : Nat} {q : Core} (h : LI c B q) (htc : q.ly_time.toNat ≤ c.toNat)
    (hev : ∀ i < NUM_EVENTS, q.ly_time.toNat ≤ (q.evAt i).toNat) :
    LI c B { Lycnt.ly_event q with ev_ly := (Lycnt.ly_event q).ly_time } := by
  have hro := h.room; have hsn := h.soon; have hb2 := h.b2
  have hlt : (Lycnt.ly_event q).ly_time.toNat = q.ly_time.toNat + 456 * stepN q := by
    have e : (Lycnt.ly_event q).ly_time = q.ly_time + Lycnt.line_time q := rfl
    rw [e, UInt64.toNat_add]
    unfold Lycnt.line_time stepN
    cases hd : q.ds
    · simp only [Bool.false_eq_true, if_false]; show (_ + 456) % _ = _; omega
    · simp only [if_true]; show (_ + 912) % _ = _; omega
  exact h.line _ rfl rfl rfl rfl rfl (h.bnd.congr rfl rfl rfl rfl rfl rfl rfl) (ly_event_lt q h.ly) rfl rfl hlt
    htc hev rfl

/-- What a memory event must keep (to be discharged from the event lemmas): from a state satisfying
`LI c` whose events are all at or after `t = ev[idx] ≤ c` (and the clock at most `t`), the event leaves
`LI c`. -/
def MemStep (c : UInt64) (B : Nat) : Prop :=
  ∀ (q : Core) (idx : Nat) (t : UInt64), LI c B q → idx < NUM_EVENTS → q.evAt idx = t →
    t.toNat ≤ c.toNat → t.toNat < q.ly_time.toNat → (∀ i < NUM_EVENTS, t.toNat ≤ (q.evAt i).toNat) →
    q.now.toNat ≤ t.toNat → t.toNat < q.now.toNat + stepN q → LI c B (Lcd.mem_event q idx t)

/-- **The event loop keeps `LI c`.** -/
theorem loop_inv (c : UInt64) (B : Nat) (ms : MemStep c B) :
    ∀ (f : Nat) (q : Core), LI c B q → LI c B (Lcd.update_loop f q c) := by
  intro f
  induction f with
  | zero => intro q h; exact h
  | succ f ih =>
    intro q h
    have M := nme_le q NUM_EVENTS 0 DISABLED 0
    have hmin : ∀ i < NUM_EVENTS, (Lcd.next_mem_event q).1.toNat ≤ (q.evAt i).toNat :=
      fun i hi => M.2.1 i (Nat.zero_le _) (by omega)
    have hro := h.room
    by_cases hf : q.ev_ly ≤ (Lcd.next_mem_event q).1
    · by_cases hct : c < q.ev_ly
      · rw [Lcd.update_loop]; simp only [if_pos hf, if_pos hct]; exact h
      · rw [Lcd.update_loop]; simp only [if_pos hf, if_neg hct]
        have hf' := UInt64.le_iff_toNat_le.mp hf
        have hc' : q.ev_ly.toNat ≤ c.toNat := by
          have := mt UInt64.lt_iff_toNat_lt.mpr hct; omega
        rw [h.evly] at hf' hc' ⊢
        have hev : ∀ i < NUM_EVENTS, q.ly_time.toNat ≤ (q.evAt i).toNat :=
          fun i hi => Nat.le_trans hf' (hmin i hi)
        obtain ⟨L, hk, _, _, _⟩ := li_update h q.ly_time h.nowly (Nat.le_refl _) hc' hev
        obtain ⟨_, e2, _, e4, _, _, _, _⟩ := kept_fields hk
        apply ih
        exact li_ly L (by rw [e2]; exact hc') (fun i hi => by rw [e2, evAt_of_ev e4]; exact hev i hi)
    · by_cases hct : c < (Lcd.next_mem_event q).1
      · rw [Lcd.update_loop]; simp only [if_neg hf, if_pos hct]; exact h
      · rw [Lcd.update_loop]; simp only [if_neg hf, if_neg hct]
        have hf' : (Lcd.next_mem_event q).1.toNat < q.ev_ly.toNat := by
          have := mt UInt64.le_iff_toNat_le.mpr hf; omega
        have hc' : (Lcd.next_mem_event q).1.toNat ≤ c.toNat := by
          have := mt UInt64.lt_iff_toNat_lt.mpr hct; omega
        rw [h.evly] at hf'
        rcases next_mem_event_val q with ⟨a, _⟩ | ⟨a, b⟩
        · exfalso; rw [a] at hc'
          have : DISABLED.toNat = 2 ^ 64 - 1 := rfl
          omega
        · have hnt : q.now.toNat ≤ (Lcd.next_mem_event q).1.toNat := by
            rw [a]; exact h.evs _ b
          obtain ⟨L, hk, hn1, hn2, _⟩ := li_update h _ hnt (by omega) hc' hmin
          obtain ⟨_, e2, _, e4, e5, _, _, _⟩ := kept_fields hk
          have hs : stepN (Render.update q (Lcd.next_mem_event q).1) = stepN q := by unfold stepN; rw [e5]
          apply ih
          exact ms _ _ _ L b (by rw [evAt_of_ev e4]; exact a.symm) hc' (by rw [e2]; exact hf')
            (fun i hi => by rw [evAt_of_ev e4]; exact hmin i hi) hn1 (by rw [hs]; exact hn2)

/-- **The last renderer call of a dot** (to the new clock `c`): forward, or (single speed only) a rewind
of at most 2. -/
theorem li_final {c : UInt64} {B : Nat} {q : Core} (h : LI c B q) (hds2 : q.ds = true → 2 ≤ c.toNat)
    (hly : c.toNat < q.ly_time.toNat) (hev : ∀ i < NUM_EVENTS, c.toNat < (q.evAt i).toNat) :
    (Render.update q c).kept = q.kept ∧ (Render.update q c).now.toNat ≤ c.toNat ∧
      c.toNat < (Render.update q c).now.toNat + stepN q ∧ (Render.update q c).cycles.toInt < 0 ∧
      ((Render.update q c).now.toNat : Int) - stepN q * (Render.update q c).cycles.toInt + 456 * stepN q + 8 ≤
        B + 2 ^ 20 ∧
      RunBounds.Bnd (Render.update q c) ∧
      (q.ds = true → (Render.update q c).now.toNat % 2 = q.ly_time.toNat % 2) := by
  have hro := h.room; have hlg := h.lag; have hcl := h.cyc_lo
  by_cases hn : q.now.toNat ≤ c.toNat
  · obtain ⟨L, hk, h1, h2, _⟩ := li_update h c hn (by omega) (Nat.le_refl _) (fun i hi => by have := hev i hi; omega)
    obtain ⟨_, e2, _, _, e5, _, _, _⟩ := kept_fields hk
    have hs : stepN (Render.update q c) = stepN q := by unfold stepN; rw [e5]
    have hlo := L.lo
    rw [hs] at hlo
    refine ⟨hk, h1, h2, L.neg, hlo, L.bnd, fun hd => ?_⟩
    rw [← e2]; exact L.par (by rw [e5]; exact hd)
  · obtain ⟨n', c', he, h1, h2, h3, h4, _⟩ := upd_bwd q c h.neg (by omega) (by omega) (by show _ ≤ _ + 8; omega) (by omega) hds2
    rw [he]
    refine ⟨rfl, h1, h2, h4, ?_, h.bnd.congr rfl rfl rfl rfl rfl rfl rfl, fun hd => ?_⟩
    · show (n'.toNat : Int) - stepN q * c'.toInt + 456 * stepN q + 8 ≤ _
      rw [h3]; exact h.lo
    · show n'.toNat % 2 = q.ly_time.toNat % 2
      have h2' : stepN q = 2 := by unfold stepN; rw [hd]; rfl
      rw [h2'] at h3
      have := h.par hd
      omega

/-- The last renderer call keeps `cyc`. -/
theorem li_final_cyc {c : UInt64} {B : Nat} {q : Core} (h : LI c B q) (hds2 : q.ds = true → 2 ≤ c.toNat)
    (hly : c.toNat < q.ly_time.toNat) (hev : ∀ i < NUM_EVENTS, c.toNat < (q.evAt i).toNat) :
    ((Render.update q c).now.toNat : Int) - stepN q * (Render.update q c).cycles.toInt ≤
      q.cc.toNat + 2 ^ 18 * stepN q := by
  have hro := h.room; have hlg := h.lag; have hcl := h.cyc_lo
  by_cases hn : q.now.toNat ≤ c.toNat
  · obtain ⟨L, hk, _⟩ := li_update h c hn (by omega) (Nat.le_refl _) (fun i hi => by have := hev i hi; omega)
    obtain ⟨_, _, _, _, e5, e6, _, _⟩ := kept_fields hk
    have hs : stepN (Render.update q c) = stepN q := by unfold stepN; rw [e5]
    have := L.cyc.2
    rw [hs, e6] at this
    exact this
  · obtain ⟨n', c', he, _, _, h3, _⟩ := upd_bwd q c h.neg (by omega) (by omega) (by show _ ≤ _ + 8; omega) (by omega) hds2
    rw [he]
    show (n'.toNat : Int) - stepN q * c'.toInt ≤ _
    rw [h3]; exact h.cyc.2

/-- `flush` only empties the pixel queue. -/
theorem flush_shape (p : Core) (v : Video) : ∃ px, (Ppu.flush p v).1 = { p with pend_px := px, pend_n := 0 } := by
  have key : ∀ (n i : Nat) (q : Core) (w : Video), ∃ px, (Ppu.flush_go n i q w).1 = { q with pend_px := px } := by
    intro n
    induction n with
    | zero => intro i q w; exact ⟨q.pend_px, rfl⟩
    | succ n ih =>
      intro i q w
      unfold Ppu.flush_go
      split
      · obtain ⟨px, e⟩ := ih (i + 1) { q with pend_px := q.pend_px.set! i 0 } _
        exact ⟨px, e⟩
      · exact ⟨q.pend_px, rfl⟩
  obtain ⟨px, e⟩ := key 256 0 p v
  refine ⟨px, ?_⟩
  unfold Ppu.flush
  simp only []
  rw [e]

/-! ## One dot with the LCD on -/

/-- The renderer and LCD timing between dots (LCD on). `now` may run up to 2 ahead of `cc` (after
`sync_ahead`). -/
structure Tm (p : Core) : Prop where
  neg : p.cycles.toInt < 0
  lo : (p.now.toNat : Int) - stepN p * p.cycles.toInt ≤ p.cc.toNat + 2 ^ 20
  lag : p.now.toNat ≤ p.cc.toNat + 8
  lead : p.cc.toNat ≤ p.now.toNat + 2
  /-- the LY event is not before the clock (it is at the clock right after leaving double speed) -/
  ahead : p.cc.toNat ≤ p.ly_time.toNat
  nowly : p.now.toNat < p.ly_time.toNat
  soon : p.ly_time.toNat ≤ p.cc.toNat + 456 * stepN p + 8
  big : 6 * CatchUp.stepN p ≤ p.ly_time.toNat
  par : p.ds = true → p.now.toNat % 2 = p.ly_time.toNat % 2
  /-- no event is before the renderer clock (one can be up to the clock right after leaving double speed) -/
  evs : ∀ i < NUM_EVENTS, p.now.toNat ≤ (p.evAt i).toNat
  /-- at double speed the renderer clock is not ahead of the next dot's clock -/
  dsl : p.ds = true → p.now.toNat ≤ p.cc.toNat + 8
  lyc : p.evAt 3 = p.lyc_time
  sz : p.ev.size = 8
  lyev : p.ly_time.toNat ≤ (p.evAt 3).toNat + 456 * stepN p
  /-- at single speed the LY event is at most a line and 2 after the clock -/
  soon1 : p.ds = false → p.ly_time.toNat ≤ p.cc.toNat + 456 + 2
  /-- the renderer's next action is near the clock, in proportion to the dot length -/
  cyc : (p.now.toNat : Int) - stepN p * p.cycles.toInt ≤ p.cc.toNat + 2 ^ 18 * stepN p
  /-- at double speed the clock is on the dot grid (so leaving double speed lands on the clock) -/
  cpar : p.ds = true → p.cc.toNat % 2 = p.ly_time.toNat % 2

/-- The state a dot starts its LCD work from. -/
def dotIn (p : Core) : Core :=
  { p with hblank_edge := false, vblank_edge := false, cc := p.cc + (if p.ds then 2 else 1) }

theorem dot_core_on (p : Core) (v : Video) (hl : (p.lcdc &&& 0x80 == 0) = false) :
    Ppu.dot_core p v = Ppu.flush (if (dotIn p).cc < p.ev_next then Render.update (dotIn p) (dotIn p).cc
      else Ppu.refresh_ev_next (Render.update (Lcd.update_loop 10000 (dotIn p) (dotIn p).cc) (dotIn p).cc)) v := by
  unfold Ppu.dot_core
  simp only [hl, Bool.false_eq_true, if_false]
  unfold Lcd.update
  simp only [dotIn, hl, Bool.false_eq_true, if_false]

theorem evmin_bounds (q : Core) : (evmin q).toNat ≤ q.ev_ly.toNat ∧
    ∀ i < NUM_EVENTS, (evmin q).toNat ≤ (q.evAt i).toNat := by
  have E := go_le q NUM_EVENTS 0 q.ev_ly
  exact ⟨E.1, fun i hi => E.2.1 i (Nat.zero_le _) (by omega)⟩

theorem li_dotIn (p : Core) (hr : p.r717_pixels = false) (hb : RunBounds.Bnd p) (hly : p.ly.toNat < 154)
    (hevly : EvLy p) (T : Tm p) (room : p.cc.toNat + 2 < 2 ^ 60) :
    LI (dotIn p).cc (p.cc.toNat + 456 * stepN p + 8) (dotIn p) ∧ (dotIn p).cc.toNat = p.cc.toNat + stepN p := by
  have hc : (dotIn p).cc.toNat = p.cc.toNat + stepN p := by
    show (p.cc + (if p.ds then 2 else 1)).toNat = _
    rw [UInt64.toNat_add]
    unfold stepN; cases hd : p.ds
    · simp only [Bool.false_eq_true, if_false]; show (_ + 1) % _ = _; omega
    · simp only [if_true]; show (_ + 2) % _ = _; omega
  have hss := stepN_cases p
  have hs : stepN (dotIn p) = stepN p := rfl
  have hl := T.lo
  refine ⟨⟨hr, hb.congr rfl rfl rfl rfl rfl rfl rfl, hly, hevly, T.neg, ?_, ?_, ?_, ?_, ?_,
    T.big, T.par, fun i hi => ?_, ?_, T.lyc, ?_, ?_, T.sz, T.lyev, fun hd => Or.inl ?_,
    ⟨Nat.le_add_right _ _, ?_⟩, fun hd => ?_⟩, hc⟩
  · show (p.now.toNat : Int) - stepN (dotIn p) * p.cycles.toInt + 456 * stepN (dotIn p) + 8 ≤
      ((p.cc.toNat + 456 * stepN p + 8 : Nat) : Int) + 2 ^ 20
    rw [hs]
    generalize (p.cycles.toInt) = y at hl ⊢
    rcases hss with e | e <;> rw [e] at hl ⊢ <;> omega
  · show p.now.toNat ≤ _; have := T.lag; omega
  · show _ ≤ p.now.toNat + 16; have := T.lead; rcases hss with e | e <;> rw [e] at hc <;> omega
  · exact Nat.le_of_lt T.nowly
  · show p.ly_time.toNat ≤ _; have := T.soon; omega
  · exact T.evs i hi
  · omega
  · show (dotIn p).cc.toNat + 456 * stepN (dotIn p) ≤ _
    rw [hs, hc]; rcases hss with e | e <;> rw [e] <;> omega
  · rw [hc]; rcases hss with e | e <;> rw [e] <;> omega
  · have hd' : p.ds = false := hd
    have h1 : stepN p = 1 := by unfold stepN; rw [hd']; rfl
    have := T.soon1 hd'; show p.ly_time.toNat + 6 ≤ _; rw [h1]; omega
  · show (p.now.toNat : Int) - stepN p * p.cycles.toInt ≤ (dotIn p).cc.toNat + 2 ^ 18 * stepN p
    have := T.cyc; rw [hc]; push_cast; omega
  · have hd' : p.ds = true := hd
    have h2 : stepN p = 2 := by unfold stepN; rw [hd']; rfl
    show (dotIn p).cc.toNat % 2 = p.ly_time.toNat % 2
    have := T.cpar hd'; omega

theorem toNat_inj' {a b : UInt64} (h : a.toNat = b.toNat) : a = b := UInt64.toNat_inj.mp h

/-- The state a dot leaves, from the state `q` before its last renderer call. -/
theorem tm_out {c : UInt64} {B : Nat} {q : Core} (L : LI c B q) (hB : B ≤ c.toNat + 456 * stepN q + 8)
    (hds2 : q.ds = true → 2 ≤ c.toNat) (hcc : q.cc = c) (hly : c.toNat < q.ly_time.toNat)
    (hev : ∀ i < NUM_EVENTS, c.toNat < (q.evAt i).toNat) (x : Core)
    (x1 : x.now = (Render.update q c).now) (x2 : x.cycles = (Render.update q c).cycles)
    (x3 : x.cc = (Render.update q c).cc) (x4 : x.ly_time = (Render.update q c).ly_time)
    (x5 : x.ev = (Render.update q c).ev) (x6 : x.ds = (Render.update q c).ds)
    (x7 : x.lyc_time = (Render.update q c).lyc_time)
    (he : c.toNat < x.ev_next.toNat) : Tm x ∧ Settled x := by
  obtain ⟨hk, h1, h2, h3, h4, _, h6⟩ := li_final L hds2 hly hev
  obtain ⟨_, e2, _, e4, e5, e6, _, _⟩ := kept_fields hk
  have hlyc : x.evAt 3 = x.lyc_time := by
    rw [evAt_of_ev (x5.trans e4), x7, kept_lyc hk]; exact L.lyc
  have hsz : x.ev.size = 8 := by rw [x5, e4]; exact L.sz
  have hxs : stepN x = stepN q := by unfold stepN; rw [x6, e5]
  have hline : x.ly_time.toNat ≤ (x.evAt 3).toNat + 456 * stepN x := by
    rw [x4, e2, evAt_of_ev (x5.trans e4), hxs]; exact L.lyev
  have hcy : (x.now.toNat : Int) - stepN x * x.cycles.toInt ≤ x.cc.toNat + 2 ^ 18 * stepN x := by
    rw [x1, x2, x3, hxs, e6]; exact li_final_cyc L hds2 hly hev
  generalize hr : Render.update q c = r0 at hk h1 h2 h3 h4 h6 e2 e4 e5 e6 x1 x2 x3 x4 x5 x6
  rw [← x2] at h3 h4; rw [← x1] at h1 h2 h6 h4; rw [← x3] at e6; rw [← x4] at e2; rw [← x5] at e4
  rw [← x6] at e5
  have hs : stepN x = stepN q := by unfold stepN; rw [e5]
  have hss := stepN_cases q
  have hro := L.room
  have hsn := L.soon; have hbg := L.big
  refine ⟨⟨by show x.cycles.toInt < 0; exact h3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i hi => ?_, ?_, hlyc, hsz, hline,
    fun hd => ?_, hcy, fun hd => ?_⟩, ⟨?_, by show x.cycles < 0; exact Int64.lt_iff_toInt_lt.mpr h3, ?_⟩⟩
  · show (x.now.toNat : Int) - stepN x * x.cycles.toInt ≤ x.cc.toNat + 2 ^ 20
    rw [hs, e6, hcc]; omega
  · show x.now.toNat ≤ x.cc.toNat + 8; rw [e6, hcc]; omega
  · show x.cc.toNat ≤ x.now.toNat + 2; rw [e6, hcc]; rcases hss with y | y <;> rw [y] at h2 <;> omega
  · show x.cc.toNat ≤ x.ly_time.toNat; rw [e6, hcc, e2]; exact Nat.le_of_lt hly
  · show x.now.toNat < x.ly_time.toNat; rw [e2]; omega
  · show x.ly_time.toNat ≤ x.cc.toNat + 456 * stepN x + 8; rw [e6, hcc, e2, hs]; omega
  · show 6 * CatchUp.stepN x ≤ x.ly_time.toNat; rw [hs, e2]; exact hbg
  · intro hd; show x.now.toNat % 2 = x.ly_time.toNat % 2
    rw [e2]; exact h6 (by rw [← e5]; exact hd)
  · show x.now.toNat ≤ (x.evAt i).toNat
    rw [evAt_of_ev e4]; have := hev i hi; omega
  · intro _; show x.now.toNat ≤ x.cc.toNat + 8; rw [e6, hcc]; omega
  · have hq : q.ds = false := by rw [← e5]; exact hd
    have h1 : stepN q = 1 := by unfold stepN; rw [hq]; rfl
    have := L.soon1 hq
    show x.ly_time.toNat ≤ x.cc.toNat + 456 + 2; rw [e6, hcc, e2]; rw [h1] at hB; omega
  · show x.cc.toNat % 2 = x.ly_time.toNat % 2
    rw [e6, e2]; exact L.cpar (by rw [← e5]; exact hd)
  · show x.cc < x.ev_next; rw [e6, hcc]; exact UInt64.lt_iff_toNat_lt.mpr he
  · show x.now = x.cc ∨ (x.ds = true ∧ x.now + 1 = x.cc)
    rw [e6, hcc]
    rcases hss with y | y
    · left; apply toNat_inj'; rw [y] at h2; omega
    · by_cases hq : x.now.toNat = c.toNat
      · left; exact toNat_inj' hq
      · right
        refine ⟨?_, toNat_inj' ?_⟩
        · rw [e5]; unfold stepN at y; cases hd : q.ds
          · rw [hd] at y; exact absurd y (by decide)
          · rfl
        · rw [UInt64.toNat_add]; show (x.now.toNat + 1) % 2 ^ 64 = _; rw [y] at h2; omega

theorem out_fields (R : Core) (px : Array UInt64) (e : UInt64) :
    let x : Core := { R with ev_next := e, pend_px := px, pend_n := 0 }
    x.now = R.now ∧ x.cycles = R.cycles ∧ x.cc = R.cc ∧ x.ly_time = R.ly_time ∧ x.ev = R.ev ∧ x.ds = R.ds ∧
      x.lyc_time = R.lyc_time ∧ x.ev_next = e :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem refresh_eq (R : Core) : Ppu.refresh_ev_next R = { R with ev_next := evmin R } := rfl

/-- **One dot keeps `Tm` and leaves the renderer `Settled`**, given that the memory events schedule
nothing early (`MemStep`) and that the event loop ends before its fuel (`ends`). -/
theorem dot_tm (p : Core) (v : Video) (hl : (p.lcdc &&& 0x80 == 0) = false) (hr : p.r717_pixels = false)
    (hb : RunBounds.Bnd p) (hly : p.ly.toNat < 154) (hevly : EvLy p) (hrf : Refreshed p) (T : Tm p)
    (room : p.cc.toNat + 2 < 2 ^ 60) (ms : MemStep (dotIn p).cc (p.cc.toNat + 456 * stepN p + 8))
    (ends : ¬ (dotIn p).cc < p.ev_next →
      (dotIn p).cc.toNat < (evmin (Lcd.update_loop 10000 (dotIn p) (dotIn p).cc)).toNat) :
    Tm (Ppu.dot_core p v).1 ∧ Settled (Ppu.dot_core p v).1 := by
  obtain ⟨L0, hc0⟩ := li_dotIn p hr hb hly hevly T room
  have hds0 : p.ds = true → 2 ≤ (dotIn p).cc.toNat := by
    intro hd; rw [hc0]
    have : stepN p = 2 := by unfold stepN; rw [hd]; rfl
    omega
  rw [dot_core_on p v hl]
  have hc4 := congrArg Prod.fst (update_loop_c4 (dotIn p).cc 10000 (dotIn p))
  have hd4 := congrArg (fun x => x.2.2.2.2) (update_loop_c4 (dotIn p).cc 10000 (dotIn p))
  generalize hcd : (dotIn p).cc = c at L0 ms ends hc4 hd4 hds0 hc0 ⊢
  by_cases hn : c < p.ev_next
  · rw [if_pos hn]
    have hn' := UInt64.lt_iff_toNat_lt.mp hn
    have he : evmin (dotIn p) = p.ev_next := hrf
    have B := evmin_bounds (dotIn p)
    rw [he] at B
    obtain ⟨px, hx⟩ := flush_shape (Render.update (dotIn p) c) v
    rw [hx]
    have ek : (Render.update (dotIn p) c).ev_next = p.ev_next :=
      congrArg LcdView.ev_next (Render.update_lcdView (dotIn p) c)
    obtain ⟨f1, f2, f3, f4, f5, f6, f8, f7⟩ := out_fields (Render.update (dotIn p) c) px
      (Render.update (dotIn p) c).ev_next
    exact tm_out L0 (by show _ ≤ c.toNat + 456 * stepN p + 8; omega) hds0 hcd (by rw [← L0.evly]; omega) (fun i hi => by have := B.2 i hi; omega) _
      f1 f2 f3 f4 f5 f6 f8 (by rw [f7, ek]; exact hn')
  · rw [if_neg hn]
    have hend := ends hn
    generalize hq : Lcd.update_loop 10000 (dotIn p) c = q at hend
    have L := loop_inv _ _ ms 10000 _ L0
    rw [hq] at L
    have hcc : q.cc = c := by
      rw [hq] at hc4; exact hc4.trans hcd
    have hqd : q.ds = p.ds := by rw [hq] at hd4; exact hd4
    have hds2 : q.ds = true → 2 ≤ c.toNat := fun e => hds0 (hqd ▸ e)
    have B := evmin_bounds q
    obtain ⟨px, hx⟩ := flush_shape (Ppu.refresh_ev_next (Render.update q c)) v
    rw [hx]
    have hk := (li_final L hds2 (by rw [← L.evly]; omega) (fun i hi => by have := B.2 i hi; omega)).1
    obtain ⟨_, _, e3, e4, _, _, _, _⟩ := kept_fields hk
    have hm : evmin (Render.update q c) = evmin q := evmin_congr _ _ e4 e3
    have hA : c.toNat < q.ly_time.toNat := by rw [← L.evly]; omega
    have hB : ∀ i < NUM_EVENTS, c.toNat < (q.evAt i).toNat := fun i hi => by have := B.2 i hi; omega
    have hE : c.toNat < (evmin (Render.update q c)).toNat := by rw [hm]; exact hend
    clear hx hk B hend hq ends ms hc4 hn hd4
    rw [refresh_eq]
    obtain ⟨f1, f2, f3, f4, f5, f6, f8, f7⟩ := out_fields (Render.update q c) px (evmin (Render.update q c))
    have hsq : stepN q = stepN p := by unfold stepN; rw [hqd]
    exact tm_out L (by rw [hsq]; omega) hds2 hcc hA hB _ f1 f2 f3 f4 f5 f6 f8 (by rw [f7]; exact hE)
end Ratboy.Ppu.GoodDot
