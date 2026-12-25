/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.GoodWr
import RatboyModel.Ppu.GoodLyWrite
import RatboyModel.Ppu.GoodSched
/-! **`Kw` through the FF40 write** (`Lcd.write_lcdc`): no change, the LCD turned off, LCDC changed with
the LCD on (DMG and CGB paths: catch-ups to the clock and up to two cycles after it, `set_lcdc`,
the sprite-map slot, `mode3_cycles_change`), LCDC changed with the LCD off, and the LCD turned on
(`Render.set_lcdc`'s rising branch, then `schedule_all` from scratch). -/

namespace Ratboy.Ppu.GoodPpu
open Ratboy.Gb Ratboy.Ppu Ratboy.Ppu.CatchUp Ratboy.Ppu.GoodDot Ratboy.Quick.Behind
open Ratboy.Ppu.Render (WIN_DRAW_START WIN_DRAW_STARTED XPOS_END)
open Ratboy.Ppu.GoodLy (and80 bit7_same rising_of not_rising_of and_or_dr)

set_option maxRecDepth 4000

/-! ## A step that may change LCDC -/

/-- `Kv cc q q'`: a step at clock `cc` that keeps `GC`, the clock and the speed; LCDC is free. -/
def Kv (cc : UInt64) (q q' : Core) : Prop :=
  q.cc = cc → cc.toNat + 8 < 2 ^ 60 → (q.ds = true → 2 ≤ cc.toNat) → GC q →
    GC q' ∧ q'.cc = cc ∧ q'.ds = q.ds

theorem Kv.of_kc {cc : UInt64} {q q' : Core} (k : Kc cc q q') : Kv cc q q' := fun ec r d G =>
  let h := k ec r (fun x _ => d x) G; ⟨h.1, h.2.1, h.2.2.2⟩

theorem Kv.kw {cc : UInt64} {q q' : Core} (k : Kv cc q q') : Kw cc q q' := fun ec r d G _ => k ec r d G

theorem Kv.ite {cc : UInt64} {c0 : Prop} [Decidable c0] {q x y : Core} (hx : Kv cc q x) (hy : Kv cc q y) :
    Kv cc q (if c0 then x else y) := by
  split <;> assumption

theorem Kv.trans {cc : UInt64} {a b c : Core} (h : Kv cc a b) (k : Kv cc b c) : Kv cc a c := by
  intro ec r d G
  obtain ⟨g1, e1, d1⟩ := h ec r d G
  obtain ⟨g2, e2, d2⟩ := k e1 r (fun x => d (d1 ▸ x)) g1
  exact ⟨g2, e2, d2.trans d1⟩

theorem Kv.trans_kc {cc : UInt64} {a b c : Core} (h : Kv cc a b) (k : Kc cc b c) : Kv cc a c :=
  h.trans (Kv.of_kc k)

theorem Kv.kc_trans {cc : UInt64} {a b c : Core} (h : Kc cc a b) (k : Kv cc b c) : Kv cc a c :=
  (Kv.of_kc h).trans k

theorem Kv.fst_ite {cc : UInt64} {c0 : Prop} [Decidable c0] {α : Type} {q : Core} {x y : Core × α}
    (hx : Kv cc q x.1) (hy : Kv cc q y.1) : Kv cc q (if c0 then x else y).1 := by
  split <;> assumption

/-! ## GC after an LCDC store -/

/-- Storing an LCDC value with the same bit 7. -/
theorem gc_lcdc_keep {q : Core} (G : GC q) (d : UInt8) (e : d &&& 0x80 = q.lcdc &&& 0x80) :
    GC { q with lcdc := d } := by
  refine ⟨G.r717, G.pend, G.ly, G.bnd.congr rfl rfl rfl rfl rfl rfl rfl, fun lc => ?_⟩
  have lc' : (q.lcdc &&& 0x80 == 0) = false := by
    have : ({ q with lcdc := d } : Core).lcdc = d := rfl
    rw [this, e] at lc; exact lc
  have P := G.on lc'
  exact ⟨lc, P.r717, P.bnd.congr rfl rfl rfl rfl rfl rfl rfl, P.ly, P.evly,
    P.tm.congr rfl rfl rfl rfl rfl rfl rfl, P.m1⟩

/-- A core with the LCD off: `GC` needs only the counters and the bounds. -/
theorem gc_off {q : Core} (r : q.r717_pixels = false) (p : q.pend_n = 0) (l : q.ly.toNat < 154)
    (b : RunBounds.Bnd q) (off : (q.lcdc &&& 0x80 == 0) = true) : GC q :=
  ⟨r, p, l, b, fun lc => absurd (off.symm.trans lc) (by decide)⟩

theorem off_of_bit {d : UInt8} (h : (d &&& 0x80 != 0) = false) : (d &&& 0x80 == 0) = true := by
  simpa using h

theorem not_rising_off (a : UInt8) {d : UInt8} (h : (d &&& 0x80 != 0) = false) :
    ((a ^^^ d) &&& d &&& 0x80 != 0) = false := by
  have z : d &&& 0x80 = 0 := by simpa using h
  rw [UInt8.and_assoc, z, UInt8.and_zero]
  decide

/-! ## `Render.set_lcdc` without the rising edge -/

/-- Without the rising edge, `set_lcdc` is a `Kc` step followed by the LCDC store. -/
theorem set_lcdc_split (cc : UInt64) (q : Core) (d : UInt8) (c : UInt64)
    (n : ((q.lcdc ^^^ d) &&& d &&& 0x80 != 0) = false) :
    ∃ x, Kc cc q x ∧ Render.set_lcdc q d c = { x with lcdc := d } := by
  unfold Render.set_lcdc
  simp only [n, Bool.false_eq_true, if_false]
  refine ⟨_, ?_, rfl⟩
  have W : Kc cc q (if ((q.lcdc ^^^ d) &&& 0x20 != 0) = true then
      if (d &&& 0x20 == 0) = true then
        if (q.win_draw_state == WIN_DRAW_STARTED || q.xpos.toUInt32 == XPOS_END) = true then
          { q with win_draw_state := q.win_draw_state &&& ~~~WIN_DRAW_STARTED } else q
      else if (q.win_draw_state == WIN_DRAW_START) = true then
        { q with win_draw_state := q.win_draw_state ||| WIN_DRAW_STARTED, win_ypos := q.win_ypos + 1 }
      else q
    else q) := by
    refine Kc.ite (Kc.ite (Kc.ite ?_ (Kc.refl _ _)) (Kc.ite ?_ (Kc.refl _ _))) (Kc.refl _ _) <;>
      exact Kc.fields rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (fun h => h.congr rfl rfl rfl rfl rfl rfl rfl)
  generalize (if ((q.lcdc ^^^ d) &&& 0x20 != 0) = true then
      if (d &&& 0x20 == 0) = true then
        if (q.win_draw_state == WIN_DRAW_STARTED || q.xpos.toUInt32 == XPOS_END) = true then
          { q with win_draw_state := q.win_draw_state &&& ~~~WIN_DRAW_STARTED } else q
      else if (q.win_draw_state == WIN_DRAW_START) = true then
        { q with win_draw_state := q.win_draw_state ||| WIN_DRAW_STARTED, win_ypos := q.win_ypos + 1 }
      else q
    else q) = p at W ⊢
  refine W.trans (Kc.ite ?_ (Kc.refl _ _))
  have K : Kc cc p (if (p.lcdc &&& d &&& 128 != 0) = true then Sprites.change p c else p) :=
    Kc.ite (kc_change cc c p) (Kc.refl cc p)
  generalize (if (p.lcdc &&& d &&& 128 != 0) = true then Sprites.change p c else p) = s at K ⊢
  exact K.trans (Kc.fields rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (fun h => h.congr rfl rfl rfl rfl rfl rfl rfl))

theorem change_now (p : Core) (c : UInt64) : (Sprites.change p c).now = p.now :=
  GoodKeeps.rp_nw (change_rp p c)

theorem set_lcdc_now (q : Core) (d : UInt8) (c : UInt64)
    (n : ((q.lcdc ^^^ d) &&& d &&& 0x80 != 0) = false) : (Render.set_lcdc q d c).now = q.now := by
  unfold Render.set_lcdc
  simp only [n, Bool.false_eq_true, if_false]
  repeat' split
  all_goals simp [change_now]

/-- `set_lcdc` with the same bit 7. -/
theorem kv_set_lcdc_keep (cc : UInt64) (q : Core) (d : UInt8) (c : UInt64) (e : d &&& 0x80 = q.lcdc &&& 0x80) :
    Kv cc q (Render.set_lcdc q d c) := by
  obtain ⟨x, K, h⟩ := set_lcdc_split cc q d c (not_rising_of e)
  rw [h]
  intro ec r dd G
  obtain ⟨G1, e1, l1, d1⟩ := K ec r (fun a _ => dd a) G
  exact ⟨gc_lcdc_keep G1 d (e.trans (by rw [l1])), e1, d1⟩

/-- `set_lcdc` to a value with the LCD off. -/
theorem kv_set_lcdc_off (cc : UInt64) (q : Core) (d : UInt8) (c : UInt64) (h : (d &&& 0x80 != 0) = false) :
    Kv cc q (Render.set_lcdc q d c) := by
  obtain ⟨x, K, hx⟩ := set_lcdc_split cc q d c (not_rising_off q.lcdc h)
  rw [hx]
  intro ec r dd G
  obtain ⟨G1, e1, _, d1⟩ := K ec r (fun a _ => dd a) G
  exact ⟨gc_off G1.r717 G1.pend G1.ly (G1.bnd.congr rfl rfl rfl rfl rfl rfl rfl) (off_of_bit h), e1, d1⟩

/-! ## LCDC changed with the LCD on -/

theorem add_toNat_small (cc : UInt64) (k : UInt64) (hk : k.toNat ≤ 8) (r : cc.toNat + 8 < 2 ^ 60) :
    (cc + k).toNat = cc.toNat + k.toNat := by
  rw [UInt64.toNat_add]; omega

/-- A catch-up to `c ∈ [cc, cc + 2]` followed by an LCDC store with the same bit 7. -/
theorem on_step (x : Core) (c : UInt64) (d : UInt8) (G : GC x) (lc : (x.lcdc &&& 0x80 == 0) = false)
    (room : x.cc.toNat + 8 < 2 ^ 60) (dsc : x.ds = true → 2 ≤ x.cc.toNat) (hc1 : x.cc.toNat ≤ c.toNat)
    (hc2 : c.toNat ≤ x.cc.toNat + 2) (e : d &&& 0x80 = x.lcdc &&& 0x80) :
    GC (Render.set_lcdc (Lcd.update x c) d c) ∧ (Render.set_lcdc (Lcd.update x c) d c).cc = x.cc ∧
      (Render.set_lcdc (Lcd.update x c) d c).ds = x.ds ∧ (Render.set_lcdc (Lcd.update x c) d c).lcdc = d ∧
      (Render.set_lcdc (Lcd.update x c) d c).now.toNat ≤ c.toNat ∧
      c.toNat < (Render.set_lcdc (Lcd.update x c) d c).now.toNat + stepN x := by
  obtain ⟨_, e1, e2, e3, hn, hs⟩ := settle_update (G.on lc) c room dsc hc1 hc2
  obtain ⟨G1, _, _, _⟩ := kc_update_at x.cc c x hc1 hc2 rfl room (fun a _ => dsc a) G
  have e' : d &&& 0x80 = (Lcd.update x c).lcdc &&& 0x80 := by rw [e2]; exact e
  obtain ⟨G2, c2, d2⟩ := kv_set_lcdc_keep x.cc (Lcd.update x c) d c e' e1 room (fun a => dsc (e3 ▸ a)) G1
  have hnow := set_lcdc_now (Lcd.update x c) d c (not_rising_of e')
  have hst : stepN (Lcd.update x c) = stepN x := by unfold stepN; rw [e3]
  refine ⟨G2, c2.trans rfl, d2.trans e3, rfl, ?_, ?_⟩
  · rw [hnow]; exact hn
  · rw [hnow, ← hst]; exact hs

/-- The sprite-map slot scheduled from `c ∈ [cc, cc + 2]` after a catch-up to `c`. -/
theorem on_sched (y : Core) (c : UInt64) (G : GC y) (lc : (y.lcdc &&& 0x80 == 0) = false)
    (room : y.cc.toNat + 8 < 2 ^ 60) (hc1 : y.cc.toNat ≤ c.toNat) (hc2 : c.toNat ≤ y.cc.toNat + 2)
    (hn : y.now.toNat ≤ c.toNat) (hs : c.toNat < y.now.toNat + stepN y) :
    Kc y.cc y (Lcd.set_ev y EV_SPRITEMAP (Sprites.schedule y c)) := by
  refine kc_set_ev y.cc y EV_SPRITEMAP (by decide) (by decide) (by decide) _ (fun _ => ?_)
  have T := (G.on lc).tm
  have h1 := T.nowly; have h2 := T.soon; have h3 := T.par
  have hss := stepN_cases y
  have hlt : c.toNat < y.ly_time.toNat := by
    rcases hss with e | e
    · rw [e] at hs; omega
    · have hd : y.ds = true := by unfold stepN at e; split at e <;> simp_all
      have := h3 hd
      rw [e] at hs; omega
  unfold Sprites.schedule
  have L := line_sched y 80 c (by decide) (by omega) hlt (by rcases hss with e | e <;> rw [e] at h2 <;> omega)
  exact ⟨by omega, by omega⟩

/-- `mode3_cycles_change` after a catch-up to `c ≥ cc`. -/
theorem on_mode3 (z : Core) (c : UInt64) (hc1 : z.cc.toNat ≤ c.toNat) (hs : c.toNat < z.now.toNat + stepN z) :
    Kc z.cc z (Lcd.mode3_cycles_change z) :=
  kc_mode3_of z.cc z (fun _ => by omega)

/-! ## The rising edge -/

theorem and_off_80 {a : UInt8} (b : UInt8) (h : (a &&& 0x80 == 0) = true) : (a &&& b &&& 0x80 != 0) = false := by
  have z : a &&& 0x80 = 0 := by simpa using h
  rw [UInt8.and_assoc, UInt8.and_comm b, ← UInt8.and_assoc, z, UInt8.zero_and]
  decide

/-- `set_lcdc`'s rising branch from an LCD-off core: the counters it starts. -/
theorem set_lcdc_rise (p : Core) (d : UInt8) (c : UInt64) (off : (p.lcdc &&& 0x80 == 0) = true)
    (n : ((p.lcdc ^^^ d) &&& d &&& 0x80 != 0) = true) :
    (Render.set_lcdc p d c).now = c ∧ (Render.set_lcdc p d c).ly = 0 ∧
      (Render.set_lcdc p d c).ly_time = c + Render.shl_ds p 456 ∧
      (Render.set_lcdc p d c).cycles = Int64.neg (Render.m3_start_line_cycle p + 2) ∧
      (Render.set_lcdc p d c).cc = p.cc ∧ (Render.set_lcdc p d c).ds = p.ds ∧
      (Render.set_lcdc p d c).r717_pixels = p.r717_pixels ∧ (Render.set_lcdc p d c).pend_n = p.pend_n ∧
      (Render.set_lcdc p d c).state = PState.M3StartF0 ∧ (Render.set_lcdc p d c).lcdc = d := by
  have k := and_off_80 d off
  unfold Render.set_lcdc
  simp only [n, if_true]
  simp only [Sprites.enable_display_lcdc, Lycnt.reset_lcdc, k, Bool.false_eq_true, if_false]
  split <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Lycnt.reset, Sprites.enable_display, Render.m3_start_line_cycle, Render.shl_ds]

/-- `GC` after `schedule_all` from the core the rising edge builds. -/
theorem rise_gc (x : Core) (cc : UInt64) (hcc : x.cc = cc) (hnow : x.now = cc) (hly : x.ly = 0)
    (hlt : x.ly_time.toNat = cc.toNat + 456 * stepN x) (hcy : x.cycles.toInt = -85 ∨ x.cycles.toInt = -86)
    (hr : x.r717_pixels = false) (hp : x.pend_n = 0) (hb : RunBounds.Bnd x)
    (hl : (x.lcdc &&& 0x80 == 0) = false) (D : Bool) (hD : x.ds = D) (hev : ∀ i, i ≠ 5 → x.evAt i = DISABLED) (hsz : x.ev.size = 8)
    (r : cc.toNat + 8 < 2 ^ 60) :
    GC (Lcd.schedule_all x cc false) ∧ (Lcd.schedule_all x cc false).cc = cc ∧
      (Lcd.schedule_all x cc false).ds = D := by
  subst hD
  have hss := stepN_cases x
  have hd := dis_toNat
  have ev0 := hev 0 (by decide); have ev1 := hev 1 (by decide); have ev7 := hev 7 (by decide)
  have hn : x.now.toNat = cc.toNat := by rw [hnow]
  have hc : x.cc.toNat = cc.toNat := by rw [hcc]
  have hpar : x.ds = true → stepN x = 2 := fun h => by unfold stepN; rw [h]; rfl
  obtain ⟨P, c1, d1, _, p1⟩ := GoodSched.pre_schedule_all x false hl hr hb (by rw [hly]; decide) (by omega)
    (by omega) (by omega) (by omega) (by rcases hss with e | e <;> omega) (by omega) (by omega)
    (fun h => by have : stepN x = 1 := by unfold stepN; rw [h]; rfl
                 omega)
    (by rcases hss with e | e <;> omega) (by omega)
    (by rcases hss with e | e <;> rw [e] <;> omega)
    (fun h => by have := hpar h; omega) (fun h => by have := hpar h; omega) hsz
    (by rw [ev0]; omega) (by rw [ev1]; omega) (by rw [ev7]; omega)
  rw [hnow] at P c1 d1 p1
  exact ⟨⟨P.r717, by rw [p1, hp], P.ly, P.bnd, fun _ => P⟩, c1.trans hcc, d1⟩

theorem ev_rep (h : UInt64) (i : Nat) (hi : i ≠ 5) :
    ((Array.replicate 8 DISABLED).set! EV_HDMA h).getD i DISABLED = DISABLED := by
  have hi' : EV_HDMA ≠ i := by unfold EV_HDMA; omega
  simp only [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne hi',
    Array.getElem?_replicate]
  split <;> rfl

theorem ev_rep_size (h : UInt64) : ((Array.replicate 8 DISABLED).set! EV_HDMA h).size = 8 := by
  simp [Array.set!_eq_setIfInBounds]

theorem m3_cyc (p : Core) : (Int64.neg (Render.m3_start_line_cycle p + 2)).toInt = -85 ∨
    (Int64.neg (Render.m3_start_line_cycle p + 2)).toInt = -86 := by
  unfold Render.m3_start_line_cycle
  split
  · exact Or.inr (by decide)
  · exact Or.inl (by decide)

/-- The optional `mode3_cycles_change` at the end of an LCDC change with the LCD on. -/
theorem mode3_tail (z : Core) (b : Bool) (G : GC z) (lc : (z.lcdc &&& 0x80 == 0) = false)
    (room : z.cc.toNat + 8 < 2 ^ 60) (dsc : z.ds = true → 2 ≤ z.cc.toNat)
    (hs : z.cc.toNat < z.now.toNat + stepN z) :
    GC (if b = true then Lcd.mode3_cycles_change z else z) ∧
      (if b = true then Lcd.mode3_cycles_change z else z).cc = z.cc ∧
      (if b = true then Lcd.mode3_cycles_change z else z).ds = z.ds := by
  have K : Kc z.cc z (if b = true then Lcd.mode3_cycles_change z else z) :=
    Kc.ite (kc_mode3_of z.cc z (fun _ => hs)) (Kc.refl _ _)
  obtain ⟨G1, c1, _, d1⟩ := K rfl room (fun a _ => dsc a) G
  exact ⟨G1, c1, d1⟩

/-- The sprite-map slot after a catch-up to `c`, with the facts the tail needs. -/
theorem sched_full (y : Core) (c : UInt64) (G : GC y) (lc : (y.lcdc &&& 0x80 == 0) = false)
    (room : y.cc.toNat + 8 < 2 ^ 60) (dsc : y.ds = true → 2 ≤ y.cc.toNat) (hc1 : y.cc.toNat ≤ c.toNat)
    (hc2 : c.toNat ≤ y.cc.toNat + 2) (hn : y.now.toNat ≤ c.toNat) (hs : c.toNat < y.now.toNat + stepN y) :
    GC (Lcd.set_ev y EV_SPRITEMAP (Sprites.schedule y c)) ∧
      (Lcd.set_ev y EV_SPRITEMAP (Sprites.schedule y c)).cc = y.cc ∧
      (Lcd.set_ev y EV_SPRITEMAP (Sprites.schedule y c)).ds = y.ds ∧
      (Lcd.set_ev y EV_SPRITEMAP (Sprites.schedule y c)).lcdc = y.lcdc ∧
      (Lcd.set_ev y EV_SPRITEMAP (Sprites.schedule y c)).now = y.now := by
  obtain ⟨G1, c1, l1, d1⟩ := on_sched y c G lc room hc1 hc2 hn hs rfl room (fun a _ => dsc a) G
  exact ⟨G1, c1, d1, l1, rfl⟩

/-! ## `lcdc_change` -/

theorem kv_lcdc_change (q : Core) (data : UInt8) (cc : UInt64) : Kv cc q (Lcd.lcdc_change q data cc) := by
  unfold Lcd.lcdc_change
  dsimp only
  split
  · rename_i edge
    split
    · rename_i on
      intro ec r dd G
      have hb' : data &&& 0x80 = 0x80 := (and80 data).resolve_left (by simpa using on)
      have off : (q.lcdc &&& 0x80 == 0) = true := by
        rcases and80 q.lcdc with h | h
        · rw [h]; decide
        · exfalso
          rw [GoodLy.and_xor_dr, h, hb'] at edge
          exact absurd edge (by decide)
      have rise : ((q.lcdc ^^^ data) &&& data &&& 0x80 != 0) = true := rising_of edge on
      have hu : Lcd.update q cc = q := by unfold Lcd.update; rw [if_pos off]
      rw [hu]
      obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := set_lcdc_rise q data cc off rise
      have hb := RunBounds.set_lcdc_bnd q data cc G.bnd
      have hlt : (cc + Render.shl_ds q 456).toNat = cc.toNat + 456 * stepN q := by
        rw [FrameLaw.add_shl_toNat q cc 456 (by omega) (by decide)]
        have : FrameLaw.S q = stepN q := rfl
        rw [this]; show cc.toNat + stepN q * 456 = _; omega
      have hcy := m3_cyc q
      generalize Render.set_lcdc q data cc = s at f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 hb ⊢
      refine rise_gc _ cc ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ q.ds ?_ ?_ ?_ r
      · exact f5.trans ec
      · exact f1
      · exact f2
      · show s.ly_time.toNat = cc.toNat + 456 * (if s.ds then 2 else 1)
        rw [f3, hlt, f6]; rfl
      · show s.cycles.toInt = -85 ∨ s.cycles.toInt = -86
        rw [f4]; exact hcy
      · exact f7.trans G.r717
      · exact f8.trans G.pend
      · exact hb.congr rfl rfl rfl rfl rfl rfl rfl
      · show (s.lcdc &&& 0x80 == 0) = false
        rw [f10, hb']; decide
      · exact f6
      · exact fun i hi => ev_rep _ i hi
      · exact ev_rep_size _
    · rename_i off
      have off' : (data &&& 0x80 != 0) = false := by simpa using off
      intro ec r dd G
      obtain ⟨G1, e1, _, d1⟩ := kc_update cc q ec r (fun a _ => dd a) G
      obtain ⟨G2, e2, d2⟩ := kv_set_lcdc_off cc (Lcd.update q cc) data cc off' e1 r (fun a => dd (d1 ▸ a)) G1
      exact ⟨gc_off G2.r717 G2.pend G2.ly (G2.bnd.congr rfl rfl rfl rfl rfl rfl rfl) (off_of_bit off'), e2,
        d2.trans d1⟩
  · rename_i edge
    have same : data &&& 0x80 = q.lcdc &&& 0x80 := bit7_same (by simpa using edge)
    split
    · rename_i on
      intro ec r dd G
      subst ec
      have lc : (q.lcdc &&& 0x80 == 0) = false := by
        have : data &&& 0x80 ≠ 0 := by simpa using on
        rw [← same]; simpa using this
      have h1 : (q.cc + 1).toNat = q.cc.toNat + 1 := add_toNat_small q.cc 1 (by decide) r
      have h2 : (q.cc + 2).toNat = q.cc.toNat + 2 := add_toNat_small q.cc 2 (by decide) r
      split
      · -- CGB: catch-ups to cc + 1 and cc + 2 around two LCDC stores
        have e1 : ((q.lcdc &&& ~~~(0x10 : UInt8)) ||| (data &&& 0x10)) &&& 0x80 = q.lcdc &&& 0x80 := by
          rw [and_or_dr, UInt8.and_assoc, UInt8.and_assoc,
            show ~~~(0x10 : UInt8) &&& 0x80 = 0x80 by decide, show (0x10 : UInt8) &&& 0x80 = 0 by decide,
            UInt8.and_zero, UInt8.or_zero]
        obtain ⟨G1, c1, d1, l1, n1, s1⟩ := on_step q (q.cc + 1) _ G lc r dd (by omega) (by omega) e1
        generalize Render.set_lcdc (Lcd.update q (q.cc + 1))
          ((q.lcdc &&& ~~~(0x10 : UInt8)) ||| (data &&& 0x10)) (q.cc + 1) = t1 at G1 c1 d1 l1 n1 s1 ⊢
        have lc1 : (t1.lcdc &&& 0x80 == 0) = false := by rw [l1, e1]; exact lc
        obtain ⟨G2, c2, d2, l2, n2, s2⟩ := on_step t1 (q.cc + 2) data G1 lc1 (by rw [c1]; exact r)
          (fun a => by rw [c1]; exact dd (d1 ▸ a)) (by rw [c1]; omega) (by rw [c1]; omega)
          (by rw [l1, e1, same])
        generalize Render.set_lcdc (Lcd.update t1 (q.cc + 2)) data (q.cc + 2) = t2 at G2 c2 d2 l2 n2 s2 ⊢
        rw [c1] at c2
        have d2' : t2.ds = q.ds := d2.trans d1
        have lc2 : (t2.lcdc &&& 0x80 == 0) = false := by rw [l2, same]; exact lc
        have st : stepN t2 = stepN t1 := by unfold stepN; rw [d2]
        rw [← st] at s2
        have dsc2 : t2.ds = true → 2 ≤ t2.cc.toNat := fun a => by rw [c2]; exact dd (d2' ▸ a)
        have K3 : GC (if ((q.lcdc ^^^ data) &&& 0x04 != 0) = true then
              Lcd.set_ev t2 EV_SPRITEMAP (Sprites.schedule t2 (q.cc + 2)) else t2) ∧
            (if ((q.lcdc ^^^ data) &&& 0x04 != 0) = true then
              Lcd.set_ev t2 EV_SPRITEMAP (Sprites.schedule t2 (q.cc + 2)) else t2).cc = t2.cc ∧
            (if ((q.lcdc ^^^ data) &&& 0x04 != 0) = true then
              Lcd.set_ev t2 EV_SPRITEMAP (Sprites.schedule t2 (q.cc + 2)) else t2).ds = t2.ds ∧
            (if ((q.lcdc ^^^ data) &&& 0x04 != 0) = true then
              Lcd.set_ev t2 EV_SPRITEMAP (Sprites.schedule t2 (q.cc + 2)) else t2).lcdc = t2.lcdc ∧
            (if ((q.lcdc ^^^ data) &&& 0x04 != 0) = true then
              Lcd.set_ev t2 EV_SPRITEMAP (Sprites.schedule t2 (q.cc + 2)) else t2).now = t2.now := by
          split
          · exact sched_full t2 (q.cc + 2) G2 lc2 (by rw [c2]; exact r) dsc2 (by rw [c2]; omega)
              (by rw [c2]; omega) n2 s2
          · exact ⟨G2, rfl, rfl, rfl, rfl⟩
        obtain ⟨G3, c3, d3, l3, n3⟩ := K3
        generalize (if ((q.lcdc ^^^ data) &&& 0x04 != 0) = true then
              Lcd.set_ev t2 EV_SPRITEMAP (Sprites.schedule t2 (q.cc + 2)) else t2) = t3 at G3 c3 d3 l3 n3 ⊢
        have st3 : stepN t3 = stepN t2 := by unfold stepN; rw [d3]
        obtain ⟨G4, c4, d4⟩ := mode3_tail t3 _ G3 (by rw [l3]; exact lc2) (by rw [c3, c2]; exact r)
          (fun a => by rw [c3]; exact dsc2 (d3 ▸ a)) (by rw [c3, c2, n3, st3]; omega)
        exact ⟨G4, c4.trans (c3.trans c2), d4.trans (d3.trans d2')⟩
      · -- DMG: a catch-up to cc, an LCDC store, maybe a catch-up to cc + 2 and the sprite map
        have e1 : ((q.lcdc &&& 0x04) ||| (data &&& ~~~(0x04 : UInt8))) &&& 0x80 = q.lcdc &&& 0x80 := by
          rw [and_or_dr, UInt8.and_assoc, UInt8.and_assoc,
            show ~~~(0x04 : UInt8) &&& 0x80 = 0x80 by decide, show (0x04 : UInt8) &&& 0x80 = 0 by decide,
            UInt8.and_zero, UInt8.zero_or, same]
        obtain ⟨G1, c1, d1, l1, n1, s1⟩ := on_step q q.cc _ G lc r dd (by omega) (by omega) e1
        generalize Render.set_lcdc (Lcd.update q q.cc)
          ((q.lcdc &&& 0x04) ||| (data &&& ~~~(0x04 : UInt8))) q.cc = t1 at G1 c1 d1 l1 n1 s1 ⊢
        have lc1 : (t1.lcdc &&& 0x80 == 0) = false := by rw [l1, e1]; exact lc
        have st1 : stepN t1 = stepN q := by unfold stepN; rw [d1]
        have K3 : GC (if ((q.lcdc ^^^ data) &&& 0x04 != 0) = true then
              Lcd.set_ev (Render.set_lcdc (Lcd.update t1 (q.cc + 2)) data (q.cc + 2)) EV_SPRITEMAP
                (Sprites.schedule (Render.set_lcdc (Lcd.update t1 (q.cc + 2)) data (q.cc + 2)) (q.cc + 2))
              else t1) ∧ (if ((q.lcdc ^^^ data) &&& 0x04 != 0) = true then
              Lcd.set_ev (Render.set_lcdc (Lcd.update t1 (q.cc + 2)) data (q.cc + 2)) EV_SPRITEMAP
                (Sprites.schedule (Render.set_lcdc (Lcd.update t1 (q.cc + 2)) data (q.cc + 2)) (q.cc + 2))
              else t1).cc = q.cc ∧ (if ((q.lcdc ^^^ data) &&& 0x04 != 0) = true then
              Lcd.set_ev (Render.set_lcdc (Lcd.update t1 (q.cc + 2)) data (q.cc + 2)) EV_SPRITEMAP
                (Sprites.schedule (Render.set_lcdc (Lcd.update t1 (q.cc + 2)) data (q.cc + 2)) (q.cc + 2))
              else t1).ds = q.ds ∧ ((if ((q.lcdc ^^^ data) &&& 0x04 != 0) = true then
              Lcd.set_ev (Render.set_lcdc (Lcd.update t1 (q.cc + 2)) data (q.cc + 2)) EV_SPRITEMAP
                (Sprites.schedule (Render.set_lcdc (Lcd.update t1 (q.cc + 2)) data (q.cc + 2)) (q.cc + 2))
              else t1).lcdc &&& 0x80 == 0) = false ∧
            q.cc.toNat < (if ((q.lcdc ^^^ data) &&& 0x04 != 0) = true then
              Lcd.set_ev (Render.set_lcdc (Lcd.update t1 (q.cc + 2)) data (q.cc + 2)) EV_SPRITEMAP
                (Sprites.schedule (Render.set_lcdc (Lcd.update t1 (q.cc + 2)) data (q.cc + 2)) (q.cc + 2))
              else t1).now.toNat + stepN q := by
          split
          · obtain ⟨G2, c2, d2, l2, n2, s2⟩ := on_step t1 (q.cc + 2) data G1 lc1 (by rw [c1]; exact r)
              (fun a => by rw [c1]; exact dd (d1 ▸ a)) (by rw [c1]; omega) (by rw [c1]; omega)
              (by rw [l1, e1, same])
            generalize Render.set_lcdc (Lcd.update t1 (q.cc + 2)) data (q.cc + 2) = t2 at G2 c2 d2 l2 n2 s2 ⊢
            rw [c1] at c2
            have d2' : t2.ds = q.ds := d2.trans d1
            have lc2 : (t2.lcdc &&& 0x80 == 0) = false := by rw [l2, same]; exact lc
            have st : stepN t2 = stepN t1 := by unfold stepN; rw [d2]
            rw [← st] at s2
            have dsc2 : t2.ds = true → 2 ≤ t2.cc.toNat := fun a => by rw [c2]; exact dd (d2' ▸ a)
            obtain ⟨G3, c3, d3, l3, n3⟩ := sched_full t2 (q.cc + 2) G2 lc2 (by rw [c2]; exact r) dsc2
              (by rw [c2]; omega) (by rw [c2]; omega) n2 s2
            refine ⟨G3, c3.trans c2, d3.trans d2', by rw [l3]; exact lc2, ?_⟩
            rw [n3, ← st1, ← st]; omega
          · exact ⟨G1, c1, d1, lc1, by rw [← st1]; omega⟩
        obtain ⟨G3, c3, d3, l3, n3⟩ := K3
        generalize (if ((q.lcdc ^^^ data) &&& 0x04 != 0) = true then
              Lcd.set_ev (Render.set_lcdc (Lcd.update t1 (q.cc + 2)) data (q.cc + 2)) EV_SPRITEMAP
                (Sprites.schedule (Render.set_lcdc (Lcd.update t1 (q.cc + 2)) data (q.cc + 2)) (q.cc + 2))
              else t1) = t3 at G3 c3 d3 l3 n3 ⊢
        have st3 : stepN t3 = stepN q := by unfold stepN; rw [d3]
        obtain ⟨G4, c4, d4⟩ := mode3_tail t3 _ G3 l3 (by rw [c3]; exact r)
          (fun a => by rw [c3]; exact dd (d3 ▸ a)) (by rw [c3, st3]; exact n3)
        exact ⟨G4, c4.trans c3, d4.trans d3⟩
    · rename_i off
      exact (Kv.of_kc (kc_update cc q)).trans (kv_set_lcdc_off cc _ data cc (by simpa using off))

/-! ## `write_lcdc` -/

theorem kc_io_lcdc (cc : UInt64) (q : Core) (d : UInt8) : Kc cc q { q with io_lcdc := d } :=
  Kc.fields rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun h => h.congr rfl rfl rfl rfl rfl rfl rfl)

/-- **The FF40 write keeps `GC`, the clock and the speed.** -/
theorem kv_write_lcdc (q : Core) (data : UInt8) (cc : UInt64) : Kv cc q (Lcd.write_lcdc q data cc) := by
  unfold Lcd.write_lcdc
  dsimp only
  split
  · exact Kv.of_kc (Kc.refl cc q)
  · refine Kv.trans_kc ?_ (kc_io_lcdc cc _ data)
    split
    · have G : Kv cc q (if (data &&& 0x80 != 0) = true then (q, q.io_stat)
          else Lcd.get_stat q q.io_lyc cc).1 :=
        Kv.fst_ite (Kv.of_kc (Kc.refl cc q)) (Kv.of_kc (kc_get_stat cc q _))
      generalize (if (data &&& 0x80 != 0) = true then (q, q.io_stat)
          else Lcd.get_stat q q.io_lyc cc) = r at G ⊢
      refine (G.trans (kv_lcdc_change r.1 data cc)).trans_kc ?_
      generalize Lcd.lcdc_change r.1 data cc = s
      split
      · split
        · exact Kc.fields rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
            (fun h => h.congr rfl rfl rfl rfl rfl rfl rfl)
        · exact Kc.fields rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
            (fun h => h.congr rfl rfl rfl rfl rfl rfl rfl)
      · split
        · exact Kc.fields rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
            (fun h => h.congr rfl rfl rfl rfl rfl rfl rfl)
        · exact Kc.fields rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
            (fun h => h.congr rfl rfl rfl rfl rfl rfl rfl)
    · exact kv_lcdc_change q data cc

/-- **`Kw` through the FF40 write** (lcd-good's interface). -/
theorem kw_write_lcdc (q : Core) (v : UInt8) : Kw q.cc q (Lcd.write_lcdc q v q.cc) :=
  (kv_write_lcdc q v q.cc).kw

/-! ## LCDC bit 7 after the write -/

theorem dmg_mix_bit7 (a d : UInt8) : ((a &&& 0x04) ||| (d &&& ~~~(0x04 : UInt8))) &&& 0x80 = d &&& 0x80 := by
  rw [and_or_dr, UInt8.and_assoc, UInt8.and_assoc,
    show ~~~(0x04 : UInt8) &&& 0x80 = 0x80 by decide, show (0x04 : UInt8) &&& 0x80 = 0 by decide,
    UInt8.and_zero, UInt8.zero_or]

theorem lcdc_change_bit7 (q : Core) (data : UInt8) (cc : UInt64) :
    (Lcd.lcdc_change q data cc).lcdc &&& 0x80 = data &&& 0x80 := by
  unfold Lcd.lcdc_change
  dsimp only
  split
  · split
    · simp [GoodLy.set_lcdc_lcdc']
    · rfl
  · split
    · split
      · split <;> (try split) <;> simp [GoodLy.set_lcdc_lcdc']
      · split <;> (try split) <;> simp [GoodLy.set_lcdc_lcdc']
        all_goals exact dmg_mix_bit7 _ _
    · rfl

/-- After the FF40 write, LCDC bit 7 is the written value's, when the register mirror agreed with
LCDC on bit 7 before; the mirror is the written value. -/
theorem write_lcdc_bit7 (q : Core) (v : UInt8) (cc : UInt64) (hio : q.io_lcdc &&& 0x80 = q.lcdc &&& 0x80) :
    (Lcd.write_lcdc q v cc).lcdc &&& 0x80 = v &&& 0x80 ∧ (Lcd.write_lcdc q v cc).io_lcdc = v := by
  unfold Lcd.write_lcdc
  dsimp only
  split
  · rename_i h
    have e : q.io_lcdc = v := by simpa using h
    exact ⟨by rw [← hio, e], e⟩
  · refine ⟨?_, rfl⟩
    show (if _ then _ else _ : Core).lcdc &&& 0x80 = _
    split
    · generalize (if (v &&& 0x80 != 0) = true then (q, q.io_stat) else Lcd.get_stat q q.io_lyc cc) = r
      have L := lcdc_change_bit7 r.1 v cc
      generalize Lcd.lcdc_change r.1 v cc = s at L
      split
      · split <;> exact L
      · split <;> exact L
    · exact lcdc_change_bit7 q v cc

/-- The FF40 write's LCD-on flag in `Bool` form (for `GoodC.dsc` and the pipeline). -/
theorem write_lcdc_on (q : Core) (v : UInt8) (cc : UInt64) (hio : q.io_lcdc &&& 0x80 = q.lcdc &&& 0x80) :
    ((Lcd.write_lcdc q v cc).lcdc &&& 0x80 == 0) = (v &&& 0x80 == 0) := by
  rw [(write_lcdc_bit7 q v cc hio).1]

/-- Without any mirror hypothesis: the FF40 write is a no-op, or LCDC bit 7 is the written value's. -/
theorem write_lcdc_cases (q : Core) (v : UInt8) (cc : UInt64) :
    Lcd.write_lcdc q v cc = q ∨ (Lcd.write_lcdc q v cc).lcdc &&& 0x80 = v &&& 0x80 := by
  unfold Lcd.write_lcdc
  dsimp only
  split
  · exact Or.inl rfl
  · refine Or.inr ?_
    show (if _ then _ else _ : Core).lcdc &&& 0x80 = _
    split
    · generalize (if (v &&& 0x80 != 0) = true then (q, q.io_stat) else Lcd.get_stat q q.io_lyc cc) = r
      have L := lcdc_change_bit7 r.1 v cc
      generalize Lcd.lcdc_change r.1 v cc = s at L
      split
      · split <;> exact L
      · split <;> exact L
    · exact lcdc_change_bit7 q v cc


end Ratboy.Ppu.GoodPpu
