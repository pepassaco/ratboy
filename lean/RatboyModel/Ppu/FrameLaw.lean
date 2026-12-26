/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.Frame
import RatboyModel.Ppu.RenderTheorems
import RatboyModel.Ppu.Port
import RatboyModel.Machine.FrameStructure
/-! `FrameLaw` for the PPU model: with the LCD on, each dot moves the frame position by one modulo
70224, and VBlank starts exactly when the position reaches `144 * 456 - 2`.

The clock is a `UInt64` and event times are compared absolutely, so no nonempty invariant can be
kept by dots for ever (at the clock's wrap the event loop breaks). The law is therefore stated as
`FrameLawUpTo`: `Ratboy.Machine.FrameLaw` with the hypothesis `clock < 2^63` on each dot.

The mode-0 and HBlank-DMA events are re-scheduled by the mode-3 length predictor
(`Predict.predicted_next_xpos_time`). That its answer lies after the event being run is not proved
here; it is the explicit hypothesis `GoodDot` (`frameLawUpTo`). With neither event scheduled
(`Quiet`: after the boot, or with the mode-0 STAT source and HDMA off) nothing is assumed
(`frameLawUpTo_quiet`). -/

namespace Ratboy.Ppu.FrameLaw

open Ratboy.Ppu Ratboy.Ppu.Lcd

/-- `omega`, splitting a conjunction first (on a conjunction `omega` uses `Classical.choice`). -/
macro "comega" : tactic =>
  `(tactic| ((repeat' (first | apply And.intro | apply Iff.intro | intro _)) <;> omega))

/-! ## Small facts -/

/-- Clock units per dot. -/
def S (p : Core) : Nat := if p.ds then 2 else 1

theorem S_cases (p : Core) : S p = 1 ∨ S p = 2 := by
  unfold S; split <;> simp

def vb : Nat := 144 * 456 - 2

theorem disabled_toNat : DISABLED.toNat = 18446744073709551615 := by
  unfold DISABLED; rfl

theorem shl_toNat (p : Core) (x : UInt64) (h : x.toNat < 4611686018427387904) :
    (Render.shl_ds p x).toNat = S p * x.toNat := by
  unfold Render.shl_ds S
  split
  · rw [UInt64.toNat_add]; comega
  · comega

theorem add_shl_toNat (p : Core) (a x : UInt64) (ha : a.toNat < 13835058055282163712)
    (h : x.toNat < 1000000) : (a + Render.shl_ds p x).toNat = a.toNat + S p * x.toNat := by
  rw [UInt64.toNat_add, shl_toNat p x (by comega)]
  have := S_cases p
  rcases this with e | e <;> rw [e] <;> comega

/-! ## The schedules -/

theorem next_frame_cycle_spec (p : Core) (fc t : UInt64) (hly : p.ly.toNat < 154)
    (hfc : fc.toNat < 70224) (ht : t.toNat < 13835058055282000000)
    (h1 : t.toNat < p.ly_time.toNat) (h2 : p.ly_time.toNat ≤ t.toNat + S p * 456) :
    t.toNat < (Lycnt.next_frame_cycle p fc t).toNat ∧
    (Lycnt.next_frame_cycle p fc t).toNat ≤ t.toNat + S p * 70224 ∧
    ((Lycnt.next_frame_cycle p fc t).toNat + S p * (p.ly.toNat * 456 + 456)) % (S p * 70224)
      = (p.ly_time.toNat + S p * fc.toNat) % (S p * 70224) := by
  have hS := S_cases p
  have hahead : ((153 - p.ly.toUInt64) * 456 + fc).toNat = (153 - p.ly.toNat) * 456 + fc.toNat := by
    have hl : p.ly.toUInt64.toNat = p.ly.toNat := UInt8.toNat_toUInt64 _
    have h153 : (153 - p.ly.toUInt64).toNat = 153 - p.ly.toNat := by
      rw [UInt64.toNat_sub_of_le]
      · rw [hl]; rfl
      · rw [UInt64.le_iff_toNat_le, hl]; show p.ly.toNat ≤ 153; comega
    rw [UInt64.toNat_add, UInt64.toNat_mul, h153]
    show (((153 - p.ly.toNat) * 456) % 2 ^ 64 + fc.toNat) % 2 ^ 64 = _
    comega
  have htmp : (p.ly_time + Render.shl_ds p ((153 - p.ly.toUInt64) * 456 + fc)).toNat
      = p.ly_time.toNat + S p * ((153 - p.ly.toNat) * 456 + fc.toNat) := by
    rw [add_shl_toNat, hahead]
    · rcases hS with e | e <;> rw [e] at h2 <;> comega
    · rw [hahead]; comega
  have hframe : (Render.shl_ds p FRAME_CYCLES).toNat = S p * 70224 := by
    rw [shl_toNat]
    · rfl
    · show (70224 : Nat) < _; comega
  unfold Lycnt.next_frame_cycle
  dsimp only
  generalize htm : p.ly_time + Render.shl_ds p ((153 - p.ly.toUInt64) * 456 + fc) = tmp at htmp
  generalize hfr : Render.shl_ds p FRAME_CYCLES = frame at hframe
  have hle : t ≤ tmp := by
    rw [UInt64.le_iff_toNat_le, htmp]; comega
  have hsub : (tmp - t).toNat = tmp.toNat - t.toNat := UInt64.toNat_sub_of_le _ _ hle
  split
  · rename_i hc
    have hc' : frame.toNat < (tmp - t).toNat := UInt64.lt_iff_toNat_lt.mp hc
    rw [hsub, hframe, htmp] at hc'
    have hle2 : frame ≤ tmp := by
      rw [UInt64.le_iff_toNat_le, hframe, htmp]; comega
    rw [UInt64.toNat_sub_of_le _ _ hle2, hframe, htmp]
    rcases hS with e | e <;> rw [e] at h2 hc' ⊢ <;> comega
  · rename_i hc
    have hc' : ¬ frame.toNat < (tmp - t).toNat := fun h => hc (UInt64.lt_iff_toNat_lt.mpr h)
    rw [hsub, hframe, htmp] at hc'
    rw [htmp]
    rcases hS with e | e <;> rw [e] at h2 hc' ⊢ <;> comega

theorem next_line_cycle_gt (p : Core) (lc t : UInt64) (hlc : lc.toNat < 456)
    (ht : t.toNat < 13835058055282000000)
    (h1 : t.toNat < p.ly_time.toNat) (h2 : p.ly_time.toNat ≤ t.toNat + S p * 456) :
    t.toNat < (Lycnt.next_line_cycle p lc t).toNat := by
  have hS := S_cases p
  have htmp : (p.ly_time + Render.shl_ds p lc).toNat = p.ly_time.toNat + S p * lc.toNat := by
    rw [add_shl_toNat]
    · rcases hS with e | e <;> rw [e] at h2 <;> comega
    · comega
  have hlt : (Lycnt.line_time p).toNat = S p * 456 := by
    unfold Lycnt.line_time S; split <;> rfl
  unfold Lycnt.next_line_cycle
  dsimp only
  generalize p.ly_time + Render.shl_ds p lc = tmp at htmp ⊢
  have hle : t ≤ tmp := by
    rw [UInt64.le_iff_toNat_le, htmp]; comega
  have hsub : (tmp - t).toNat = tmp.toNat - t.toNat := UInt64.toNat_sub_of_le _ _ hle
  split
  · rename_i hc
    have hc' := UInt64.lt_iff_toNat_lt.mp hc
    rw [hsub, hlt, htmp] at hc'
    have hle2 : Lycnt.line_time p ≤ tmp := by
      rw [UInt64.le_iff_toNat_le, hlt, htmp]; comega
    rw [UInt64.toNat_sub_of_le _ _ hle2, hlt, htmp]
    rcases hS with e | e <;> rw [e] at h2 hc' ⊢ <;> comega
  · rw [htmp]; comega

theorem lyc_schedule_gt (p : Core) (stat lyc : UInt8) (t : UInt64) (hly : p.ly.toNat < 154)
    (ht : t.toNat < 13835058055282000000)
    (h1 : t.toNat < p.ly_time.toNat) (h2 : p.ly_time.toNat ≤ t.toNat + S p * 456) :
    t.toNat < (Irqs.schedule p stat lyc t).toNat := by
  unfold Irqs.schedule
  split
  · rename_i h
    dsimp only
    refine (next_frame_cycle_spec p _ t hly ?_ ht h1 h2).1
    have hlyc : lyc.toNat < 154 := by
      have := (Bool.and_eq_true _ _).mp h
      have h' := of_decide_eq_true this.2
      have := UInt64.lt_iff_toNat_lt.mp h'
      rw [UInt8.toNat_toUInt64] at this
      exact this
    split
    · rename_i hz
      have hz' : lyc.toNat ≠ 0 := by
        intro e
        have : lyc = 0 := UInt8.toNat_inj.mp (by rw [e]; rfl)
        rw [this] at hz
        exact absurd hz (by decide)
      have hm : (lyc.toUInt64 * 456).toNat = lyc.toNat * 456 := by
        rw [UInt64.toNat_mul, UInt8.toNat_toUInt64]
        show (lyc.toNat * 456) % 2 ^ 64 = _
        comega
      have hle : (2 : UInt64) ≤ lyc.toUInt64 * 456 := by
        rw [UInt64.le_iff_toNat_le, hm]; show (2 : Nat) ≤ _; comega
      rw [UInt64.toNat_sub_of_le _ _ hle, hm]
      show lyc.toNat * 456 - 2 < 70224
      comega
    · decide
  · rw [disabled_toNat]; comega

/-! ## Events as an array -/

theorem evAt_set (p : Core) (i j : Nat) (v : UInt64) :
    (set_ev p i v).evAt j = if i = j ∧ j < p.ev.size then v else p.evAt j := by
  unfold set_ev Core.evAt
  simp only [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds,
    Array.getElem?_setIfInBounds]
  by_cases h : i = j
  · subst h
    by_cases h2 : i < p.ev.size
    · simp [h2]
    · have : p.ev[i]? = none := by
        apply Array.getElem?_eq_none; comega
      simp [h2, this]
  · simp [h]

theorem set_ev_size (p : Core) (i : Nat) (v : UInt64) : (set_ev p i v).ev.size = p.ev.size := by
  unfold set_ev
  simp [Array.set!_eq_setIfInBounds]

/-! ## The fields the proof follows -/

structure View where
  lcdc : UInt8
  ds : Bool
  cc : UInt64
  ly : UInt8
  ly_time : UInt64
  ev_ly : UInt64
  ev : Array UInt64
  vblank_edge : Bool
  lyc_time : UInt64

def view (p : Core) : View :=
  ⟨p.lcdc, p.ds, p.cc, p.ly, p.ly_time, p.ev_ly, p.ev, p.vblank_edge, p.lyc_time⟩

def ofLcd (v : LcdView) : View :=
  ⟨v.lcdc, v.ds, v.cc, v.ly, v.ly_time, v.ev_ly, v.ev, v.vblank_edge, v.lyc_time⟩

theorem view_of_lcd {a b : Core} (h : a.lcdView = b.lcdView) : view a = view b :=
  (congrArg ofLcd h : _)

theorem render_view (p : Core) (t : UInt64) : view (Render.update p t) = view p :=
  view_of_lcd (Render.update_lcdView p t)

theorem predict_view (p : Core) (x : UInt32) :
    view (Predict.predicted_next_xpos_time p x).1 = view p :=
  view_of_lcd (Predict.predicted_next_xpos_time_lcdView p x)

theorem lcdView_m0 (m : Core) (v : UInt64) : ({ m with next_m0_time := v } : Core).lcdView = m.lcdView := rfl

attribute [local irreducible] Sprites.map_entries in
theorem map_sprites_view (q : Core) : view (Sprites.map_sprites q) = view q := by
  have e : (Sprites.map_sprites q).lcdView = q.lcdView := by
    have h := Sprites.map_entries_lcdView 40 0 { q with sprite_num := bytes 144 0x80 }
    have e1 : ({ q with sprite_num := bytes 144 0x80 } : Core).lcdView = q.lcdView := rfl
    unfold Sprites.map_sprites
    exact (lcdView_m0 _ _).trans (h.trans e1)
  exact view_of_lcd e

theorem sprites_view (p : Core) (t : UInt64) : view (Sprites.do_event p t).1 = view p := by
  have h1 : view (Sprites.reader_update p t) = view p :=
    view_of_lcd (congrArg Kept.view (Sprites.reader_update_kept p t))
  have e : (Sprites.do_event p t).1 = Sprites.map_sprites (Sprites.reader_update p t) := rfl
  rw [e]
  exact (map_sprites_view _).trans h1

theorem sprites_due (p : Core) (t : UInt64) (ht : t.toNat < 13835058055282000000) :
    t.toNat < (Sprites.do_event p t).2.toNat := by
  unfold Sprites.do_event
  dsimp only
  split
  · rw [UInt64.toNat_add]
    unfold Lycnt.line_time
    split <;> simp only [UInt64.reduceToNat] <;> comega
  · rw [disabled_toNat]; comega

/-- `q'` differs from `q` only in ways `dot`'s bookkeeping ignores, plus `ev`. -/
structure Same (q q' : Core) : Prop where
  lcdc : q'.lcdc = q.lcdc
  ds : q'.ds = q.ds
  cc : q'.cc = q.cc
  ly : q'.ly = q.ly
  ly_time : q'.ly_time = q.ly_time
  ev_ly : q'.ev_ly = q.ev_ly
  size : q'.ev.size = q.ev.size

theorem Same.refl (q : Core) : Same q q := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Same.trans {a b c : Core} (h : Same a b) (k : Same b c) : Same a c :=
  ⟨k.lcdc.trans h.lcdc, k.ds.trans h.ds, k.cc.trans h.cc, k.ly.trans h.ly,
    k.ly_time.trans h.ly_time, k.ev_ly.trans h.ev_ly, k.size.trans h.size⟩

theorem Same.of_view {q q' : Core} (h : view q' = view q) : Same q q' :=
  ⟨congrArg View.lcdc h, congrArg View.ds h, congrArg View.cc h, congrArg View.ly h,
    congrArg View.ly_time h, congrArg View.ev_ly h, congrArg (fun v => v.ev.size) h⟩

theorem set_same (p : Core) (i : Nat) (v : UInt64) : Same p (set_ev p i v) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, set_ev_size p i v⟩

-- Rewriting with these three is much cheaper than `rfl` through a chain of `set_ev`s.
theorem view_set_ev (p : Core) (i : Nat) (v : UInt64) :
    view (set_ev p i v) = { view p with ev := (set_ev p i v).ev } := rfl

theorem set_ev_stat_reg (p : Core) (i : Nat) (v : UInt64) : (set_ev p i v).stat_reg = p.stat_reg :=
  rfl

theorem mode1_set_ev (p : Core) (i : Nat) (v t : UInt64) :
    Lcd.mode1_irq_schedule (set_ev p i v) t = Lcd.mode1_irq_schedule p t := rfl

theorem evAt_of_view {q q' : Core} (h : view q' = view q) (j : Nat) : q'.evAt j = q.evAt j := by
  have := congrArg View.ev h
  simp only [view] at this
  simp only [Core.evAt, this]

/-- A step that keeps the followed fields, and the event slots other than 5 and 7 (mode 0 and
HDMA), which it leaves disabled if they were. -/
structure Calm (q q' : Core) : Prop extends Same q q' where
  vblank : q'.vblank_edge = q.vblank_edge
  lyc : q'.lyc_time = q.lyc_time
  other : ∀ j, j ≠ 5 → j ≠ 7 → q'.evAt j = q.evAt j
  quiet5 : q.evAt 5 = DISABLED → q'.evAt 5 = DISABLED
  quiet7 : q.evAt 7 = DISABLED → q'.evAt 7 = DISABLED

theorem Calm.of_view {q q' : Core} (h : view q' = view q) : Calm q q' :=
  { Same.of_view h with
    vblank := congrArg View.vblank_edge h
    lyc := congrArg View.lyc_time h
    other := fun j _ _ => evAt_of_view h j
    quiet5 := fun e => (evAt_of_view h 5).trans e
    quiet7 := fun e => (evAt_of_view h 7).trans e }

theorem Calm.trans {a b c : Core} (h : Calm a b) (k : Calm b c) : Calm a c :=
  { h.toSame.trans k.toSame with
    vblank := k.vblank.trans h.vblank
    lyc := k.lyc.trans h.lyc
    other := fun j h5 h7 => (k.other j h5 h7).trans (h.other j h5 h7)
    quiet5 := fun e => k.quiet5 (h.quiet5 e)
    quiet7 := fun e => k.quiet7 (h.quiet7 e) }

theorem Calm.set5 (q : Core) (v : UInt64) (h : q.evAt 5 ≠ DISABLED) : Calm q (set_ev q 5 v) :=
  { set_same q 5 v with
    vblank := rfl, lyc := rfl
    other := fun j h5 _ => by rw [evAt_set, if_neg]; comega
    quiet5 := fun e => absurd e h
    quiet7 := fun e => by rw [evAt_set, if_neg]; exact e; comega }

theorem Calm.set7 (q : Core) (v : UInt64) (h : q.evAt 7 ≠ DISABLED) : Calm q (set_ev q 7 v) :=
  { set_same q 7 v with
    vblank := rfl, lyc := rfl
    other := fun j _ h7 => by rw [evAt_set, if_neg]; comega
    quiet5 := fun e => by rw [evAt_set, if_neg]; exact e; comega
    quiet7 := fun e => absurd e h }

/-- `mode3_cycles_change`'s two halves. -/
def m3m0 (p : Core) : Core :=
  if (p.evAt 7 != DISABLED && decide (p.evAt 7 > p.now)) = true then
    set_ev (Predict.predicted_next_xpos_time p 166).1 7 (Predict.predicted_next_xpos_time p 166).2
  else p

def m3hdma (p : Core) : Core :=
  if (p.evAt 5 != DISABLED && decide (p.evAt 5 > p.last_m0_time)) = true then
    set_ev { (Predict.predicted_next_xpos_time p 167).1 with
      next_m0_time := (Predict.predicted_next_xpos_time p 167).2 } 5
      (Predict.predicted_next_xpos_time p 167).2
  else p

theorem mode3_eq (p : Core) :
    mode3_cycles_change p = m3hdma (m3m0 { p with next_m0_time := 0 }) := by
  -- a bare `rfl` takes the kernel ten seconds
  unfold mode3_cycles_change m3hdma m3m0
  dsimp only
  rfl

theorem m3m0_calm (p : Core) : Calm p (m3m0 p) := by
  unfold m3m0
  split
  · rename_i h
    have hne : p.evAt 7 ≠ DISABLED := bne_iff_ne.mp ((Bool.and_eq_true _ _).mp h).1
    have hv := predict_view p 166
    refine (Calm.of_view hv).trans (Calm.set7 _ _ ?_)
    rw [evAt_of_view hv]; exact hne
  · exact Calm.of_view rfl

theorem m3hdma_calm (p : Core) : Calm p (m3hdma p) := by
  unfold m3hdma
  split
  · rename_i h
    have hne : p.evAt 5 ≠ DISABLED := bne_iff_ne.mp ((Bool.and_eq_true _ _).mp h).1
    have hv := predict_view p 167
    have hc : Calm p { (Predict.predicted_next_xpos_time p 167).1 with
        next_m0_time := (Predict.predicted_next_xpos_time p 167).2 } := Calm.of_view hv
    refine hc.trans (Calm.set5 _ _ ?_)
    show (Predict.predicted_next_xpos_time p 167).1.evAt 5 ≠ DISABLED
    rw [evAt_of_view hv]; exact hne
  · exact Calm.of_view rfl

theorem mode3_calm (p : Core) : Calm p (mode3_cycles_change p) := by
  rw [mode3_eq]
  have h0 : Calm p { p with next_m0_time := 0 } := Calm.of_view rfl
  exact h0.trans ((m3m0_calm _).trans (m3hdma_calm _))

/-! ## One memory event -/

/-- What running event `idx` at time `t` does to the followed fields. -/
structure Eff (q q' : Core) (idx : Nat) (t : UInt64) : Prop extends Same q q' where
  vblank : q'.vblank_edge = (if idx = 2 then true else q.vblank_edge)
  m1 : idx = 2 → q'.evAt 2 = t + Render.shl_ds q FRAME_CYCLES
  lyc : q'.evAt 3 = q'.lyc_time
  other : ∀ j, j ≠ idx → j ≠ 5 → j ≠ 7 → q'.evAt j = q.evAt j
  self : idx ≠ 5 → idx ≠ 7 → t.toNat < (q'.evAt idx).toNat
  quiet5 : idx ≠ 5 → q.evAt 5 = DISABLED → q'.evAt 5 = DISABLED
  quiet7 : idx ≠ 7 → q.evAt 7 = DISABLED → q'.evAt 7 = DISABLED

theorem flag_view (p : Core) (b : UInt8) (t : UInt64) : view (flag_irq p b t) = view p := rfl

/-- Events 0 to 4 and 6: the event's own slot gets a new time, then possibly `mode3_cycles_change`
(which `Calm` covers). -/
theorem eff_of {q a q' : Core} {idx : Nat} {t v : UInt64} (hi : idx < 8) (h5 : idx ≠ 5)
    (h7 : idx ≠ 7) (hsz : q.ev.size = 8) (h2 : idx ≠ 2) (hv : view a = view q)
    (hc : Calm (set_ev a idx v) q') (ht : t.toNat < v.toNat)
    (hlyc : idx ≠ 3 → q.evAt 3 = q.lyc_time) (hlyc3 : idx = 3 → v = a.lyc_time) :
    Eff q q' idx t := by
  have hsame : Same q a := Same.of_view hv
  have hasz : a.ev.size = 8 := by rw [hsame.size, hsz]
  have hself : q'.evAt idx = v := by
    rw [hc.other idx h5 h7, evAt_set, if_pos ⟨rfl, by comega⟩]
  have hoth : ∀ j, j ≠ idx → j ≠ 5 → j ≠ 7 → q'.evAt j = q.evAt j := by
    intro j hj a5 a7
    rw [hc.other j a5 a7, evAt_set, if_neg (fun h => hj h.1.symm), evAt_of_view hv]
  exact
    { (hsame.trans ((set_same a idx v).trans hc.toSame)) with
      vblank := by
        rw [if_neg h2, hc.vblank]; exact congrArg View.vblank_edge hv
      m1 := fun e => absurd e h2
      lyc := by
        by_cases h3 : idx = 3
        · have e1 : q'.lyc_time = a.lyc_time := hc.lyc
          rw [e1, ← h3, hself]; exact hlyc3 h3
        · have e1 : q'.lyc_time = a.lyc_time := hc.lyc
          have e2 : a.lyc_time = q.lyc_time := congrArg View.lyc_time hv
          rw [hoth 3 (fun h => h3 h.symm) (by comega) (by comega), e1, e2]
          exact hlyc h3
      other := hoth
      self := fun _ _ => by rw [hself]; exact ht
      quiet5 := fun _ e => by
        refine hc.quiet5 ?_
        rw [evAt_set, if_neg (fun h => h5 h.1), evAt_of_view hv]; exact e
      quiet7 := fun _ e => by
        refine hc.quiet7 ?_
        rw [evAt_set, if_neg (fun h => h7 h.1), evAt_of_view hv]; exact e }

theorem mem_event_eff (q : Core) (idx : Nat) (t : UInt64) (hi : idx < 8) (hsz : q.ev.size = 8)
    (hev : q.evAt idx = t) (hlyc : q.evAt 3 = q.lyc_time) (hly : q.ly.toNat < 154)
    (ht : t.toNat < 13835058055282000000) (h1 : t.toNat < q.ly_time.toNat)
    (h2 : idx = 3 → q.ly_time.toNat ≤ t.toNat + S q * 456) :
    Eff q (mem_event q idx t) idx t := by
  have hS := S_cases q
  have hcases : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 := by
    comega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- one-shot STAT
    refine eff_of (a := flag_irq q 2 0) (v := DISABLED) hi (by comega) (by comega) hsz (by comega)
      (flag_view _ _ _) (Calm.of_view rfl) ?_ (fun _ => hlyc) (fun h => by comega)
    rw [disabled_toNat]; comega
  · -- one-shot WY2
    have hm := mode3_calm { q with wy2 := q.wy }
    have hw : Calm q (mode3_cycles_change { q with wy2 := q.wy }) :=
      (Calm.of_view (q := q) (q' := { q with wy2 := q.wy }) rfl).trans hm
    show Eff q (set_ev (mode3_cycles_change { q with wy2 := q.wy }) 1 DISABLED) 1 t
    generalize mode3_cycles_change { q with wy2 := q.wy } = m at hw ⊢
    have hsz' : m.ev.size = 8 := by rw [hw.size, hsz]
    have hself : (set_ev m 1 DISABLED).evAt 1 = DISABLED := by rw [evAt_set, if_pos ⟨rfl, by comega⟩]
    have hoth : ∀ j, j ≠ 1 → (set_ev m 1 DISABLED).evAt j = m.evAt j := by
      intro j hj; rw [evAt_set, if_neg (fun h => hj h.1.symm)]
    exact
      { hw.toSame.trans (set_same _ 1 DISABLED) with
        vblank := hw.vblank
        m1 := fun e => by comega
        lyc := by
          rw [hoth 3 (by comega), hw.other 3 (by comega) (by comega), hlyc]
          exact hw.lyc.symm
        other := fun j a b c => by rw [hoth j a, hw.other j b c]
        self := fun _ _ => by rw [hself, disabled_toNat]; comega
        quiet5 := fun _ e => by rw [hoth 5 (by comega)]; exact hw.quiet5 e
        quiet7 := fun _ e => by rw [hoth 7 (by comega)]; exact hw.quiet7 e }
  · -- mode 1
    let r := Irqs.ms_do_m1 q q.stat_reg
    let a := flag_irq r.1 (if r.2 then 3 else 1) t
    have hv : view a = view q := rfl
    have hsame : Same q a := Same.of_view hv
    have hasz : a.ev.size = 8 := by rw [hsame.size, hsz]
    show Eff q { set_ev a 2 (t + Render.shl_ds a FRAME_CYCLES) with vblank_edge := true } 2 t
    have hshl : Render.shl_ds a FRAME_CYCLES = Render.shl_ds q FRAME_CYCLES := by
      unfold Render.shl_ds; rw [hsame.ds]
    generalize hw : t + Render.shl_ds a FRAME_CYCLES = w
    have hwn : w.toNat = t.toNat + S q * 70224 := by
      rw [← hw, hshl, add_shl_toNat]
      · rfl
      · comega
      · show (70224 : Nat) < _; comega
    have hat : ∀ j, ({ set_ev a 2 w with vblank_edge := true } : Core).evAt j
        = if 2 = j ∧ j < 8 then w else q.evAt j := by
      intro j
      show (set_ev a 2 w).evAt j = _
      rw [evAt_set, hasz, evAt_of_view hv]
    exact
      { lcdc := hsame.lcdc, ds := hsame.ds, cc := hsame.cc, ly := hsame.ly
        ly_time := hsame.ly_time, ev_ly := hsame.ev_ly
        size := (set_ev_size a 2 w).trans hsame.size
        vblank := rfl
        m1 := fun _ => by rw [hat, if_pos ⟨rfl, by comega⟩, ← hw, hshl]
        lyc := by
          rw [hat, if_neg (by comega), hlyc]; rfl
        other := fun j hj _ _ => by rw [hat, if_neg (fun h => hj h.1.symm)]
        self := fun _ _ => by
          rw [hat, if_pos ⟨rfl, by comega⟩, hwn]
          rcases hS with e | e <;> rw [e] <;> comega
        quiet5 := fun _ e => by rw [hat, if_neg (by comega)]; exact e
        quiet7 := fun _ e => by rw [hat, if_neg (by comega)]; exact e }
  · -- LYC
    have hlt : q.lyc_time = t := by rw [← hlyc]; exact hev
    have hv : view (Irqs.lyc_do_event q).1 = { view q with lyc_time := (Irqs.lyc_do_event q).1.lyc_time } := rfl
    have hdue : t.toNat < (Irqs.lyc_do_event q).1.lyc_time.toNat := by
      unfold Irqs.lyc_do_event
      dsimp only
      rw [hlt]
      exact lyc_schedule_gt _ _ _ t hly ht h1 (h2 rfl)
    let r := Irqs.lyc_do_event q
    let a := if r.2 then flag_irq r.1 2 t else r.1
    have hva : view a = view r.1 := by
      show view (if r.2 then flag_irq r.1 2 t else r.1) = view r.1
      split <;> rfl
    show Eff q (set_ev a 3 a.lyc_time) 3 t
    have halt : a.lyc_time = r.1.lyc_time := congrArg View.lyc_time hva
    have hev' : a.ev = q.ev := by
      have := congrArg View.ev hva
      exact this
    have hsame : Same q a :=
      ⟨congrArg View.lcdc hva, congrArg View.ds hva, congrArg View.cc hva, congrArg View.ly hva,
        congrArg View.ly_time hva, congrArg View.ev_ly hva, by rw [hev']⟩
    have hat : ∀ j, (set_ev a 3 a.lyc_time).evAt j = if 3 = j ∧ j < 8 then a.lyc_time else q.evAt j := by
      intro j
      rw [evAt_set, hsame.size, hsz]
      simp only [Core.evAt, hev']
    exact
      { hsame.trans (set_same a 3 a.lyc_time) with
        vblank := by
          rw [if_neg (by comega)]
          show a.vblank_edge = q.vblank_edge
          exact congrArg View.vblank_edge hva
        m1 := fun e => by comega
        lyc := by
          rw [hat, if_pos ⟨rfl, by comega⟩]; rfl
        other := fun j hj _ _ => by rw [hat, if_neg (fun h => hj h.1.symm)]
        self := fun _ _ => by rw [hat, if_pos ⟨rfl, by comega⟩, halt]; exact hdue
        quiet5 := fun _ e => by rw [hat, if_neg (by comega)]; exact e
        quiet7 := fun _ e => by rw [hat, if_neg (by comega)]; exact e }
  · -- sprite map
    exact eff_of (a := (Sprites.do_event q t).1) (v := (Sprites.do_event q t).2) hi (by comega)
      (by comega) hsz (by comega) (sprites_view _ _) (mode3_calm _) (sprites_due _ _ ht)
      (fun _ => hlyc) (fun h => by comega)
  · -- HDMA: the slot's new time is the predictor's
    have hv0 : view (flag_hdma_video q) = view q := by
      unfold flag_hdma_video; split <;> rfl
    have hv : view (Predict.predicted_next_xpos_time (flag_hdma_video q) 167).1 = view q :=
      (predict_view _ _).trans hv0
    show Eff q (set_ev { (Predict.predicted_next_xpos_time (flag_hdma_video q) 167).1 with
      next_m0_time := (Predict.predicted_next_xpos_time (flag_hdma_video q) 167).2 } 5
      (Predict.predicted_next_xpos_time (flag_hdma_video q) 167).2) 5 t
    generalize (Predict.predicted_next_xpos_time (flag_hdma_video q) 167).2 = w
    generalize (Predict.predicted_next_xpos_time (flag_hdma_video q) 167).1 = b at hv ⊢
    have hv' : view { b with next_m0_time := w } = view q := hv
    generalize ({ b with next_m0_time := w } : Core) = a at hv' ⊢
    have hsame : Same q a := Same.of_view hv'
    have hat : ∀ j, j ≠ 5 → (set_ev a 5 w).evAt j = q.evAt j := by
      intro j hj
      rw [evAt_set, if_neg (fun h => hj h.1.symm), evAt_of_view hv']
    exact
      { hsame.trans (set_same a 5 w) with
        vblank := by
          rw [if_neg (by comega)]
          exact congrArg View.vblank_edge hv'
        m1 := fun e => by comega
        lyc := by
          rw [hat 3 (by comega), hlyc]
          exact (congrArg View.lyc_time hv').symm
        other := fun j hj _ _ => hat j hj
        self := fun a _ => absurd rfl a
        quiet5 := fun a _ => absurd rfl a
        quiet7 := fun _ e => by rw [hat 7 (by comega)]; exact e }
  · -- mode 2
    let ly := if q.ev_ly - t < 16 then inc_ly q.ly else q.ly
    let r := Irqs.ms_do_m2 q ly q.stat_reg q.lyc_src
    let a := if r.2 then flag_irq r.1 2 t else r.1
    have hv : view a = view q := by
      show view (if r.2 then flag_irq r.1 2 t else r.1) = view q
      split <;> rfl
    let next : UInt64 :=
      if a.stat_reg &&& 0x08 == 0 then
        if ly == 0 then 456 - 2 else if ly == 144 then 456 + 456 * 9 + 2 else 456
      else FRAME_CYCLES
    show Eff q (set_ev a 6 (t + Render.shl_ds a next)) 6 t
    refine eff_of (a := a) (v := t + Render.shl_ds a next) hi (by comega) (by comega) hsz (by comega)
      hv (Calm.of_view rfl) ?_ (fun _ => hlyc) (fun h => by comega)
    have key2 : ∀ b1 b2 b3 : Bool,
        0 < (if b1 then if b2 then (456 - 2 : UInt64) else if b3 then 456 + 456 * 9 + 2 else 456
          else FRAME_CYCLES).toNat ∧
        (if b1 then if b2 then (456 - 2 : UInt64) else if b3 then 456 + 456 * 9 + 2 else 456
          else FRAME_CYCLES).toNat < 1000000 := by decide
    have hn : 0 < next.toNat ∧ next.toNat < 1000000 := key2 _ _ _
    have hSa := S_cases a
    rw [add_shl_toNat]
    · rcases hSa with e | e <;> rw [e] <;> comega
    · comega
    · exact hn.2
  · -- mode 0: the slot's new time is the predictor's, or disabled
    let r := Irqs.ms_do_m0 q q.ly q.stat_reg q.lyc_src
    let a := if r.2 then flag_irq r.1 2 t else r.1
    have hv : view a = view q := by
      show view (if r.2 then flag_irq r.1 2 t else r.1) = view q
      split <;> rfl
    show Eff q (if a.stat_reg &&& 0x08 != 0 then
        set_ev (Predict.predicted_next_xpos_time a 166).1 7 (Predict.predicted_next_xpos_time a 166).2
      else set_ev a 7 DISABLED) 7 t
    have key : ∀ (b : Core) (w : UInt64), view b = view q → Eff q (set_ev b 7 w) 7 t := by
      intro b w hb
      have hsame : Same q b := Same.of_view hb
      have hat : ∀ j, j ≠ 7 → (set_ev b 7 w).evAt j = q.evAt j := by
        intro j hj
        rw [evAt_set, if_neg (fun h => hj h.1.symm), evAt_of_view hb]
      exact
        { hsame.trans (set_same b 7 w) with
          vblank := by
            rw [if_neg (by comega)]
            exact congrArg View.vblank_edge hb
          m1 := fun e => by comega
          lyc := by
            rw [hat 3 (by comega), hlyc]
            exact (congrArg View.lyc_time hb).symm
          other := fun j hj _ _ => hat j hj
          self := fun _ a => absurd rfl a
          quiet5 := fun _ e => by rw [hat 5 (by comega)]; exact e
          quiet7 := fun a _ => absurd rfl a }
    split
    · exact key _ _ ((predict_view _ _).trans hv)
    · exact key _ _ hv

/-! ## The earliest event -/

theorem next_go_spec (p : Core) : ∀ (n i : Nat) (best : UInt64) (idx : Nat),
    let r := next_mem_event_go p n i best idx
    r.1.toNat ≤ best.toNat ∧ (∀ j, i ≤ j → j < i + n → r.1.toNat ≤ (p.evAt j).toNat) ∧
    (r = (best, idx) ∨ ∃ j, i ≤ j ∧ j < i + n ∧ r = (p.evAt j, j)) := by
  intro n
  induction n with
  | zero =>
    intro i best idx
    refine ⟨Nat.le_refl _, fun j a b => by comega, Or.inl rfl⟩
  | succ n ih =>
    intro i best idx
    simp only [next_mem_event_go]
    split
    · rename_i h
      have h' := UInt64.le_iff_toNat_le.mp h
      obtain ⟨a, b, c⟩ := ih (i + 1) (p.evAt i) i
      refine ⟨by comega, fun j hj hj2 => ?_, Or.inr ?_⟩
      · by_cases e : j = i
        · subst e; exact a
        · exact b j (by comega) (by comega)
      · rcases c with c | ⟨j, x, y, z⟩
        · exact ⟨i, Nat.le_refl _, by comega, c⟩
        · exact ⟨j, by comega, by comega, z⟩
    · rename_i h
      have h' : ¬ (p.evAt i).toNat ≤ best.toNat := fun k => h (UInt64.le_iff_toNat_le.mpr k)
      obtain ⟨a, b, c⟩ := ih (i + 1) best idx
      refine ⟨a, fun j hj hj2 => ?_, ?_⟩
      · by_cases e : j = i
        · subst e; comega
        · exact b j (by comega) (by comega)
      · rcases c with c | ⟨j, x, y, z⟩
        · exact Or.inl c
        · exact Or.inr ⟨j, by comega, by comega, z⟩

theorem next_mem_spec (p : Core) :
    (next_mem_event p).2 < 8 ∧ p.evAt (next_mem_event p).2 = (next_mem_event p).1 ∧
    ∀ j, j < 8 → (next_mem_event p).1.toNat ≤ (p.evAt j).toNat := by
  have h0 : next_mem_event p = next_mem_event_go p 7 1 (p.evAt 0) 0 := by
    show next_mem_event_go p (7 + 1) 0 DISABLED 0 = _
    rw [next_mem_event_go, if_pos]
    rw [UInt64.le_iff_toNat_le, disabled_toNat]
    have := UInt64.toNat_lt (p.evAt 0)
    comega
  obtain ⟨a, b, c⟩ := next_go_spec p 7 1 (p.evAt 0) 0
  rw [h0]
  have hall : ∀ j, j < 8 → (next_mem_event_go p 7 1 (p.evAt 0) 0).1.toNat ≤ (p.evAt j).toNat := by
    intro j hj
    by_cases e : j = 0
    · subst e; exact a
    · exact b j (by comega) (by comega)
  rcases c with c | ⟨j, x, y, z⟩
  · exact ⟨by rw [c]; show (0 : Nat) < 8; comega, by rw [c], hall⟩
  · exact ⟨by rw [z]; show j < 8; comega, by rw [z], hall⟩

/-! ## The loop -/

/-- The LY event's turn of the loop. -/
def lyStep (p : Core) : Core :=
  let q := Lycnt.ly_event (Render.update p p.ev_ly)
  { q with ev_ly := q.ly_time }

/-- The mode-0 and HDMA slots (the only ones the predictor writes) end up after `t`, or are left
alone by another event. -/
def StepOK (q : Core) (idx : Nat) (t : UInt64) : Prop :=
  ∀ j, j = 5 ∨ j = 7 → t.toNat < ((mem_event q idx t).evAt j).toNat ∨
    (j ≠ idx ∧ (mem_event q idx t).evAt j = q.evAt j)

/-- `StepOK` at every memory event of the run of the event loop. -/
def Good : Nat → Core → UInt64 → Prop
  | 0, _, _ => True
  | n + 1, p, cc =>
    let me := next_mem_event p
    if p.ev_ly ≤ me.1 then
      if cc < p.ev_ly then True else Good n (lyStep p) cc
    else
      if cc < me.1 then True
      else StepOK (Render.update p me.1) me.2 me.1 ∧
        Good n (mem_event (Render.update p me.1) me.2 me.1) cc

theorem loop_ly (n : Nat) (p : Core) (cc : UInt64) (h : p.ev_ly ≤ (next_mem_event p).1)
    (hd : ¬ cc < p.ev_ly) : update_loop (n + 1) p cc = update_loop n (lyStep p) cc := by
  simp only [update_loop, h, decide_true, if_true, if_neg hd, lyStep]

theorem loop_mem (n : Nat) (p : Core) (cc : UInt64) (h : ¬ p.ev_ly ≤ (next_mem_event p).1)
    (hd : ¬ cc < (next_mem_event p).1) :
    update_loop (n + 1) p cc = update_loop n
      (mem_event (Render.update p (next_mem_event p).1) (next_mem_event p).2 (next_mem_event p).1)
      cc := by
  simp only [update_loop, h, decide_false, Bool.false_eq_true, if_false, if_neg hd]

theorem loop_stop (n : Nat) (p : Core) (cc : UInt64)
    (hd : cc < (if p.ev_ly ≤ (next_mem_event p).1 then p.ev_ly else (next_mem_event p).1)) :
    update_loop (n + 1) p cc = p := by
  by_cases h : p.ev_ly ≤ (next_mem_event p).1
  · rw [if_pos h] at hd
    simp only [update_loop, h, decide_true, if_true, if_pos hd]
  · rw [if_neg h] at hd
    simp only [update_loop, h, decide_false, Bool.false_eq_true, if_false, if_pos hd]

/-- What the state before the dot fixes: the clock `C`, the LY time `T`, the line `l`, the mode-1
event time `e` and the clock units per dot `s`. -/
structure Start where
  C : Nat
  T : Nat
  l : Nat
  e : Nat
  s : Nat
  lcdc : UInt8

def nl (l : Nat) : Nat := if l = 153 then 0 else l + 1

structure StartOK (a : Start) : Prop where
  s : a.s = 1 ∨ a.s = 2
  l : a.l < 154
  C : a.C < 9223372036854775808
  T1 : a.C < a.T
  T2 : a.T ≤ a.C + a.s * 456
  e1 : a.C < a.e
  e2 : a.e ≤ a.C + a.s * 70224

/-- The loop's invariant; `lo` is a lower bound of all event times. -/
structure Mid (a : Start) (p : Core) (lo : Nat) : Prop where
  lcdc : p.lcdc = a.lcdc
  s : S p = a.s
  cc : p.cc.toNat = a.C + a.s
  size : p.ev.size = 8
  ev_ly : p.ev_ly = p.ly_time
  lo1 : a.C < lo
  lo2 : lo ≤ a.C + a.s + 1
  lb_ly : lo ≤ p.ly_time.toNat
  lb : ∀ j, j < 8 → lo ≤ (p.evAt j).toNat
  lyc : p.evAt 3 = p.lyc_time
  ly : (p.ly.toNat = a.l ∧ p.ly_time.toNat = a.T) ∨
    (a.T ≤ a.C + a.s ∧ a.T ≤ lo ∧ p.ly.toNat = nl a.l ∧ p.ly_time.toNat = a.T + a.s * 456)
  m1 : ((p.evAt 2).toNat + a.s * (p.ly.toNat * 456 + 456)) % (a.s * 70224)
    = (p.ly_time.toNat + a.s * vb) % (a.s * 70224)
  vblank : (p.vblank_edge = false ∧ (p.evAt 2).toNat = a.e) ∨
    (p.vblank_edge = true ∧ a.e ≤ a.C + a.s ∧ (p.evAt 2).toNat = a.e + a.s * 70224)

theorem Mid.ly_lt {a p lo} (h : Mid a p lo) (ok : StartOK a) : p.ly.toNat < 154 := by
  rcases h.ly with ⟨x, _⟩ | ⟨_, _, x, _⟩
  · rw [x]; exact ok.l
  · rw [x]; unfold nl; have := ok.l; split <;> comega

theorem Mid.render {a p lo} (h : Mid a p lo) (t : UInt64) : Mid a (Render.update p t) lo := by
  have hv := render_view p t
  have hs : Same p (Render.update p t) := Same.of_view hv
  have he : ∀ j, (Render.update p t).evAt j = p.evAt j := evAt_of_view hv
  have hvb : (Render.update p t).vblank_edge = p.vblank_edge := congrArg View.vblank_edge hv
  have hl : (Render.update p t).lyc_time = p.lyc_time := congrArg View.lyc_time hv
  refine
    { lcdc := hs.lcdc.trans h.lcdc
      s := by rw [← h.s]; unfold S; rw [hs.ds]
      cc := by rw [hs.cc, h.cc]
      size := hs.size.trans h.size
      ev_ly := by rw [hs.ev_ly, hs.ly_time, h.ev_ly]
      lo1 := h.lo1
      lo2 := h.lo2
      lb_ly := by rw [hs.ly_time]; exact h.lb_ly
      lb := fun j hj => by rw [he]; exact h.lb j hj
      lyc := by rw [he, hl, h.lyc]
      ly := by rw [hs.ly, hs.ly_time]; exact h.ly
      m1 := by rw [he, hs.ly, hs.ly_time]; exact h.m1
      vblank := by rw [he, hvb]; exact h.vblank }

/-- The number of events due at `t`. -/
def cnt (p : Core) (t : Nat) : Nat :=
  (if p.ly_time.toNat = t then 1 else 0) +
  (if (p.evAt 0).toNat = t then 1 else 0) + (if (p.evAt 1).toNat = t then 1 else 0) +
  (if (p.evAt 2).toNat = t then 1 else 0) + (if (p.evAt 3).toNat = t then 1 else 0) +
  (if (p.evAt 4).toNat = t then 1 else 0) + (if (p.evAt 5).toNat = t then 1 else 0) +
  (if (p.evAt 6).toNat = t then 1 else 0) + (if (p.evAt 7).toNat = t then 1 else 0)

theorem cnt_le (p : Core) (t : Nat) : cnt p t ≤ 9 := by
  have h : ∀ (c : Prop) [Decidable c], (if c then 1 else 0 : Nat) ≤ 1 := by
    intro c _; split <;> decide
  unfold cnt
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (h _) (h _)) (h _)) (h _)) (h _)) (h _))
    (h _)) (h _)) (h _)

theorem cnt_render (p : Core) (u : UInt64) (t : Nat) : cnt (Render.update p u) t = cnt p t := by
  have hv := render_view p u
  have hs : Same p (Render.update p u) := Same.of_view hv
  unfold cnt
  simp only [evAt_of_view hv, hs.ly_time]

theorem indicator_le (x y t : Nat) (h : x = t → y = t) :
    (if x = t then 1 else 0) ≤ (if y = t then 1 else (0 : Nat)) := by
  by_cases a : x = t
  · rw [if_pos a, if_pos (h a)]; exact Nat.le_refl _
  · rw [if_neg a]; exact Nat.zero_le _

theorem indicator_lt (x y t : Nat) (hx : x ≠ t) (hy : y = t) :
    (if x = t then 1 else 0) + 1 ≤ (if y = t then 1 else (0 : Nat)) := by
  rw [if_neg hx, if_pos hy]; exact Nat.le_refl _

theorem mid_lyStep {a p lo} (ok : StartOK a) (h : Mid a p lo)
    (hle : p.ev_ly ≤ (next_mem_event p).1) (hd : p.ev_ly.toNat ≤ a.C + a.s) :
    Mid a (lyStep p) p.ly_time.toNat ∧
      cnt (lyStep p) p.ly_time.toNat + 1 ≤ cnt p p.ly_time.toNat := by
  have hT : p.ly_time.toNat ≤ a.C + a.s := by rw [← h.ev_ly]; exact hd
  have hlo := h.lb_ly
  have hlo1 := h.lo1
  have hs := ok.s
  have hC := ok.C
  have hT1 := ok.T1
  -- the LY counter has not moved yet: one LY event a dot
  have hold : p.ly.toNat = a.l ∧ p.ly_time.toNat = a.T := by
    rcases h.ly with x | ⟨_, _, _, x⟩
    · exact x
    · rcases hs with e | e <;> rw [e] at x hT <;> comega
  have hv := render_view p p.ev_ly
  have hm := h.render p.ev_ly
  have hrs : Same p (Render.update p p.ev_ly) := Same.of_view hv
  have hr_cnt := cnt_render p p.ev_ly
  unfold lyStep
  generalize Render.update p p.ev_ly = r at hv hm hrs hr_cnt ⊢
  have hrt : r.ly_time.toNat = p.ly_time.toNat := by rw [hrs.ly_time]
  have hrl : r.ly = p.ly := hrs.ly
  have hlt : (Lycnt.line_time r).toNat = a.s * 456 := by
    rw [← hm.s]; unfold Lycnt.line_time S; split <;> rfl
  have hly : (Lycnt.ly_event r).ly.toNat = nl a.l := by
    have hl := ok.l
    have e1 : (r.ly + 1).toNat = a.l + 1 := by
      rw [UInt8.toNat_add, hrl, hold.1]
      show (a.l + 1) % 256 = _
      comega
    show (if (r.ly + 1).toUInt64 == LINES_PER_FRAME then (0 : UInt8) else r.ly + 1).toNat = nl a.l
    unfold nl
    by_cases c : a.l = 153
    · have : (r.ly + 1).toUInt64 = LINES_PER_FRAME := by
        apply UInt64.toNat_inj.mp
        rw [UInt8.toNat_toUInt64, e1, c]; rfl
      rw [if_pos (beq_iff_eq.mpr this), if_pos c]; rfl
    · have : ¬ (r.ly + 1).toUInt64 = LINES_PER_FRAME := by
        intro k
        have := congrArg UInt64.toNat k
        rw [UInt8.toNat_toUInt64, e1] at this
        have : a.l + 1 = 154 := this
        comega
      rw [if_neg (fun k => this (beq_iff_eq.mp k)), if_neg c, e1]
  have htime : (Lycnt.ly_event r).ly_time.toNat = a.T + a.s * 456 := by
    show (r.ly_time + Lycnt.line_time r).toNat = _
    rw [UInt64.toNat_add, hlt, hrt, hold.2]
    have := ok.T2
    rcases hs with e | e <;> rw [e] at this ⊢ <;> comega
  have hsame : ∀ j, ({ Lycnt.ly_event r with ev_ly := (Lycnt.ly_event r).ly_time } : Core).evAt j
      = r.evAt j := fun _ => rfl
  have hvb : ((Lycnt.ly_event r).vblank_edge) = r.vblank_edge := rfl
  constructor
  · refine
      { lcdc := hm.lcdc
        s := hm.s
        cc := hm.cc
        size := hm.size
        ev_ly := rfl
        lo1 := by comega
        lo2 := by comega
        lb_ly := by
          show _ ≤ (Lycnt.ly_event r).ly_time.toNat
          rw [htime, hold.2]; comega
        lb := fun j hj => by
          rw [hsame]
          have h1 := (next_mem_spec p).2.2 j hj
          have h2 := UInt64.le_iff_toNat_le.mp hle
          rw [h.ev_ly] at h2
          have : r.evAt j = p.evAt j := evAt_of_view hv j
          rw [this]; comega
        lyc := by rw [hsame]; exact hm.lyc
        ly := Or.inr ⟨by comega, by comega, hly, htime⟩
        m1 := by
          show ((r.evAt 2).toNat + a.s * ((Lycnt.ly_event r).ly.toNat * 456 + 456)) % (a.s * 70224)
            = ((Lycnt.ly_event r).ly_time.toNat + a.s * vb) % (a.s * 70224)
          have hm1 := hm.m1
          rw [hrl, hold.1, hrt, hold.2] at hm1
          rw [hly, htime]
          have hl := ok.l
          unfold nl vb at *
          rcases hs with e | e <;> rw [e] at hm1 ⊢ <;> split <;> comega
        vblank := hm.vblank }
  · rw [← hr_cnt p.ly_time.toNat]
    have e1 : (Lycnt.ly_event r).ly_time.toNat ≠ p.ly_time.toNat := by
      rw [htime, hold.2]; rcases hs with e | e <;> rw [e] <;> comega
    unfold cnt
    simp only [hsame]
    show (if (Lycnt.ly_event r).ly_time.toNat = p.ly_time.toNat then 1 else 0) + _ + _ + _ + _ + _ + _ + _ + _ + 1 ≤ _
    rw [if_neg e1, if_pos hrt]
    comega


theorem mid_mem {a p lo} (ok : StartOK a) (h : Mid a p lo)
    (hle : ¬ p.ev_ly ≤ (next_mem_event p).1) (hd : (next_mem_event p).1.toNat ≤ a.C + a.s)
    (hs : StepOK (Render.update p (next_mem_event p).1) (next_mem_event p).2 (next_mem_event p).1) :
    Mid a (mem_event (Render.update p (next_mem_event p).1) (next_mem_event p).2
        (next_mem_event p).1) (next_mem_event p).1.toNat ∧
      cnt (mem_event (Render.update p (next_mem_event p).1) (next_mem_event p).2
        (next_mem_event p).1) (next_mem_event p).1.toNat + 1 ≤ cnt p (next_mem_event p).1.toNat := by
  obtain ⟨hidx, hev, hmin⟩ := next_mem_spec p
  generalize (next_mem_event p).2 = idx at hidx hev hs ⊢
  generalize (next_mem_event p).1 = t at hev hmin hle hd hs ⊢
  have hss := ok.s
  have hC := ok.C
  have hT1 := ok.T1
  have hT2 := ok.T2
  have he1 := ok.e1
  have htly : t.toNat < p.ly_time.toNat := by
    have : ¬ p.ev_ly.toNat ≤ t.toNat := fun k => hle (UInt64.le_iff_toNat_le.mpr k)
    rw [h.ev_ly] at this; comega
  have hlot : lo ≤ t.toNat := by
    rw [← hev]; exact h.lb idx hidx
  have hm := h.render t
  have hrev : (Render.update p t).evAt idx = t := by
    rw [evAt_of_view (render_view p t)]; exact hev
  have hrt : (Render.update p t).ly_time = p.ly_time := (Same.of_view (render_view p t)).ly_time
  have hrmin : ∀ j, j < 8 → t.toNat ≤ ((Render.update p t).evAt j).toNat := by
    intro j hj
    rw [evAt_of_view (render_view p t)]; exact hmin j hj
  rw [← cnt_render p t]
  generalize Render.update p t = r at hm hrev hrt hrmin hs ⊢
  have hrs : S r = a.s := hm.s
  have eff : Eff r (mem_event r idx t) idx t := by
    refine mem_event_eff r idx t hidx hm.size hrev hm.lyc (hm.ly_lt ok) ?_ ?_ (fun _ => ?_)
    · comega
    · rw [hrt]; exact htly
    · rw [hrs]
      have hlo1 := hm.lo1
      rcases hm.ly with ⟨_, x⟩ | ⟨_, x, _, y⟩
      · rcases hss with e | e <;> rw [e] at hT2 ⊢ <;> comega
      · rcases hss with e | e <;> rw [e] at y ⊢ <;> comega
  have hnew : ∀ j, j < 8 → t.toNat < ((mem_event r idx t).evAt j).toNat ∨
      (j ≠ idx ∧ (mem_event r idx t).evAt j = r.evAt j) := by
    intro j hj
    by_cases h57 : j = 5 ∨ j = 7
    · exact hs j h57
    · have h5 : j ≠ 5 := fun c => h57 (Or.inl c)
      have h7 : j ≠ 7 := fun c => h57 (Or.inr c)
      by_cases c : j = idx
      · subst c; exact Or.inl (eff.self h5 h7)
      · exact Or.inr ⟨c, eff.other j c h5 h7⟩
  generalize mem_event r idx t = q at eff hnew ⊢
  have hlb : ∀ j, j < 8 → t.toNat ≤ (q.evAt j).toNat := by
    intro j hj
    rcases hnew j hj with c | ⟨_, c⟩
    · comega
    · rw [c]; exact hrmin j hj
  have hqt : q.ly_time = r.ly_time := eff.ly_time
  have hqly : q.ly = r.ly := eff.ly
  constructor
  · exact
      { lcdc := eff.lcdc.trans hm.lcdc
        s := by rw [← hrs]; unfold S; rw [eff.ds]
        cc := by rw [eff.cc]; exact hm.cc
        size := eff.size.trans hm.size
        ev_ly := by rw [eff.ev_ly, hqt]; exact hm.ev_ly
        lo1 := by have := h.lo1; comega
        lo2 := by comega
        lb_ly := by rw [hqt, hrt]; comega
        lb := hlb
        lyc := eff.lyc
        ly := by
          rw [hqly, hqt]
          rcases hm.ly with x | ⟨x1, x2, x3, x4⟩
          · exact Or.inl x
          · exact Or.inr ⟨x1, by comega, x3, x4⟩
        m1 := by
          rw [hqly, hqt]
          by_cases c : idx = 2
          · have e2 := eff.m1 c
            have hm1 := hm.m1
            rw [← c, hrev] at hm1
            rw [e2, add_shl_toNat]
            · rw [hrs, show FRAME_CYCLES.toNat = 70224 from rfl]
              unfold vb at hm1 ⊢
              rcases hss with e | e <;> rw [e] at hm1 ⊢ <;> comega
            · comega
            · show (70224 : Nat) < _; comega
          · rw [eff.other 2 (fun k => c k.symm) (by comega) (by comega)]; exact hm.m1
        vblank := by
          rw [eff.vblank]
          by_cases c : idx = 2
          · rw [if_pos c]
            have e2 := eff.m1 c
            have hq : (q.evAt 2).toNat = t.toNat + a.s * 70224 := by
              rw [e2, add_shl_toNat]
              · rw [hrs]; rfl
              · comega
              · show (70224 : Nat) < _; comega
            have hr2 : (r.evAt 2).toNat = t.toNat := by rw [← c, hrev]
            rcases hm.vblank with ⟨_, x⟩ | ⟨_, x, y⟩
            · exact Or.inr ⟨rfl, by comega, by comega⟩
            · exfalso
              rcases hss with e | e <;> rw [e] at x y hd <;> comega
          · rw [if_neg c, eff.other 2 (fun k => c k.symm) (by comega) (by comega)]
            exact hm.vblank }
  · have key : ∀ j, j < 8 →
        (if (q.evAt j).toNat = t.toNat then 1 else 0) ≤
          (if (r.evAt j).toNat = t.toNat then 1 else (0 : Nat)) := by
      intro j hj
      refine indicator_le _ _ _ (fun e => ?_)
      rcases hnew j hj with c | ⟨_, c⟩
      · comega
      · rw [← c]; exact e
    have strict : (if (q.evAt idx).toNat = t.toNat then 1 else 0) + 1 ≤
        (if (r.evAt idx).toNat = t.toNat then 1 else (0 : Nat)) := by
      refine indicator_lt _ _ _ ?_ (by rw [hrev])
      rcases hnew idx hidx with c | ⟨c, _⟩
      · comega
      · exact absurd rfl c
    have k0 := key 0 (by comega)
    have k1 := key 1 (by comega)
    have k2 := key 2 (by comega)
    have k3 := key 3 (by comega)
    have k4 := key 4 (by comega)
    have k5 := key 5 (by comega)
    have k6 := key 6 (by comega)
    have k7 := key 7 (by comega)
    unfold cnt
    rw [hqt]
    have : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 := by
      comega
    rcases this with c | c | c | c | c | c | c | c <;> rw [c] at strict <;> comega


/-! ## The whole loop -/

-- keep the unifier out of the big definitions
attribute [local irreducible] Render.update Lcd.mem_event Lcd.update_loop Ppu.refresh_ev_next_go

/-- When nothing is due any more, the lower bound is past the clock. -/
theorem Mid.raise {a p lo} (ok : StartOK a) (h : Mid a p lo)
    (h1 : a.C + a.s < p.ly_time.toNat) (h2 : ∀ j, j < 8 → a.C + a.s < (p.evAt j).toNat) :
    Mid a p (a.C + a.s + 1) := by
  have := h.lo2
  have := ok.s
  exact
    { h with
      lo1 := by comega
      lo2 := Nat.le_refl _
      lb_ly := by comega
      lb := fun j hj => by have := h2 j hj; comega
      ly := by
        rcases h.ly with x | ⟨x1, x2, x3, x4⟩
        · exact Or.inl x
        · exact Or.inr ⟨x1, by comega, x3, x4⟩ }

theorem stop_all {a p lo} (ok : StartOK a) (h : Mid a p lo)
    (hd : a.C + a.s < (if p.ev_ly ≤ (next_mem_event p).1 then p.ev_ly
      else (next_mem_event p).1).toNat) : Mid a p (a.C + a.s + 1) := by
  have hmin := (next_mem_spec p).2.2
  by_cases c : p.ev_ly ≤ (next_mem_event p).1
  · rw [if_pos c] at hd
    have c' := UInt64.le_iff_toNat_le.mp c
    refine h.raise ok (by rw [← h.ev_ly]; exact hd) (fun j hj => ?_)
    have := hmin j hj; comega
  · rw [if_neg c] at hd
    have c' : ¬ p.ev_ly.toNat ≤ (next_mem_event p).1.toNat :=
      fun k => c (UInt64.le_iff_toNat_le.mpr k)
    refine h.raise ok (by rw [← h.ev_ly]; comega) (fun j hj => ?_)
    have := hmin j hj; comega

theorem loop_done {a} (ok : StartOK a) (cc : UInt64) (hcc : cc.toNat = a.C + a.s) :
    ∀ (n : Nat) (p : Core) (lo : Nat), Mid a p lo → 10 * (a.C + a.s + 1 - lo) + cnt p lo < n →
      Good n p cc → Mid a (update_loop n p cc) (a.C + a.s + 1) := by
  intro n
  induction n with
  | zero => intro p lo _ h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro p lo h hf hg
    have hlo2 := h.lo2
    simp only [Good] at hg
    by_cases c : p.ev_ly ≤ (next_mem_event p).1
    · rw [if_pos c] at hg
      by_cases d : cc < p.ev_ly
      · rw [loop_stop n p cc (by rw [if_pos c]; exact d)]
        refine stop_all ok h ?_
        rw [if_pos c, ← hcc]; exact UInt64.lt_iff_toNat_lt.mp d
      · rw [if_neg d] at hg
        rw [loop_ly n p cc c d]
        have hd : p.ev_ly.toNat ≤ a.C + a.s := by
          have : ¬ cc.toNat < p.ev_ly.toNat := fun k => d (UInt64.lt_iff_toNat_lt.mpr k)
          comega
        obtain ⟨hm, hc⟩ := mid_lyStep ok h c hd
        refine ih _ _ hm ?_ hg
        have hlb := h.lb_ly
        have h9 := cnt_le p p.ly_time.toNat
        rw [h.ev_ly] at hd
        by_cases e : p.ly_time.toNat = lo
        · rw [e] at hc ⊢; comega
        · comega
    · rw [if_neg c] at hg
      by_cases d : cc < (next_mem_event p).1
      · rw [loop_stop n p cc (by rw [if_neg c]; exact d)]
        refine stop_all ok h ?_
        rw [if_neg c, ← hcc]; exact UInt64.lt_iff_toNat_lt.mp d
      · rw [if_neg d] at hg
        rw [loop_mem n p cc c d]
        have hd : (next_mem_event p).1.toNat ≤ a.C + a.s := by
          have : ¬ cc.toNat < (next_mem_event p).1.toNat :=
            fun k => d (UInt64.lt_iff_toNat_lt.mpr k)
          comega
        obtain ⟨hm, hc⟩ := mid_mem ok h c hd hg.1
        refine ih _ _ hm ?_ hg.2
        have hlb : lo ≤ (next_mem_event p).1.toNat := by
          have := h.lb _ (next_mem_spec p).1
          rwa [(next_mem_spec p).2.1] at this
        have h9 := cnt_le p (next_mem_event p).1.toNat
        by_cases e : (next_mem_event p).1.toNat = lo
        · rw [e] at hc ⊢; comega
        · comega

/-- With neither the mode-0 nor the HDMA event scheduled, the predictor is never needed. -/
def Quiet (p : Core) : Prop := p.evAt 5 = DISABLED ∧ p.evAt 7 = DISABLED

theorem quiet_loop {a} (ok : StartOK a) (cc : UInt64) (hcc : cc.toNat = a.C + a.s) :
    ∀ (n : Nat) (p : Core) (lo : Nat), Mid a p lo → Quiet p →
      Good n p cc ∧ Quiet (update_loop n p cc) := by
  intro n
  induction n with
  | zero => intro p _ _ q; exact ⟨by simp only [Good], by simp only [Lcd.update_loop]; exact q⟩
  | succ n ih =>
    intro p lo h hq
    simp only [Good]
    by_cases c : p.ev_ly ≤ (next_mem_event p).1
    · rw [if_pos c]
      by_cases d : cc < p.ev_ly
      · rw [if_pos d, loop_stop n p cc (by rw [if_pos c]; exact d)]
        exact ⟨trivial, hq⟩
      · rw [if_neg d, loop_ly n p cc c d]
        have hd : p.ev_ly.toNat ≤ a.C + a.s := by
          have : ¬ cc.toNat < p.ev_ly.toNat := fun k => d (UInt64.lt_iff_toNat_lt.mpr k)
          comega
        refine ih _ _ (mid_lyStep ok h c hd).1 ?_
        have he : ∀ j, (lyStep p).evAt j = p.evAt j := fun j =>
          (show (lyStep p).evAt j = (Render.update p p.ev_ly).evAt j from rfl).trans
            (evAt_of_view (render_view p p.ev_ly) j)
        exact ⟨(he 5).trans hq.1, (he 7).trans hq.2⟩
    · rw [if_neg c]
      by_cases d : cc < (next_mem_event p).1
      · rw [if_pos d, loop_stop n p cc (by rw [if_neg c]; exact d)]
        exact ⟨trivial, hq⟩
      · rw [if_neg d, loop_mem n p cc c d]
        have hd : (next_mem_event p).1.toNat ≤ a.C + a.s := by
          have : ¬ cc.toNat < (next_mem_event p).1.toNat :=
            fun k => d (UInt64.lt_iff_toNat_lt.mpr k)
          comega
        obtain ⟨hidx, hev, _⟩ := next_mem_spec p
        have hC := ok.C
        have hs := ok.s
        have htD : (next_mem_event p).1 ≠ DISABLED := by
          intro e
          rw [e, disabled_toNat] at hd
          rcases hs with x | x <;> rw [x] at hd <;> comega
        -- the event run is neither of the two, and neither gets scheduled
        have hrq : Quiet (Render.update p (next_mem_event p).1) :=
          ⟨(evAt_of_view (render_view p _) 5).trans hq.1,
            (evAt_of_view (render_view p _) 7).trans hq.2⟩
        have h5 : (next_mem_event p).2 ≠ 5 := fun e => htD (by rw [← hev, e]; exact hq.1)
        have h7 : (next_mem_event p).2 ≠ 7 := fun e => htD (by rw [← hev, e]; exact hq.2)
        have hq' : Quiet (mem_event (Render.update p (next_mem_event p).1) (next_mem_event p).2
              (next_mem_event p).1) := by
          have hm := h.render (next_mem_event p).1
          have hrt : (Render.update p (next_mem_event p).1).ly_time = p.ly_time :=
            (Same.of_view (render_view p _)).ly_time
          have htly : (next_mem_event p).1.toNat < p.ly_time.toNat := by
            have : ¬ p.ev_ly.toNat ≤ (next_mem_event p).1.toNat :=
              fun k => c (UInt64.le_iff_toNat_le.mpr k)
            rw [h.ev_ly] at this; comega
          have hlot : lo ≤ (next_mem_event p).1.toNat := by
            have := h.lb _ hidx; rwa [hev] at this
          have eff : Eff (Render.update p (next_mem_event p).1)
              (mem_event (Render.update p (next_mem_event p).1) (next_mem_event p).2
                (next_mem_event p).1) (next_mem_event p).2 (next_mem_event p).1 := by
            refine mem_event_eff _ _ _ hidx hm.size
              (by rw [evAt_of_view (render_view p _)]; exact hev) hm.lyc (hm.ly_lt ok) ?_ ?_ (fun _ => ?_)
            · comega
            · rw [hrt]; exact htly
            · rw [show S (Render.update p (next_mem_event p).1) = a.s from hm.s]
              have hlo1 := hm.lo1
              have hT2 := ok.T2
              rcases hm.ly with ⟨_, x⟩ | ⟨_, x, _, y⟩
              · rcases hs with e | e <;> rw [e] at hT2 ⊢ <;> comega
              · rcases hs with e | e <;> rw [e] at y ⊢ <;> comega
          exact ⟨eff.quiet5 h5 hrq.1, eff.quiet7 h7 hrq.2⟩
        have hstep : StepOK (Render.update p (next_mem_event p).1) (next_mem_event p).2
            (next_mem_event p).1 := by
          intro j hj
          left
          have : (mem_event (Render.update p (next_mem_event p).1) (next_mem_event p).2
              (next_mem_event p).1).evAt j = DISABLED := by
            rcases hj with e | e <;> rw [e]
            · exact hq'.1
            · exact hq'.2
          rw [this, disabled_toNat]
          rcases hs with x | x <;> rw [x] at hd <;> comega
        have := ih _ _ (mid_mem ok h c hd hstep).1 hq'
        exact ⟨⟨hstep, this.1⟩, this.2⟩

/-! ## One dot -/

attribute [local irreducible] Good

/-- The frame position the PPU counts: line `ly`, dot `456 -` the dots left to the next line. -/
def pos (p : Core) : Nat :=
  (p.ly.toNat * 456 + 456 - (p.ly_time.toNat - p.cc.toNat + S p - 1) / S p) % 70224

/-- The invariant of the states with the LCD on. -/
structure Base (p : Core) : Prop where
  size : p.ev.size = 8
  ly : p.ly.toNat < 154
  ly1 : p.cc.toNat < p.ly_time.toNat
  ly2 : p.ly_time.toNat ≤ p.cc.toNat + S p * 456
  ev_ly : p.ev_ly = p.ly_time
  ev : ∀ j, j < 8 → p.cc.toNat < (p.evAt j).toNat
  lyc : p.evAt 3 = p.lyc_time
  m1le : (p.evAt 2).toNat ≤ p.cc.toNat + S p * 70224
  m1 : ((p.evAt 2).toNat + S p * (p.ly.toNat * 456 + 456)) % (S p * 70224)
    = (p.ly_time.toNat + S p * vb) % (S p * 70224)
  next_ly : p.ev_next.toNat ≤ p.ly_time.toNat
  next_ev : ∀ j, j < 8 → p.ev_next.toNat ≤ (p.evAt j).toNat

/-- The state `dot_core` hands to the event loop. -/
def pre (p : Core) : Core :=
  { p with hblank_edge := false, vblank_edge := false, cc := p.cc + (if p.ds then 2 else 1) }

/-- The hypothesis on the predictor, for the dot from `p`. -/
def GoodDot (p : Core) : Prop :=
  p.lcdc &&& 0x80 ≠ 0 → ¬ (pre p).cc < p.ev_next → Good 10000 (pre p) (pre p).cc

def start (p : Core) : Start :=
  ⟨p.cc.toNat, p.ly_time.toNat, p.ly.toNat, (p.evAt 2).toNat, S p, p.lcdc⟩

theorem start_ok {p : Core} (h : Base p) (hc : p.cc.toNat < 9223372036854775808) :
    StartOK (start p) :=
  ⟨S_cases p, h.ly, hc, h.ly1, h.ly2, h.ev 2 (by comega), h.m1le⟩

theorem pre_cc {p : Core} (hc : p.cc.toNat < 9223372036854775808) :
    (pre p).cc.toNat = p.cc.toNat + S p := by
  show (p.cc + (if p.ds then 2 else 1)).toNat = _
  unfold S
  rw [UInt64.toNat_add]
  split <;> simp only [UInt64.reduceToNat] <;> comega

theorem start_mid {p : Core} (h : Base p) (hc : p.cc.toNat < 9223372036854775808) :
    Mid (start p) (pre p) (p.cc.toNat + 1) := by
  have hs := S_cases p
  exact
    { lcdc := rfl
      s := rfl
      cc := pre_cc hc
      size := h.size
      ev_ly := h.ev_ly
      lo1 := Nat.lt_succ_self _
      lo2 := by show p.cc.toNat + 1 ≤ p.cc.toNat + S p + 1; comega
      lb_ly := h.ly1
      lb := h.ev
      lyc := h.lyc
      ly := Or.inl ⟨rfl, rfl⟩
      m1 := h.m1
      vblank := Or.inl ⟨rfl, rfl⟩ }

/-- What `dot_core` leaves, before and after `flush`. -/
structure Post (a : Start) (q : Core) : Prop where
  mid : Mid a q (a.C + a.s + 1)
  next_ly : q.ev_next.toNat ≤ q.ly_time.toNat
  next_ev : ∀ j, j < 8 → q.ev_next.toNat ≤ (q.evAt j).toNat

theorem Post.of_eq {a q q'} (h : Post a q) (hv : view q' = view q) (hn : q'.ev_next = q.ev_next) :
    Post a q' := by
  have hs : Same q q' := Same.of_view hv
  have he : ∀ j, q'.evAt j = q.evAt j := evAt_of_view hv
  have hvb : q'.vblank_edge = q.vblank_edge := congrArg View.vblank_edge hv
  have hl : q'.lyc_time = q.lyc_time := congrArg View.lyc_time hv
  have m := h.mid
  refine ⟨?_, by rw [hn, hs.ly_time]; exact h.next_ly,
    fun j hj => by rw [hn, he]; exact h.next_ev j hj⟩
  exact
    { lcdc := hs.lcdc.trans m.lcdc
      s := by rw [← m.s]; unfold S; rw [hs.ds]
      cc := by rw [hs.cc, m.cc]
      size := hs.size.trans m.size
      ev_ly := by rw [hs.ev_ly, hs.ly_time, m.ev_ly]
      lo1 := m.lo1
      lo2 := m.lo2
      lb_ly := by rw [hs.ly_time]; exact m.lb_ly
      lb := fun j hj => by rw [he]; exact m.lb j hj
      lyc := by rw [he, hl, m.lyc]
      ly := by rw [hs.ly, hs.ly_time]; exact m.ly
      m1 := by rw [he, hs.ly, hs.ly_time]; exact m.m1
      vblank := by rw [he, hvb]; exact m.vblank }

theorem refresh_go_spec (p : Core) : ∀ (n i : Nat) (m : UInt64),
    (Ppu.refresh_ev_next_go p n i m).toNat ≤ m.toNat ∧
    ∀ j, i ≤ j → j < i + n → (Ppu.refresh_ev_next_go p n i m).toNat ≤ (p.evAt j).toNat := by
  intro n
  induction n with
  | zero =>
    intro i m
    simp only [Ppu.refresh_ev_next_go]
    exact ⟨Nat.le_refl _, fun j _ _ => by comega⟩
  | succ n ih =>
    intro i m
    simp only [Ppu.refresh_ev_next_go]
    obtain ⟨a, b⟩ := ih (i + 1) (if p.evAt i < m then p.evAt i else m)
    have hm : (if p.evAt i < m then p.evAt i else m).toNat ≤ m.toNat ∧
        (if p.evAt i < m then p.evAt i else m).toNat ≤ (p.evAt i).toNat := by
      split
      · rename_i c; have := UInt64.lt_iff_toNat_lt.mp c; comega
      · rename_i c
        have : ¬ (p.evAt i).toNat < m.toNat := fun k => c (UInt64.lt_iff_toNat_lt.mpr k)
        comega
    refine ⟨by comega, fun j hj hj2 => ?_⟩
    by_cases e : j = i
    · subst e; comega
    · exact b j (by comega) (by comega)

theorem refresh_view (p : Core) : view (Ppu.refresh_ev_next p) = view p := rfl

theorem refresh_spec (p : Core) :
    (Ppu.refresh_ev_next p).ev_next.toNat ≤ p.ev_ly.toNat ∧
    ∀ j, j < 8 → (Ppu.refresh_ev_next p).ev_next.toNat ≤ (p.evAt j).toNat := by
  obtain ⟨a, b⟩ := refresh_go_spec p 8 0 p.ev_ly
  exact ⟨a, fun j hj => b j (by comega) (by comega)⟩

theorem flush_go_keeps : ∀ (n i : Nat) (p : Core) (v : Video),
    view (Ppu.flush_go n i p v).1 = view p ∧ (Ppu.flush_go n i p v).1.ev_next = p.ev_next := by
  intro n
  induction n with
  | zero => intro i p v; exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro i p v
    simp only [Ppu.flush_go]
    split
    · exact ⟨(ih _ _ _).1.trans rfl, (ih _ _ _).2.trans rfl⟩
    · exact ⟨rfl, rfl⟩

theorem flush_keeps (p : Core) (v : Video) :
    view (Ppu.flush p v).1 = view p ∧ (Ppu.flush p v).1.ev_next = p.ev_next :=
  flush_go_keeps 256 0 p v

/-- The event part of `dot_core` with the LCD on. -/
def core_events (p : Core) : Core :=
  if (pre p).cc < (pre p).ev_next then Render.update (pre p) (pre p).cc
  else Ppu.refresh_ev_next (Lcd.update (pre p) (pre p).cc)

theorem dot_core_eq (p : Core) (v : Video) (hl : p.lcdc &&& 0x80 ≠ 0) :
    Ppu.dot_core p v = Ppu.flush (core_events p) v := by
  have h : ¬ (p.lcdc &&& 0x80 == 0) = true := fun k => hl (eq_of_beq k)
  unfold Ppu.dot_core core_events pre
  dsimp only
  rw [if_neg h]

theorem post_events {p : Core} (h : Base p) (hc : p.cc.toNat < 9223372036854775808)
    (hl : p.lcdc &&& 0x80 ≠ 0) (hg : GoodDot p) :
    Post (start p) (core_events p) ∧ (Quiet p → Quiet (core_events p)) := by
  have ok := start_ok h hc
  have hm := start_mid h hc
  have hcc := pre_cc hc
  have hs := S_cases p
  unfold core_events
  by_cases c : (pre p).cc < (pre p).ev_next
  · rw [if_pos c]
    have c' : p.cc.toNat + S p < p.ev_next.toNat := by
      have := UInt64.lt_iff_toNat_lt.mp c
      rw [hcc] at this; exact this
    have hr : Mid (start p) (pre p) (p.cc.toNat + S p + 1) :=
      hm.raise ok (show p.cc.toNat + S p < p.ly_time.toNat by have := h.next_ly; comega)
        (fun j hj => show p.cc.toNat + S p < (p.evAt j).toNat by
          have := h.next_ev j hj; comega)
    have hpost : Post (start p) (pre p) := ⟨hr, h.next_ly, h.next_ev⟩
    have hv := render_view (pre p) (pre p).cc
    refine ⟨hpost.of_eq hv (congrArg LcdView.ev_next (Render.update_lcdView _ _)), fun q => ?_⟩
    exact ⟨(evAt_of_view hv 5).trans q.1, (evAt_of_view hv 7).trans q.2⟩
  · rw [if_neg c]
    have hbeq : ¬ ((pre p).lcdc &&& 0x80 == 0) = true := fun k => hl (eq_of_beq k)
    have hu : Lcd.update (pre p) (pre p).cc
        = Render.update (update_loop 10000 (pre p) (pre p).cc) (pre p).cc := by
      unfold Lcd.update
      rw [if_neg hbeq]
    rw [hu]
    have hfuel : 10 * ((start p).C + (start p).s + 1 - (p.cc.toNat + 1))
        + cnt (pre p) (p.cc.toNat + 1) < 10000 := by
      have := cnt_le (pre p) (p.cc.toNat + 1)
      show 10 * (p.cc.toNat + S p + 1 - (p.cc.toNat + 1)) + _ < _
      comega
    have hL := loop_done ok (pre p).cc hcc 10000 (pre p) _ hm hfuel (hg hl c)
    have hq : Quiet p → Quiet (update_loop 10000 (pre p) (pre p).cc) := fun q =>
      (quiet_loop ok (pre p).cc hcc 10000 (pre p) _ hm q).2
    generalize update_loop 10000 (pre p) (pre p).cc = m at hL hq ⊢
    have hm2 := hL.render (pre p).cc
    have hv := render_view m (pre p).cc
    generalize Render.update m (pre p).cc = m2 at hm2 hv ⊢
    have hsp := refresh_spec m2
    have hpost : Post (start p) (Ppu.refresh_ev_next m2) := by
      refine ⟨{ hm2 with }, ?_, hsp.2⟩
      show (Ppu.refresh_ev_next m2).ev_next.toNat ≤ m2.ly_time.toNat
      rw [← hm2.ev_ly]; exact hsp.1
    refine ⟨hpost, fun q => ?_⟩
    have q' := hq q
    exact ⟨(evAt_of_view hv 5).trans q'.1, (evAt_of_view hv 7).trans q'.2⟩

/-- A `Post` state satisfies the invariant again, one dot further, with VBlank raised exactly at
position `vb`. -/
theorem post_spec {p q : Core} (h : Base p) (hc : p.cc.toNat < 9223372036854775808)
    (hq : Post (start p) q) :
    Base q ∧ q.lcdc = p.lcdc ∧ S q = S p ∧ q.cc.toNat = p.cc.toNat + S p ∧
    pos q = (pos p + 1) % 70224 ∧ (q.vblank_edge = true ↔ pos q = vb) := by
  have ok := start_ok h hc
  have m := hq.mid
  have hs := S_cases p
  have hS : S q = S p := m.s
  have hcc : q.cc.toNat = p.cc.toNat + S p := m.cc
  have hlt := m.lb_ly
  have hlt' : p.cc.toNat + S p + 1 ≤ q.ly_time.toNat := hlt
  have hly1 := h.ly1
  have hly2 := h.ly2
  have hl := h.ly
  have hly : (q.ly.toNat = p.ly.toNat ∧ q.ly_time.toNat = p.ly_time.toNat) ∨
      (p.ly_time.toNat ≤ p.cc.toNat + S p ∧ q.ly.toNat = nl p.ly.toNat ∧
        q.ly_time.toNat = p.ly_time.toNat + S p * 456) := by
    rcases m.ly with x | ⟨x1, _, x3, x4⟩
    · exact Or.inl x
    · exact Or.inr ⟨x1, x3, x4⟩
  have hvb : (q.vblank_edge = false ∧ (q.evAt 2).toNat = (p.evAt 2).toNat) ∨
      (q.vblank_edge = true ∧ (p.evAt 2).toNat ≤ p.cc.toNat + S p ∧
        (q.evAt 2).toNat = (p.evAt 2).toNat + S p * 70224) := m.vblank
  have hpos : pos q = (pos p + 1) % 70224 := by
    unfold pos
    rw [hS, hcc]
    unfold nl at hly
    rcases hs with e | e <;> rw [e] at hly hly2 hlt' ⊢
    · rcases hly with ⟨x, y⟩ | ⟨x1, x, y⟩
      · rw [x, y]; comega
      · rw [x, y]; split <;> comega
    · rcases hly with ⟨x, y⟩ | ⟨x1, x, y⟩
      · rw [x, y]; comega
      · rw [x, y]; split <;> comega
  refine ⟨?_, m.lcdc, hS, hcc, hpos, ?_⟩
  · refine
      { size := m.size
        ly := m.ly_lt ok
        ly1 := by comega
        ly2 := by
          rw [hS, hcc]
          rcases hs with e | e <;> rw [e] at hly hly2 ⊢ <;> comega
        ev_ly := m.ev_ly
        ev := fun j hj => by
          have : p.cc.toNat + S p + 1 ≤ (q.evAt j).toNat := m.lb j hj
          comega
        lyc := m.lyc
        m1le := by
          rw [hS, hcc]
          have he := h.m1le
          rcases hs with e | e <;> rw [e] at hvb he ⊢ <;> comega
        m1 := by rw [hS]; exact m.m1
        next_ly := hq.next_ly
        next_ev := hq.next_ev }
  · rw [hpos]
    have e1 : p.cc.toNat < (p.evAt 2).toNat := h.ev 2 (by comega)
    have e2 := h.m1le
    have hm1 := h.m1
    have key : (p.evAt 2).toNat ≤ p.cc.toNat + S p ↔ (pos p + 1) % 70224 = vb := by
      unfold pos vb at *
      rcases hs with e | e <;> rw [e] at hly2 e2 hm1 ⊢ <;> comega
    rw [← key]
    rcases hvb with ⟨a, b⟩ | ⟨a, b, _⟩
    · rw [a]
      refine ⟨fun k => (Bool.false_ne_true k).elim, fun k => ?_⟩
      have : p.cc.toNat + S p + 1 ≤ (q.evAt 2).toNat := m.lb 2 (by comega)
      comega
    · exact ⟨fun _ => b, fun _ => a⟩

/-- **One dot of the timing core with the LCD on.** -/
theorem dot_core_spec {p : Core} (v : Video) (h : Base p) (hc : p.cc.toNat < 9223372036854775808)
    (hl : p.lcdc &&& 0x80 ≠ 0) (hg : GoodDot p) :
    let q := (Ppu.dot_core p v).1
    Base q ∧ q.lcdc = p.lcdc ∧ S q = S p ∧ q.cc.toNat = p.cc.toNat + S p ∧
    pos q = (pos p + 1) % 70224 ∧ (q.vblank_edge = true ↔ pos q = vb) ∧ (Quiet p → Quiet q) := by
  intro q
  have hq : q = (Ppu.flush (core_events p) v).1 := by
    show (Ppu.dot_core p v).1 = _
    rw [dot_core_eq p v hl]
  obtain ⟨hpost, hquiet⟩ := post_events h hc hl hg
  obtain ⟨fv, fn⟩ := flush_keeps (core_events p) v
  have := post_spec h hc (hpost.of_eq fv fn)
  rw [← hq] at this
  refine ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2, fun x => ?_⟩
  have y := hquiet x
  rw [← hq] at fv
  exact ⟨(evAt_of_view fv 5).trans y.1, (evAt_of_view fv 7).trans y.2⟩

/-! ## The law for `Ratboy.Ppu.Unit` -/

open Ratboy.Gb Ratboy.Machine

/-- `Ratboy.Machine.FrameLaw` with a bound on a clock for each dot. -/
structure FrameLawUpTo {P : Type} [MachinePpu P] (inv : P → Prop) (pos : P → Nat) (vb : Nat)
    (clock : P → Nat) (limit : Nat) : Prop where
  vb_lt : vb < FRAME
  inv_dot : ∀ p : P, inv p → DmaPpu.lcd_on p = true → clock p < limit → inv (DmaPpu.dot p)
  lcd_dot : ∀ p : P, inv p → DmaPpu.lcd_on p = true → clock p < limit →
    DmaPpu.lcd_on (DmaPpu.dot p) = true
  clock_dot : ∀ p : P, inv p → DmaPpu.lcd_on p = true → clock p < limit →
    clock (DmaPpu.dot p) ≤ clock p + 2
  dot_pos : ∀ p : P, inv p → DmaPpu.lcd_on p = true → clock p < limit →
    pos (DmaPpu.dot p) = (pos p + 1) % FRAME
  vblank : ∀ p : P, inv p → DmaPpu.lcd_on p = true → clock p < limit →
    (DmaPpu.vblank_started (DmaPpu.dot p) = true ↔ pos (DmaPpu.dot p) = vb)

theorem vblanks_upTo {P : Type} [MachinePpu P] {inv : P → Prop} {pos : P → Nat} {vb : Nat}
    {clock : P → Nat} {limit : Nat} (law : FrameLawUpTo inv pos vb clock limit) :
    ∀ (n : Nat) (p : P), inv p → DmaPpu.lcd_on p = true → clock p + 2 * n ≤ limit →
      vblanks n p = ((List.range n).filter fun i => decide ((pos p + i + 1) % FRAME = vb)).length := by
  intro n
  induction n with
  | zero => intro p _ _ _; rfl
  | succ n ih =>
    intro p hi h hc
    have hc0 : clock p < limit := by comega
    have hcd := law.clock_dot p hi h hc0
    simp only [vblanks]
    rw [ih _ (law.inv_dot p hi h hc0) (law.lcd_dot p hi h hc0) (by comega),
      law.dot_pos p hi h hc0]
    have hv := law.vblank p hi h hc0
    rw [law.dot_pos p hi h hc0] at hv
    rw [List.range_succ_eq_map]
    simp only [List.filter_cons, List.filter_map]
    have e : ((fun i => decide ((pos p + i + 1) % FRAME = vb)) ∘ Nat.succ) =
        (fun i => decide (((pos p + 1) % FRAME + i + 1) % FRAME = vb)) := by
      funext i; simp only [Function.comp, FRAME]; congr 2; comega
    rw [e]
    by_cases hb : DmaPpu.vblank_started (DmaPpu.dot p) = true
    · have h1 := hv.1 hb
      have h2 : decide ((pos p + 0 + 1) % FRAME = vb) = true := by
        rw [Nat.add_zero]; exact decide_eq_true h1
      rw [if_pos hb, if_pos h2, List.length_cons, List.length_map]
      comega
    · have h1 : ¬ (pos p + 1) % FRAME = vb := fun x => hb (hv.2 x)
      have h2 : ¬ decide ((pos p + 0 + 1) % FRAME = vb) = true := by
        rw [Nat.add_zero]; exact fun x => h1 (of_decide_eq_true x)
      rw [if_neg hb, if_neg h2, List.length_map]
      comega

/-- VBlank starts exactly once in any 70224 dots, while the clock stays in range. -/
theorem vblank_once_upTo {P : Type} [MachinePpu P] {inv : P → Prop} {pos : P → Nat} {vb : Nat}
    {clock : P → Nat} {limit : Nat} (law : FrameLawUpTo inv pos vb clock limit) (p : P) (hi : inv p)
    (h : DmaPpu.lcd_on p = true) (hc : clock p + 140448 ≤ limit) : vblanks FRAME p = 1 := by
  rw [vblanks_upTo law FRAME p hi h hc, one_in_frame _ _ law.vb_lt]

def upos (u : Ratboy.Ppu.Unit) : Nat := pos u.ppu.toCore

def clock (u : Ratboy.Ppu.Unit) : Nat := u.ppu.cc.toNat

theorem dot_ppu (u : Ratboy.Ppu.Unit) :
    (DmaPpu.dot u).ppu.toCore = (Ppu.dot_core u.ppu.toCore u.video).1 :=
  dot_toCore u.ppu u.video

theorem lcd_on_iff (u : Ratboy.Ppu.Unit) :
    DmaPpu.lcd_on u = true ↔ u.ppu.lcdc &&& 0x80 ≠ 0 :=
  bne_iff_ne

/-- The invariant: `Base`, and the predictor's answers are good on every dot from here on (while
the clock is in range). -/
def Inv (u : Ratboy.Ppu.Unit) : Prop :=
  Base u.ppu.toCore ∧
  ∀ n, u.ppu.cc.toNat + S u.ppu.toCore * n < 9223372036854775808 →
    GoodDot (dots n u).ppu.toCore

/-- The invariant without any assumption on the predictor. -/
def QuietInv (u : Ratboy.Ppu.Unit) : Prop := Base u.ppu.toCore ∧ Quiet u.ppu.toCore

theorem quiet_good {p : Core} (h : Base p) (q : Quiet p) (hc : p.cc.toNat < 9223372036854775808) :
    GoodDot p := fun _ _ =>
  (quiet_loop (start_ok h hc) (pre p).cc (pre_cc hc) 10000 (pre p) _ (start_mid h hc) q).1

theorem unit_dot {u : Ratboy.Ppu.Unit} (h : Base u.ppu.toCore) (hl : DmaPpu.lcd_on u = true)
    (hc : clock u < 9223372036854775808) (hg : GoodDot u.ppu.toCore) :
    Base (DmaPpu.dot u).ppu.toCore ∧ DmaPpu.lcd_on (DmaPpu.dot u) = true ∧
    S (DmaPpu.dot u).ppu.toCore = S u.ppu.toCore ∧
    clock (DmaPpu.dot u) = clock u + S u.ppu.toCore ∧
    upos (DmaPpu.dot u) = (upos u + 1) % FRAME ∧
    (DmaPpu.vblank_started (DmaPpu.dot u) = true ↔ upos (DmaPpu.dot u) = vb) ∧
    (Quiet u.ppu.toCore → Quiet (DmaPpu.dot u).ppu.toCore) := by
  have hl' := (lcd_on_iff u).mp hl
  have r := dot_core_spec u.video h hc hl' hg
  dsimp only at r
  rw [← dot_ppu u] at r
  obtain ⟨b, l, s, c, ps, vbl, q⟩ := r
  refine ⟨b, (lcd_on_iff _).mpr ?_, s, c, ps, vbl, q⟩
  rw [show (DmaPpu.dot u).ppu.lcdc = u.ppu.lcdc from l]; exact hl'

/-- **The frame law of the PPU model**, assuming `GoodDot` along the run (part of `Inv`). -/
theorem frameLawUpTo :
    FrameLawUpTo (P := Ratboy.Ppu.Unit) Inv upos vb clock 9223372036854775808 where
  vb_lt := by decide
  inv_dot u h hl hc := by
    have g : GoodDot u.ppu.toCore := h.2 0 (by simpa [clock] using hc)
    obtain ⟨b, _, s, c, _⟩ := unit_dot h.1 hl hc g
    refine ⟨b, fun n hn => ?_⟩
    refine h.2 (n + 1) ?_
    rw [s, show (DmaPpu.dot u).ppu.cc.toNat = u.ppu.cc.toNat + S u.ppu.toCore from c] at hn
    rw [Nat.mul_succ]
    comega
  lcd_dot u h hl hc := (unit_dot h.1 hl hc (h.2 0 (by simpa [clock] using hc))).2.1
  clock_dot u h hl hc := by
    have r := (unit_dot h.1 hl hc (h.2 0 (by simpa [clock] using hc))).2.2.2.1
    have := S_cases u.ppu.toCore
    comega
  dot_pos u h hl hc := (unit_dot h.1 hl hc (h.2 0 (by simpa [clock] using hc))).2.2.2.2.1
  vblank u h hl hc := (unit_dot h.1 hl hc (h.2 0 (by simpa [clock] using hc))).2.2.2.2.2.1

/-- **The frame law with no hypothesis**, for states with neither the mode-0 nor the HDMA event. -/
theorem frameLawUpTo_quiet :
    FrameLawUpTo (P := Ratboy.Ppu.Unit) QuietInv upos vb clock 9223372036854775808 where
  vb_lt := by decide
  inv_dot u h hl hc := by
    have r := unit_dot h.1 hl hc (quiet_good h.1 h.2 hc)
    exact ⟨r.1, r.2.2.2.2.2.2 h.2⟩
  lcd_dot u h hl hc := (unit_dot h.1 hl hc (quiet_good h.1 h.2 hc)).2.1
  clock_dot u h hl hc := by
    have r := (unit_dot h.1 hl hc (quiet_good h.1 h.2 hc)).2.2.2.1
    have := S_cases u.ppu.toCore
    comega
  dot_pos u h hl hc := (unit_dot h.1 hl hc (quiet_good h.1 h.2 hc)).2.2.2.2.1
  vblank u h hl hc := (unit_dot h.1 hl hc (quiet_good h.1 h.2 hc)).2.2.2.2.2.1


/-! ## Where the invariant is established -/

/-- The followed fields and the STAT/LYC registers, which the palette and OAM code keep. -/
def Regs (p : Core) := (view p, p.io_stat, p.io_lyc, p.now)

theorem regs_set_dmg_go : ∀ (n i : Nat) (p : Core) (w d : UInt8),
    Regs (Palette.set_dmg.go w d n i p) = Regs p := by
  intro n
  induction n with
  | zero => intro i p w d; rfl
  | succ n ih =>
    intro i p w d
    simp only [Palette.set_dmg.go]
    split
    · refine (ih _ _ _ _).trans ?_
      split <;> rfl
    · rfl

theorem regs_set_dmg (p : Core) (w d : UInt8) : Regs (Palette.set_dmg p w d) = Regs p :=
  regs_set_dmg_go 4 0 p w d

theorem regs_palette_change (p : Core) (w d : UInt8) :
    Regs (Palette.dmg_palette_change p w d) = Regs p := by
  unfold Palette.dmg_palette_change
  dsimp only
  refine (regs_set_dmg _ _ _).trans ?_
  split <;> rfl

theorem regs_refresh_cgb : ∀ (n i : Nat) (p : Core), Regs (Palette.refresh_cgb n i p) = Regs p := by
  intro n
  induction n with
  | zero => intro i p; rfl
  | succ n ih =>
    intro i p
    simp only [Palette.refresh_cgb]
    split
    · exact (ih _ _).trans rfl
    · rfl

theorem regs_refresh_palettes (p : Core) : Regs (Palette.refresh_palettes p) = Regs p := by
  unfold Palette.refresh_palettes
  split
  · exact regs_refresh_cgb _ _ _
  · exact (regs_set_dmg _ _ _).trans ((regs_set_dmg _ _ _).trans (regs_set_dmg _ _ _))

theorem regs_power_on_bg : ∀ (n i : Nat) (p : Core), Regs (Palette.power_on_bg n i p) = Regs p := by
  intro n
  induction n with
  | zero => intro i p; rfl
  | succ n ih =>
    intro i p
    simp only [Palette.power_on_bg]
    split
    · exact (ih _ _).trans rfl
    · rfl

theorem regs_power_on_dmg : ∀ (n i : Nat) (p : Core), Regs (Palette.power_on_dmg n i p) = Regs p := by
  intro n
  induction n with
  | zero => intro i p; rfl
  | succ n ih =>
    intro i p
    simp only [Palette.power_on_dmg]
    split
    · exact (ih _ _).trans rfl
    · rfl

theorem regs_power_on_palettes (p : Core) : Regs (Palette.power_on_palettes p) = Regs p := by
  unfold Palette.power_on_palettes
  dsimp only
  refine (regs_refresh_palettes _).trans ?_
  have h : Regs (Palette.power_on_dmg 12 0 (Palette.power_on_bg 64 0 p)) = Regs p :=
    (regs_power_on_dmg _ _ _).trans (regs_power_on_bg _ _ _)
  generalize Palette.power_on_dmg 12 0 (Palette.power_on_bg 64 0 p) = m at h ⊢
  split
  · exact h
  · exact h

theorem map_lines_now : ∀ (n i ly e : Nat) (p : Core), (Sprites.map_lines n i ly e p).now = p.now := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro i ly e p
    simp only [Sprites.map_lines]
    split
    · split <;> rfl
    · refine (ih _ _ _ _).trans ?_
      split <;> rfl

theorem map_entries_now : ∀ (n i : Nat) (p : Core), (Sprites.map_entries n i p).now = p.now := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro i p
    unfold Sprites.map_entries
    split
    · extract_lets height bottom top ly e q
      have h : q.now = p.now := by
        simp only [q]
        split
        · exact map_lines_now _ _ _ _ _
        · rfl
      clear_value q
      exact (ih _ _).trans h
    · rfl

theorem regs_of {a b : Core} (h : a.lcdView = b.lcdView) (hn : a.now = b.now) : Regs a = Regs b := by
  have h1 : view a = view b := view_of_lcd h
  have h2 : a.io_stat = b.io_stat := (congrArg LcdView.io_stat h : _)
  have h3 : a.io_lyc = b.io_lyc := (congrArg LcdView.io_lyc h : _)
  unfold Regs
  rw [h1, h2, h3, hn]

/-- `Sprites.change` at the reader's own time leaves everything followed alone. -/
theorem regs_change (p : Core) (cc : UInt64) (h : p.oam_lu = cc) :
    Regs (Sprites.change p cc) = Regs p := by
  have e : Sprites.reader_update p cc = p := by
    unfold Sprites.reader_update
    rw [if_pos (by rw [h]; exact UInt64.le_refl _)]
  unfold Sprites.change
  rw [e]
  dsimp only [Regs, view]

attribute [local irreducible] Sprites.map_entries in
theorem regs_map_sprites (p : Core) : Regs (Sprites.map_sprites p) = Regs p := by
  have h := Sprites.map_entries_lcdView 40 0 { p with sprite_num := bytes 144 0x80 }
  have hn := map_entries_now 40 0 { p with sprite_num := bytes 144 0x80 }
  have e1 : ({ p with sprite_num := bytes 144 0x80 } : Core).lcdView = p.lcdView := rfl
  unfold Sprites.map_sprites
  exact regs_of ((lcdView_m0 _ _).trans (h.trans e1)) hn

theorem regs_ite {c : Prop} [Decidable c] {a b : Core} {r} (ha : Regs a = r) (hb : Regs b = r) :
    Regs (if c then a else b) = r := by split <;> assumption

theorem regs_position_state (p : Core) (vc : UInt64) : Regs (Lcd.position_state p vc) = Regs p := by
  unfold Regs view Lcd.position_state
  dsimp only
  split
  · split <;> dsimp only
  · dsimp only

/-! `Lcd.post_boot` up to the schedules, in steps. -/

def pbA (p : Core) : Core := { p with io_lcdc := 0x91, lcdc := 0x91, io_bgp := 0xFC }
def pbB (p : Core) : Core := if !p.cgb then Palette.dmg_palette_change p 0 0xFC else p
def pbC (compat : Bool) (p : Core) : Core :=
  if compat && p.cgb then { p with cgb_dmg := true } else p
def pbD (vc cc : UInt64) (p : Core) : Core := Lycnt.reset { p with now := cc } vc cc
def pbE (cc : UInt64) (p : Core) : Core :=
  Sprites.map_sprites (Sprites.change { p with oam_lu := cc } cc)
def pbF (vc cc : UInt64) (p : Core) : Core :=
  Lcd.position_state
    { p with win_ypos := 0xFF, wy2 := p.wy, xpos := 0, endx := 8, last_m0_time := cc - 1234 } vc
def pbG (p : Core) : Core :=
  { p with stat_reg := p.io_stat, lyc_src := p.io_lyc, lyc_stat_src := p.io_stat,
           lyc_cur := p.io_lyc, lyc_stat_cur := p.io_stat, ms_lyc := p.io_lyc,
           ms_stat := p.io_stat }

def pb_pre (p : Core) (compat : Bool) (vc : UInt64) : Core :=
  pbG (pbF vc p.cc (pbE p.cc (pbD vc p.cc (pbC compat (pbB (pbA p))))))

theorem regs_pbB (p : Core) : Regs (pbB p) = Regs p :=
  regs_ite (regs_palette_change _ _ _) rfl

theorem regs_pbC (compat : Bool) (p : Core) : Regs (pbC compat p) = Regs p :=
  regs_ite rfl rfl

theorem regs_pbE (cc : UInt64) (p : Core) : Regs (pbE cc p) = Regs p := by
  unfold pbE
  exact (regs_map_sprites _).trans ((regs_change _ _ rfl).trans rfl)

theorem regs_pbF (vc cc : UInt64) (p : Core) : Regs (pbF vc cc p) = Regs p := by
  unfold pbF
  exact (regs_position_state _ _).trans rfl

def pbS1 (p : Core) : Core :=
  { (Predict.predicted_next_xpos_time p 167).1 with
    next_m0_time := (Predict.predicted_next_xpos_time p 167).2 }
def pbS3 (p : Core) : Core := { p with ev := Array.replicate 8 DISABLED }
def pbS4 (p : Core) : Core := { p with ev_ly := p.ly_time }

/-- The schedules of `Lcd.post_boot`. -/
def pb_sched (p : Core) : Core :=
  let now := p.now
  let p := pbS4 (pbS3 (Irqs.lyc_reschedule (pbS1 p) now))
  let p := Lcd.set_ev p EV_SPRITEMAP (Sprites.schedule p now)
  let p := Lcd.set_ev p EV_LYCIRQ p.lyc_time
  let p := Lcd.set_ev p EV_M1IRQ (Lcd.mode1_irq_schedule p now)
  let stat := p.stat_reg
  let p := Lcd.set_ev p EV_M2IRQ (Lcd.mode2_irq_schedule p stat now)
  if p.stat_reg &&& 0x08 != 0 then Lcd.set_ev p EV_M0IRQ now else p

attribute [local irreducible] Palette.dmg_palette_change Palette.refresh_palettes
  Palette.power_on_palettes Sprites.change Sprites.map_sprites Lcd.position_state
  Predict.predicted_next_xpos_time Irqs.lyc_reschedule Sprites.schedule Sprites.map_entries

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem post_boot_eq (p : Core) (compat : Bool) (vc : UInt64) :
    Lcd.post_boot p compat vc = Palette.refresh_palettes (pb_sched (pb_pre p compat vc)) := rfl

/-- The fields the schedules start from, in `Core.lyc*` and the LY counter. -/
theorem schedules_base (p : Core) (cc : UInt64) (hc : cc.toNat < 9223372036854775808)
    (hcc : p.cc = cc) (hly : p.ly.toNat < 154) (h1 : cc.toNat < p.ly_time.toNat)
    (h2 : p.ly_time.toNat ≤ cc.toNat + S p * 456) (hev : p.ev_ly = p.ly_time)
    (hsz : p.ev.size = 8) (hlyc : p.evAt 3 = p.lyc_time) (hl : cc.toNat < p.lyc_time.toNat)
    (hm1 : p.evAt 2 = Lcd.mode1_irq_schedule p cc) (h4 : cc.toNat < (p.evAt 4).toNat)
    (hrest : ∀ j, j = 0 ∨ j = 1 ∨ j = 5 ∨ j = 6 ∨ j = 7 → cc.toNat < (p.evAt j).toNat) :
    Base (Ppu.refresh_ev_next p) := by
  have hm := next_frame_cycle_spec p (144 * 456 - 2) cc hly (by decide) (by comega) h1 h2
  have hm' : cc.toNat < (p.evAt 2).toNat ∧ (p.evAt 2).toNat ≤ cc.toNat + S p * 70224 ∧
      ((p.evAt 2).toNat + S p * (p.ly.toNat * 456 + 456)) % (S p * 70224)
        = (p.ly_time.toNat + S p * vb) % (S p * 70224) := by
    rw [hm1]; exact hm
  have hall : ∀ j, j < 8 → cc.toNat < (p.evAt j).toNat := by
    intro j hj
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by comega
    rcases this with e | e | e | e | e | e | e | e
    · exact hrest j (by comega)
    · exact hrest j (by comega)
    · rw [e]; exact hm'.1
    · rw [e, hlyc]; exact hl
    · rw [e]; exact h4
    · exact hrest j (by comega)
    · exact hrest j (by comega)
    · exact hrest j (by comega)
  have hsp := refresh_spec p
  have he : p.cc.toNat = cc.toNat := by rw [hcc]
  exact
    { size := hsz
      ly := hly
      ly1 := show p.cc.toNat < p.ly_time.toNat by comega
      ly2 := show p.ly_time.toNat ≤ p.cc.toNat + S p * 456 by comega
      ev_ly := hev
      ev := fun j hj => show p.cc.toNat < (p.evAt j).toNat by have := hall j hj; comega
      lyc := hlyc
      m1le := show (p.evAt 2).toNat ≤ p.cc.toNat + S p * 70224 by have := hm'.2.1; comega
      m1 := hm'.2.2
      next_ly := show (Ppu.refresh_ev_next p).ev_next.toNat ≤ p.ly_time.toNat by
        rw [← hev]; exact hsp.1
      next_ev := hsp.2 }

theorem lyc_reschedule_gt (p : Core) (cc : UInt64) (hc : cc.toNat < 9223372036854775808)
    (hly : p.ly.toNat < 154) (h1 : cc.toNat < p.ly_time.toNat)
    (h2 : p.ly_time.toNat ≤ cc.toNat + S p * 456) :
    cc.toNat < (Irqs.lyc_reschedule p cc).lyc_time.toNat := by
  unfold Irqs.lyc_reschedule
  dsimp only
  split
  · exact lyc_schedule_gt p _ _ cc hly (by comega) h1 h2
  · exact lyc_schedule_gt p _ _ cc hly (by comega) h1 h2

theorem lyc_reschedule_keeps (p : Core) (cc : UInt64) :
    let q := Irqs.lyc_reschedule p cc
    q.stat_reg = p.stat_reg ∧ q.ds = p.ds ∧ q.cc = p.cc ∧ q.ly = p.ly ∧ q.ly_time = p.ly_time ∧
    q.lcdc = p.lcdc := by
  unfold Irqs.lyc_reschedule
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem lycnt_reset_fields (p : Core) (vc t : UInt64) (hvc : vc.toNat < 70224)
    (ht : t.toNat < 9223372036854775808) :
    (Lycnt.reset p vc t).ly.toNat < 154 ∧
    t.toNat < (Lycnt.reset p vc t).ly_time.toNat ∧
    (Lycnt.reset p vc t).ly_time.toNat ≤ t.toNat + S p * 456 ∧
    (Lycnt.reset p vc t).ly.toNat = vc.toNat / 456 ∧
    (Lycnt.reset p vc t).ly_time.toNat = t.toNat + S p * (456 - vc.toNat % 456) := by
  have hdiv : (vc / 456).toNat = vc.toNat / 456 := by rw [UInt64.toNat_div]; rfl
  have hly : (vc / 456).toUInt8.toNat = vc.toNat / 456 := by
    rw [UInt64.toNat_toUInt8, hdiv]; comega
  have hmul : (vc / 456 * 456).toNat = vc.toNat / 456 * 456 := by
    rw [UInt64.toNat_mul, hdiv]
    show (vc.toNat / 456 * 456) % 2 ^ 64 = _
    comega
  have hle1 : vc / 456 * 456 ≤ vc := by rw [UInt64.le_iff_toNat_le, hmul]; comega
  have hsub1 : (vc - vc / 456 * 456).toNat = vc.toNat % 456 := by
    rw [UInt64.toNat_sub_of_le _ _ hle1, hmul]; comega
  have hle2 : vc - vc / 456 * 456 ≤ 456 := by
    rw [UInt64.le_iff_toNat_le, hsub1]; show _ ≤ 456; comega
  have hrest : (456 - (vc - vc / 456 * 456)).toNat = 456 - vc.toNat % 456 := by
    rw [UInt64.toNat_sub_of_le _ _ hle2, hsub1]; rfl
  have htime : (Lycnt.reset p vc t).ly_time.toNat = t.toNat + S p * (456 - vc.toNat % 456) := by
    show (t + Render.shl_ds { p with ly := (vc / 456).toUInt8 } (456 - (vc - vc / 456 * 456))).toNat = _
    rw [add_shl_toNat, hrest]
    · rfl
    · comega
    · rw [hrest]; comega
  have hlyn : (Lycnt.reset p vc t).ly.toNat = vc.toNat / 456 := hly
  refine ⟨by rw [hlyn]; comega, ?_, ?_, hlyn, htime⟩
  · rw [htime]; rcases S_cases p with e | e <;> rw [e] <;> comega
  · rw [htime]; rcases S_cases p with e | e <;> rw [e] <;> comega

/-- The followed fields of a state `pb_pre` starts from. -/
structure Fresh (p : Core) : Prop where
  ds : p.ds = false
  cc : p.cc = 0
  stat : p.io_stat = 0x80
  lyc : p.io_lyc = 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem pb_pre_spec (p : Core) (compat : Bool) (vc : UInt64) (h : Fresh p)
    (hvc : vc.toNat < 70224) :
    let q := pb_pre p compat vc
    q.ds = false ∧ q.cc = 0 ∧ q.now = 0 ∧ q.lcdc = 0x91 ∧ q.stat_reg = 0x80 ∧
    q.ly.toNat = vc.toNat / 456 ∧ q.ly_time.toNat = 456 - vc.toNat % 456 := by
  intro q
  have hA : view (pbA p) = view { p with lcdc := 0x91 } := rfl
  have sA : (pbA p).io_stat = p.io_stat := rfl
  have h1 : Regs (pbC compat (pbB (pbA p))) = Regs (pbA p) := (regs_pbC _ _).trans (regs_pbB _)
  have h2 : view (pbC compat (pbB (pbA p))) = view { p with lcdc := 0x91 } :=
    (congrArg (fun x => x.1) h1 : _).trans hA
  have s2 : (pbC compat (pbB (pbA p))).io_stat = p.io_stat :=
    (congrArg (fun x => x.2.1) h1 : _).trans sA
  have h3 : ∀ x : Core, view x = view { p with lcdc := 0x91 } → x.io_stat = p.io_stat →
      let r := pbG (pbF vc p.cc (pbE p.cc (pbD vc p.cc x)))
      r.ds = false ∧ r.cc = 0 ∧ r.now = 0 ∧ r.lcdc = 0x91 ∧ r.stat_reg = 0x80 ∧
      r.ly.toNat = vc.toNat / 456 ∧ r.ly_time.toNat = 456 - vc.toNat % 456 := by
    intro x vx sx r
    have hxds : x.ds = false := (congrArg View.ds vx : _).trans h.ds
    have hxlcdc : x.lcdc = 0x91 := (congrArg View.lcdc vx : _)
    have hxcc : x.cc = p.cc := (congrArg View.cc vx : _)
    have hf := lycnt_reset_fields { x with now := p.cc } vc p.cc hvc (by rw [h.cc]; decide)
    have hS : S { x with now := p.cc } = 1 := by
      show (if x.ds then 2 else 1) = 1
      rw [hxds]; rfl
    have dv : view (pbD vc p.cc x) = view (Lycnt.reset { x with now := p.cc } vc p.cc) := rfl
    have dn : (pbD vc p.cc x).now = p.cc := rfl
    have ds : (pbD vc p.cc x).io_stat = p.io_stat := sx
    have dds : (pbD vc p.cc x).ds = false := hxds
    have dlc : (pbD vc p.cc x).lcdc = 0x91 := hxlcdc
    have dcc : (pbD vc p.cc x).cc = p.cc := hxcc
    have dly : (pbD vc p.cc x).ly.toNat = vc.toNat / 456 := hf.2.2.2.1
    have dlt : (pbD vc p.cc x).ly_time.toNat = 456 - vc.toNat % 456 := by
      refine hf.2.2.2.2.trans ?_
      rw [hS, h.cc, show (0 : UInt64).toNat = 0 from rfl]; comega
    have r2 : Regs (pbF vc p.cc (pbE p.cc (pbD vc p.cc x))) = Regs (pbD vc p.cc x) :=
      (regs_pbF _ _ _).trans (regs_pbE _ _)
    unfold r
    generalize pbD vc p.cc x = d at r2 dn ds dds dlc dcc dly dlt ⊢
    generalize pbF vc p.cc (pbE p.cc d) = g at r2 ⊢
    have gv : view g = view d := (congrArg (fun x => x.1) r2 : _)
    have gs : g.io_stat = d.io_stat := (congrArg (fun x => x.2.1) r2 : _)
    have gn : g.now = d.now := (congrArg (fun x => x.2.2.2) r2 : _)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (congrArg View.ds gv : _).trans dds
    · exact (congrArg View.cc gv : _).trans (dcc.trans h.cc)
    · exact gn.trans (dn.trans h.cc)
    · exact (congrArg View.lcdc gv : _).trans dlc
    · exact gs.trans (ds.trans h.stat)
    · exact (congrArg (fun v => v.ly.toNat) gv : _).trans dly
    · exact (congrArg (fun v => v.ly_time.toNat) gv : _).trans dlt
  exact h3 (pbC compat (pbB (pbA p))) h2 s2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem pb_sched_spec (p : Core) (hds : p.ds = false) (hcc : p.cc = 0) (hnow : p.now = 0)
    (hstat : p.stat_reg = 0x80) (hly : p.ly.toNat < 154) (h1 : 0 < p.ly_time.toNat)
    (h2 : p.ly_time.toNat ≤ 456) :
    let q := pb_sched p
    Base (Ppu.refresh_ev_next q) ∧ Quiet q ∧ q.lcdc = p.lcdc ∧ q.cc = 0 := by
  intro q
  have h0 : (0 : UInt64).toNat = 0 := rfl
  unfold q pb_sched
  rw [hnow]
  dsimp only
  have vb' : view (pbS1 p) = view p := (predict_view p 167 : _)
  have bs : (pbS1 p).stat_reg = 0x80 :=
    (congrArg LcdView.stat_reg (Predict.predicted_next_xpos_time_lcdView p 167) : _).trans hstat
  generalize pbS1 p = b at vb' bs ⊢
  have bds : b.ds = false := (congrArg View.ds vb' : _).trans hds
  have bcc : b.cc = 0 := (congrArg View.cc vb' : _).trans hcc
  have bly : b.ly = p.ly := (congrArg View.ly vb' : _)
  have blt : b.ly_time = p.ly_time := (congrArg View.ly_time vb' : _)
  have blcdc : b.lcdc = p.lcdc := (congrArg View.lcdc vb' : _)
  have bS : S b = 1 := by unfold S; rw [bds]; rfl
  have hl := lyc_reschedule_gt b 0 (by decide) (by rw [bly]; exact hly) (by rw [blt]; exact h1)
    (by rw [blt, bS, h0]; comega)
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := lyc_reschedule_keeps b 0
  generalize Irqs.lyc_reschedule b 0 = c at hl k1 k2 k3 k4 k5 k6 ⊢
  have cs : c.stat_reg = 0x80 := k1.trans bs
  have cds : c.ds = false := k2.trans bds
  have ccc : c.cc = 0 := k3.trans bcc
  have cly : c.ly = p.ly := k4.trans bly
  have clt : c.ly_time = p.ly_time := k5.trans blt
  have clcdc : c.lcdc = p.lcdc := k6.trans blcdc
  have eev : (pbS4 (pbS3 c)).ev = Array.replicate 8 DISABLED := rfl
  have es : (pbS4 (pbS3 c)).stat_reg = 0x80 := cs
  have eds : (pbS4 (pbS3 c)).ds = false := cds
  have ecc : (pbS4 (pbS3 c)).cc = 0 := ccc
  have ely : (pbS4 (pbS3 c)).ly = p.ly := cly
  have elt : (pbS4 (pbS3 c)).ly_time = p.ly_time := clt
  have eevly : (pbS4 (pbS3 c)).ev_ly = p.ly_time := clt
  have elcdc : (pbS4 (pbS3 c)).lcdc = p.lcdc := clcdc
  have elyc : (pbS4 (pbS3 c)).lyc_time = c.lyc_time := rfl
  generalize pbS4 (pbS3 c) = e at eev es eds ecc ely elt eevly elcdc elyc ⊢
  have eS : S e = 1 := by unfold S; rw [eds]; rfl
  have esz : e.ev.size = 8 := by rw [eev]; simp
  have eat : ∀ j, j < 8 → e.evAt j = DISABLED := by
    intro j hj
    unfold Core.evAt
    rw [eev]
    simp [Array.getD_eq_getD_getElem?, hj]
  have hspr : (0 : UInt64).toNat < (Sprites.schedule e 0).toNat := by
    unfold Sprites.schedule
    exact next_line_cycle_gt e 80 0 (by decide) (by decide) (by rw [elt, h0]; exact h1)
      (by rw [elt, eS, h0]; comega)
  generalize Sprites.schedule e 0 = sp at hspr ⊢
  generalize hf : Lcd.set_ev e EV_SPRITEMAP sp = f
  have flyc : f.lyc_time = c.lyc_time := by rw [← hf]; exact elyc
  rw [flyc]
  generalize hg : Lcd.set_ev f EV_LYCIRQ c.lyc_time = g
  have gm : Lcd.mode1_irq_schedule g 0 = Lcd.mode1_irq_schedule e 0 := by
    rw [← hg, ← hf]; simp only [mode1_set_ev]
  rw [gm]
  generalize hm : Lcd.mode1_irq_schedule e 0 = m1
  generalize hi : Lcd.set_ev g EV_M1IRQ m1 = i
  have ist : i.stat_reg = 0x80 := by
    rw [← hi, ← hg, ← hf]; simp only [set_ev_stat_reg]; exact es
  have im2 : Lcd.mode2_irq_schedule i i.stat_reg 0 = DISABLED := by
    rw [ist]; unfold Lcd.mode2_irq_schedule; rw [if_pos (by decide)]
  rw [im2]
  generalize hk : Lcd.set_ev i EV_M2IRQ DISABLED = k
  have kst : k.stat_reg = 0x80 := by rw [← hk]; exact ist
  rw [if_neg (by rw [kst]; decide)]
  have ksz : k.ev.size = 8 := by
    rw [← hk, set_ev_size, ← hi, set_ev_size, ← hg, set_ev_size, ← hf, set_ev_size]; exact esz
  have kat : ∀ j, j < 8 → k.evAt j =
      if j = 6 then DISABLED else if j = 2 then m1 else if j = 3 then c.lyc_time
      else if j = 4 then sp else DISABLED := by
    intro j hj
    have s1 : i.ev.size = 8 := by
      rw [← hi, set_ev_size, ← hg, set_ev_size, ← hf, set_ev_size]; exact esz
    have s2 : g.ev.size = 8 := by rw [← hg, set_ev_size, ← hf, set_ev_size]; exact esz
    have s3 : f.ev.size = 8 := by rw [← hf, set_ev_size]; exact esz
    rw [← hk, evAt_set, s1, ← hi, evAt_set, s2, ← hg, evAt_set, s3, ← hf, evAt_set, esz, eat j hj]
    simp only [EV_M2IRQ, EV_M1IRQ, EV_LYCIRQ, EV_SPRITEMAP]
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by comega
    rcases this with x | x | x | x | x | x | x | x <;> subst x <;>
      simp only [Nat.reduceEqDiff, Nat.reduceLT, and_self, and_true, true_and, false_and,
        and_false, if_true, if_false]
  have vk : view k = { view e with ev := k.ev } := by
    rw [← hk, ← hi, ← hg, ← hf]; simp only [view_set_ev]
  have kds : k.ds = false := (congrArg View.ds vk : _).trans eds
  have kcc : k.cc = 0 := (congrArg View.cc vk : _).trans ecc
  have kly : k.ly = p.ly := (congrArg View.ly vk : _).trans ely
  have klt : k.ly_time = p.ly_time := (congrArg View.ly_time vk : _).trans elt
  have kevly : k.ev_ly = p.ly_time := (congrArg View.ev_ly vk : _).trans eevly
  have klcdc : k.lcdc = p.lcdc := (congrArg View.lcdc vk : _).trans elcdc
  have klyc : k.lyc_time = c.lyc_time := (congrArg View.lyc_time vk : _).trans elyc
  have kS : S k = 1 := by unfold S; rw [kds]; rfl
  have m1k : m1 = Lcd.mode1_irq_schedule k 0 := by
    rw [← hm]
    unfold Lcd.mode1_irq_schedule Lycnt.next_frame_cycle Render.shl_ds
    rw [kly, klt, kds, ely, elt, eds]
  have hdis : (0 : UInt64).toNat < DISABLED.toNat := by rw [disabled_toNat, h0]; comega
  refine ⟨?_, ⟨?_, ?_⟩, klcdc, kcc⟩
  · refine schedules_base k 0 (by decide) kcc (by rw [kly]; exact hly) (by rw [klt]; exact h1)
      (by rw [klt, kS, h0]; comega) (kevly.trans klt.symm) ksz ?_ (by rw [klyc]; exact hl) ?_ ?_ ?_
    · rw [kat 3 (by comega), klyc]
      simp only [Nat.reduceEqDiff, if_true, if_false]
    · rw [kat 2 (by comega), ← m1k]
      simp only [Nat.reduceEqDiff, if_true, if_false]
    · rw [kat 4 (by comega)]
      simp only [Nat.reduceEqDiff, if_true, if_false]
      exact hspr
    · intro j hj
      have : k.evAt j = DISABLED := by
        rw [kat j (by comega)]
        rcases hj with x | x | x | x | x <;> subst x <;>
          simp only [Nat.reduceEqDiff, if_true, if_false]
      rw [this]; exact hdis
  · rw [kat 5 (by comega)]; simp only [Nat.reduceEqDiff, if_false]
  · rw [kat 7 (by comega)]; simp only [Nat.reduceEqDiff, if_false]

theorem fresh_power_on (cgb : Bool) : Fresh (Ppu.power_on cgb).toCore := by
  unfold Ppu.power_on Ppu.with_chip
  dsimp only
  have h := fun q => regs_power_on_palettes q
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (congrArg (fun x => x.1.ds) (h _) : _)
  · exact (congrArg (fun x => x.1.cc) (h _) : _)
  · exact (congrArg (fun x => x.2.1) (h _) : _)
  · exact (congrArg (fun x => x.2.2.1) (h _) : _)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- **The invariant holds after the boot**, with the LCD on, at any video position. -/
theorem post_boot_quiet (cgb compat : Bool) (ly : UInt8) (dot : UInt16)
    (hly : ly.toNat < 154) (hdot : dot.toNat < 456) (v : Video) :
    let u : Ratboy.Ppu.Unit := ⟨Ppu.post_boot cgb compat ly dot, v⟩
    QuietInv u ∧ DmaPpu.lcd_on u = true ∧ clock u = 0 := by
  intro u
  have hvc : (ly.toUInt64 * LINE_CYCLES + dot.toUInt64).toNat < 70224 := by
    rw [UInt64.toNat_add, UInt64.toNat_mul, UInt8.toNat_toUInt64, UInt16.toNat_toUInt64,
      show LINE_CYCLES.toNat = 456 from rfl]
    have a1 : (ly.toNat * 456) % 2 ^ 64 = ly.toNat * 456 := Nat.mod_eq_of_lt (by comega)
    have a2 : ly.toNat * 456 + dot.toNat < 70224 := by comega
    rw [a1, Nat.mod_eq_of_lt (by comega)]
    exact a2
  generalize hvc' : ly.toUInt64 * LINE_CYCLES + dot.toUInt64 = vc at hvc
  have hcore : u.ppu.toCore = Ppu.refresh_ev_next (Palette.refresh_palettes
      (pb_sched (pb_pre (Ppu.power_on cgb).toCore compat vc))) := by
    show Ppu.refresh_ev_next (Lcd.post_boot (Ppu.power_on cgb).toCore compat
      (ly.toUInt64 * LINE_CYCLES + dot.toUInt64)) = _
    rw [hvc', post_boot_eq]
  have f := fresh_power_on cgb
  generalize (Ppu.power_on cgb).toCore = c at f hcore
  have a := pb_pre_spec c compat vc f hvc
  dsimp only at a
  obtain ⟨ads, acc, anow, alcdc, ast, aly, alt⟩ := a
  generalize pb_pre c compat vc = d at ads acc anow alcdc ast aly alt hcore
  have b := pb_sched_spec d ads acc anow ast (by rw [aly]; comega) (by rw [alt]; comega)
    (by rw [alt]; comega)
  dsimp only at b
  obtain ⟨bb, bq, bl, bc⟩ := b
  generalize pb_sched d = e at bb bq bl bc hcore
  have r := regs_refresh_palettes e
  have rv : view (Palette.refresh_palettes e) = view e := (congrArg (fun x => x.1) r : _)
  generalize Palette.refresh_palettes e = g at rv hcore
  have base : Base u.ppu.toCore := by
    rw [hcore]
    have hs : Same e g := Same.of_view rv
    have he : ∀ j, g.evAt j = e.evAt j := evAt_of_view rv
    have hg : Ppu.refresh_ev_next_go g NUM_EVENTS 0 g.ev_ly
        = Ppu.refresh_ev_next_go e NUM_EVENTS 0 e.ev_ly := by
      have : ∀ n i m, Ppu.refresh_ev_next_go g n i m = Ppu.refresh_ev_next_go e n i m := by
        intro n
        induction n with
        | zero => intro i m; simp only [Ppu.refresh_ev_next_go]
        | succ n ih => intro i m; simp only [Ppu.refresh_ev_next_go, he, ih]
      rw [this, hs.ev_ly]
    have hS : S g = S e := by unfold S; rw [hs.ds]
    have hn : (Ppu.refresh_ev_next g).ev_next = (Ppu.refresh_ev_next e).ev_next := hg
    have hl : g.lyc_time = e.lyc_time := congrArg View.lyc_time rv
    exact
      { size := hs.size.trans bb.size
        ly := show g.ly.toNat < 154 by rw [hs.ly]; exact bb.ly
        ly1 := show g.cc.toNat < g.ly_time.toNat by rw [hs.cc, hs.ly_time]; exact bb.ly1
        ly2 := show g.ly_time.toNat ≤ g.cc.toNat + S g * 456 by
          rw [hs.cc, hs.ly_time, hS]; exact bb.ly2
        ev_ly := show g.ev_ly = g.ly_time by rw [hs.ev_ly, hs.ly_time]; exact bb.ev_ly
        ev := fun j hj => show g.cc.toNat < (g.evAt j).toNat by rw [hs.cc, he]; exact bb.ev j hj
        lyc := show g.evAt 3 = g.lyc_time by rw [he, hl]; exact bb.lyc
        m1le := show (g.evAt 2).toNat ≤ g.cc.toNat + S g * 70224 by
          rw [hs.cc, he, hS]; exact bb.m1le
        m1 := show ((g.evAt 2).toNat + S g * (g.ly.toNat * 456 + 456)) % (S g * 70224)
            = (g.ly_time.toNat + S g * vb) % (S g * 70224) by
          rw [he, hs.ly, hs.ly_time, hS]; exact bb.m1
        next_ly := show (Ppu.refresh_ev_next g).ev_next.toNat ≤ g.ly_time.toNat by
          rw [hn, hs.ly_time]; exact bb.next_ly
        next_ev := fun j hj => show (Ppu.refresh_ev_next g).ev_next.toNat ≤ (g.evAt j).toNat by
          rw [hn, he]; exact bb.next_ev j hj }
  have gq : Quiet u.ppu.toCore := by
    rw [hcore]
    exact ⟨(evAt_of_view rv 5).trans bq.1, (evAt_of_view rv 7).trans bq.2⟩
  refine ⟨⟨base, gq⟩, ?_, ?_⟩
  · rw [lcd_on_iff]
    show u.ppu.toCore.lcdc &&& 0x80 ≠ 0
    rw [hcore]
    show g.lcdc &&& 0x80 ≠ 0
    rw [(Same.of_view rv).lcdc, bl, alcdc]
    decide
  · show u.ppu.toCore.cc.toNat = 0
    rw [hcore]
    show g.cc.toNat = 0
    rw [(Same.of_view rv).cc]
    rw [bc]; rfl

/-! ## The LCD switched on by a write -/

/-- `Lcd.schedule_all`'s event slots, in steps. -/
def sa4 (p : Core) (cc : UInt64) : Core :=
  let p := Lcd.set_ev p EV_SPRITEMAP (Sprites.schedule p cc)
  let p := Lcd.set_ev p EV_LYCIRQ p.lyc_time
  let p := Lcd.set_ev p EV_M1IRQ (Lcd.mode1_irq_schedule p cc)
  let stat := p.stat_reg
  Lcd.set_ev p EV_M2IRQ (Lcd.mode2_irq_schedule p stat cc)

def saM0 (p : Core) : Core :=
  if (p.stat_reg &&& 0x08 != 0) = true then
    Lcd.set_ev (Predict.predicted_next_xpos_time p 166).1 EV_M0IRQ
      (Predict.predicted_next_xpos_time p 166).2
  else p

def saH (p : Core) : Core :=
  if (p.evAt EV_HDMA != DISABLED) = true then Lcd.set_ev p EV_HDMA p.next_m0_time else p

theorem schedule_all_eq (p : Core) (cc : UInt64) :
    Lcd.schedule_all p cc false =
      saH (saM0 (sa4 (pbS4 (Irqs.lyc_reschedule (pbS1 p) cc)) cc)) := rfl

/-- `b` is `a` but for the mode-0 and HDMA slots. -/
structure Others (a b : Core) : Prop extends Same a b where
  lyc : b.lyc_time = a.lyc_time
  other : ∀ j, j ≠ 5 → j ≠ 7 → b.evAt j = a.evAt j

theorem Others.trans {a b c : Core} (h : Others a b) (k : Others b c) : Others a c :=
  { h.toSame.trans k.toSame with
    lyc := k.lyc.trans h.lyc
    other := fun j h5 h7 => (k.other j h5 h7).trans (h.other j h5 h7) }

theorem Others.set {a b : Core} (h : view b = view a) (i : Nat) (v : UInt64) (hi : i = 5 ∨ i = 7) :
    Others a (Lcd.set_ev b i v) :=
  { (Same.of_view h).trans (set_same b i v) with
    lyc := (congrArg View.lyc_time h : _)
    other := fun j h5 h7 => by
      rw [evAt_set, if_neg (by rcases hi with x | x <;> comega), evAt_of_view h] }

theorem saM0_others (p : Core) : Others p (saM0 p) := by
  unfold saM0
  split
  · exact Others.set (predict_view p 166) _ _ (Or.inr rfl)
  · exact { Same.refl p with lyc := rfl, other := fun _ _ _ => rfl }

theorem saH_others (p : Core) : Others p (saH p) := by
  unfold saH
  split
  · exact Others.set rfl _ _ (Or.inl rfl)
  · exact { Same.refl p with lyc := rfl, other := fun _ _ _ => rfl }

theorem mode1_congr (a b : Core) (cc : UInt64) (hd : a.ds = b.ds) (hl : a.ly = b.ly)
    (ht : a.ly_time = b.ly_time) : Lcd.mode1_irq_schedule a cc = Lcd.mode1_irq_schedule b cc := by
  unfold Lcd.mode1_irq_schedule Lycnt.next_frame_cycle Render.shl_ds
  rw [hd, hl, ht]

theorem mode2_congr (a b : Core) (stat : UInt8) (cc : UInt64) (hd : a.ds = b.ds) (hl : a.ly = b.ly)
    (ht : a.ly_time = b.ly_time) :
    Lcd.mode2_irq_schedule a stat cc = Lcd.mode2_irq_schedule b stat cc := by
  unfold Lcd.mode2_irq_schedule Lycnt.next_frame_cycle Lycnt.next_line_cycle Lycnt.frame_cycles
    Lycnt.line_cycles Lycnt.line_time Render.shl_ds
  simp only [hd, hl, ht]

theorem set_ev_lyc (p : Core) (i : Nat) (v : UInt64) : (Lcd.set_ev p i v).lyc_time = p.lyc_time := by
  unfold Lcd.set_ev; exact rfl

theorem set_ev_stat (p : Core) (i : Nat) (v : UInt64) : (Lcd.set_ev p i v).stat_reg = p.stat_reg := by
  unfold Lcd.set_ev; exact rfl

theorem sa4_spec (p : Core) (cc : UInt64) (hsz : p.ev.size = 8) :
    Same p (sa4 p cc) ∧ (sa4 p cc).lyc_time = p.lyc_time ∧ (sa4 p cc).stat_reg = p.stat_reg ∧
    (sa4 p cc).evAt 3 = p.lyc_time ∧ (sa4 p cc).evAt 2 = Lcd.mode1_irq_schedule p cc ∧
    (sa4 p cc).evAt 4 = Sprites.schedule p cc ∧
    (sa4 p cc).evAt 6 = Lcd.mode2_irq_schedule p p.stat_reg cc ∧
    ∀ j, j = 0 ∨ j = 1 ∨ j = 5 ∨ j = 7 → (sa4 p cc).evAt j = p.evAt j := by
  unfold sa4
  dsimp only
  generalize Sprites.schedule p cc = sp
  generalize hf : Lcd.set_ev p EV_SPRITEMAP sp = f
  have flyc : f.lyc_time = p.lyc_time := by rw [← hf]; simp only [set_ev_lyc]
  rw [flyc]
  generalize hg : Lcd.set_ev f EV_LYCIRQ p.lyc_time = g
  have sg' : Same p g := by
    rw [← hg, ← hf]; exact (set_same _ _ _).trans (set_same _ _ _)
  rw [mode1_congr g p cc sg'.ds sg'.ly sg'.ly_time]
  generalize Lcd.mode1_irq_schedule p cc = m1
  generalize hi : Lcd.set_ev g EV_M1IRQ m1 = i
  have si' : Same p i := by
    rw [← hi]; exact sg'.trans (set_same _ _ _)
  have ist : i.stat_reg = p.stat_reg := by rw [← hi, ← hg, ← hf]; simp only [set_ev_stat]
  rw [ist, mode2_congr i p _ cc si'.ds si'.ly si'.ly_time]
  generalize Lcd.mode2_irq_schedule p p.stat_reg cc = m2
  have sf : f.ev.size = 8 := by rw [← hf, set_ev_size]; exact hsz
  have sg : g.ev.size = 8 := by rw [← hg, set_ev_size]; exact sf
  have si : i.ev.size = 8 := by rw [← hi, set_ev_size]; exact sg
  have at_ : ∀ j, (Lcd.set_ev i EV_M2IRQ m2).evAt j =
      if 6 = j ∧ j < 8 then m2 else if 2 = j ∧ j < 8 then m1 else if 3 = j ∧ j < 8 then p.lyc_time
      else if 4 = j ∧ j < 8 then sp else p.evAt j := by
    intro j
    rw [evAt_set, si, ← hi, evAt_set, sg, ← hg, evAt_set, sf, ← hf, evAt_set, hsz]
    simp only [EV_M2IRQ, EV_M1IRQ, EV_LYCIRQ, EV_SPRITEMAP]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hi, ← hg, ← hf]
    exact (set_same _ _ _).trans ((set_same _ _ _).trans ((set_same _ _ _).trans (set_same _ _ _)))
  · rw [← hi, ← hg, ← hf]; simp only [set_ev_lyc]
  · rw [← hi, ← hg, ← hf]; simp only [set_ev_stat]
  · rw [at_]; simp only [Nat.reduceEqDiff, Nat.reduceLT, and_self, false_and, and_true, if_true, if_false]
  · rw [at_]; simp only [Nat.reduceEqDiff, Nat.reduceLT, and_self, false_and, and_true, if_true, if_false]
  · rw [at_]; simp only [Nat.reduceEqDiff, Nat.reduceLT, and_self, false_and, and_true, if_true, if_false]
  · rw [at_]; simp only [Nat.reduceEqDiff, Nat.reduceLT, and_self, false_and, and_true, if_true, if_false]
  · intro j hj
    rw [at_, if_neg (by comega), if_neg (by comega), if_neg (by comega), if_neg (by comega)]

theorem mode2_gt (p : Core) (stat : UInt8) (cc : UInt64) (hc : cc.toNat < 9223372036854775808)
    (hly : p.ly.toNat < 154) (h1 : cc.toNat < p.ly_time.toNat)
    (h2 : p.ly_time.toNat ≤ cc.toNat + S p * 456) :
    cc.toNat < (Lcd.mode2_irq_schedule p stat cc).toNat := by
  unfold Lcd.mode2_irq_schedule
  split
  · rw [disabled_toNat]; comega
  · dsimp only
    split
    · exact (next_frame_cycle_spec p _ cc hly (by decide) (by comega) h1 h2).1
    · exact next_line_cycle_gt p 452 cc (by decide) (by comega) h1 h2

/-- The state the LCD-on write hands to `schedule_all`. -/
def on_pre (p : Core) (data : UInt8) (cc : UInt64) : Core :=
  let a := Irqs.lyc_lcd_reset (Render.set_lcdc p data cc)
  let a := { a with ms_lyc := a.lyc_src }
  { a with ev := (Array.replicate 8 DISABLED).set! EV_HDMA (a.evAt EV_HDMA) }

set_option maxRecDepth 100000 in
theorem rising_bits (old data : UInt8) (hl : old &&& 0x80 = 0) (hd : data &&& 0x80 ≠ 0) :
    ((old ^^^ data) &&& 0x80 != 0) = true ∧ ((old ^^^ data) &&& data &&& 0x80 != 0) = true ∧
    (old &&& data &&& 0x80 != 0) = false := by
  have top : ∀ n, n < 256 → UInt8.ofNat n &&& 0x80 ≠ 0 → UInt8.ofNat n &&& 0x80 = 0x80 := by decide
  have d80 : data &&& 0x80 = 0x80 := by
    have := top data.toNat (UInt8.toNat_lt data)
    rw [UInt8.ofNat_toNat] at this
    exact this hd
  have x : (old ^^^ data) &&& 0x80 = 0x80 := by
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_and, UInt8.toNat_xor, Nat.and_xor_distrib_right, ← UInt8.toNat_and,
      ← UInt8.toNat_and, hl, d80]
    rfl
  refine ⟨by rw [x]; rfl, ?_, ?_⟩
  · rw [UInt8.and_assoc, d80, x]; rfl
  · rw [UInt8.and_assoc, d80, show (0x80 : UInt8) = 0x80 from rfl]
    have : old &&& 0x80 = 0 := hl
    rw [this]; rfl

theorem on_pre_spec (p : Core) (data : UInt8) (hc : p.cc.toNat < 9223372036854775808)
    (hl : p.lcdc &&& 0x80 = 0) (hd : data &&& 0x80 ≠ 0) :
    let q := on_pre p data p.cc
    q.cc = p.cc ∧ q.ds = p.ds ∧ q.lcdc = data ∧ q.stat_reg = p.stat_reg ∧ q.ly.toNat = 0 ∧
    q.ly_time.toNat = p.cc.toNat + S p * 456 ∧ q.ev.size = 8 ∧ q.evAt 0 = DISABLED ∧
    q.evAt 1 = DISABLED ∧ q.evAt 5 = p.evAt 5 ∧ q.evAt 7 = DISABLED := by
  intro q
  obtain ⟨_, r2, r3⟩ := rising_bits p.lcdc data hl hd
  have key : ∃ a : Core, Render.set_lcdc p data p.cc = a ∧ a.cc = p.cc ∧ a.ds = p.ds ∧
      a.lcdc = data ∧ a.stat_reg = p.stat_reg ∧ a.ly.toNat = 0 ∧
      a.ly_time.toNat = p.cc.toNat + S p * 456 ∧ a.ev = p.ev := by
    refine ⟨_, rfl, ?_⟩
    unfold Render.set_lcdc
    simp only [r2, if_true]
    have hf := lycnt_reset_fields { p with now := p.cc, last_m0_time := 0 } 0 p.cc (by decide) hc
    have t : (Lycnt.reset { p with now := p.cc, last_m0_time := 0 } 0 p.cc).ly_time.toNat
        = p.cc.toNat + S p * 456 := by
      refine hf.2.2.2.2.trans ?_
      rw [show (0 : UInt64).toNat = 0 from rfl]; rfl
    have l : (Lycnt.reset { p with now := p.cc, last_m0_time := 0 } 0 p.cc).ly.toNat = 0 := by
      refine hf.2.2.2.1.trans ?_
      rfl
    have kc : (Lycnt.reset { p with now := p.cc, last_m0_time := 0 } 0 p.cc).cc = p.cc := rfl
    have kd : (Lycnt.reset { p with now := p.cc, last_m0_time := 0 } 0 p.cc).ds = p.ds := rfl
    have ks : (Lycnt.reset { p with now := p.cc, last_m0_time := 0 } 0 p.cc).stat_reg
        = p.stat_reg := rfl
    have ke : (Lycnt.reset { p with now := p.cc, last_m0_time := 0 } 0 p.cc).ev = p.ev := rfl
    have kl : (Lycnt.reset { p with now := p.cc, last_m0_time := 0 } 0 p.cc).lcdc = p.lcdc := rfl
    generalize Lycnt.reset { p with now := p.cc, last_m0_time := 0 } 0 p.cc = b
      at t l kc kd ks ke kl ⊢
    unfold Sprites.enable_display
    dsimp only
    rw [kl]
    split
    · rw [if_neg (by rw [r3]; decide)]
      exact ⟨kc, kd, by first | rfl | trivial, ks, l, t, ke⟩
    · exact ⟨kc, kd, by first | rfl | trivial, ks, l, t, ke⟩
  obtain ⟨a, ea, a1, a2, a3, a4, a5, a6, a7⟩ := key
  have eq : q = { a with
      lyc_stat_cur := a.lyc_stat_src, lyc_cur := a.lyc_src, ms_lyc := a.lyc_src,
      ev := (Array.replicate 8 DISABLED).set! EV_HDMA (a.evAt EV_HDMA) } := by
    show on_pre p data p.cc = _
    unfold on_pre
    rw [ea]
    rfl
  have at_ : ∀ j, j < 8 → q.evAt j = if 5 = j then p.evAt 5 else DISABLED := by
    intro j hj
    have h5 : a.evAt EV_HDMA = p.evAt 5 := by unfold Core.evAt; rw [a7]; rfl
    rw [eq]
    show ((Array.replicate 8 DISABLED).set! EV_HDMA (a.evAt EV_HDMA)).getD j DISABLED = _
    rw [h5]
    simp only [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds,
      Array.getElem?_setIfInBounds, EV_HDMA, Array.size_replicate, Array.getElem?_replicate]
    by_cases c : 5 = j
    · subst c; rfl
    · rw [if_neg c, if_neg c, if_pos hj]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eq]; exact a1
  · rw [eq]; exact a2
  · rw [eq]; exact a3
  · rw [eq]; exact a4
  · rw [eq]; exact a5
  · rw [eq]; exact a6
  · rw [eq]; simp [Array.set!_eq_setIfInBounds]
  · rw [at_ 0 (by comega), if_neg (by comega)]
  · rw [at_ 1 (by comega), if_neg (by comega)]
  · rw [at_ 5 (by comega), if_pos rfl]
  · rw [at_ 7 (by comega), if_neg (by comega)]

theorem lcdc_change_on (p : Core) (data : UInt8) (cc : UInt64)
    (hl : p.lcdc &&& 0x80 = 0) (hd : data &&& 0x80 ≠ 0) :
    Lcd.lcdc_change p data cc = Lcd.schedule_all (on_pre p data cc) cc false := by
  have r1 := (rising_bits p.lcdc data hl hd).1
  have hu : Lcd.update p cc = p := by
    unfold Lcd.update
    rw [if_pos (by rw [hl]; rfl)]
  have h2 : (data &&& 0x80 != 0) = true := bne_iff_ne.mpr hd
  unfold Lcd.lcdc_change on_pre
  simp only [r1, if_true, h2, hu]

/-- **The invariant holds after the write that switches the LCD on**, if the mode-0 and HDMA times
the predictor gives are after the clock. -/
theorem lcd_on_base (p : Core) (data : UInt8) (hc : p.cc.toNat < 9223372036854775808)
    (hl : p.lcdc &&& 0x80 = 0) (hd : data &&& 0x80 ≠ 0)
    (h5 : p.cc.toNat < ((Lcd.lcdc_change p data p.cc).evAt 5).toNat)
    (h7 : p.cc.toNat < ((Lcd.lcdc_change p data p.cc).evAt 7).toNat) :
    let q := Ppu.refresh_ev_next (Lcd.lcdc_change p data p.cc)
    Base q ∧ q.lcdc = data ∧ q.cc = p.cc ∧
    (p.evAt 5 = DISABLED → p.stat_reg &&& 0x08 = 0 → Quiet q) := by
  intro q
  unfold q
  rw [lcdc_change_on p data p.cc hl hd] at h5 h7 ⊢
  obtain ⟨occ, ods, olc, ost, oly, olt, osz, o0, o1, o5, o7⟩ := on_pre_spec p data hc hl hd
  generalize on_pre p data p.cc = o at occ ods olc ost oly olt osz o0 o1 o5 o7 h5 h7 ⊢
  rw [schedule_all_eq] at h5 h7 ⊢
  have vb' : view (pbS1 o) = view o := (predict_view o 167 : _)
  have bs : (pbS1 o).stat_reg = o.stat_reg :=
    (congrArg LcdView.stat_reg (Predict.predicted_next_xpos_time_lcdView o 167) : _)
  generalize pbS1 o = b at vb' bs h5 h7 ⊢
  have bds : b.ds = p.ds := (congrArg View.ds vb' : _).trans ods
  have bcc : b.cc = p.cc := (congrArg View.cc vb' : _).trans occ
  have bly : b.ly = o.ly := (congrArg View.ly vb' : _)
  have blt : b.ly_time = o.ly_time := (congrArg View.ly_time vb' : _)
  have blc : b.lcdc = data := (congrArg View.lcdc vb' : _).trans olc
  have bev : b.ev = o.ev := (congrArg View.ev vb' : _)
  have bS : S b = S p := by unfold S; rw [bds]
  have hS := S_cases p
  have hly : b.ly.toNat < 154 := by rw [bly, oly]; comega
  have h1 : p.cc.toNat < b.ly_time.toNat := by
    rw [blt, olt]; rcases hS with e | e <;> rw [e] <;> comega
  have h2 : b.ly_time.toNat ≤ p.cc.toNat + S b * 456 := by rw [blt, olt, bS]; exact Nat.le_refl _
  have hlyc := lyc_reschedule_gt b p.cc hc hly h1 h2
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := lyc_reschedule_keeps b p.cc
  have kev : (Irqs.lyc_reschedule b p.cc).ev = b.ev := by unfold Irqs.lyc_reschedule; rfl
  generalize Irqs.lyc_reschedule b p.cc = c at hlyc k1 k2 k3 k4 k5 k6 kev h5 h7 ⊢
  have es : (pbS4 c).stat_reg = p.stat_reg := k1.trans (bs.trans ost)
  have eds : (pbS4 c).ds = p.ds := k2.trans bds
  have ecc : (pbS4 c).cc = p.cc := k3.trans bcc
  have ely : (pbS4 c).ly = b.ly := k4
  have elt : (pbS4 c).ly_time = b.ly_time := k5
  have eevly : (pbS4 c).ev_ly = b.ly_time := k5
  have elc : (pbS4 c).lcdc = data := k6.trans blc
  have elyc : (pbS4 c).lyc_time = c.lyc_time := rfl
  have eev : (pbS4 c).ev = o.ev := kev.trans bev
  generalize pbS4 c = e at es eds ecc ely elt eevly elc elyc eev h5 h7 ⊢
  have eS : S e = S p := by unfold S; rw [eds]
  have esz : e.ev.size = 8 := by rw [eev]; exact osz
  have eat : ∀ j, e.evAt j = o.evAt j := fun j => by unfold Core.evAt; rw [eev]
  have ely1 : e.ly.toNat < 154 := by rw [ely]; exact hly
  have e1 : p.cc.toNat < e.ly_time.toNat := by rw [elt]; exact h1
  have e2 : e.ly_time.toNat ≤ p.cc.toNat + S e * 456 := by rw [elt, eS, ← bS]; exact h2
  have hspr : p.cc.toNat < (Sprites.schedule e p.cc).toNat := by
    unfold Sprites.schedule
    exact next_line_cycle_gt e 80 p.cc (by decide) (by comega) e1 e2
  have hm2 := mode2_gt e e.stat_reg p.cc hc ely1 e1 e2
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := sa4_spec e p.cc esz
  have gm1 : Lcd.mode1_irq_schedule (sa4 e p.cc) p.cc = Lcd.mode1_irq_schedule e p.cc :=
    mode1_congr _ _ _ s1.ds s1.ly s1.ly_time
  generalize sa4 e p.cc = a at s1 s2 s3 s4 s5 s6 s7 s8 gm1 h5 h7 ⊢
  have o2 := (saM0_others a).trans (saH_others (saM0 a))
  have q5 : p.evAt 5 = DISABLED → p.stat_reg &&& 0x08 = 0 →
      (saH (saM0 a)).evAt 5 = DISABLED ∧ (saH (saM0 a)).evAt 7 = DISABLED := by
    intro d5 st
    have m : saM0 a = a := by
      unfold saM0; rw [if_neg (by rw [s3, es, st]; decide)]
    have a5 : a.evAt 5 = DISABLED := by rw [s8 5 (by comega), eat, o5]; exact d5
    have h : saH a = a := by
      unfold saH; rw [if_neg (by rw [show a.evAt EV_HDMA = DISABLED from a5]; decide)]
    rw [m, h]
    exact ⟨a5, by rw [s8 7 (by comega), eat, o7]⟩
  generalize saH (saM0 a) = z at o2 h5 h7 q5 ⊢
  have zS : S z = S p := by unfold S; rw [o2.ds, s1.ds, eds]
  have zcc : z.cc = p.cc := o2.cc.trans (s1.cc.trans ecc)
  have zly : z.ly = e.ly := o2.ly.trans s1.ly
  have zlt : z.ly_time = e.ly_time := o2.ly_time.trans s1.ly_time
  have base : Base (Ppu.refresh_ev_next z) := by
    refine schedules_base z p.cc hc zcc (by rw [zly]; exact ely1) (by rw [zlt]; exact e1)
      (by rw [zlt, zS, ← eS]; exact e2) ((o2.ev_ly.trans s1.ev_ly).trans (eevly.trans (by rw [zlt, elt])))
      (o2.size.trans (s1.size.trans esz)) ?_ ?_ ?_ ?_ ?_
    · rw [o2.other 3 (by comega) (by comega), s4, o2.lyc, s2]
    · rw [o2.lyc, s2, elyc]; exact hlyc
    · rw [o2.other 2 (by comega) (by comega), s5, ← gm1]
      exact (mode1_congr _ _ _ o2.ds o2.ly o2.ly_time).symm
    · rw [o2.other 4 (by comega) (by comega), s6]; exact hspr
    · intro j hj
      rcases hj with x | x | x | x | x <;> subst x
      · rw [o2.other 0 (by comega) (by comega), s8 0 (by comega), eat, o0, disabled_toNat]; comega
      · rw [o2.other 1 (by comega) (by comega), s8 1 (by comega), eat, o1, disabled_toNat]; comega
      · exact h5
      · rw [o2.other 6 (by comega) (by comega), s7]; exact hm2
      · exact h7
  refine ⟨base, o2.lcdc.trans (s1.lcdc.trans elc), zcc, fun d5 st => ?_⟩
  exact q5 d5 st


/-! ## The invariant under the console's register writes

`Ppu.write` runs the LCD up to the clock before it changes a register. With `Base` no event is due
then, so that run is the renderer alone. -/

/-- Only the followed fields decide `Base`. -/
theorem base_of_view {p q : Core} (h : Base p) (hv : view q = view p) :
    Base (Ppu.refresh_ev_next q) := by
  have hs : Same p q := Same.of_view hv
  have he : ∀ j, q.evAt j = p.evAt j := evAt_of_view hv
  have hS : S q = S p := by unfold S; rw [hs.ds]
  have hl : q.lyc_time = p.lyc_time := congrArg View.lyc_time hv
  have r := refresh_spec q
  exact
    { size := hs.size.trans h.size
      ly := show q.ly.toNat < 154 by rw [hs.ly]; exact h.ly
      ly1 := show q.cc.toNat < q.ly_time.toNat by rw [hs.cc, hs.ly_time]; exact h.ly1
      ly2 := show q.ly_time.toNat ≤ q.cc.toNat + S q * 456 by
        rw [hs.cc, hs.ly_time, hS]; exact h.ly2
      ev_ly := show q.ev_ly = q.ly_time by rw [hs.ev_ly, hs.ly_time]; exact h.ev_ly
      ev := fun j hj => show q.cc.toNat < (q.evAt j).toNat by rw [hs.cc, he]; exact h.ev j hj
      lyc := show q.evAt 3 = q.lyc_time by rw [he, hl]; exact h.lyc
      m1le := show (q.evAt 2).toNat ≤ q.cc.toNat + S q * 70224 by
        rw [hs.cc, he, hS]; exact h.m1le
      m1 := show ((q.evAt 2).toNat + S q * (q.ly.toNat * 456 + 456)) % (S q * 70224)
          = (q.ly_time.toNat + S q * vb) % (S q * 70224) by
        rw [he, hs.ly, hs.ly_time, hS]; exact h.m1
      next_ly := show (Ppu.refresh_ev_next q).ev_next.toNat ≤ q.ly_time.toNat by
        rw [← show q.ev_ly = q.ly_time by rw [hs.ev_ly, hs.ly_time]; exact h.ev_ly]; exact r.1
      next_ev := r.2 }

/-- A change of event times (the mode-1 one excepted) that keeps them after the clock. -/
theorem base_of_events {p q : Core} (h : Base p) (hs : Same p q)
    (hev : ∀ j, j < 8 → p.cc.toNat < (q.evAt j).toNat) (hlyc : q.evAt 3 = q.lyc_time)
    (h2 : q.evAt 2 = p.evAt 2) : Base (Ppu.refresh_ev_next q) := by
  have hS : S q = S p := by unfold S; rw [hs.ds]
  have r := refresh_spec q
  have evly : q.ev_ly = q.ly_time := by rw [hs.ev_ly, hs.ly_time]; exact h.ev_ly
  exact
    { size := hs.size.trans h.size
      ly := show q.ly.toNat < 154 by rw [hs.ly]; exact h.ly
      ly1 := show q.cc.toNat < q.ly_time.toNat by rw [hs.cc, hs.ly_time]; exact h.ly1
      ly2 := show q.ly_time.toNat ≤ q.cc.toNat + S q * 456 by
        rw [hs.cc, hs.ly_time, hS]; exact h.ly2
      ev_ly := evly
      ev := fun j hj => show q.cc.toNat < (q.evAt j).toNat by rw [hs.cc]; exact hev j hj
      lyc := hlyc
      m1le := show (q.evAt 2).toNat ≤ q.cc.toNat + S q * 70224 by
        rw [hs.cc, h2, hS]; exact h.m1le
      m1 := show ((q.evAt 2).toNat + S q * (q.ly.toNat * 456 + 456)) % (S q * 70224)
          = (q.ly_time.toNat + S q * vb) % (S q * 70224) by
        rw [h2, hs.ly, hs.ly_time, hS]; exact h.m1
      next_ly := show (Ppu.refresh_ev_next q).ev_next.toNat ≤ q.ly_time.toNat by
        rw [← evly]; exact r.1
      next_ev := r.2 }

/-- With `Base`, running the LCD to the clock runs no event. -/
theorem update_at_clock (p : Core) (cc : UInt64) (hcc : cc = p.cc)
    (hly : p.cc.toNat < p.ly_time.toNat) (hevly : p.ev_ly = p.ly_time)
    (hev : ∀ j, j < 8 → p.cc.toNat < (p.evAt j).toNat) :
    view (Lcd.update p cc) = view p := by
  subst hcc
  unfold Lcd.update
  split
  · rfl
  · have due : p.cc < (if p.ev_ly ≤ (next_mem_event p).1 then p.ev_ly
        else (next_mem_event p).1) := by
      rw [UInt64.lt_iff_toNat_lt]
      split
      · rw [hevly]; exact hly
      · obtain ⟨hidx, he, _⟩ := next_mem_spec p
        rw [← he]; exact hev _ hidx
    have : update_loop 10000 p p.cc = p := loop_stop 9999 p p.cc due
    rw [this]
    exact render_view _ _

theorem update_base {p : Core} (h : Base p) : view (Lcd.update p p.cc) = view p :=
  update_at_clock p p.cc rfl h.ly1 h.ev_ly h.ev

theorem view_dmg_palette {p : Core} (h : Base p) (which v : UInt8) :
    view (Lcd.write_dmg_palette p which v p.cc) = view p := by
  have key : view (if (!p.cgb || p.cgb_dmg) = true then
      Palette.dmg_palette_change (Lcd.update p p.cc) which v else p) = view p := by
    split
    · exact (congrArg (fun x => x.1) (regs_palette_change _ _ _) : _).trans (update_base h)
    · rfl
  unfold Lcd.write_dmg_palette
  dsimp only
  generalize (if (!p.cgb || p.cgb_dmg) = true then
    Palette.dmg_palette_change (Lcd.update p p.cc) which v else p) = m at key ⊢
  split <;> exact key

theorem write_toCore (p : Ppu) (addr : UInt16) (v : UInt8) :
    (Ppu.write p addr v).toCore = Ppu.refresh_ev_next (Lcd.cpu_write p.toCore addr v) := by
  unfold Ppu.write
  dsimp only
  split <;> rfl

theorem cpu_write_bgp (p : Core) (v : UInt8) :
    Lcd.cpu_write p 0xFF47 v = Lcd.write_dmg_palette p 0 v p.cc := rfl
theorem cpu_write_obp0 (p : Core) (v : UInt8) :
    Lcd.cpu_write p 0xFF48 v = Lcd.write_dmg_palette p 1 v p.cc := rfl
theorem cpu_write_obp1 (p : Core) (v : UInt8) :
    Lcd.cpu_write p 0xFF49 v = Lcd.write_dmg_palette p 2 v p.cc := rfl
theorem cpu_write_lyc (p : Core) (v : UInt8) :
    Lcd.cpu_write p 0xFF45 v = { Lcd.lyc_change p v p.cc with io_lyc := v } := rfl
theorem cpu_write_stat (p : Core) (v : UInt8) :
    Lcd.cpu_write p 0xFF41 v = Lcd.write_stat p v p.cc := rfl
theorem cpu_write_lcdc (p : Core) (v : UInt8) :
    Lcd.cpu_write p 0xFF40 v = Lcd.write_lcdc p v p.cc := rfl

/-- BGP, OBP0 and OBP1 writes keep the invariant. -/
theorem write_palette_base (p : Ppu) (addr : UInt16) (v : UInt8)
    (ha : addr = 0xFF47 ∨ addr = 0xFF48 ∨ addr = 0xFF49) (h : Base p.toCore) :
    Base (Ppu.write p addr v).toCore ∧
    (Quiet p.toCore → Quiet (Ppu.write p addr v).toCore) := by
  rw [write_toCore]
  have key : view (Lcd.cpu_write p.toCore addr v) = view p.toCore := by
    rcases ha with e | e | e <;> subst e
    · rw [cpu_write_bgp]; exact view_dmg_palette h _ _
    · rw [cpu_write_obp0]; exact view_dmg_palette h _ _
    · rw [cpu_write_obp1]; exact view_dmg_palette h _ _
  refine ⟨base_of_view h key, fun q => ?_⟩
  exact ⟨(evAt_of_view key 5).trans q.1, (evAt_of_view key 7).trans q.2⟩

/-- `LycIrq::regChange` after its `lyc_time` update. -/
def lyc_tail (time_src : UInt64) (stat lyc : UInt8) (cc : UInt64) (p : Core) : Core :=
  let ahead := p.lyc_time - cc
  if p.cgb then
    let limit : UInt64 := if p.ds then 10 else 6
    let p := if ahead > limit || (time_src != p.lyc_time && ahead > 2) then
      { p with lyc_cur := lyc } else p
    if ahead > 2 then { p with lyc_stat_cur := stat } else p
  else
    let p := if ahead > 4 || time_src != p.lyc_time then { p with lyc_cur := lyc } else p
    { p with lyc_stat_cur := stat }

theorem lyc_reg_change_eq (p : Core) (stat lyc : UInt8) (cc : UInt64) :
    Irqs.lyc_reg_change p stat lyc cc =
      lyc_tail (Irqs.schedule p stat lyc cc) stat lyc cc
        (if Irqs.schedule p stat lyc cc < p.lyc_time then
          { p with lyc_stat_src := stat, lyc_src := lyc,
                   lyc_time := Irqs.schedule p stat lyc cc }
        else { p with lyc_stat_src := stat, lyc_src := lyc }) := by
  unfold Irqs.lyc_reg_change lyc_tail
  exact rfl

theorem view_ite {c : Prop} [Decidable c] {a b : Core} {v : View} {x : UInt8}
    (ha : view a = v ∧ a.stat_reg = x) (hb : view b = v ∧ b.stat_reg = x) :
    view (if c then a else b) = v ∧ (if c then a else b).stat_reg = x := by
  split <;> assumption

theorem lyc_tail_view (ts : UInt64) (stat lyc : UInt8) (cc : UInt64) (p : Core) :
    view (lyc_tail ts stat lyc cc p) = view p ∧ (lyc_tail ts stat lyc cc p).stat_reg = p.stat_reg := by
  unfold lyc_tail
  dsimp only
  refine view_ite (view_ite ?_ ?_) ?_
  · exact view_ite ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  · exact view_ite ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  · have h : ∀ c : Prop, [Decidable c] → view (if c then { p with lyc_cur := lyc } else p) = view p ∧
        (if c then { p with lyc_cur := lyc } else p).stat_reg = p.stat_reg :=
      fun c _ => view_ite ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    exact h _

/-- `LycIrq::regChange` leaves a `lyc_time` after the clock and the events alone. -/
theorem lyc_reg_change_spec (p : Core) (stat lyc : UInt8) (cc : UInt64)
    (hc : cc.toNat < 9223372036854775808) (hly : p.ly.toNat < 154)
    (h1 : cc.toNat < p.ly_time.toNat) (h2 : p.ly_time.toNat ≤ cc.toNat + S p * 456)
    (h3 : cc.toNat < p.lyc_time.toNat) :
    let q := Irqs.lyc_reg_change p stat lyc cc
    Same p q ∧ q.ev = p.ev ∧ cc.toNat < q.lyc_time.toNat ∧ q.stat_reg = p.stat_reg := by
  intro q
  have hs := lyc_schedule_gt p stat lyc cc hly (by omega) h1 h2
  unfold q
  rw [lyc_reg_change_eq]
  generalize Irqs.schedule p stat lyc cc = ts at hs ⊢
  split
  · have v := lyc_tail_view ts stat lyc cc
      { p with lyc_stat_src := stat, lyc_src := lyc, lyc_time := ts }
    generalize lyc_tail ts stat lyc cc
      { p with lyc_stat_src := stat, lyc_src := lyc, lyc_time := ts } = r at v ⊢
    obtain ⟨v, st⟩ := v
    refine ⟨⟨congrArg View.lcdc v, congrArg View.ds v, congrArg View.cc v, congrArg View.ly v,
      congrArg View.ly_time v, congrArg View.ev_ly v, congrArg (fun w => w.ev.size) v⟩,
      congrArg View.ev v, ?_, st⟩
    rw [show r.lyc_time = ts from congrArg View.lyc_time v]; exact hs
  · have v := lyc_tail_view ts stat lyc cc { p with lyc_stat_src := stat, lyc_src := lyc }
    generalize lyc_tail ts stat lyc cc { p with lyc_stat_src := stat, lyc_src := lyc } = r at v ⊢
    obtain ⟨v, st⟩ := v
    refine ⟨⟨congrArg View.lcdc v, congrArg View.ds v, congrArg View.cc v, congrArg View.ly v,
      congrArg View.ly_time v, congrArg View.ev_ly v, congrArg (fun w => w.ev.size) v⟩,
      congrArg View.ev v, ?_, st⟩
    rw [show r.lyc_time = p.lyc_time from congrArg View.lyc_time v]; exact h3

/-- `Base` without the cache `ev_next`: what the register paths need and keep. -/
structure Core0 (p : Core) : Prop where
  cc : p.cc.toNat < 9223372036854775808
  size : p.ev.size = 8
  ly : p.ly.toNat < 154
  ly1 : p.cc.toNat < p.ly_time.toNat
  ly2 : p.ly_time.toNat ≤ p.cc.toNat + S p * 456
  ev_ly : p.ev_ly = p.ly_time
  ev : ∀ j, j < 8 → p.cc.toNat < (p.evAt j).toNat
  lyc : p.evAt 3 = p.lyc_time

theorem core0_of {p : Core} (h : Base p) (hc : p.cc.toNat < 9223372036854775808) : Core0 p :=
  ⟨hc, h.size, h.ly, h.ly1, h.ly2, h.ev_ly, h.ev, h.lyc⟩

/-- A `stat`/`lyc` change followed by the LYC slot's new time. -/
theorem lyc_set_spec {p q : Core} (h : Core0 p) (hv : view q = view p) (stat lyc : UInt8) :
    let r := Irqs.lyc_reg_change q stat lyc p.cc
    let z := Lcd.set_ev r EV_LYCIRQ r.lyc_time
    Same p z ∧ (∀ j, j < 8 → p.cc.toNat < (z.evAt j).toNat) ∧ z.evAt 3 = z.lyc_time ∧
    (∀ j, j ≠ 3 → z.evAt j = p.evAt j) ∧ z.stat_reg = q.stat_reg := by
  intro r z
  have hs : Same p q := Same.of_view hv
  have he : ∀ j, q.evAt j = p.evAt j := evAt_of_view hv
  have hS : S q = S p := by unfold S; rw [hs.ds]
  have hl : q.lyc_time = p.lyc_time := congrArg View.lyc_time hv
  have h3 := h.ev 3 (by omega)
  rw [h.lyc] at h3
  have sp := lyc_reg_change_spec q stat lyc p.cc h.cc (by rw [hs.ly]; exact h.ly)
    (by rw [hs.ly_time]; exact h.ly1) (by rw [hs.ly_time, hS]; exact h.ly2) (by rw [hl]; exact h3)
  obtain ⟨a, b, c, d⟩ := sp
  change Same q r at a
  change r.ev = q.ev at b
  change p.cc.toNat < r.lyc_time.toNat at c
  change r.stat_reg = q.stat_reg at d
  have sz : r.ev.size = 8 := by rw [b, hs.size]; exact h.size
  have hat : ∀ j, z.evAt j = if 3 = j ∧ j < 8 then r.lyc_time else p.evAt j := by
    intro j
    show (Lcd.set_ev r 3 r.lyc_time).evAt j = _
    rw [evAt_set, sz]
    have : r.evAt j = p.evAt j := by
      rw [← he j]; unfold Core.evAt; rw [b]
    rw [this]
  refine ⟨hs.trans (a.trans (set_same _ _ _)), ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [hat]
    split
    · exact c
    · exact h.ev j hj
  · rw [hat, if_pos ⟨rfl, by omega⟩]
    show r.lyc_time = z.lyc_time
    unfold z; rw [set_ev_lyc]
  · intro j hj
    rw [hat, if_neg (fun k => hj k.1.symm)]
  · unfold z; rw [set_ev_stat]; exact d

theorem ms_lyc_change_view (p : Core) (lyc : UInt8) (cc : UInt64) :
    view (Irqs.ms_lyc_change p lyc cc) = view p ∧
    (Irqs.ms_lyc_change p lyc cc).stat_reg = p.stat_reg := by
  have h : ∀ c : Prop, [Decidable c] → view (if c then { p with ms_lyc := lyc } else p) = view p ∧
      (if c then { p with ms_lyc := lyc } else p).stat_reg = p.stat_reg :=
    fun c _ => view_ite ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  unfold Irqs.ms_lyc_change
  exact h _

theorem ms_stat_change_view (p : Core) (stat : UInt8) (cc : UInt64) :
    view (Irqs.ms_stat_change p stat cc) = view p := by
  have h : ∀ c : Prop, [Decidable c] → view (if c then { p with ms_stat := stat } else p) = view p ∧
      (if c then { p with ms_stat := stat } else p).stat_reg = p.stat_reg :=
    fun c _ => view_ite ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  unfold Irqs.ms_stat_change
  exact (h _).1

/-- A LYC write keeps the invariant (LCD on). -/
theorem write_lyc_base (p : Ppu) (v : UInt8) (h : Base p.toCore)
    (hc : p.cc.toNat < 9223372036854775808) (hl : p.lcdc &&& 0x80 ≠ 0) :
    Base (Ppu.write p 0xFF45 v).toCore ∧
    (Quiet p.toCore → Quiet (Ppu.write p 0xFF45 v).toCore) := by
  rw [write_toCore, cpu_write_lyc]
  have h0 := core0_of h hc
  generalize p.toCore = c at h h0 hl ⊢
  have key : Same c (Lcd.lyc_change c v c.cc) ∧
      (∀ j, j < 8 → c.cc.toNat < ((Lcd.lyc_change c v c.cc).evAt j).toNat) ∧
      (Lcd.lyc_change c v c.cc).evAt 3 = (Lcd.lyc_change c v c.cc).lyc_time ∧
      (∀ j, j ≠ 0 → j ≠ 3 → (Lcd.lyc_change c v c.cc).evAt j = c.evAt j) := by
    unfold Lcd.lyc_change
    dsimp only
    split
    · exact ⟨Same.refl c, h.ev, h.lyc, fun _ _ _ => rfl⟩
    · have hu := update_base h
      generalize Lcd.update c c.cc = u at hu ⊢
      unfold Irqs.lyc_lyc_change
      have ls := lyc_set_spec h0 hu u.lyc_stat_src v
      dsimp only at ls
      generalize Irqs.lyc_reg_change u u.lyc_stat_src v c.cc = r at ls ⊢
      obtain ⟨mv, _⟩ := ms_lyc_change_view r v c.cc
      generalize Irqs.ms_lyc_change r v c.cc = m at mv ⊢
      have ml : m.lyc_time = r.lyc_time := congrArg View.lyc_time mv
      have mlc : m.lcdc = c.lcdc :=
        (congrArg View.lcdc mv : _).trans ((set_same r EV_LYCIRQ r.lyc_time).lcdc.symm.trans ls.1.lcdc)
      rw [if_pos (by rw [mlc]; exact bne_iff_ne.mpr hl)]
      have zv : view (Lcd.set_ev m EV_LYCIRQ m.lyc_time)
          = view (Lcd.set_ev r EV_LYCIRQ r.lyc_time) := by
        have me : m.ev = r.ev := congrArg View.ev mv
        rw [ml]
        unfold view Lcd.set_ev
        dsimp only
        rw [show m.lcdc = r.lcdc from congrArg View.lcdc mv,
          show m.ds = r.ds from congrArg View.ds mv, show m.cc = r.cc from congrArg View.cc mv,
          show m.ly = r.ly from congrArg View.ly mv,
          show m.ly_time = r.ly_time from congrArg View.ly_time mv,
          show m.ev_ly = r.ev_ly from congrArg View.ev_ly mv, me,
          show m.vblank_edge = r.vblank_edge from congrArg View.vblank_edge mv, ml]
      generalize Lcd.set_ev m EV_LYCIRQ m.lyc_time = z at zv ⊢
      have zs : Same (Lcd.set_ev r EV_LYCIRQ r.lyc_time) z := Same.of_view zv
      have ze : ∀ j, z.evAt j = (Lcd.set_ev r EV_LYCIRQ r.lyc_time).evAt j := evAt_of_view zv
      obtain ⟨l1, l2, l3, l4, _⟩ := ls
      have base : Same c z ∧ (∀ j, j < 8 → c.cc.toNat < (z.evAt j).toNat) ∧
          z.evAt 3 = z.lyc_time ∧ (∀ j, j ≠ 0 → j ≠ 3 → z.evAt j = c.evAt j) := by
        refine ⟨l1.trans zs, fun j hj => by rw [ze]; exact l2 j hj, ?_, fun j _ h3 => by
          rw [ze]; exact l4 j h3⟩
        rw [ze, l3]; exact (congrArg View.lyc_time zv : _).symm
      split
      · split
        · have zsz : z.ev.size = 8 := by rw [base.1.size]; exact h.size
          refine ⟨base.1.trans (set_same _ _ _), fun j hj => ?_, ?_, fun j h0' h3 => ?_⟩
          · rw [evAt_set]
            split
            · have := h0.cc
              rw [UInt64.toNat_add, show (5 : UInt64).toNat = 5 from rfl]
              omega
            · exact base.2.1 j hj
          · rw [evAt_set, if_neg (by unfold EV_ONESHOT_STATIRQ; omega), set_ev_lyc]
            exact base.2.2.1
          · rw [evAt_set, if_neg (fun k => h0' k.1.symm)]
            exact base.2.2.2 j h0' h3
        · exact ⟨base.1.trans (Same.of_view rfl), base.2.1, base.2.2.1, base.2.2.2⟩
      · exact base
  obtain ⟨k1, k2, k3, k4⟩ := key
  generalize Lcd.lyc_change c v c.cc = z at k1 k2 k3 k4 ⊢
  have vz : view { z with io_lyc := v } = view z := rfl
  have he : ∀ j, ({ z with io_lyc := v } : Core).evAt j = z.evAt j := fun _ => rfl
  refine ⟨base_of_events h (k1.trans (Same.of_view vz)) (fun j hj => by rw [he]; exact k2 j hj)
    k3 (by rw [he]; exact k4 2 (by omega) (by omega)), fun q => ?_⟩
  exact ⟨(he 5).trans ((k4 5 (by omega) (by omega)).trans q.1),
    (he 7).trans ((k4 7 (by omega) (by omega)).trans q.2)⟩

/-- The write that switches the LCD on, through `Ppu.write`. -/
theorem write_lcd_on (p : Ppu) (data : UInt8) (hc : p.cc.toNat < 9223372036854775808)
    (hio : p.io_lcdc &&& 0x80 = 0) (hl : p.lcdc &&& 0x80 = 0) (hd : data &&& 0x80 ≠ 0)
    (h5 : p.cc.toNat < ((Lcd.lcdc_change p.toCore data p.cc).evAt 5).toNat)
    (h7 : p.cc.toNat < ((Lcd.lcdc_change p.toCore data p.cc).evAt 7).toNat) :
    Base (Ppu.write p 0xFF40 data).toCore ∧ (Ppu.write p 0xFF40 data).lcdc = data ∧
    (p.evAt 5 = DISABLED → p.stat_reg &&& 0x08 = 0 → Quiet (Ppu.write p 0xFF40 data).toCore) := by
  have on := lcd_on_base p.toCore data hc hl hd h5 h7
  dsimp only at on
  obtain ⟨ob, olc, _, oq⟩ := on
  have wv : view (Lcd.write_lcdc p.toCore data p.cc) = view (Lcd.lcdc_change p.toCore data p.cc) := by
    have r := rising_bits p.io_lcdc data hio hd
    have ne : ¬ (p.io_lcdc == data) = true := by
      intro k
      have e : p.io_lcdc = data := eq_of_beq k
      rw [← e] at hd; exact hd hio
    have h2 : (data &&& 0x80 != 0) = true := bne_iff_ne.mpr hd
    unfold Lcd.write_lcdc
    rw [if_neg ne]
    dsimp only
    rw [if_pos r.1]
    simp only [h2, if_true]
    generalize Lcd.lcdc_change p.toCore data p.cc = z
    split <;> rfl
  rw [show (Ppu.write p 0xFF40 data).lcdc = (Ppu.write p 0xFF40 data).toCore.lcdc from rfl,
    write_toCore, cpu_write_lcdc]
  generalize Lcd.write_lcdc p.toCore data p.cc = w at wv ⊢
  generalize Lcd.lcdc_change p.toCore data p.cc = z at ob olc oq wv
  have zb : view (Ppu.refresh_ev_next z) = view z := rfl
  have wb := base_of_view ob (wv.trans zb.symm)
  refine ⟨wb, (Same.of_view wv).lcdc.trans olc, fun d5 st => ?_⟩
  have q := oq d5 st
  exact ⟨(evAt_of_view wv 5).trans q.1, (evAt_of_view wv 7).trans q.2⟩

/-! ## What is left of `GoodDot` -/

/-- A prediction made with budget `-cycles > 0` lies after `t` when `now` is less than a dot
behind `t` and the states' own count is not 0: what `GoodDot` needs of the renderer (that
`Render.update p t` leaves `cycles < 0` and `t < now + S`) and of the predictor (a count ≠ 0). -/
theorem predicted_after (q : Core) (x : UInt32) (t : UInt64)
    (hnow : t.toNat < (Predict.predicted_next_xpos_time q x).1.now.toNat + S q)
    (hmax : (Predict.predicted_next_xpos_time q x).1.now.toNat < 4611686018427387904)
    (hcnt : (Predict.from_state q x.toInt32 (Int64.neg q.cycles).toUInt64.toUInt32).2 ≠ 0) :
    t.toNat < (Predict.predicted_next_xpos_time q x).2.toNat := by
  have hds : (Predict.predicted_next_xpos_time q x).1.ds = q.ds :=
    (congrArg View.ds (predict_view q x) : _)
  have e : (Predict.predicted_next_xpos_time q x).2
      = (Predict.predicted_next_xpos_time q x).1.now +
        Render.shl_ds (Predict.predicted_next_xpos_time q x).1
          (Predict.from_state q x.toInt32 (Int64.neg q.cycles).toUInt64.toUInt32).2.toUInt64 := by
    unfold Predict.predicted_next_xpos_time; exact rfl
  have hS : S (Predict.predicted_next_xpos_time q x).1 = S q := by unfold S; rw [hds]
  generalize (Predict.from_state q x.toInt32 (Int64.neg q.cycles).toUInt64.toUInt32).2 = n at e hcnt
  generalize (Predict.predicted_next_xpos_time q x).2 = w at e ⊢
  generalize (Predict.predicted_next_xpos_time q x).1 = a at e hnow hmax hS
  have hn : n.toUInt64.toNat = n.toNat := UInt32.toNat_toUInt64 _
  have hn0 : n.toNat ≠ 0 := fun k => hcnt (UInt32.toNat_inj.mp (by rw [k]; rfl))
  have hnlt := UInt32.toNat_lt n
  rw [e, UInt64.toNat_add, shl_toNat a n.toUInt64 (by rw [hn]; omega), hn, hS]
  rcases S_cases q with s | s <;> rw [s] at hnow ⊢ <;> omega

end Ratboy.Ppu.FrameLaw
