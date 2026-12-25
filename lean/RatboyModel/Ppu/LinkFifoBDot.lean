/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
-- The pipeline is ported from SameBoy Core/display.c (MIT, Copyright (c) 2015-2024 Lior Halphon).
import RatboyModel.Ppu.LinkFifoA
import RatboyModel.Ppu.LinkFifoB
/-! The formal link of the pipeline's upper layer, the functions that draw: a dot of mode 3, a dot
of a line, and `fifo::run`. The model equals `crates/ppu/specs/PpuFifoB.antt`. -/

namespace Ratboy.Ppu.LinkFifoB

open Ratboy.Ppu Ratboy.Ppu.PortLink Ratboy.Ppu.Fifo
open RatboyModel RatboyModel.Prelude RatboyModel.Spec

/-- The core as the specification sees it. -/
private abbrev co (p : Ppu) : PpuState.PpuCore := absCore p.toCore

/-- The model's pipeline and picture as the specification's pair. -/
def absDrawn (r : Fifo × Video) : PpuFifoB.PpuDrawn :=
  { fifo := absFifo r.1, video := absVideo r.2 }

private theorem dr_fifo (r : Fifo × Video) : (absDrawn r).fifo = absFifo r.1 := rfl
private theorem dr_video (r : Fifo × Video) : (absDrawn r).video = absVideo r.2 := rfl

private theorem lt160 (x : UInt8) : (x < 160) = (x.toNat < 160) := by
  rw [UInt8.lt_iff_toNat_lt]; rfl

private theorem add1 (x : UInt8) (h : x.toNat < 160) : (x + 1).toNat = x.toNat + 1 := by
  rw [UInt8.toNat_add]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_right h 1) (by decide))

/-! ## The end of a line -/

private theorem abort_fill_link (line : UInt8) (white : UInt16) :
    ∀ (fuel : Nat) (f : Fifo) (v : Video), 160 - f.lcd_x.toNat ≤ fuel →
      absDrawn (Mode3.abort_fill line white fuel f v)
        = { fifo := { absFifo f with lcd_x := f.lcd_x.toNat + (160 - f.lcd_x.toNat) },
            video := PpuFifoB.blank (160 - f.lcd_x.toNat) f.lcd_x.toNat line.toNat white.toNat
                      (absVideo v) } := by
  intro fuel
  induction fuel with
  | zero =>
    intro f v h
    have e : 160 - f.lcd_x.toNat = 0 := Nat.le_zero.mp h
    rw [e]; rfl
  | succ fuel ih =>
    intro f v h
    unfold Mode3.abort_fill
    by_cases c : f.lcd_x < 160
    · have c' : f.lcd_x.toNat < 160 := (lt160 _).mp c
      have e1 := add1 _ c'
      have e : 160 - f.lcd_x.toNat = (160 - (f.lcd_x.toNat + 1)) + 1 := by omega
      rw [if_pos c]
      dsimp only
      rw [ih _ _ (by show 160 - (f.lcd_x + 1).toNat ≤ fuel; omega), video_put_link]
      show ({ fifo := { absFifo f with lcd_x := (f.lcd_x + 1).toNat + (160 - (f.lcd_x + 1).toNat) },
              video := PpuFifoB.blank (160 - (f.lcd_x + 1).toNat) (f.lcd_x + 1).toNat line.toNat
                white.toNat (PpuVideo.video_put (absVideo v) f.lcd_x.toNat line.toNat white.toNat) }
            : PpuFifoB.PpuDrawn) = _
      rw [e1, e]
      have s : f.lcd_x.toNat + 1 + (160 - (f.lcd_x.toNat + 1))
          = f.lcd_x.toNat + (160 - (f.lcd_x.toNat + 1) + 1) := by omega
      rw [s]; rfl
    · rw [if_neg c]
      have e : 160 - f.lcd_x.toNat = 0 := by
        rw [lt160] at c; omega
      rw [e]; rfl

theorem abort_line_link (p : Ppu) (f : Fifo) (line : UInt8) (v : Video) :
    absDrawn (Mode3.abort_line p f line v)
      = PpuFifoB.abort_line (co p) (absFifo f) line.toNat (absVideo v) := by
  have w : (if p.cgb then (0x7FFF : UInt16) else 0).toNat = PpuFifoB.abort_white (co p) := by
    show _ = (match p.cgb with | true => 32767 | false => 0)
    cases p.cgb <;> rfl
  have h := abort_fill_link line (if p.cgb then (0x7FFF : UInt16) else 0) 160 f v
    (Nat.sub_le _ _)
  unfold Mode3.abort_line
  dsimp only
  generalize Mode3.abort_fill line (if p.cgb then (0x7FFF : UInt16) else 0) 160 f v = r at h ⊢
  have h1 := congrArg PpuFifoB.PpuDrawn.fifo h
  have h2 := congrArg PpuFifoB.PpuDrawn.video h
  simp only [dr_fifo, dr_video] at h1 h2
  rw [w] at h2
  have e : ∀ (g : Fifo) (y : Video),
      absDrawn (Mode3.stop p { g with position_in_line := 0xF0,
                                      line_has_fractional_scrolling := false,
                                      wx_triggered := false }, y)
        = { fifo := PpuFifoA.stop ({ (absFifo g) with position_in_line := 240, line_has_fractional_scrolling := false, wx_triggered := false }), video := absVideo y } :=
    fun _ _ => rfl
  rw [e, h1, h2]; rfl

private theorem end_fill_link (p : Ppu) :
    ∀ (fuel : Nat) (f : Fifo) (v : Video), 160 - f.lcd_x.toNat ≤ fuel →
      absDrawn (Mode3.end_fill p f.line.toUInt32 fuel f v)
        = PpuFifoB.fill (160 - f.lcd_x.toNat) (co p)
            { fifo := absFifo f, video := absVideo v } := by
  intro fuel
  induction fuel with
  | zero =>
    intro f v h
    have e : 160 - f.lcd_x.toNat = 0 := Nat.le_zero.mp h
    rw [e]; rfl
  | succ fuel ih =>
    intro f v h
    unfold Mode3.end_fill
    by_cases c : f.lcd_x < 160
    · have c' : f.lcd_x.toNat < 160 := (lt160 _).mp c
      have e1 := add1 _ c'
      have e : 160 - f.lcd_x.toNat = (160 - (f.lcd_x.toNat + 1)) + 1 := by omega
      rw [if_pos c]
      dsimp only
      have col : (if (f.lcd_x == 0) = true then Pixel.bg_color0 p f else f.last_color).toNat
          = PpuFifoB.fill_color (co p) (absFifo f) := by
        show _ = (match Nat.beq f.lcd_x.toNat 0 with
          | true => PpuFifoA.bg_color0 (co p) (absFifo f)
          | false => f.last_color.toNat)
        have b : (f.lcd_x == 0) = Nat.beq f.lcd_x.toNat 0 := beq8 f.lcd_x 0
        rw [← b, ← LinkFifoA.bg_color0_link]
        cases f.lcd_x == 0 <;> rfl
      generalize (if (f.lcd_x == 0) = true then Pixel.bg_color0 p f else f.last_color) = color
        at col ⊢
      have step := ih { f with last_color := color, lcd_x := f.lcd_x + 1 }
        (v.put f.lcd_x.toUInt32 f.line.toUInt32 color)
        (by show 160 - (f.lcd_x + 1).toNat ≤ fuel; omega)
      refine step.trans ?_
      rw [video_put_link]
      show PpuFifoB.fill (160 - (f.lcd_x + 1).toNat) (co p)
          { fifo := { absFifo f with last_color := color.toNat, lcd_x := (f.lcd_x + 1).toNat },
            video := PpuVideo.video_put (absVideo v) f.lcd_x.toNat f.line.toNat color.toNat } = _
      rw [e1, e, col]; rfl
    · rw [if_neg c]
      have e : 160 - f.lcd_x.toNat = 0 := by
        rw [lt160] at c; omega
      rw [e]; rfl

theorem end_link (p : Ppu) (f : Fifo) (v : Video) :
    absDrawn (Mode3.«end» p f v) = PpuFifoB.«end» (co p) (absFifo f) (absVideo v) := by
  unfold Mode3.«end»
  dsimp only
  generalize hg : (if (f.fetcher_state == Fetch.HIGH_T1 || f.fetcher_state == Fetch.HIGH_T2) = true
    then _ else _ : Fifo) = g
  have es : PpuFifoB.end_start (absFifo f) = absFifo g ∧ g.lcd_x = f.lcd_x := by
    subst hg
    have b4 : (f.fetcher_state == Fetch.HIGH_T1) = Nat.beq f.fetcher_state.toNat 4 :=
      beq8 f.fetcher_state 4
    have b5 : (f.fetcher_state == Fetch.HIGH_T2) = Nat.beq f.fetcher_state.toNat 5 :=
      beq8 f.fetcher_state 5
    have u : PpuFifoB.end_start (absFifo f)
        = (let g := { absFifo f with m3_end := f.dot.toNat, position_in_line := 240,
                                     line_has_fractional_scrolling := false }
           match Nat.beq f.fetcher_state.toNat 4 || Nat.beq f.fetcher_state.toNat 5 with
           | true => { g with cur_data := g.cur_data.set 1 (PpuPalette.«at» g.cur_data 0) }
           | false => g) := rfl
    rw [u, ← b4, ← b5]
    cases (f.fetcher_state == Fetch.HIGH_T1 || f.fetcher_state == Fetch.HIGH_T2)
    · exact ⟨rfl, rfl⟩
    · refine ⟨?_, rfl⟩
      show ({ absFifo f with m3_end := f.dot.toNat, position_in_line := 240,
                             line_has_fractional_scrolling := false,
                             cur_data := (PortLink.bytes f.cur_data).set 1
                               (PpuPalette.«at» (PortLink.bytes f.cur_data) 0) } : PpuState.PpuFifo)
        = { absFifo f with m3_end := f.dot.toNat, position_in_line := 240,
                           line_has_fractional_scrolling := false,
                           cur_data := PortLink.bytes (f.cur_data.set! 1 (f.cur_data.get! 0)) }
      rw [at_bytes, bytes_set]
  have u : PpuFifoB.«end» (co p) (absFifo f) (absVideo v)
      = PpuFifoB.end_filled (co p) (PpuFifoB.fill (160 - f.lcd_x.toNat) (co p)
          { fifo := PpuFifoB.end_start (absFifo f), video := absVideo v }) := rfl
  rw [u, es.1, ← es.2, ← end_fill_link p 160 g v (Nat.sub_le _ _)]
  generalize Mode3.end_fill p g.line.toUInt32 160 g v = r
  show _ = ({ fifo := PpuFifoA.stop (PpuFifoB.end_latch (co p) (absFifo r.1)),
              video := absVideo r.2 } : PpuFifoB.PpuDrawn)
  have latch : PpuFifoB.end_latch (co p) (absFifo r.1)
      = (let h := { absFifo r.1 with wx_triggered := false }
         match !p.cgb && r.1.wy_triggered && Nat.beq r.1.wx.toNat 166 with
         | true => { h with wx_triggered := PpuFifoA.set_in r.1.lcdc.toNat 32, win_pending := 2 }
         | false => h) := rfl
  have b : (r.1.wx == 166) = Nat.beq r.1.wx.toNat 166 := beq8 r.1.wx 166
  have l : ((r.1.lcdc &&& 0x20) != 0) = PpuFifoA.set_in r.1.lcdc.toNat 32 :=
    LinkFifoA.u8_set r.1.lcdc 32
  rw [latch, ← b, ← l]
  cases (!p.cgb && r.1.wy_triggered && r.1.wx == 166) <;> rfl

/-! ## A dot of mode 3 -/

theorem finish_link (p : Ppu) (f : Fifo) (v : Video) :
    absDrawn (Mode3.finish p f v) = PpuFifoB.finish (co p) (absFifo f) (absVideo v) := by
  unfold Mode3.finish
  dsimp only
  generalize hg : ({ f with object_fetch_aborted := false, during_object_fetch := false } : Fifo) = g
  have u : PpuFifoB.finish (co p) (absFifo f) (absVideo v)
      = PpuFifoB.finish_end (co p)
          { fifo := PpuFifoA.advance (co p) (PpuFifoA.render (co p) (absFifo g)),
            video := PpuFifoA.render_picture (co p) (absFifo g) (absVideo v) } := by
    subst hg; rfl
  have r := LinkFifoA.render_link p g v
  rw [u, ← r.1, ← r.2, ← LinkFifoA.advance_link]
  generalize Pixel.render p g v = q
  generalize Fetch.advance p q.1 = h
  have e : PpuFifoB.finish_end (co p) { fifo := absFifo h, video := absVideo q.2 }
      = (match Nat.beq h.position_in_line.toNat 160 with
        | true => PpuFifoB.«end» (co p) (absFifo h) (absVideo q.2)
        | false => { fifo := PpuFifoB.sleep (absFifo h) 0 1, video := absVideo q.2 }) := rfl
  have b : (h.position_in_line == 160) = Nat.beq h.position_in_line.toNat 160 :=
    beq8 h.position_in_line 160
  rw [e, ← b]
  cases h.position_in_line == 160
  · rfl
  · exact end_link _ _ _

theorem obj_wait_link (p : Ppu) (f : Fifo) :
    absFifo (Mode3.obj_wait p f) = PpuFifoB.obj_wait (co p) (absFifo f) := by
  have u : PpuFifoB.obj_wait (co p) (absFifo f)
      = (match Nat.blt f.fetcher_state.toNat 5 || Nat.beq f.bg_size.toNat 0 with
        | true => PpuFifoB.sleep (PpuFifoA.advance (co p) (absFifo f)) 2 1
        | false => PpuFifoB.sleep (PpuFifoA.advance (co p) (absFifo f)) 3 1) := rfl
  have a : decide (f.fetcher_state < Fetch.HIGH_T2) = Nat.blt f.fetcher_state.toNat 5 :=
    blt8 f.fetcher_state 5
  have b : (f.bg_size == 0) = Nat.beq f.bg_size.toNat 0 := beq8 f.bg_size 0
  rw [u, ← a, ← b, ← LinkFifoA.advance_link]
  unfold Mode3.obj_wait
  by_cases c : f.fetcher_state < Fetch.HIGH_T2
  · rw [decide_eq_true c, Bool.true_or, if_pos rfl]; rfl
  · rw [decide_eq_false c, Bool.false_or]
    cases h : f.bg_size == 0
    · rw [if_neg Bool.false_ne_true]; rfl
    · rw [if_pos rfl]; rfl

theorem obj_check_link (p : Ppu) (f : Fifo) (v : Video) :
    absDrawn (Mode3.obj_check p f v) = PpuFifoB.obj_check (co p) (absFifo f) (absVideo v) := by
  have u : PpuFifoB.obj_check (co p) (absFifo f) (absVideo v)
      = (match PpuFifoB.object_due (co p) (absFifo f) with
        | true => { fifo := PpuFifoB.obj_wait (co p) (absFifo f), video := absVideo v }
        | false => PpuFifoB.finish (co p) (absFifo f) (absVideo v)) := rfl
  rw [u, ← object_due_link, ← obj_wait_link]
  unfold Mode3.obj_check
  cases Mode3.object_due p f
  · exact finish_link _ _ _
  · rfl

private theorem drop_link (x : UInt8) : ∀ (fuel : Nat) (f : Fifo), f.n_vis.toNat ≤ fuel →
    absFifo (Mode3.drop_objects x fuel f) = PpuFifoB.drop_objects (absFifo f) x.toNat := by
  have u : ∀ g : Fifo, PpuFifoB.drop_objects (absFifo g) x.toNat
      = { absFifo g with
            n_vis := PpuFifoB.drop_to g.n_vis.toNat x.toNat (PortLink.bytes g.vis_x) } :=
    fun _ => rfl
  intro fuel
  induction fuel with
  | zero =>
    intro f h
    have e : f.n_vis.toNat = 0 := Nat.le_zero.mp h
    rw [u, e]
    show absFifo f = { absFifo f with n_vis := 0 }
    rw [← e]; rfl
  | succ fuel ih =>
    intro f h
    unfold Mode3.drop_objects
    have b : (f.n_vis != 0) = !(Nat.beq f.n_vis.toNat 0) := by rw [bne, beq8]; rfl
    cases hn : f.n_vis.toNat with
    | zero =>
      rw [if_neg (by rw [b, hn]; simp [Nat.beq]), u, hn]
      show absFifo f = { absFifo f with n_vis := 0 }
      rw [← hn]; rfl
    | succ k =>
      have e : (f.n_vis - 1).toNat = k := by
        rw [UInt8.toNat_sub_of_le, hn]
        · rfl
        rw [UInt8.le_iff_toNat_le, hn]; exact Nat.succ_le_succ (Nat.zero_le _)
      have lt : decide (f.vis_x.get! k < x)
          = Nat.blt (PpuPalette.«at» (PortLink.bytes f.vis_x) k) x.toNat := by
        rw [at_bytes]; exact blt8 _ _
      have d : PpuFifoB.drop_to (k + 1) x.toNat (PortLink.bytes f.vis_x)
          = (match Nat.blt (PpuPalette.«at» (PortLink.bytes f.vis_x) k) x.toNat with
            | true => PpuFifoB.drop_to k x.toNat (PortLink.bytes f.vis_x)
            | false => k + 1) := rfl
      rw [u, hn, d, ← lt, e]
      have t : (f.n_vis != 0) = true := by rw [b, hn]; rfl
      rw [t, Bool.true_and]
      by_cases c : f.vis_x.get! k < x
      · rw [if_pos (decide_eq_true c), decide_eq_true c,
          ih { f with n_vis := f.n_vis - 1 } (by show (f.n_vis - 1).toNat ≤ fuel; omega), u]
        show ({ absFifo f with n_vis := PpuFifoB.drop_to (f.n_vis - 1).toNat x.toNat
                                          (PortLink.bytes f.vis_x) } : PpuState.PpuFifo) = _
        rw [e]
      · rw [if_neg (by rw [decide_eq_false c]; decide), decide_eq_false c]
        show absFifo f = { absFifo f with n_vis := k + 1 }
        rw [← hn]; rfl

theorem after_window_link (p : Ppu) (f : Fifo) (v : Video) :
    absDrawn (Mode3.after_window p f v)
      = PpuFifoB.after_window (co p) (absFifo f) (absVideo v) := by
  unfold Mode3.after_window
  dsimp only
  generalize hg : (if (f.wx == f.position_in_line + 7 && f.wx_triggered
      && !f.window_is_being_fetched && f.fetcher_state == Fetch.GET_TILE_T1
      && f.bg_size == 8) = true then { f with insert_bg_pixel := true } else f) = g
  have mark : PpuFifoB.insert_mark (absFifo f) = absFifo g := by
    subst hg
    have a : (f.wx == f.position_in_line + 7)
        = Nat.beq f.wx.toNat ((f.position_in_line.toNat + 7) % 256) := by
      rw [beq8, UInt8.toNat_add]; rfl
    have b : (f.fetcher_state == Fetch.GET_TILE_T1) = Nat.beq f.fetcher_state.toNat 0 :=
      beq8 f.fetcher_state 0
    have c : (f.bg_size == 8) = Nat.beq f.bg_size.toNat 8 := beq8 f.bg_size 8
    have u : PpuFifoB.insert_mark (absFifo f)
        = (match Nat.beq f.wx.toNat ((f.position_in_line.toNat + 7) % 256) && f.wx_triggered
              && !f.window_is_being_fetched && Nat.beq f.fetcher_state.toNat 0
              && Nat.beq f.bg_size.toNat 8 with
          | true => { absFifo f with insert_bg_pixel := true }
          | false => absFifo f) := rfl
    rw [u, ← a, ← b, ← c]
    cases (f.wx == f.position_in_line + 7 && f.wx_triggered && !f.window_is_being_fetched
      && f.fetcher_state == Fetch.GET_TILE_T1 && f.bg_size == 8) <;> rfl
  have u : PpuFifoB.after_window (co p) (absFifo f) (absVideo v)
      = PpuFifoB.obj_check (co p)
          { PpuFifoB.drop_objects (PpuFifoB.insert_mark (absFifo f))
              (PpuFifoB.x_match (PpuFifoB.insert_mark (absFifo f))) with
            during_object_fetch := true }
          (absVideo v) := rfl
  rw [u, mark, ← x_match_link p, ← drop_link (Mode3.x_match p g) g.n_vis.toNat g (Nat.le_refl _)]
  exact obj_check_link _ _ _

private theorem add_wy (x : UInt8) : (x + 1).toNat = (x.toNat + 1) % 256 := UInt8.toNat_add x 1

theorem top_link (p : Ppu) (f : Fifo) (v : Video) :
    absDrawn (Mode3.top p f v) = PpuFifoB.top (co p) (absFifo f) (absVideo v) := by
  have line : ∀ g : Fifo, absFifo { g with window_y := g.window_y + 1, window_tile_x := 0 }
      = PpuFifoB.window_line (absFifo g) := by
    intro g
    show ({ absFifo g with window_y := (g.window_y + 1).toNat, window_tile_x := 0 }
        : PpuState.PpuFifo)
      = { absFifo g with window_y := (g.window_y.toNat + 1) % 256, window_tile_x := 0 }
    rw [add_wy]
  have u : PpuFifoB.top (co p) (absFifo f) (absVideo v)
      = (match f.wy_just_checked with
        | true => PpuFifoB.after_window (co p) { absFifo f with wy_just_checked := false }
                    (absVideo v)
        | false => (match f.win_start_req with
          | true => PpuFifoB.after_window (co p) (PpuFifoB.top_request (absFifo f)) (absVideo v)
          | false => (match !f.wx_triggered && f.wy_triggered
                && PpuFifoA.set_in f.lcdc.toNat 32 with
            | true => PpuFifoB.top_window (co p) (absFifo f) (absVideo v)
            | false => PpuFifoB.after_window (co p) (absFifo f) (absVideo v)))) := rfl
  have l : ∀ x : UInt8, ((x &&& 0x20) != 0) = PpuFifoA.set_in x.toNat 32 :=
    fun x => LinkFifoA.u8_set x 32
  rw [u, ← l]
  unfold Mode3.top
  cases h1 : f.wy_just_checked
  · simp only [Bool.false_eq_true, if_false]
    cases h2 : f.win_start_req
    · simp only [Bool.false_eq_true, if_false]
      cases h3 : (!f.wx_triggered && f.wy_triggered && (f.lcdc &&& 0x20) != 0)
      · simp only [Bool.false_eq_true, if_false]
        exact after_window_link _ _ _
      · simp only [if_true]
        have w := window_should_start_link p f
        have uw : PpuFifoB.top_window (co p) (absFifo f) (absVideo v)
            = (match PpuFifoB.window_should_start_result (co p) (absFifo f) with
              | true => PpuFifoB.top_started (co p)
                  (PpuFifoA.bg_clear (PpuFifoB.window_line
                    (PpuFifoB.window_should_start (co p) (absFifo f)))) (absVideo v)
              | false => PpuFifoB.after_window (co p)
                  (PpuFifoB.top_missed (co p)
                    (PpuFifoB.window_should_start (co p) (absFifo f))) (absVideo v)) := rfl
        rw [uw, ← w.1, ← w.2]
        generalize Mode3.window_should_start p f = r
        obtain ⟨g, res⟩ := r
        dsimp only
        cases res
        · simp only [Bool.false_eq_true, if_false]
          have um : PpuFifoB.top_missed (co p) (absFifo g)
              = (match !p.cgb && Nat.beq g.wx.toNat 166
                    && Nat.beq g.wx.toNat ((g.position_in_line.toNat + 7) % 256) with
                | true => { absFifo g with window_y := (g.window_y.toNat + 1) % 256 }
                | false => absFifo g) := rfl
          have a : (g.wx == 166) = Nat.beq g.wx.toNat 166 := beq8 g.wx 166
          have b : (g.wx == g.position_in_line + 7)
              = Nat.beq g.wx.toNat ((g.position_in_line.toNat + 7) % 256) := by
            rw [beq8, UInt8.toNat_add]; rfl
          rw [um, ← a, ← b]
          cases (!p.cgb && g.wx == 166 && g.wx == g.position_in_line + 7)
          · simp only [Bool.false_eq_true, if_false]
            exact after_window_link _ _ _
          · simp only [if_true]
            rw [← add_wy]
            exact after_window_link _ _ _
        · simp only [if_true]
          rw [← line, ← LinkFifoA.bg_clear_link p]
          generalize Pixel.bg_clear p { g with window_y := g.window_y + 1, window_tile_x := 0 } = h
          have us : PpuFifoB.top_started (co p) (absFifo h) (absVideo v)
              = (match Nat.beq h.wx.toNat 0 && !(Nat.beq (Nat.land h.scx.toNat 7) 0) && !p.cgb with
                | true => { fifo := PpuFifoB.sleep (absFifo h) 1 1, video := absVideo v }
                | false => PpuFifoB.after_window (co p) (PpuFifoB.window_tail (absFifo h))
                    (absVideo v)) := rfl
          have a : (h.wx == 0) = Nat.beq h.wx.toNat 0 := beq8 h.wx 0
          have b : ((h.scx &&& 7) != 0) = !(Nat.beq (Nat.land h.scx.toNat 7) 0) := bit8 h.scx 7
          rw [us, ← a, ← b]
          cases (h.wx == 0 && (h.scx &&& 7) != 0 && !p.cgb)
          · simp only [Bool.false_eq_true, if_false]
            exact after_window_link _ _ _
          · rfl
    · simp only [if_true]
      have ur : PpuFifoB.top_request (absFifo f)
          = (let g := absFifo { f with win_start_req := false }
             match !f.wx_triggered && PpuFifoA.set_in f.lcdc.toNat 32 with
             | true => PpuFifoB.window_tail (PpuFifoA.bg_clear (PpuFifoB.window_line g))
             | false => g) := rfl
      rw [ur, ← l]
      cases hc : (!f.wx_triggered && (f.lcdc &&& 0x20) != 0)
      · simp only [Bool.false_eq_true, if_false]
        refine (after_window_link _ _ _).trans ?_
        rw [h1]
      · simp only [if_true]
        refine (after_window_link _ _ _).trans ?_
        show _ = PpuFifoB.after_window (co p) (PpuFifoB.window_tail (PpuFifoA.bg_clear
          (PpuFifoB.window_line (absFifo { f with win_start_req := false })))) (absVideo v)
        rw [← line, h1]; rfl
  · simp only [if_true]
    exact after_window_link _ _ _

private def start_fifos (p : Ppu) (f : Fifo) : Fifo :=
  let g : Fifo := { f with disable_window_pixel_insertion_glitch := false }
  let h := Pixel.push_bg_row p (Pixel.ob_clear p (Pixel.bg_clear p g)) 0 0 0 false false
  { h with lcd_x := 0, fetcher_state := Fetch.GET_TILE_T1 }

private def start_first (f : Fifo) : Fifo :=
  let g : Fifo := if f.first_line then { f with wx_triggered := false } else f
  { g with win_start_req := false }

private def start_pending (f : Fifo) : Fifo :=
  if f.win_pending != 0 then
    let on := (f.lcdc &&& 0x20) != 0
    let g : Fifo := { f with win_pending := 0, wx_triggered := on }
    if on then { g with window_y := g.window_y + 1, window_tile_x := 1 } else g
  else f

theorem start_link (p : Ppu) (f : Fifo) (v : Video) :
    absDrawn (Mode3.start p f v) = PpuFifoB.start (co p) (absFifo f) (absVideo v) := by
  have mdl : Mode3.start p f v
      = Mode3.top p { start_pending (start_first (start_fifos p f)) with m3 := true } v := rfl
  have a : PpuFifoB.start_fifos (absFifo f) = absFifo (start_fifos p f) := by
    have u : PpuFifoB.start_fifos (absFifo f)
        = { PpuFifoA.push_bg_row (PpuFifoA.ob_clear (PpuFifoA.bg_clear
              (absFifo { f with disable_window_pixel_insertion_glitch := false }))) 0 0 0 false false
            with lcd_x := 0, fetcher_state := 0 } := rfl
    have q : ∀ g : Fifo, PpuFifoA.push_bg_row (absFifo g) 0 0 0 false false
        = absFifo (Pixel.push_bg_row p g 0 0 0 false false) :=
      fun g => (LinkFifoA.push_bg_row_link p g 0 0 0 false false).symm
    rw [u, ← LinkFifoA.bg_clear_link p, ← LinkFifoA.ob_clear_link p, q]
    unfold start_fifos
    dsimp only
    generalize Pixel.push_bg_row p (Pixel.ob_clear p (Pixel.bg_clear p
      { f with disable_window_pixel_insertion_glitch := false })) 0 0 0 false false = h
    rfl
  have b : ∀ g : Fifo, PpuFifoB.start_first (absFifo g) = absFifo (start_first g) := by
    intro g
    have u : PpuFifoB.start_first (absFifo g)
        = { (match g.first_line with
              | true => { absFifo g with wx_triggered := false }
              | false => absFifo g) with win_start_req := false } := rfl
    have e : ∀ c : Bool, (match c with
          | true => { absFifo g with wx_triggered := false }
          | false => absFifo g)
        = absFifo (if c = true then { g with wx_triggered := false } else g) := by
      intro c; cases c <;> rfl
    rw [u, e]
    rfl
  have c : ∀ h : Fifo, PpuFifoB.start_pending (absFifo h) = absFifo (start_pending h) := by
    intro h
    have w : (h.win_pending != 0) = !(Nat.beq h.win_pending.toNat 0) := by rw [bne, beq8]; rfl
    have l : ((h.lcdc &&& 0x20) != 0) = PpuFifoA.set_in h.lcdc.toNat 32 :=
      LinkFifoA.u8_set h.lcdc 32
    have u : PpuFifoB.start_pending (absFifo h)
        = (match !(Nat.beq h.win_pending.toNat 0) with
          | true => (match PpuFifoA.set_in h.lcdc.toNat 32 with
            | true => { absFifo h with
                win_pending := 0, wx_triggered := PpuFifoA.set_in h.lcdc.toNat 32,
                window_y := (h.window_y.toNat + 1) % 256, window_tile_x := 1 }
            | false => { absFifo h with
                win_pending := 0, wx_triggered := PpuFifoA.set_in h.lcdc.toNat 32 })
          | false => absFifo h) := rfl
    rw [u, ← w, ← l, ← add_wy]
    unfold start_pending
    cases (h.win_pending != 0)
    · rfl
    · simp only [if_true]
      cases ((h.lcdc &&& 0x20) != 0) <;> rfl
  have u : PpuFifoB.start (co p) (absFifo f) (absVideo v)
      = PpuFifoB.top (co p)
          { PpuFifoB.start_pending (PpuFifoB.start_first (PpuFifoB.start_fifos (absFifo f)))
            with m3 := true } (absVideo v) := rfl
  rw [mdl, u, a, b, c]
  exact top_link _ _ _

/-! ## The object fetch -/

private theorem last (f : Fifo) : (f.n_vis - 1).toNat = (f.n_vis.toNat + 255) % 256 := by
  have := f.n_vis.toNat_lt
  rw [UInt8.toNat_sub, show (1 : UInt8).toNat = 1 from rfl]
  omega

theorem obj_a_link (p : Ppu) (f : Fifo) (v : Video) :
    absDrawn (Mode3.obj_a p f v) = PpuFifoB.obj_a (co p) (absFifo f) (absVideo v) := by
  have u : PpuFifoB.obj_a (co p) (absFifo f) (absVideo v)
      = (match f.object_fetch_aborted with
        | true => PpuFifoB.finish (co p) (absFifo f) (absVideo v)
        | false => { fifo := PpuFifoB.sleep (PpuFifoB.obj_read (co p)
                        (PpuFifoA.advance (co p) (absFifo f))) 4 2,
                     video := absVideo v }) := rfl
  rw [u, ← LinkFifoA.advance_link]
  unfold Mode3.obj_a
  cases f.object_fetch_aborted
  rotate_left
  · exact finish_link _ _ _
  simp only [Bool.false_eq_true, if_false]
  generalize Fetch.advance p f = g
  have rd : ∀ i : Nat, PpuFifoB.obj_index (absFifo g) = i →
      PpuFifoB.obj_read (co p) (absFifo g)
        = absFifo { g with
            obj_tile := Mode3.obj_oam p g (i * 4 + 2),
            obj_flags := Mode3.obj_oam p { g with obj_tile := Mode3.obj_oam p g (i * 4 + 2) }
              (i * 4 + 3) } := by
    intro i hi
    have ur : PpuFifoB.obj_read (co p) (absFifo g)
        = (let h := { absFifo g with
                obj_tile := PpuFifoB.obj_oam (co p) (absFifo g)
                  (PpuFifoB.obj_index (absFifo g) * 4 + 2) }
           { h with obj_flags := (PpuFifoB.obj_oam (co p) h
               (PpuFifoB.obj_index (absFifo g) * 4 + 3)) }) := rfl
    rw [ur, hi, ← obj_oam_link]
    dsimp only
    generalize Mode3.obj_oam p g (i * 4 + 2) = t
    have e : ({ absFifo g with obj_tile := t.toNat } : PpuState.PpuFifo)
        = absFifo { g with obj_tile := t } := rfl
    rw [e, ← obj_oam_link]
    rfl
  have ix : PpuFifoB.obj_index (absFifo g) = (g.vis_idx.get! (g.n_vis - 1).toNat).toNat := by
    show PpuPalette.«at» (PortLink.bytes g.vis_idx) ((g.n_vis.toNat + 255) % 256) = _
    rw [at_bytes, last]
  rw [rd _ ix]
  rfl

private theorem row_addr (p : Ppu) (f : Fifo) :
    PpuFifoB.obj_row_addr (co p) (absFifo f)
      = (Fetch.object_line_address p f (f.vis_y.get! (f.n_vis - 1).toNat)
          f.obj_tile f.obj_flags).toNat := by
  show PpuFifoA.object_line_address (co p) (absFifo f)
      (PpuPalette.«at» (PortLink.bytes f.vis_y) ((f.n_vis.toNat + 255) % 256))
      f.obj_tile.toNat f.obj_flags.toNat = _
  rw [at_bytes, ← last, ← LinkFifoA.object_line_address_link]

private theorem obj_b_key (p : Ppu) (f : Fifo) (v : Video) (a : UInt16)
    (ha : a = Fetch.object_line_address p f (f.vis_y.get! (f.n_vis - 1).toNat)
      f.obj_tile f.obj_flags) :
    PpuFifoB.obj_low (co p) (absFifo f)
      = absFifo { f with obj_addr := a, obj_data := f.obj_data.set! 0 (Fetch.vram_byte p a) } := by
  have ul : PpuFifoB.obj_low (co p) (absFifo f)
      = { absFifo f with
            obj_addr := PpuFifoB.obj_row_addr (co p) (absFifo f),
            obj_data := (PortLink.bytes f.obj_data).set 0
              (PpuFifoA.vram_read (co p) (PpuFifoB.obj_row_addr (co p) (absFifo f))) } := rfl
  rw [ul, row_addr, ← ha, ← LinkFifoA.vram_byte_link, ← bytes_set]
  rfl

theorem obj_b_link (p : Ppu) (f : Fifo) (v : Video) :
    absDrawn (Mode3.obj_b p f v) = PpuFifoB.obj_b (co p) (absFifo f) (absVideo v) := by
  have u : PpuFifoB.obj_b (co p) (absFifo f) (absVideo v)
      = (match f.object_fetch_aborted with
        | true => PpuFifoB.finish (co p) (absFifo f) (absVideo v)
        | false => { fifo := PpuFifoB.sleep (PpuFifoB.obj_low (co p) (absFifo f)) 5 2,
                     video := absVideo v }) := rfl
  have key : ∀ (c : Bool) (g : Fifo), PpuFifoB.obj_low (co p) (absFifo f) = absFifo g →
      absDrawn (if c = true then Mode3.finish p f v else (Mode3.sleep p g Mode3.S_OBJ_C 2, v))
        = (match c with
          | true => PpuFifoB.finish (co p) (absFifo f) (absVideo v)
          | false => { fifo := PpuFifoB.sleep (PpuFifoB.obj_low (co p) (absFifo f)) 5 2,
                       video := absVideo v }) := by
    intro c g h
    cases c
    · rw [h]; rfl
    · exact finish_link _ _ _
  rw [u]
  exact key _ _ (obj_b_key p f v _ rfl)

theorem obj_c_link (p : Ppu) (f : Fifo) (v : Video) :
    absDrawn (Mode3.obj_c p f v) = PpuFifoB.obj_c (co p) (absFifo f) (absVideo v) := by
  have u : PpuFifoB.obj_c (co p) (absFifo f) (absVideo v)
      = (match f.object_fetch_aborted with
        | true => PpuFifoB.finish (co p) (absFifo f) (absVideo v)
        | false => { fifo := PpuFifoB.sleep (PpuFifoB.obj_high (co p)
                        (absFifo { f with during_object_fetch := false })) 6 1,
                     video := absVideo v }) := rfl
  rw [u]
  unfold Mode3.obj_c
  cases f.object_fetch_aborted
  rotate_left
  · exact finish_link _ _ _
  simp only [Bool.false_eq_true, if_false]
  have high : ∀ g : Fifo, PpuFifoB.obj_high (co p) (absFifo g)
      = absFifo { g with
          obj_addr := Fetch.object_line_address p g (g.vis_y.get! (g.n_vis - 1).toNat)
            g.obj_tile g.obj_flags,
          obj_data := g.obj_data.set! 1 (Fetch.vram_byte p (Fetch.object_line_address p g
            (g.vis_y.get! (g.n_vis - 1).toNat) g.obj_tile g.obj_flags + 1)) } := by
    intro g
    have ul : PpuFifoB.obj_high (co p) (absFifo g)
        = { absFifo g with
              obj_addr := PpuFifoB.obj_row_addr (co p) (absFifo g),
              obj_data := (PortLink.bytes g.obj_data).set 1 (PpuFifoA.vram_read (co p)
                ((PpuFifoB.obj_row_addr (co p) (absFifo g) + 1) % 65536)) } := rfl
    rw [ul, row_addr]
    generalize Fetch.object_line_address p g (g.vis_y.get! (g.n_vis - 1).toNat)
      g.obj_tile g.obj_flags = a
    have e : (a.toNat + 1) % 65536 = (a + 1).toNat := by rw [UInt16.toNat_add]; rfl
    rw [e, ← LinkFifoA.vram_byte_link, ← bytes_set]
    rfl
  rw [high]
  rfl

theorem obj_d_link (p : Ppu) (f : Fifo) (v : Video) :
    absDrawn (Mode3.obj_d p f v) = PpuFifoB.obj_d (co p) (absFifo f) (absVideo v) := by
  unfold Mode3.obj_d
  dsimp only
  generalize hpal : (if (p.cgb && !p.cgb_dmg) = true then f.obj_flags &&& 7
    else if ((f.obj_flags &&& 0x10) != 0) = true then 1 else 0) = pal
  generalize hord : (if Mode3.priority_by_x p = true then 0
    else f.vis_idx.get! (f.n_vis - 1).toNat) = ord
  have a : PpuFifoB.obj_pal_of (co p) f.obj_flags.toNat = pal.toNat := by
    subst hpal
    have u : PpuFifoB.obj_pal_of (co p) f.obj_flags.toNat
        = (match p.cgb && !p.cgb_dmg with
          | true => Nat.land f.obj_flags.toNat 7
          | false => (match Nat.beq (Nat.land f.obj_flags.toNat 16) 0 with
            | true => 0 | false => 1)) := rfl
    have b : ((f.obj_flags &&& 0x10) != 0) = !(Nat.beq (Nat.land f.obj_flags.toNat 16) 0) :=
      bit8 f.obj_flags 16
    have m : (f.obj_flags &&& 7).toNat = Nat.land f.obj_flags.toNat 7 := and8 f.obj_flags 7
    rw [u, b, ← m]
    cases (p.cgb && !p.cgb_dmg)
    · cases Nat.beq (Nat.land f.obj_flags.toNat 16) 0 <;> rfl
    · rfl
  have b : PpuFifoB.obj_order (co p) (absFifo f) = ord.toNat := by
    subst hord
    have u : PpuFifoB.obj_order (co p) (absFifo f)
        = (match PpuFifoB.priority_by_x (co p) with
          | true => 0
          | false => PpuPalette.«at» (PortLink.bytes f.vis_idx) ((f.n_vis.toNat + 255) % 256)) := rfl
    rw [u, ← priority_by_x_link, at_bytes, ← last]
    cases Mode3.priority_by_x p <;> rfl
  have s80 : ((f.obj_flags &&& 0x80) != 0) = PpuFifoA.set_in f.obj_flags.toNat 128 :=
    LinkFifoA.u8_set f.obj_flags 128
  have s20 : ((f.obj_flags &&& 0x20) != 0) = PpuFifoA.set_in f.obj_flags.toNat 32 :=
    LinkFifoA.u8_set f.obj_flags 32
  have row : PpuFifoB.obj_row (co p) (absFifo f)
      = absFifo (Pixel.overlay_object_row p f (f.obj_data.get! 0) (f.obj_data.get! 1) pal
          ((f.obj_flags &&& 0x80) != 0) ord ((f.obj_flags &&& 0x20) != 0)) := by
    have u : PpuFifoB.obj_row (co p) (absFifo f)
        = PpuFifoA.overlay_object_row (absFifo f)
            (PpuPalette.«at» (PortLink.bytes f.obj_data) 0)
            (PpuPalette.«at» (PortLink.bytes f.obj_data) 1)
            (PpuFifoB.obj_pal_of (co p) f.obj_flags.toNat)
            (PpuFifoA.set_in f.obj_flags.toNat 128) (PpuFifoB.obj_order (co p) (absFifo f))
            (PpuFifoA.set_in f.obj_flags.toNat 32) := rfl
    rw [u, a, b, at_bytes, at_bytes, ← s80, ← s20, ← LinkFifoA.overlay_object_row_link p]
  have u : PpuFifoB.obj_d (co p) (absFifo f) (absVideo v)
      = PpuFifoB.obj_check (co p)
          (PpuFifoB.obj_done (co p) (PpuFifoB.obj_row (co p) (absFifo f))) (absVideo v) := rfl
  rw [u, row]
  generalize Pixel.overlay_object_row p f (f.obj_data.get! 0) (f.obj_data.get! 1) pal
    ((f.obj_flags &&& 0x80) != 0) ord ((f.obj_flags &&& 0x20) != 0) = g
  have ud : PpuFifoB.obj_done (co p) (absFifo g)
      = { absFifo g with
            data_for_sel_glitch := PpuFifoA.vram_read (co p) ((g.obj_addr.toNat + 1) % 65536),
            n_vis := (g.n_vis.toNat + 255) % 256 } := rfl
  have e : (g.obj_addr.toNat + 1) % 65536 = (g.obj_addr + 1).toNat := by
    rw [UInt16.toNat_add]; rfl
  rw [ud, e, ← LinkFifoA.vram_byte_link, ← last]
  exact obj_check_link _ _ _

private def tick_body (p : Ppu) (f : Fifo) (v : Video) : Fifo × Video :=
  match f.step.toNat with
  | 0 => Mode3.top p f v
  | 1 => Mode3.after_window p (Mode3.window_tail p f) v
  | 2 => if f.object_fetch_aborted then Mode3.finish p f v else (Mode3.obj_wait p f, v)
  | 3 => Mode3.obj_a p f v
  | 4 => Mode3.obj_b p f v
  | 5 => Mode3.obj_c p f v
  | _ => Mode3.obj_d p f v

private theorem tick_step_link (p : Ppu) (g : Fifo) (v : Video) :
    absDrawn (tick_body p g v) = PpuFifoB.tick_step (co p) (absFifo g) (absVideo v) := by
  have us : PpuFifoB.tick_step (co p) (absFifo g) (absVideo v)
      = (match Nat.beq g.step.toNat 0 with
        | true => PpuFifoB.top (co p) (absFifo g) (absVideo v)
        | false => (match Nat.beq g.step.toNat 1 with
          | true => PpuFifoB.after_window (co p) (PpuFifoB.window_tail (absFifo g)) (absVideo v)
          | false => (match Nat.beq g.step.toNat 2 with
            | true => PpuFifoB.tick_obj_wait (co p) (absFifo g) (absVideo v)
            | false => (match Nat.beq g.step.toNat 3 with
              | true => PpuFifoB.obj_a (co p) (absFifo g) (absVideo v)
              | false => (match Nat.beq g.step.toNat 4 with
                | true => PpuFifoB.obj_b (co p) (absFifo g) (absVideo v)
                | false => (match Nat.beq g.step.toNat 5 with
                  | true => PpuFifoB.obj_c (co p) (absFifo g) (absVideo v)
                  | false => PpuFifoB.obj_d (co p) (absFifo g) (absVideo v))))))) := rfl
  rw [us]
  have wait : absDrawn (if g.object_fetch_aborted = true then Mode3.finish p g v
        else (Mode3.obj_wait p g, v))
      = PpuFifoB.tick_obj_wait (co p) (absFifo g) (absVideo v) := by
    have uw : PpuFifoB.tick_obj_wait (co p) (absFifo g) (absVideo v)
        = (match g.object_fetch_aborted with
          | true => PpuFifoB.finish (co p) (absFifo g) (absVideo v)
          | false => { fifo := PpuFifoB.obj_wait (co p) (absFifo g),
                       video := absVideo v }) := rfl
    rw [uw, ← obj_wait_link]
    cases g.object_fetch_aborted
    · rfl
    · exact finish_link _ _ _
  unfold tick_body
  match h : g.step.toNat with
  | 0 => exact top_link _ _ _
  | 1 => exact after_window_link _ _ _
  | 2 => exact wait
  | 3 => exact obj_a_link _ _ _
  | 4 => exact obj_b_link _ _ _
  | 5 => exact obj_c_link _ _ _
  | n + 6 => exact obj_d_link _ _ _

theorem tick_link (p : Ppu) (f : Fifo) (v : Video) :
    absDrawn (Mode3.tick p f v) = PpuFifoB.tick (co p) (absFifo f) (absVideo v) := by
  have u : PpuFifoB.tick (co p) (absFifo f) (absVideo v)
      = (match Nat.blt 1 f.wait.toNat with
        | true => { fifo := { absFifo f with wait := f.wait.toNat - 1 }, video := absVideo v }
        | false => PpuFifoB.tick_step (co p) (absFifo { f with wait := 0 }) (absVideo v)) := rfl
  have w : decide (f.wait > 1) = Nat.blt 1 f.wait.toNat := blt16 1 f.wait
  have mdl : Mode3.tick p f v
      = if f.wait > 1 then ({ f with wait := f.wait - 1 }, v)
        else tick_body p { f with wait := 0 } v := rfl
  rw [u, ← w, mdl]
  by_cases c : f.wait > 1
  · rw [if_pos c, decide_eq_true c]
    have c' := UInt16.lt_iff_toNat_lt.mp c
    have e : (f.wait - 1).toNat = f.wait.toNat - 1 := by
      rw [UInt16.toNat_sub_of_le]
      · rfl
      rw [UInt16.le_iff_toNat_le]; exact Nat.le_of_lt c'
    show ({ fifo := { absFifo f with wait := (f.wait - 1).toNat }, video := absVideo v }
      : PpuFifoB.PpuDrawn) = _
    rw [e]
  · rw [if_neg c, decide_eq_false c]
    exact tick_step_link _ _ _

/-! ## `fifo/line.rt`: a dot -/

theorem resync_link (p : Ppu) (f : Fifo) (d : UInt16) :
    absFifo (Line.resync p f d) = PpuFifoB.resync (absFifo f) d.toNat := by
  have u : PpuFifoB.resync (absFifo f) d.toNat
      = (let g := PpuFifoA.stop (absFifo { f with synced := true })
         { (match Nat.blt 4 d.toNat with | true => { g with n_vis := 0 } | false => g) with
           position_in_line := 240, line_has_fractional_scrolling := false }) := rfl
  have c : decide (d > 4) = Nat.blt 4 d.toNat := blt16 4 d
  rw [u, ← c]
  unfold Line.resync
  by_cases h : d > 4
  · rw [decide_eq_true h]
    dsimp only
    rw [if_pos h]; rfl
  · rw [decide_eq_false h]
    dsimp only
    rw [if_neg h]; rfl

theorem line_start_link (p : Ppu) (f : Fifo) (v : Video) :
    absDrawn (Line.line_start p f v) = PpuFifoB.line_start (co p) (absFifo f) (absVideo v) := by
  unfold Line.line_start
  dsimp only
  generalize hr : (if f.m3 = true then _ else (f, v) : Fifo × Video) = r
  have cut : PpuFifoB.line_cut (co p) (absFifo f) (absVideo v) = absDrawn r := by
    subst hr
    have u : PpuFifoB.line_cut (co p) (absFifo f) (absVideo v)
        = (match f.m3 with
          | true => PpuFifoB.abort_line (co p) (absFifo f)
              (match Nat.beq f.line.toNat 0 with | true => 153 | false => f.line.toNat - 1)
              (absVideo v)
          | false => { fifo := absFifo f, video := absVideo v }) := rfl
    rw [u]
    cases f.m3
    · rfl
    · have e : (if (f.line == 0) = true then (153 : UInt8) else f.line - 1).toNat
          = (match Nat.beq f.line.toNat 0 with | true => 153 | false => f.line.toNat - 1) := by
        have b : (f.line == 0) = Nat.beq f.line.toNat 0 := beq8 f.line 0
        cases h : f.line == 0
        · have ne : f.line.toNat ≠ 0 := by
            rw [b] at h; exact Nat.ne_of_beq_eq_false h
          rw [← b, h]
          show (f.line - 1).toNat = f.line.toNat - 1
          rw [UInt8.toNat_sub_of_le]
          · rfl
          rw [UInt8.le_iff_toNat_le]; exact Nat.one_le_iff_ne_zero.mpr ne
        · rw [← b, h]; rfl
      dsimp only
      rw [← e]
      exact (abort_line_link _ _ _ _).symm
  have u : PpuFifoB.line_start (co p) (absFifo f) (absVideo v)
      = (let d := PpuFifoB.line_cut (co p) (absFifo f) (absVideo v)
         { fifo := PpuFifoB.line_wy (co p) (PpuFifoB.line_frame (PpuFifoB.line_first d.fifo)),
           video := d.video }) := rfl
  rw [u, cut]
  dsimp only [dr_fifo, dr_video]
  generalize hg : (if (r.1.first_line && r.1.line != 0) = true then _ else r.1 : Fifo) = g
  have first : PpuFifoB.line_first (absFifo r.1) = absFifo g := by
    subst hg
    have b : (r.1.line != 0) = !(Nat.beq r.1.line.toNat 0) := by rw [bne, beq8]; rfl
    have u : PpuFifoB.line_first (absFifo r.1)
        = (match r.1.first_line && !(Nat.beq r.1.line.toNat 0) with
          | true => { absFifo r.1 with first_line := false }
          | false => absFifo r.1) := rfl
    rw [u, ← b]
    cases (r.1.first_line && r.1.line != 0) <;> rfl
  generalize hh : (if (g.line == 0) = true then _ else g : Fifo) = h
  have frame : PpuFifoB.line_frame (absFifo g) = absFifo h := by
    subst hh
    have b : (g.line == 0) = Nat.beq g.line.toNat 0 := beq8 g.line 0
    have u : PpuFifoB.line_frame (absFifo g)
        = (match Nat.beq g.line.toNat 0 with
          | true => { absFifo g with wy_triggered := false, window_y := 255 }
          | false => absFifo g) := rfl
    rw [u, ← b]
    cases (g.line == 0) <;> rfl
  have wy : PpuFifoB.line_wy (co p) (absFifo h)
      = absFifo (if h.line < 144 then Line.wy_check p h (Line.wy_compare_line p h) else h) := by
    have u : PpuFifoB.line_wy (co p) (absFifo h)
        = (match Nat.blt h.line.toNat 144 with
          | true => PpuFifoB.wy_check (absFifo h) (PpuFifoB.wy_compare_line (co p) (absFifo h))
          | false => absFifo h) := rfl
    have c : decide (h.line < 144) = Nat.blt h.line.toNat 144 := blt8 h.line 144
    rw [u, ← c]
    by_cases d : h.line < 144
    · rw [decide_eq_true d, if_pos d, ← wy_compare_line_link, ← wy_check_link p]
    · rw [decide_eq_false d, if_neg d]
  rw [first, frame, wy]
  rfl

private def moved (p : Ppu) (f : Fifo) (ln : UInt8) (d : UInt16) : Fifo :=
  let g : Fifo := if !f.synced || (d == 0 && ln != Line.next_line f.line) || (d != 0 && f.dot == 455)
    then Line.resync p f d else f
  { g with line := ln, dot := d }

private def begun (p : Ppu) (h : Fifo) (d : UInt16) (v : Video) : Fifo × Video :=
  if d == 0 then Line.line_start p h v else (h, v)

private def checked (p : Ppu) (g : Fifo) : Fifo :=
  if g.wy_check_pending then Line.scheduled_wy_check p g else g

private def scanned (p : Ppu) (k : Fifo) (d : UInt16) : Fifo :=
  if d ≥ 4 && d ≤ 84 && (d &&& 1) == 0 then Line.scan_dot p k d else k

private def rest (p : Ppu) (k : Fifo) (ln : UInt8) (d : UInt16) (v : Video) : Fifo × Video :=
  if ln ≥ 144 then (k, v)
  else if k.m3 then Mode3.tick p k v
  else if d == Line.mode3_start_dot p (scanned p k d) then Mode3.start p (scanned p k d) v
  else (scanned p k d, v)

private theorem moved_link (p : Ppu) (f : Fifo) (ln : UInt8) (d : UInt16) :
    PpuFifoB.dot_moved (absFifo f) ln.toNat d.toNat = absFifo (moved p f ln d) := by
  have a : (d == 0) = Nat.beq d.toNat 0 := beq16 d 0
  have b : (ln != Line.next_line f.line)
      = !(Nat.beq ln.toNat (PpuFifoB.next_line f.line.toNat)) := by
    rw [bne, beq8, next_line_link]
  have c : (d != 0) = !(Nat.beq d.toNat 0) := by rw [bne, a]
  have e : (f.dot == 455) = Nat.beq f.dot.toNat 455 := beq16 f.dot 455
  have j : PpuFifoB.dot_jumped (absFifo f) ln.toNat d.toNat
      = (!f.synced || (d == 0 && ln != Line.next_line f.line) || (d != 0 && f.dot == 455)) := by
    rw [b, c, a, e]; rfl
  have u : PpuFifoB.dot_moved (absFifo f) ln.toNat d.toNat
      = { (match PpuFifoB.dot_jumped (absFifo f) ln.toNat d.toNat with
            | true => PpuFifoB.resync (absFifo f) d.toNat
            | false => absFifo f) with line := ln.toNat, dot := d.toNat } := rfl
  rw [u, j, ← resync_link p]
  unfold moved
  cases (!f.synced || (d == 0 && ln != Line.next_line f.line) || (d != 0 && f.dot == 455)) <;> rfl

private theorem wy_keep (p : Ppu) (x : Fifo) (l : UInt8) :
    (Line.wy_check p x l).line = x.line ∧ (Line.wy_check p x l).dot = x.dot := by
  unfold Line.wy_check; split <;> exact ⟨rfl, rfl⟩

private theorem swy_keep (p : Ppu) (x : Fifo) :
    (Line.scheduled_wy_check p x).line = x.line ∧ (Line.scheduled_wy_check p x).dot = x.dot := by
  unfold Line.scheduled_wy_check
  dsimp only
  split
  · exact ⟨rfl, rfl⟩
  · split
    · exact ⟨(wy_keep p _ _).1, (wy_keep p _ _).2⟩
    · exact wy_keep p _ _

private theorem abort_keep (l : UInt8) (w : UInt16) : ∀ (n : Nat) (x : Fifo) (y : Video),
    (Mode3.abort_fill l w n x y).1.line = x.line ∧ (Mode3.abort_fill l w n x y).1.dot = x.dot := by
  intro n
  induction n with
  | zero => intro x y; exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro x y
    unfold Mode3.abort_fill
    split
    · exact ih _ _
    · exact ⟨rfl, rfl⟩

private def first_of (x : Fifo) : Fifo :=
  if x.first_line && x.line != 0 then { x with first_line := false } else x
private def frame_of (x : Fifo) : Fifo :=
  if x.line == 0 then { x with wy_triggered := false, window_y := 0xFF } else x
private def wy_of (p : Ppu) (x : Fifo) : Fifo :=
  if x.line < 144 then Line.wy_check p x (Line.wy_compare_line p x) else x
private def cut_of (p : Ppu) (x : Fifo) (y : Video) : Fifo × Video :=
  if x.m3 then Mode3.abort_line p x (if x.line == 0 then 153 else x.line - 1) y else (x, y)

private theorem line_keep (p : Ppu) (x : Fifo) (y : Video) :
    (Line.line_start p x y).1.line = x.line ∧ (Line.line_start p x y).1.dot = x.dot := by
  have m : Line.line_start p x y
      = (wy_of p (frame_of (first_of (cut_of p x y).1)), (cut_of p x y).2) := rfl
  have a : ∀ z : Fifo, (first_of z).line = z.line ∧ (first_of z).dot = z.dot := by
    intro z; unfold first_of; split <;> exact ⟨rfl, rfl⟩
  have b : ∀ z : Fifo, (frame_of z).line = z.line ∧ (frame_of z).dot = z.dot := by
    intro z; unfold frame_of; split <;> exact ⟨rfl, rfl⟩
  have c : ∀ z : Fifo, (wy_of p z).line = z.line ∧ (wy_of p z).dot = z.dot := by
    intro z; unfold wy_of; split
    · exact wy_keep p _ _
    · exact ⟨rfl, rfl⟩
  have d : (cut_of p x y).1.line = x.line ∧ (cut_of p x y).1.dot = x.dot := by
    unfold cut_of; split
    · exact abort_keep _ _ _ _ _
    · exact ⟨rfl, rfl⟩
  rw [m]
  exact ⟨(c _).1.trans ((b _).1.trans ((a _).1.trans d.1)),
    (c _).2.trans ((b _).2.trans ((a _).2.trans d.2))⟩

private theorem scanned_link (p : Ppu) (k : Fifo) (d : UInt16) :
    PpuFifoB.dot_scan (co p) d.toNat (absFifo k) = absFifo (scanned p k d) := by
  have u : PpuFifoB.dot_scan (co p) d.toNat (absFifo k)
      = (match Nat.ble 4 d.toNat && Nat.ble d.toNat 84
            && Nat.beq (Nat.land d.toNat 1) 0 with
        | true => PpuFifoB.scan_dot (co p) (absFifo k) d.toNat
        | false => absFifo k) := rfl
  have a : decide (d ≥ 4) = Nat.ble 4 d.toNat := ble16 4 d
  have b : decide (d ≤ 84) = Nat.ble d.toNat 84 := ble16 d 84
  have e : ((d &&& 1) == 0) = Nat.beq (Nat.land d.toNat 1) 0 := by
    rw [beq16, UInt16.toNat_and]; rfl
  rw [u, ← a, ← b, ← e]
  unfold scanned
  cases hc : (decide (d ≥ 4) && decide (d ≤ 84) && (d &&& 1) == 0)
  · rfl
  · simp only [if_true]
    rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    have h4 : 4 ≤ d.toNat := UInt16.le_iff_toNat_le.mp (of_decide_eq_true hc.1.1)
    exact (scan_dot_link p k d h4).symm

private theorem rest_link (p : Ppu) (k : Fifo) (ln : UInt8) (d : UInt16) (v : Video) :
    absDrawn (rest p k ln d v)
      = PpuFifoB.dot_run (co p) ln.toNat d.toNat (absFifo k) (absVideo v) := by
  have ur : PpuFifoB.dot_run (co p) ln.toNat d.toNat (absFifo k) (absVideo v)
      = (match Nat.ble 144 ln.toNat with
        | true => { fifo := absFifo k, video := absVideo v }
        | false => (match k.m3 with
          | true => PpuFifoB.tick (co p) (absFifo k) (absVideo v)
          | false => PpuFifoB.dot_idle (co p) d.toNat (PpuFifoB.dot_scan (co p) d.toNat (absFifo k))
              (absVideo v))) := rfl
  have c144 : decide (ln ≥ 144) = Nat.ble 144 ln.toNat := ble8 144 ln
  rw [ur, ← c144]
  unfold rest
  by_cases c : ln ≥ 144
  · rw [if_pos c, decide_eq_true c]; rfl
  rw [if_neg c, decide_eq_false c]
  dsimp only
  cases hm : k.m3
  rotate_left
  · exact tick_link _ _ _
  simp only [Bool.false_eq_true, if_false]
  rw [scanned_link]
  generalize scanned p k d = s
  have ui : PpuFifoB.dot_idle (co p) d.toNat (absFifo s) (absVideo v)
      = (match Nat.beq d.toNat (PpuFifoB.mode3_start_dot (co p) (absFifo s)) with
        | true => PpuFifoB.start (co p) (absFifo s) (absVideo v)
        | false => { fifo := absFifo s, video := absVideo v }) := rfl
  have m : (d == Line.mode3_start_dot p s)
      = Nat.beq d.toNat (PpuFifoB.mode3_start_dot (co p) (absFifo s)) := by
    rw [beq16, mode3_start_dot_link]
  rw [ui, ← m]
  cases (d == Line.mode3_start_dot p s)
  · rfl
  · exact start_link _ _ _

theorem dot_link (p : Ppu) (f : Fifo) (t : UInt64) (v : Video) :
    absDrawn (Line.dot p f t v) = PpuFifoB.dot (co p) (absFifo f) t.toNat (absVideo v) := by
  have pos := position_link p t
  have mdl : Line.dot p f t v
      = (let ln : UInt8 := if f.synced && f.dot != 455 then f.line else (Line.position p t).1
         let d : UInt16 := if f.synced && f.dot != 455 then f.dot + 1 else (Line.position p t).2
         let r := begun p (moved p f ln d) d v
         rest p (checked p r.1) ln d r.2) := rfl
  have bc : (f.synced && f.dot != 455) = PpuFifoB.dot_counting (absFifo f) := by
    show _ = (f.synced && !(Nat.beq f.dot.toNat 455))
    have : (f.dot != 455) = !(Nat.beq f.dot.toNat 455) := by rw [bne, beq16]; rfl
    rw [this]
  have eln : PpuFifoB.dot_line (co p) (absFifo f) t.toNat
      = (if f.synced && f.dot != 455 then f.line else (Line.position p t).1).toNat := by
    have u : PpuFifoB.dot_line (co p) (absFifo f) t.toNat
        = (match PpuFifoB.dot_counting (absFifo f) with
          | true => f.line.toNat
          | false => PpuFifoB.position_line (co p) t.toNat) := rfl
    rw [u, ← bc, ← pos.1]
    cases (f.synced && f.dot != 455) <;> rfl
  have ed : PpuFifoB.dot_dot (co p) (absFifo f) t.toNat
      = (if f.synced && f.dot != 455 then f.dot + 1 else (Line.position p t).2).toNat := by
    have u : PpuFifoB.dot_dot (co p) (absFifo f) t.toNat
        = (match PpuFifoB.dot_counting (absFifo f) with
          | true => (f.dot.toNat + 1) % 65536
          | false => PpuFifoB.position_dot (co p) t.toNat) := rfl
    have a : (f.dot + 1).toNat = (f.dot.toNat + 1) % 65536 := UInt16.toNat_add _ _
    rw [u, ← bc, ← pos.2, ← a]
    cases (f.synced && f.dot != 455) <;> rfl
  have u : PpuFifoB.dot (co p) (absFifo f) t.toNat (absVideo v)
      = (let e := PpuFifoB.dot_begun (co p) (PpuFifoB.dot_moved (absFifo f)
            (PpuFifoB.dot_line (co p) (absFifo f) t.toNat)
            (PpuFifoB.dot_dot (co p) (absFifo f) t.toNat)) (absVideo v)
         PpuFifoB.dot_run (co p) (PpuFifoB.dot_line (co p) (absFifo f) t.toNat)
           (PpuFifoB.dot_dot (co p) (absFifo f) t.toNat)
           (PpuFifoB.dot_checked (co p) e.fifo) e.video) := rfl
  rw [mdl, u, eln, ed]
  dsimp only
  generalize (if (f.synced && f.dot != 455) = true then f.line else (Line.position p t).1) = ln
  generalize (if (f.synced && f.dot != 455) = true then f.dot + 1 else (Line.position p t).2) = d
  rw [moved_link p]
  have dl : (moved p f ln d).dot = d := rfl
  have ll : (moved p f ln d).line = ln := rfl
  generalize moved p f ln d = h at dl ll ⊢
  have bg : PpuFifoB.dot_begun (co p) (absFifo h) (absVideo v) = absDrawn (begun p h d v) := by
    have u : PpuFifoB.dot_begun (co p) (absFifo h) (absVideo v)
        = (match Nat.beq h.dot.toNat 0 with
          | true => PpuFifoB.line_start (co p) (absFifo h) (absVideo v)
          | false => { fifo := absFifo h, video := absVideo v }) := rfl
    have a : (d == 0) = Nat.beq d.toNat 0 := beq16 d 0
    rw [u, dl, ← a]
    unfold begun
    cases (d == 0)
    · rfl
    · exact (line_start_link _ _ _).symm
  rw [bg]
  dsimp only [dr_fifo, dr_video]
  generalize begun p h d v = r
  have ck : PpuFifoB.dot_checked (co p) (absFifo r.1) = absFifo (checked p r.1) := by
    have u : PpuFifoB.dot_checked (co p) (absFifo r.1)
        = (match r.1.wy_check_pending with
          | true => PpuFifoB.scheduled_wy_check (co p) (absFifo r.1)
          | false => absFifo r.1) := rfl
    rw [u, ← scheduled_wy_check_link]
    unfold checked
    cases r.1.wy_check_pending <;> rfl
  rw [ck, ← rest_link]

/-! ## `fifo.rt` -/

theorem follow_link (p : Ppu) (f : Fifo) :
    absFifo (Fifo.follow p f) = PpuFifoB.follow (co p) (absFifo f) := by
  have u : PpuFifoB.follow (co p) (absFifo f)
      = { PpuFifoA.apply_all (co p) (absFifo f) with
          cc := p.cc.toNat, synced := false, m3 := false } := rfl
  rw [u, ← LinkFifoA.apply_all_link]
  rfl

private def idle (p : Ppu) (f : Fifo) (target step : UInt64) : Fifo :=
  if f.q_n == 0 && (f.lcdc &&& 0x80) != 0 then
    let idle := (Line.idle_dots p f).toUInt64
    let room := (target - f.cc) / step - 1
    let k := if idle < room then idle else room
    if k > 0 then Line.skip p { f with cc := f.cc + k * step } k.toUInt16 else f
  else f

private def queued (p : Ppu) (i : Fifo) : Fifo :=
  if i.q_n != 0 then Queue.apply_due p i i.cc else i

private def step_of (p : Ppu) (j : Fifo) (start step : UInt64) (v : Video) : Fifo × Video :=
  let m : Fifo := { j with cc := start + step }
  if (m.lcdc &&& 0x80) != 0 then Line.dot p m start v else ({ m with synced := false }, v)

private def iter (p : Ppu) (f : Fifo) (target step : UInt64) (v : Video) : Fifo × Video :=
  step_of p (queued p (idle p f target step)) (idle p f target step).cc step v

private theorem spec_step (fuel : Nat) (c : PpuState.PpuCore) (target step : Nat)
    (f : PpuState.PpuFifo) (v : PpuVideo.PpuVideo) :
    PpuFifoB.run_loop (fuel + 1) c target step { fifo := f, video := v }
      = (match Nat.ble (PpuLycnt.w64 (f.cc + step)) target with
        | true => PpuFifoB.run_loop fuel c target step
            (PpuFifoB.run_dot c (PpuFifoB.run_idle c f target step) step v)
        | false => { fifo := f, video := v }) := by
  rw [PpuFifoB.run_loop]
  cases Nat.ble (PpuLycnt.w64 (f.cc + step)) target <;> rfl

private theorem model_step (p : Ppu) (target step : UInt64) (fuel : Nat) (f : Fifo) (v : Video) :
    Fifo.run_loop p target step (fuel + 1) f v
      = if f.cc + step ≤ target then
          Fifo.run_loop p target step fuel (iter p f target step v).1 (iter p f target step v).2
        else (f, v) := by
  rw [Fifo.run_loop]
  unfold iter step_of queued idle
  rfl

-- The spec's step functions, unfolded at variables: at concrete arguments the kernel
-- goes into the `2^64` literals and overflows its stack.
private theorem sub64_def (a b : Nat) :
    PpuLycnt.sub64 a b = (a + 18446744073709551616 - b) % 18446744073709551616 := by
  unfold PpuLycnt.sub64
  rfl

private theorem w64_def (a : Nat) : PpuLycnt.w64 a = a % 18446744073709551616 := by
  unfold PpuLycnt.w64
  rfl

private theorem run_idle_eq (c : PpuState.PpuCore) (f : PpuState.PpuFifo) (target step : Nat) :
    PpuFifoB.run_idle c f target step
      = (match Nat.beq f.q_n 0 && !(Nat.beq (Nat.land f.lcdc 128) 0) with
        | true => PpuFifoB.run_skipped f (PpuFifoB.run_skip_count c f target step) step
        | false => f) := by
  unfold PpuFifoB.run_idle
  rfl

private theorem run_room_eq (f : PpuState.PpuFifo) (target step : Nat) :
    PpuFifoB.run_room f target step = PpuLycnt.sub64 target f.cc / step - 1 := by
  unfold PpuFifoB.run_room
  rfl

-- `run_skip_count` branches on a comparison over `sub64`, which the kernel must not evaluate: the
-- body is restated verbatim, and its two matchers are rewritten as variables (as in `LinkLcd`).
private theorem skip_count_body : PpuFifoB.run_skip_count = fun x y z w =>
    PpuFifoB.obj_oam_dma.match_1 (fun _ _ _ _ => Nat) x y z w fun c f target step =>
      PpuFifoB.pos_lt.match_1 (fun _ => Nat)
        (Nat.blt (PpuFifoB.idle_dots c f) (PpuFifoB.run_room f target step))
        (fun _ => PpuFifoB.idle_dots c f) fun _ => PpuFifoB.run_room f target step := rfl

private theorem match_four (c : PpuState.PpuCore) (f : PpuState.PpuFifo) (a b : Nat)
    (h : PpuState.PpuCore → PpuState.PpuFifo → Nat → Nat → Nat) :
    PpuFifoB.obj_oam_dma.match_1 (fun _ _ _ _ => Nat) c f a b h = h c f a b := rfl

private theorem match_bool (c : Bool) (a b : Unit → Nat) :
    PpuFifoB.pos_lt.match_1 (fun _ => Nat) c a b = bif c then a () else b () := by
  cases c <;> rfl

private theorem run_skip_count_eq (c : PpuState.PpuCore) (f : PpuState.PpuFifo)
    (target step : Nat) :
    PpuFifoB.run_skip_count c f target step
      = bif Nat.blt (PpuFifoB.idle_dots c f) (PpuFifoB.run_room f target step)
        then PpuFifoB.idle_dots c f else PpuFifoB.run_room f target step := by
  have h := congrFun (congrFun (congrFun (congrFun skip_count_body c) f) target) step
  refine h.trans ?_
  refine (match_four c f target step (fun c f target step =>
    PpuFifoB.pos_lt.match_1 (fun _ => Nat)
      (Nat.blt (PpuFifoB.idle_dots c f) (PpuFifoB.run_room f target step))
      (fun _ => PpuFifoB.idle_dots c f) fun _ => PpuFifoB.run_room f target step)).trans ?_
  exact match_bool (Nat.blt (PpuFifoB.idle_dots c f) (PpuFifoB.run_room f target step))
    (fun _ => PpuFifoB.idle_dots c f) fun _ => PpuFifoB.run_room f target step

private theorem run_skipped_eq (f : PpuState.PpuFifo) (k step : Nat) :
    PpuFifoB.run_skipped f k step
      = (match Nat.blt 0 k with
        | true => PpuFifoB.skip { f with cc := PpuLycnt.w64 (f.cc + k * step) } (k % 65536)
        | false => f) := by
  unfold PpuFifoB.run_skipped
  rfl

private theorem room_link (p : Ppu) (f : Fifo) (target step : UInt64)
    (hsn : step.toNat = 1 ∨ step.toNat = 2) (htop : target.toNat ≤ 18446744073709551611)
    (c : f.cc + step ≤ target) :
    ((target - f.cc) / step - 1).toNat
      = PpuFifoB.run_room (absFifo f) target.toNat step.toNat := by
  have e3 : (absFifo f).cc = f.cc.toNat := rfl
  rw [run_room_eq, e3]
  have c' := UInt64.le_iff_toNat_le.mp c
  rw [UInt64.toNat_add] at c'
  have ht := target.toNat_lt
  have hc := f.cc.toNat_lt
  have s64 : (target - f.cc).toNat = PpuLycnt.sub64 target.toNat f.cc.toNat := by
    rw [sub64_def, UInt64.toNat_sub]
    omega
  have q : 1 ≤ ((target - f.cc) / step).toNat := by
    rw [UInt64.toNat_div, s64]
    rw [sub64_def]
    rcases hsn with h | h <;> rw [h] at c' ⊢ <;> omega
  rw [UInt64.toNat_sub_of_le, UInt64.toNat_div, s64]
  · rfl
  rw [UInt64.le_iff_toNat_le]; exact q

private theorem count_link (p : Ppu) (f : Fifo) (target step : UInt64)
    (hsn : step.toNat = 1 ∨ step.toNat = 2) (htop : target.toNat ≤ 18446744073709551611)
    (c : f.cc + step ≤ target) :
    (if (Line.idle_dots p f).toUInt64 < (target - f.cc) / step - 1
        then (Line.idle_dots p f).toUInt64 else (target - f.cc) / step - 1).toNat
      = PpuFifoB.run_skip_count (co p) (absFifo f) target.toNat step.toNat := by
  have room := room_link p f target step hsn htop c
  have a : (Line.idle_dots p f).toUInt64.toNat = PpuFifoB.idle_dots (co p) (absFifo f) := by
    rw [UInt16.toNat_toUInt64]; exact idle_dots_link p f
  rw [run_skip_count_eq]
  -- With the spec's values as variables, the kernel has no `2^64` to evaluate.
  generalize PpuFifoB.run_room (absFifo f) target.toNat step.toNat = r at room ⊢
  generalize PpuFifoB.idle_dots (co p) (absFifo f) = n at a ⊢
  generalize (Line.idle_dots p f).toUInt64 = x at a ⊢
  generalize (target - f.cc) / step - 1 = y at room ⊢
  subst a room
  have l : Nat.blt x.toNat y.toNat = decide (x < y) := by
    rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_iff, UInt64.lt_iff_toNat_lt]
  rw [l]
  by_cases d : x < y
  · rw [if_pos d, decide_eq_true d]; rfl
  · rw [if_neg d, decide_eq_false d]; rfl

private theorem idle_link (p : Ppu) (f : Fifo) (target step : UInt64)
    (hsn : step.toNat = 1 ∨ step.toNat = 2) (htop : target.toNat ≤ 18446744073709551611)
    (c : f.cc + step ≤ target) :
    PpuFifoB.run_idle (co p) (absFifo f) target.toNat step.toNat
      = absFifo (idle p f target step) := by
  have a : (f.q_n == 0) = Nat.beq f.q_n.toNat 0 := beq8 f.q_n 0
  have b : ((f.lcdc &&& 0x80) != 0) = !(Nat.beq (Nat.land f.lcdc.toNat 128) 0) :=
    bit8 f.lcdc 128
  have e1 : (absFifo f).q_n = f.q_n.toNat := rfl
  have e2 : (absFifo f).lcdc = f.lcdc.toNat := rfl
  rw [run_idle_eq, e1, e2, ← a, ← b]
  unfold idle
  cases (f.q_n == 0 && (f.lcdc &&& 0x80) != 0)
  · rfl
  simp only [if_true]
  have count := count_link p f target step hsn htop c
  generalize (if (Line.idle_dots p f).toUInt64 < (target - f.cc) / step - 1
    then (Line.idle_dots p f).toUInt64 else (target - f.cc) / step - 1) = k at count ⊢
  rw [← count]
  have pos : Nat.blt 0 k.toNat = decide (k > 0) := by
    rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_iff]
    exact (UInt64.lt_iff_toNat_lt (a := 0) (b := k)).symm
  have cc : PpuLycnt.w64 (f.cc.toNat + k.toNat * step.toNat) = (f.cc + k * step).toNat := by
    rw [w64_def, UInt64.toNat_add, UInt64.toNat_mul]
    exact (Nat.add_mod_mod _ _ _).symm
  have k16 : k.toNat % 65536 = k.toUInt16.toNat := (UInt64.toNat_toUInt16 k).symm
  have e3 : (absFifo f).cc = f.cc.toNat := rfl
  rw [run_skipped_eq, e3, pos, cc, k16]
  by_cases d : k > 0
  · rw [if_pos d, decide_eq_true d]
    exact (skip_link p { f with cc := f.cc + k * step } k.toUInt16).symm
  · rw [if_neg d, decide_eq_false d]

private theorem queued_link (p : Ppu) (i : Fifo) :
    PpuFifoB.run_queued (co p) (absFifo i) = absFifo (queued p i) := by
  have uq : PpuFifoB.run_queued (co p) (absFifo i)
      = (match !(Nat.beq i.q_n.toNat 0) with
        | true => PpuFifoA.apply_due (co p) (absFifo i) i.cc.toNat
        | false => absFifo i) := rfl
  have a : (i.q_n != 0) = !(Nat.beq i.q_n.toNat 0) := by rw [bne, beq8]; rfl
  rw [uq, ← a, ← LinkFifoA.apply_due_link]
  unfold queued
  cases (i.q_n != 0) <;> rfl

private theorem drawn_link (p : Ppu) (v : Video) (step : UInt64) (j : Fifo) (start : UInt64) :
    PpuFifoB.run_drawn (co p) (absFifo { j with cc := start + step }) start.toNat (absVideo v)
      = absDrawn (step_of p j start step v) := by
  have sm : step_of p j start step v
      = (if ({ j with cc := start + step } : Fifo).lcdc &&& 0x80 != 0 then
          Line.dot p { j with cc := start + step } start v
        else ({ ({ j with cc := start + step } : Fifo) with synced := false }, v)) := rfl
  rw [sm]
  generalize ({ j with cc := start + step } : Fifo) = m
  have uv : PpuFifoB.run_drawn (co p) (absFifo m) start.toNat (absVideo v)
      = (match !(Nat.beq (Nat.land m.lcdc.toNat 128) 0) with
        | true => PpuFifoB.dot (co p) (absFifo m) start.toNat (absVideo v)
        | false => { fifo := { absFifo m with synced := false }, video := absVideo v }) := rfl
  have a : ((m.lcdc &&& 0x80) != 0) = !(Nat.beq (Nat.land m.lcdc.toNat 128) 0) :=
    bit8 m.lcdc 128
  rw [uv, ← a]
  cases ((m.lcdc &&& 0x80) != 0)
  · rfl
  · exact (dot_link _ _ _ _).symm

private theorem run_dot_eq (c : PpuState.PpuCore) (f : PpuState.PpuFifo) (step : Nat)
    (v : PpuVideo.PpuVideo) :
    PpuFifoB.run_dot c f step v
      = PpuFifoB.run_drawn c
          { PpuFifoB.run_queued c f with cc := PpuLycnt.w64 (f.cc + step) } f.cc v := by
  unfold PpuFifoB.run_dot
  rfl

private theorem cc_abs (j : Fifo) (start step : UInt64) :
    ({ absFifo j with cc := PpuLycnt.w64 (start.toNat + step.toNat) } : PpuState.PpuFifo)
      = absFifo { j with cc := start + step } := by
  have w : PpuLycnt.w64 (start.toNat + step.toNat) = (start + step).toNat :=
    (UInt64.toNat_add _ _).symm
  rw [w]
  rfl

private theorem iter_link (p : Ppu) (i : Fifo) (step : UInt64) (v : Video) :
    PpuFifoB.run_dot (co p) (absFifo i) step.toNat (absVideo v)
      = absDrawn (step_of p (queued p i) i.cc step v) := by
  have e0 : (absFifo i).cc = i.cc.toNat := rfl
  rw [run_dot_eq, queued_link, e0, cc_abs]
  exact drawn_link _ _ _ _ _

private theorem run_loop_link (p : Ppu) (target step : UInt64)
    (hs : step = 1 ∨ step = 2) (htop : target.toNat ≤ 18446744073709551611) :
    ∀ (fuel : Nat) (f : Fifo) (v : Video),
      absDrawn (Fifo.run_loop p target step fuel f v)
        = PpuFifoB.run_loop fuel (co p) target.toNat step.toNat
            { fifo := absFifo f, video := absVideo v } := by
  intro fuel
  induction fuel with
  | zero => intro f v; rfl
  | succ fuel ih =>
    intro f v
    have hsn : step.toNat = 1 ∨ step.toNat = 2 := by
      rcases hs with h | h <;> rw [h]
      · exact Or.inl rfl
      · exact Or.inr rfl
    have u := spec_step fuel (co p) target.toNat step.toNat (absFifo f) (absVideo v)
    have e0 : (absFifo f).cc = f.cc.toNat := rfl
    rw [e0] at u
    have w : ∀ a b : UInt64, PpuLycnt.w64 (a.toNat + b.toNat) = (a + b).toNat :=
      fun a b => (UInt64.toNat_add a b).symm
    have g : Nat.ble (f.cc + step).toNat target.toNat = decide (f.cc + step ≤ target) := by
      rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_iff, UInt64.le_iff_toNat_le]
    rw [u, w, g]
    have mdl := model_step p target step fuel f v
    rw [mdl]
    by_cases c : f.cc + step ≤ target
    rotate_left
    · rw [if_neg c, decide_eq_false c]; rfl
    rw [if_pos c, decide_eq_true c]
    dsimp only
    have whole : PpuFifoB.run_dot (co p) (PpuFifoB.run_idle (co p) (absFifo f) target.toNat step.toNat)
          step.toNat (absVideo v)
        = absDrawn (iter p f target step v) := by
      rw [idle_link p f target step hsn htop c]
      exact iter_link _ _ _ _
    rw [whole]
    exact ih _ _

theorem run_link (p : Ppu) (f : Fifo) (v : Video) :
    absDrawn (Fifo.run p f v) = PpuFifoB.run (co p) p.render (absFifo f) (absVideo v) := by
  have u : PpuFifoB.run (co p) p.render (absFifo f) (absVideo v)
      = (match !p.render with
        | true => { fifo := PpuFifoB.follow (co p) (absFifo f), video := absVideo v }
        | false => PpuFifoB.run_on (co p) (absFifo f) (p.cc.toNat - 4) (absVideo v)) := rfl
  rw [u, ← follow_link]
  unfold Fifo.run
  cases p.render
  · rfl
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  have target : (satSub p.cc LAG).toNat = p.cc.toNat - 4 := by
    unfold satSub
    by_cases c : p.cc ≥ LAG
    · rw [if_pos c, UInt64.toNat_sub_of_le _ _ c]; rfl
    · rw [if_neg c]
      rw [ge_iff_le, UInt64.le_iff_toNat_le] at c
      have : p.cc.toNat < 4 := Nat.lt_of_not_le c
      show 0 = _
      omega
  generalize satSub p.cc LAG = t at target ⊢
  rw [← target]
  have uo : PpuFifoB.run_on (co p) (absFifo f) t.toNat (absVideo v)
      = (match Nat.beq (Nat.land f.lcdc.toNat 128) 0 && Nat.beq f.q_n.toNat 0 with
        | true => { fifo := PpuFifoB.run_off (absFifo f) t.toNat, video := absVideo v }
        | false => PpuFifoB.run_loop ((t.toNat - f.cc.toNat) / PpuFifoB.run_step (co p)) (co p)
            t.toNat (PpuFifoB.run_step (co p))
            { fifo := absFifo f, video := absVideo v }) := rfl
  have a : ((f.lcdc &&& 0x80) == 0) = Nat.beq (Nat.land f.lcdc.toNat 128) 0 := by
    rw [beq8, and8]; rfl
  have b : (f.q_n == 0) = Nat.beq f.q_n.toNat 0 := beq8 f.q_n 0
  rw [uo, ← a, ← b]
  cases ((f.lcdc &&& 0x80) == 0 && f.q_n == 0)
  rotate_left
  · simp only [if_true]
    have uf : PpuFifoB.run_off (absFifo f) t.toNat
        = { (match Nat.blt f.cc.toNat t.toNat with
              | true => { absFifo f with cc := t.toNat }
              | false => absFifo f) with synced := false } := rfl
    have l : Nat.blt f.cc.toNat t.toNat = decide (f.cc < t) := by
      rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_iff, UInt64.lt_iff_toNat_lt]
    rw [uf, l]
    by_cases c : f.cc < t
    · rw [if_pos c, decide_eq_true c]; rfl
    · rw [if_neg c, decide_eq_false c]; rfl
  simp only [Bool.false_eq_true, if_false]
  have st : (if p.ds then (2 : UInt64) else 1).toNat = PpuFifoB.run_step (co p) := by
    show _ = (match p.ds with | true => 2 | false => 1)
    cases p.ds <;> rfl
  have hs : (if p.ds then (2 : UInt64) else 1) = 1 ∨ (if p.ds then (2 : UInt64) else 1) = 2 := by
    cases p.ds
    · exact Or.inl rfl
    · exact Or.inr rfl
  generalize (if p.ds then (2 : UInt64) else 1) = step at st hs ⊢
  rw [← st]
  have fuel : (if f.cc ≤ t then ((t - f.cc) / step).toNat else 0)
      = (t.toNat - f.cc.toNat) / step.toNat := by
    by_cases c : f.cc ≤ t
    · rw [if_pos c, UInt64.toNat_div, UInt64.toNat_sub_of_le _ _ c]
    · rw [if_neg c]
      rw [UInt64.le_iff_toNat_le] at c
      have : t.toNat - f.cc.toNat = 0 := by omega
      rw [this, Nat.zero_div]
  rw [fuel]
  have htop : t.toNat ≤ 18446744073709551611 := by
    have := p.cc.toNat_lt
    omega
  exact run_loop_link p t step hs htop _ _ _

end Ratboy.Ppu.LinkFifoB
