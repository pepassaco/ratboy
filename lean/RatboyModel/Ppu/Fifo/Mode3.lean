/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
-- Ported from SameBoy Core/display.c (MIT, Copyright (c) 2015-2024 Lior Halphon), as
-- crates/ppu/src/fifo/mode3.rt is; THIRD_PARTY_NOTICES.md.
import RatboyModel.Ppu.Fifo.Fetch
/-! Mode 3, one dot at a time (`fifo/mode3.rt`). Conventions: `Types.lean`. `mode3::end` is
`«end»` (a Lean keyword). -/

namespace Ratboy.Ppu.Fifo.Mode3
open Ratboy.Ppu

def S_LOOP : UInt8 := 0
def S_WINDOW : UInt8 := 1
def S_OBJ_WAIT : UInt8 := 2
def S_OBJ_A : UInt8 := 3
def S_OBJ_B : UInt8 := 4
def S_OBJ_C : UInt8 := 5
def S_OBJ_D : UInt8 := 6

/-- `mode3::sleep`. -/
def sleep (_p : Ppu) (f : Fifo) (next : UInt8) (dots : UInt16) : Fifo :=
  { f with step := next, wait := dots }

/-- `mode3::stop`. -/
def stop (_p : Ppu) (f : Fifo) : Fifo :=
  { f with m3 := false, wait := 0, during_object_fetch := false, object_fetch_aborted := false }

/-- `mode3::window_should_start` (it may move the LCD one pixel left). -/
def window_should_start (p : Ppu) (f : Fifo) : Fifo × Bool :=
  let pos := f.position_in_line
  let wx := f.wx
  if wx == 0 then
    if pos == 0xF9 then (f, true)
    else if pos == 0xF0 && (f.scx &&& 7) != 0 then (f, true)
    else (f, pos ≥ 0xF1 && pos ≤ 0xF8)
  else
    let limit : UInt8 := if p.cgb then 167 else 166
    if wx ≥ limit then (f, false)
    else if wx == pos + 7 then (f, true)
    else if !p.cgb && wx == pos + 6 && !f.wx_just_changed then
      let f : Fifo := if f.lcd_x > 0 then { f with lcd_x := f.lcd_x - 1 } else f
      (f, true)
    else (f, false)

/-- `mode3::window_tail`. -/
def window_tail (_p : Ppu) (f : Fifo) : Fifo :=
  { f with wx_triggered := true, fetcher_state := Fetch.GET_TILE_T1,
           window_is_being_fetched := true }

/-- `mode3::x_match` (SameBoy `x_for_object_match`). -/
def x_match (_p : Ppu) (f : Fifo) : UInt8 :=
  let x := f.position_in_line + 8
  if x > 0xF0 then 0 else x

/-- `mode3::object_due`. -/
def object_due (p : Ppu) (f : Fifo) : Bool :=
  let n := f.n_vis
  if n == 0 then false
  else if (f.lcdc &&& 0x02) == 0 && !p.cgb then false
  else f.vis_x.get! (n - 1).toNat == x_match p f

/-- `mode3::obj_oam`: an OAM read of the object fetch (OAM DMA as the pipeline sees it). -/
def obj_oam (p : Ppu) (f : Fifo) (addr : Nat) : UInt8 :=
  if !p.oam_dma then Render.oam_at p.toCore addr
  else
    let t := f.cc
    let done : UInt64 := if t < f.dma_t0 then 0 else (t - f.dma_t0) / 4 + 1
    let dest : Nat := if done > 160 then 160 else done.toNat
    -- `(dest & !1) | (addr & 1)`
    let a := dest / 2 * 2 + addr % 2
    if a ≥ 160 then 0xFF
    else if a < dest then p.oam.get! a
    else f.oam_old.get! a

/-- `mode3::priority_by_x`. -/
def priority_by_x (p : Ppu) : Bool := !p.cgb || p.cgb_dmg || (p.io_opri &&& 1) != 0

/-- The fill loop of `mode3::end` (`while lcd_x < 160`). -/
def end_fill (p : Ppu) (line : UInt32) : Nat → Fifo → Video → Fifo × Video
  | 0, f, v => (f, v)
  | fuel + 1, f, v =>
    if f.lcd_x < 160 then
      let c := if f.lcd_x == 0 then Pixel.bg_color0 p f else f.last_color
      let v := v.put f.lcd_x.toUInt32 line c
      end_fill p line fuel { f with last_color := c, lcd_x := f.lcd_x + 1 } v
    else (f, v)

/-- `mode3::end` (SameBoy `skip_slow_mode_3`). -/
def «end» (p : Ppu) (f : Fifo) (v : Video) : Fifo × Video :=
  let f : Fifo := { f with m3_end := f.dot, position_in_line := 0xF0,
                           line_has_fractional_scrolling := false }
  let f : Fifo :=
    if f.fetcher_state == Fetch.HIGH_T1 || f.fetcher_state == Fetch.HIGH_T2 then
      { f with cur_data := f.cur_data.set! 1 (f.cur_data.get! 0) }
    else f
  let line := f.line.toUInt32
  let r := end_fill p line 160 f v
  let f : Fifo := { r.1 with wx_triggered := false }
  let f : Fifo :=
    if !p.cgb && f.wy_triggered && f.wx == 166 then
      { f with wx_triggered := (f.lcdc &&& 0x20) != 0, win_pending := 2 }
    else f
  (stop p f, r.2)

/-- The fill loop of `mode3::abort_line`. -/
def abort_fill (line : UInt8) (white : UInt16) : Nat → Fifo → Video → Fifo × Video
  | 0, f, v => (f, v)
  | fuel + 1, f, v =>
    if f.lcd_x < 160 then
      let v := v.put f.lcd_x.toUInt32 line.toUInt32 white
      abort_fill line white fuel { f with lcd_x := f.lcd_x + 1 } v
    else (f, v)

/-- `mode3::abort_line`: mode 3 ran into the next line. -/
def abort_line (p : Ppu) (f : Fifo) (line : UInt8) (v : Video) : Fifo × Video :=
  let white : UInt16 := if p.cgb then 0x7FFF else 0
  let r := abort_fill line white 160 f v
  let f : Fifo := { r.1 with position_in_line := 0xF0, line_has_fractional_scrolling := false,
                             wx_triggered := false }
  (stop p f, r.2)

/-- `mode3::finish`: a pixel, a fetcher step, and the end of mode 3 after pixel 159. -/
def finish (p : Ppu) (f : Fifo) (v : Video) : Fifo × Video :=
  let f : Fifo := { f with object_fetch_aborted := false, during_object_fetch := false }
  let r := Pixel.render p f v
  let f := Fetch.advance p r.1
  if f.position_in_line == 160 then «end» p f r.2
  else (sleep p f S_LOOP 1, r.2)

/-- `mode3::obj_wait`. -/
def obj_wait (p : Ppu) (f : Fifo) : Fifo :=
  if f.fetcher_state < Fetch.HIGH_T2 || f.bg_size == 0 then
    sleep p (Fetch.advance p f) S_OBJ_WAIT 1
  else
    sleep p (Fetch.advance p f) S_OBJ_A 1

/-- `mode3::obj_check`. -/
def obj_check (p : Ppu) (f : Fifo) (v : Video) : Fifo × Video :=
  if object_due p f then (obj_wait p f, v) else finish p f v

/-- The dropping loop of `after_window`. -/
def drop_objects (x : UInt8) : Nat → Fifo → Fifo
  | 0, f => f
  | fuel + 1, f =>
    if f.n_vis != 0 && f.vis_x.get! (f.n_vis - 1).toNat < x then
      drop_objects x fuel { f with n_vis := f.n_vis - 1 }
    else f

/-- `mode3::after_window`. -/
def after_window (p : Ppu) (f : Fifo) (v : Video) : Fifo × Video :=
  let insert : Bool := f.wx == f.position_in_line + 7 && f.wx_triggered
    && !f.window_is_being_fetched && f.fetcher_state == Fetch.GET_TILE_T1 && f.bg_size == 8
  let f : Fifo := if insert then { f with insert_bg_pixel := true } else f
  let x := x_match p f
  let f := drop_objects x f.n_vis.toNat f
  let f : Fifo := { f with during_object_fetch := true }
  obj_check p f v

/-- `mode3::top`: the top of a mode-3 dot; the window may start here. -/
def top (p : Ppu) (f : Fifo) (v : Video) : Fifo × Video :=
  if f.wy_just_checked then after_window p { f with wy_just_checked := false } v
  else if f.win_start_req then
    let f : Fifo := { f with win_start_req := false }
    let f : Fifo :=
      if !f.wx_triggered && (f.lcdc &&& 0x20) != 0 then
        let f : Fifo := { f with window_y := f.window_y + 1, window_tile_x := 0 }
        window_tail p (Pixel.bg_clear p f)
      else f
    after_window p f v
  else if !f.wx_triggered && f.wy_triggered && (f.lcdc &&& 0x20) != 0 then
    let r := window_should_start p f
    let f := r.1
    if r.2 then
      let f : Fifo := { f with window_y := f.window_y + 1, window_tile_x := 0 }
      let f := Pixel.bg_clear p f
      if f.wx == 0 && (f.scx &&& 7) != 0 && !p.cgb then (sleep p f S_WINDOW 1, v)
      else after_window p (window_tail p f) v
    else if !p.cgb && f.wx == 166 && f.wx == f.position_in_line + 7 then
      after_window p { f with window_y := f.window_y + 1 } v
    else after_window p f v
  else after_window p f v

/-- `mode3::start`: dot 89 (SameBoy `mode_3_start`). -/
def start (p : Ppu) (f : Fifo) (v : Video) : Fifo × Video :=
  let f : Fifo := { f with disable_window_pixel_insertion_glitch := false }
  let f := Pixel.bg_clear p f
  let f := Pixel.ob_clear p f
  let f := Pixel.push_bg_row p f 0 0 0 false false
  let f : Fifo := { f with lcd_x := 0, fetcher_state := Fetch.GET_TILE_T1 }
  let f : Fifo := if f.first_line then { f with wx_triggered := false } else f
  let f : Fifo := { f with win_start_req := false }
  let f : Fifo :=
    if f.win_pending != 0 then
      let on := (f.lcdc &&& 0x20) != 0
      let f : Fifo := { f with win_pending := 0, wx_triggered := on }
      if on then { f with window_y := f.window_y + 1, window_tile_x := 1 } else f
    else f
  let f : Fifo := { f with m3 := true }
  top p f v

/-- `mode3::obj_a`: the tile number and flags from OAM. -/
def obj_a (p : Ppu) (f : Fifo) (v : Video) : Fifo × Video :=
  if f.object_fetch_aborted then finish p f v
  else
    let f := Fetch.advance p f
    let i := (f.vis_idx.get! (f.n_vis - 1).toNat).toNat
    let f : Fifo := { f with obj_tile := obj_oam p f (i * 4 + 2) }
    let f : Fifo := { f with obj_flags := obj_oam p f (i * 4 + 3) }
    (sleep p f S_OBJ_B 2, v)

/-- `mode3::obj_b`: the low byte. -/
def obj_b (p : Ppu) (f : Fifo) (v : Video) : Fifo × Video :=
  if f.object_fetch_aborted then finish p f v
  else
    let y := f.vis_y.get! (f.n_vis - 1).toNat
    let a := Fetch.object_line_address p f y f.obj_tile f.obj_flags
    let f : Fifo := { f with obj_addr := a, obj_data := f.obj_data.set! 0 (Fetch.vram_byte p a) }
    (sleep p f S_OBJ_C 2, v)

/-- `mode3::obj_c`: the high byte (the address formed again). -/
def obj_c (p : Ppu) (f : Fifo) (v : Video) : Fifo × Video :=
  if f.object_fetch_aborted then finish p f v
  else
    let f : Fifo := { f with during_object_fetch := false }
    let y := f.vis_y.get! (f.n_vis - 1).toNat
    let a := Fetch.object_line_address p f y f.obj_tile f.obj_flags
    let f : Fifo := { f with obj_addr := a,
                             obj_data := f.obj_data.set! 1 (Fetch.vram_byte p (a + 1)) }
    (sleep p f S_OBJ_D 1, v)

/-- `mode3::obj_d`: the row goes into the object FIFO. -/
def obj_d (p : Ppu) (f : Fifo) (v : Video) : Fifo × Video :=
  let last := (f.n_vis - 1).toNat
  let flags := f.obj_flags
  let pal : UInt8 :=
    if p.cgb && !p.cgb_dmg then flags &&& 7 else if (flags &&& 0x10) != 0 then 1 else 0
  let order : UInt8 := if priority_by_x p then 0 else f.vis_idx.get! last
  let f := Pixel.overlay_object_row p f (f.obj_data.get! 0) (f.obj_data.get! 1) pal
    ((flags &&& 0x80) != 0) order ((flags &&& 0x20) != 0)
  let a := f.obj_addr + 1
  let f : Fifo := { f with data_for_sel_glitch := Fetch.vram_byte p a, n_vis := f.n_vis - 1 }
  obj_check p f v

/-- `mode3::tick`: a dot of mode 3. -/
def tick (p : Ppu) (f : Fifo) (v : Video) : Fifo × Video :=
  if f.wait > 1 then ({ f with wait := f.wait - 1 }, v)
  else
    let f : Fifo := { f with wait := 0 }
    match f.step.toNat with
    | 0 => top p f v
    | 1 => after_window p (window_tail p f) v
    | 2 => if f.object_fetch_aborted then finish p f v else (obj_wait p f, v)
    | 3 => obj_a p f v
    | 4 => obj_b p f v
    | 5 => obj_c p f v
    | _ => obj_d p f v

end Ratboy.Ppu.Fifo.Mode3
