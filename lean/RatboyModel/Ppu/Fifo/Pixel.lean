/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
-- Ported from SameBoy Core/display.c (MIT, Copyright (c) 2015-2024 Lior Halphon), as
-- crates/ppu/src/fifo/pixel.rt is; THIRD_PARTY_NOTICES.md.
import RatboyModel.Ppu.Fifo.Base
/-! The two pixel FIFOs and the pixel that leaves them each dot (`fifo/pixel.rt`). Conventions:
`Types.lean` (pipeline functions take `(p : Ppu) (f : Fifo)` and return the new `Fifo`). -/

namespace Ratboy.Ppu.Fifo.Pixel
open Ratboy.Ppu

/-- `pixel::bg_clear`. -/
def bg_clear (_p : Ppu) (f : Fifo) : Fifo := { f with bg_read := 0, bg_size := 0 }

/-- `pixel::ob_clear`. -/
def ob_clear (_p : Ppu) (f : Fifo) : Fifo := { f with ob_read := 0, ob_size := 0 }

/-- The loop of `push_bg_row` (`i` from 0 to 7). -/
def push_bg_row_loop (lo hi pal : UInt8) (pri flip : Bool) : Nat → Nat → Fifo → Fifo
  | 0, _, f => f
  | fuel + 1, i, f =>
    if i < 8 then
      let bit : UInt8 := if flip then i.toUInt8 else 7 - i.toUInt8
      let f := { f with
        bg_px := f.bg_px.set! i (((lo >>> bit) &&& (1 : UInt8)) ||| (((hi >>> bit) &&& (1 : UInt8)) <<< (1 : UInt8))),
        bg_pal := f.bg_pal.set! i pal,
        bg_pri := f.bg_pri.set! i pri }
      push_bg_row_loop lo hi pal pri flip fuel (i + 1) f
    else f

/-- `pixel::push_bg_row`. -/
def push_bg_row (_p : Ppu) (f : Fifo) (lo hi pal : UInt8) (pri flip : Bool) : Fifo :=
  push_bg_row_loop lo hi pal pri flip 8 0 { f with bg_size := 8, bg_read := 0 }

/-- `pixel::insert_blank_bg`. -/
def insert_blank_bg (_p : Ppu) (f : Fifo) : Fifo :=
  let r := (f.bg_read + 7) &&& 7
  let s := r.toNat
  { f with bg_read := r, bg_px := f.bg_px.set! s 0, bg_pal := f.bg_pal.set! s 0,
           bg_pri := f.bg_pri.set! s false, bg_size := 1 }

/-- The padding loop of `overlay_object_row` (`while ob_size < 8`). -/
def overlay_pad : Nat → Fifo → Fifo
  | 0, f => f
  | fuel + 1, f =>
    if f.ob_size < 8 then
      let s := ((f.ob_read + f.ob_size) &&& 7).toNat
      let f := { f with ob_px := f.ob_px.set! s 0, ob_pal := f.ob_pal.set! s 0,
                        ob_pri := f.ob_pri.set! s false, ob_order := f.ob_order.set! s 0,
                        ob_size := f.ob_size + 1 }
      overlay_pad fuel f
    else f

/-- The merging loop of `overlay_object_row` (`i` from 0 to 7). -/
def overlay_loop (lo hi pal : UInt8) (pri : Bool) (order : UInt8) (flip : Bool) :
    Nat → UInt8 → Fifo → Fifo
  | 0, _, f => f
  | fuel + 1, i, f =>
    if i < 8 then
      let bit := 7 - i
      let px := ((lo >>> bit) &&& (1 : UInt8)) ||| (((hi >>> bit) &&& (1 : UInt8)) <<< (1 : UInt8))
      let pos := if flip then 7 - i else i
      let s := ((f.ob_read + pos) &&& 7).toNat
      let f :=
        if px != 0 && (f.ob_px.get! s == 0 || f.ob_order.get! s > order) then
          { f with ob_px := f.ob_px.set! s px, ob_pal := f.ob_pal.set! s pal,
                   ob_pri := f.ob_pri.set! s pri, ob_order := f.ob_order.set! s order }
        else f
      overlay_loop lo hi pal pri order flip fuel (i + 1) f
    else f

/-- `pixel::overlay_object_row`. -/
def overlay_object_row (_p : Ppu) (f : Fifo) (lo hi pal : UInt8) (pri : Bool) (order : UInt8)
    (flip : Bool) : Fifo :=
  overlay_loop lo hi pal pri order flip 8 0 (overlay_pad 8 f)

/-- `pixel::ram_color`. -/
def ram_color (ram : ByteArray) (pal px : UInt8) : UInt16 :=
  let i := (pal.toNat &&& 7) * 8 + px.toNat * 2
  ((ram.get! i).toUInt16 ||| ((ram.get! (i + 1)).toUInt16 <<< 8)) &&& 0x7FFF

/-- `pixel::bg_color`. -/
def bg_color (p : Ppu) (f : Fifo) (pal px : UInt8) : UInt16 :=
  if p.cgb && !p.cgb_dmg then ram_color p.bg_pal pal px
  else
    let shade := (f.bgp >>> (px <<< 1)) &&& 3
    if p.cgb then p.dmg_colors[shade.toNat]! else shade.toUInt16

/-- `pixel::obj_color`. -/
def obj_color (p : Ppu) (f : Fifo) (pal px : UInt8) : UInt16 :=
  if p.cgb && !p.cgb_dmg then ram_color p.obj_pal pal px
  else
    let reg := if pal != 0 then f.obp1 else f.obp0
    let shade := (reg >>> (px <<< 1)) &&& 3
    if p.cgb then p.dmg_colors[4 + (pal.toNat &&& 1) * 4 + shade.toNat]! else shade.toUInt16

/-- `pixel::bg_color0`. -/
def bg_color0 (p : Ppu) (f : Fifo) : UInt16 := bg_color p f 0 0

/-- `pixel::fine_scroll`: the new FIFO and whether the pixel is kept. -/
def fine_scroll (_p : Ppu) (f : Fifo) : Fifo × Bool :=
  let pos := f.position_in_line
  if pos + 16 ≥ 8 then (f, true)
  else
    let scx := f.scx &&& 7
    if pos == 0xEF then ({ f with position_in_line := 0xF0 }, true)
    else if (pos &&& 7) == scx then ({ f with position_in_line := 0xF8 }, true)
    else if f.window_is_being_fetched && (pos &&& 7) == 6 && scx == 7 then
      ({ f with position_in_line := 0xF8 }, true)
    else if pos == 0xF7 then ({ f with position_in_line := 0xF0 }, false)
    else ({ f with line_has_fractional_scrolling := true }, true)

/-- `pixel::render` (SameBoy `render_pixel_if_possible`). -/
def render (p : Ppu) (f : Fifo) (v : Video) : Fifo × Video :=
  let n := f.n_vis
  if n != 0 && ((f.lcdc &&& 0x02) != 0 || p.cgb) && f.vis_x.get! (n - 1).toNat == 0 then (f, v)
  else if f.bg_size == 0 then (f, v)
  else
    let ins := f.insert_bg_pixel
    let s := f.bg_read.toNat
    let bpx : UInt8 := if ins then 0 else f.bg_px.get! s
    let bpal : UInt8 := if ins then 0 else f.bg_pal.get! s
    let bpri0 : Bool := if ins then false else f.bg_pri[s]!
    let f : Fifo := if ins then { f with insert_bg_pixel := false }
      else { f with bg_read := (f.bg_read + 1) &&& 7, bg_size := f.bg_size - 1 }
    let has : Bool := f.ob_size != (0 : UInt8)
    let os := f.ob_read.toNat
    let take := has && f.ob_px.get! os != 0 && (f.lcdc &&& 0x02) != 0
    let opx : UInt8 := if take then f.ob_px.get! os else 0
    let opal : UInt8 := if take then f.ob_pal.get! os else 0
    let bpri1 : Bool := if take then bpri0 || f.ob_pri[os]! else bpri0
    let f := if has then { f with ob_read := (f.ob_read + 1) &&& 7, ob_size := f.ob_size - 1 } else f
    let r := fine_scroll p f
    let f := r.1
    if !r.2 then (f, v)
    else
      let f := { f with window_is_being_fetched := false }
      if f.position_in_line ≥ 160 then ({ f with position_in_line := f.position_in_line + 1 }, v)
      else
        let bgoff := (f.lcdc &&& 0x01) == 0
        let cgbm := p.cgb && !p.cgb_dmg
        let bpri := if bgoff && cgbm then false else bpri1
        let bg_enabled := !(bgoff && !cgbm)
        let px := if bg_enabled then bpx else 0
        let draw_obj := if px != 0 && bpri then false else take
        let color := if draw_obj then obj_color p f opal opx else bg_color p f bpal px
        let v := v.put f.lcd_x.toUInt32 f.line.toUInt32 color
        ({ f with last_color := color, position_in_line := f.position_in_line + 1,
                  lcd_x := f.lcd_x + 1 }, v)

end Ratboy.Ppu.Fifo.Pixel
