/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
-- Ported from SameBoy Core/display.c (MIT, Copyright (c) 2015-2024 Lior Halphon), as
-- crates/ppu/src/fifo/fetch.rt is; THIRD_PARTY_NOTICES.md.
import RatboyModel.Ppu.Fifo.Pixel
/-! The background/window fetcher (`fifo/fetch.rt`). Conventions: `Types.lean`. -/

namespace Ratboy.Ppu.Fifo.Fetch
open Ratboy.Ppu

def GET_TILE_T1 : UInt8 := 0
def GET_TILE_T2 : UInt8 := 1
def LOW_T1 : UInt8 := 2
def LOW_T2 : UInt8 := 3
def HIGH_T1 : UInt8 := 4
def HIGH_T2 : UInt8 := 5
def PUSH : UInt8 := 6

/-- `fetch::vram_read`. -/
def vram_read (p : Ppu) (addr : UInt16) : UInt8 :=
  let a := (addr &&& 0x3FFF).toNat
  if a < p.vram.size then p.vram.get! a else 0

/-- `fetch::fetcher_y`. -/
def fetcher_y (_p : Ppu) (f : Fifo) : UInt8 :=
  if f.wx_triggered then f.window_y else f.line + f.scy

/-- `fetch::update_wx_glitch` (SameBoy `GB_update_wx_glitch`). -/
def update_wx_glitch (p : Ppu) (f : Fifo) : Fifo :=
  if !p.cgb then f
  else if (f.lcdc &&& 0x20) == 0 || !f.wy_triggered then { f with cgb_wx_glitch := false }
  else
    let pos := f.position_in_line
    if f.wx == 0 then
      { f with cgb_wx_glitch := pos + 16 ≤ 8 || (pos == 0xF9 && f.line_has_fractional_scrolling) }
    else
      let fetching : UInt8 := if f.window_is_being_fetched then 1 else 0
      { f with cgb_wx_glitch := pos + 7 + fetching == f.wx }

/-- `fetch::get_tile_t1`. -/
def get_tile_t1 (p : Ppu) (f : Fifo) : Fifo :=
  let f := update_wx_glitch p f
  let lcdc := f.lcdc
  let f : Fifo := if (lcdc &&& 0x20) == 0 then { f with wx_triggered := false } else f
  let wt := f.wx_triggered
  let map : UInt16 :=
    if ((lcdc &&& 0x08) != 0 && !wt) || ((lcdc &&& 0x40) != 0 && wt) then 0x1C00 else 0x1800
  let y := fetcher_y p f
  let pos := f.position_in_line
  let x : UInt8 :=
    if wt then f.window_tile_x
    else if pos + 16 < 8 then f.scx >>> 3
    else
      let lag : UInt8 := if p.cgb && !f.during_object_fetch then 1 else 0
      ((f.scx + pos + 8 - lag) >>> 3) &&& 0x1F
  { f with tile_index_addr := map + x.toUInt16 + (y.toUInt16 / 8) * 32,
           fetcher_state := GET_TILE_T2 }

/-- `fetch::get_tile_t2`. -/
def get_tile_t2 (p : Ppu) (f : Fifo) : Fifo :=
  let f : Fifo :=
    if !p.cgb && f.wx_triggered && (f.lcdc &&& 0x20) == 0 then get_tile_t1 p f else f
  let f : Fifo :=
    if !f.cgb_wx_glitch then
      let a := f.tile_index_addr
      { f with cur_tile := vram_read p a,
               cur_attr := if p.cgb && !p.cgb_dmg then vram_read p (a + 0x2000) else 0 }
    else f
  { f with fetcher_state := LOW_T1 }

/-- `fetch::data_t1`. -/
def data_t1 (p : Ppu) (f : Fifo) (high : Bool) : Fifo :=
  let f := update_wx_glitch p f
  let y := fetcher_y p f
  let f : Fifo := { f with last_tileset := (f.lcdc &&& 0x10) != 0 }
  let t := f.cur_tile.toUInt16
  let addr0 : UInt16 := if f.last_tileset || (t &&& 0x80) != 0 then t * 16 else 0x1000 + t * 16
  let attr := f.cur_attr
  let addr : UInt16 := if (attr &&& 0x08) != 0 then addr0 + 0x2000 else addr0
  let flip : UInt8 := if (attr &&& 0x40) != 0 then 7 else 0
  let extra : UInt16 := if high then 1 else 0
  { f with tile_data_addr := addr + ((y &&& 7) ^^^ flip).toUInt16 * 2 + extra,
           fetcher_state := if high then HIGH_T2 else LOW_T2 }

/-- `fetch::tile_sel_glitch_data`: `(value, use it)`. -/
def tile_sel_glitch_data (_p : Ppu) (f : Fifo) : UInt8 × Bool :=
  if f.last_tileset then (f.cur_tile, (f.cur_tile &&& 0x80) == 0)
  else (f.data_for_sel_glitch, true)

/-- `fetch::low_t2`. -/
def low_t2 (p : Ppu) (f : Fifo) : Fifo :=
  let f : Fifo := { f with fetcher_state := HIGH_T1 }
  if f.cgb_wx_glitch then { f with cur_data := f.cur_data.set! 0 (f.cur_data.get! 1) }
  else
    let g := tile_sel_glitch_data p f
    let used : Bool := f.tile_sel_glitch && g.2
    let f : Fifo := if f.tile_sel_glitch then { f with cur_data := f.cur_data.set! 0 g.1 } else f
    let a := f.tile_data_addr
    let f : Fifo := if !used then { f with cur_data := f.cur_data.set! 0 (vram_read p a) } else f
    if f.last_tileset && f.tile_sel_glitch then { f with data_for_sel_glitch := vram_read p a }
    else f

/-- `fetch::push`: pushes the fetched row once the background FIFO is empty. -/
def push (p : Ppu) (f : Fifo) : Fifo :=
  let f : Fifo := { f with fetcher_state := PUSH }
  if f.bg_size > 0 then f
  else
    let glitch : Bool := f.wy_triggered && (f.lcdc &&& 0x20) == 0 && !p.cgb
      && !f.disable_window_pixel_insertion_glitch
    let logical0 := f.position_in_line + 7
    let logical : UInt8 := if logical0 > 167 then 0 else logical0
    if glitch && f.wx == logical then Pixel.insert_blank_bg p f
    else
      let a := f.cur_attr
      let f := Pixel.push_bg_row p f (f.cur_data.get! 0) (f.cur_data.get! 1) (a &&& 7)
        ((a &&& 0x80) != 0) ((a &&& 0x20) != 0)
      { f with fetcher_state := GET_TILE_T1 }

/-- `fetch::high_t2`. -/
def high_t2 (p : Ppu) (f : Fifo) : Fifo :=
  if f.cgb_wx_glitch then
    let f : Fifo := { f with cur_data := f.cur_data.set! 1 (f.cur_data.get! 0), fetcher_state := PUSH }
    if f.wx_triggered then { f with window_tile_x := (f.window_tile_x + 1) &&& 0x1F } else f
  else
    let g := tile_sel_glitch_data p f
    let used : Bool := f.tile_sel_glitch && g.2
    let f : Fifo := if f.tile_sel_glitch then { f with cur_data := f.cur_data.set! 1 g.1 } else f
    let a := f.tile_data_addr
    let f : Fifo :=
      if !used then
        let vv := vram_read p a
        let f : Fifo := { f with cur_data := f.cur_data.set! 1 vv }
        if f.last_tileset then { f with data_for_sel_glitch := vv } else f
      else f
    let f : Fifo :=
      if f.last_tileset && f.tile_sel_glitch then { f with data_for_sel_glitch := vram_read p a }
      else f
    let f : Fifo :=
      if f.wx_triggered then { f with window_tile_x := (f.window_tile_x + 1) &&& 0x1F } else f
    push p f

/-- `fetch::advance`: one dot of the fetcher. -/
def advance (p : Ppu) (f : Fifo) : Fifo :=
  match f.fetcher_state.toNat with
  | 0 => get_tile_t1 p f
  | 1 => get_tile_t2 p f
  | 2 => data_t1 p f false
  | 3 => low_t2 p f
  | 4 => data_t1 p f true
  | 5 => high_t2 p f
  | _ => push p f

/-- `fetch::object_line_address`. -/
def object_line_address (p : Ppu) (f : Fifo) (y tile flags : UInt8) : UInt16 :=
  let tall := (f.lcdc &&& 0x04) != 0
  let mask : UInt8 := if tall then 0x0F else 0x07
  let row0 := (f.line - y) &&& mask
  let row : UInt8 := if (flags &&& 0x40) != 0 then row0 ^^^ mask else row0
  let t : UInt8 := if tall then tile &&& 0xFE else tile
  let addr : UInt16 := t.toUInt16 * 16 + row.toUInt16 * 2
  if p.cgb && !p.cgb_dmg && (flags &&& 0x08) != 0 then addr + 0x2000 else addr

/-- `fetch::vram_byte`. -/
def vram_byte (p : Ppu) (addr : UInt16) : UInt8 := vram_read p addr

end Ratboy.Ppu.Fifo.Fetch
