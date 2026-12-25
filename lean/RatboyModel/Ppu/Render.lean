/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
-- Derived from Gambatte-Speedrun r717 libgambatte/src/video* (GPL-2.0-only),
-- Copyright (C) 2007 sinamas and contributors.
import RatboyModel.Ppu.Fast
import RatboyModel.Ppu.Sprites
import RatboyModel.Ppu.Palette
/-! The PPU proper (`crates/ppu/src/render.rt`, Gambatte r717 `video/ppu.cpp`): a per-cycle state
machine with a cycle budget. The leaves that `fast.rt` also calls are in `RenderBase.lean`; the
definitions here are in dependency order (the state functions, then `dispatch`, `run`, `update`). -/

namespace Ratboy.Ppu.Render
open Ratboy.Ppu

-- ---- Mode 2 ----

/-- `m2_ly0` (`M2_Ly0::f0`). -/
def m2_ly0 (p : Core) : Core :=
  let p := { p with we_master := win_en p && p.wy == 0, win_ypos := 0xFF }
  let wait := m3_start_line_cycle p - we_master_check_ly0 p
  next_call p wait PState.M3StartF0

/-- `m2_lynon0_f0` (`M2_LyNon0::f0`, line cycle 450). -/
def m2_lynon0_f0 (p : Core) : Core :=
  let p := if win_en p && p.ly == p.wy then { p with we_master := true } else p
  next_call p (WE_MASTER_AFTER - WE_MASTER_PRIOR) PState.M2LyNon0F1

/-- `m2_lynon0_f1` (`M2_LyNon0::f1`, line cycle 454). -/
def m2_lynon0_f1 (p : Core) : Core :=
  let p := if win_en p && p.ly.toUInt32 + 1 == p.wy.toUInt32 then { p with we_master := true } else p
  let wait := 456 - WE_MASTER_AFTER + m3_start_line_cycle p
  next_call p wait PState.M3StartF0

-- ---- M3Start ----

/-- `m3_start_f0` (`M3Start::f0`). -/
def m3_start_f0 (p : Core) : Core :=
  let p := { p with xpos := 0 }
  let p :=
    if p.win_draw_state &&& WIN_DRAW_START != 0 && win_en p then
      { p with win_draw_state := WIN_DRAW_STARTED, wscx := 8 + (p.scx &&& 7),
               win_ypos := p.win_ypos + 1 }
    else { p with win_draw_state := 0 }
  { p with state := PState.M3StartF1 }

/-- The loop of `m3_start_f1`; the `Bool` is true when the function returned from inside it. -/
def m3_start_f1_loop : Nat → Core → Core × Bool
  | 0, p => (p, false)
  | fuel + 1, p =>
    if p.xpos.toUInt32 < MAX_M3START_CYCLES then
      if (p.xpos &&& 7) == (p.scx &&& 7) then (p, false)
      else
        let phase := p.xpos &&& 7
        let p :=
          if phase == 0 then
            if p.win_draw_state &&& WIN_DRAW_STARTED != 0 then
              fetch_map p (win_map_row p + (p.wscx.toNat / 8) % 32)
            else
              fetch_map p (bg_map_row p + p.scx.toNat / 8)
          else if phase == 2 then { p with reg0 := tile_byte p false }
          else if phase == 4 then
            let r1 := tile_byte p true
            { p with ntileword := tile_word p.reg0 r1 p.nattrib }
          else p
        let p := { p with xpos := p.xpos + 1, cycles := p.cycles - 1 }
        if p.cycles < 0 then (p, true) else m3_start_f1_loop fuel p
    else (p, false)

/-- The loop of `load_sprite_list`. -/
def load_sprite_list_loop (ly n : Nat) : Nat → Nat → Core → Core
  | 0, _, p => p
  | fuel + 1, i, p =>
    if i < n then
      let pos := (p.sprite_map.get! (ly * 10 + i)).toNat
      let spy := p.oam_buf.get! pos
      let spx := p.oam_buf.get! (pos + 1)
      let p := { p with sp_x := p.sp_x.set! i spx,
                        sp_line := p.sp_line.set! i (p.ly + 16 - spy),
                        sp_oampos := p.sp_oampos.set! i (pos * 2).toUInt8,
                        sp_word := p.sp_word.set! i 0 }
      load_sprite_list_loop ly n fuel (i + 1) p
    else p

/-- `load_sprite_list`. -/
def load_sprite_list (p : Core) : Core :=
  let ly := p.ly.toNat
  let p := Sprites.ensure_sorted p ly
  let n := Sprites.num_sprites p ly
  let p := load_sprite_list_loop ly n n 0 p
  { p with sp_x := p.sp_x.set! n 0xFF, next_sprite := 0 }

/-- `m3_start_f1` (`M3Start::f1`). -/
def m3_start_f1 (p : Core) : Core :=
  let r := m3_start_f1_loop 80 p
  let p := r.1
  if r.2 then p
  else
    let p := load_sprite_list p
    let p := { p with xpos := 0, endx := 8 - (p.scx &&& 7) }
    let nx := match (p.scx &&& 7).toNat with
      | 0 => PState.Tile0
      | 1 => PState.Tile1
      | 2 => PState.Tile2
      | 3 => PState.Tile3
      | 4 => PState.Tile4
      | _ => PState.Tile5
    let c : Int64 := if p.cgb then 0 else 1
    let first := (p.sp_x.get! 0).toUInt32
    next_call p (c + (x0_sprite_wait p first).toUInt64.toInt64) nx

-- ---- Pixels ----

/-- The loop of `mix_sprites`: (state, spdata, attrib, min_id). -/
def mix_loop (xpos : Int32) : Nat → Int32 → Core → UInt32 → UInt8 → UInt32 → Core × UInt32 × UInt8 × UInt32
  | 0, _, p, spdata, attrib, min_id => (p, spdata, attrib, min_id)
  | fuel + 1, i, p, spdata, attrib, min_id =>
    if i ≥ 0 && (p.sp_x.get! i.toInt.toNat).toNat.toInt32 > xpos - 8 then
      let k := i.toInt.toNat
      let d := p.sp_word[k]! &&& 3
      let take := if p.cgb then d != 0 && (p.sp_oampos.get! k).toUInt32 < min_id else d != 0
      let spdata := if take then d else spdata
      let attrib := if take then p.sp_attrib.get! k else attrib
      let min_id := if take && p.cgb then (p.sp_oampos.get! k).toUInt32 else min_id
      let p := { p with sp_word := p.sp_word.set! k (p.sp_word[k]! >>> 2) }
      mix_loop xpos fuel (i - 1) p spdata attrib min_id
    else (p, spdata, attrib, min_id)

/-- `mix_sprites(first, xpos, twdata, bg)`. -/
def mix_sprites (p : Core) (first xpos : Int32) (twdata : UInt32) (bg : UInt16) : Core × UInt16 :=
  let r := mix_loop xpos (first.toInt.toNat + 1) first p 0 0 0xFF
  let p := r.1
  let spdata := r.2.1
  let attrib := r.2.2.1
  if spdata == 0 || !obj_en p then (p, bg)
  else if p.cgb then
    let behind := (attrib ||| p.attrib) &&& 0x80 != 0
    if !behind || twdata == 0 || p.lcdc &&& 1 == 0 then (p, Palette.cgb_sp_color p attrib spdata)
    else (p, bg)
  else if attrib &&& 0x80 == 0 || twdata == 0 then
    let base : Nat := if attrib &&& 0x10 != 0 then 4 else 0
    (p, p.sp_palette[base + spdata.toNat]!)
  else (p, bg)

/-- The loop of `shift_sprites`. -/
def shift_loop (xpos : Int32) : Nat → Int32 → Core → Core
  | 0, _, p => p
  | fuel + 1, i, p =>
    if i ≥ 0 && (p.sp_x.get! i.toInt.toNat).toNat.toInt32 > xpos - 8 then
      let k := i.toInt.toNat
      shift_loop xpos fuel (i - 1) { p with sp_word := p.sp_word.set! k (p.sp_word[k]! >>> 2) }
    else p

/-- `shift_sprites(first, xpos)`. -/
def shift_sprites (p : Core) (first xpos : Int32) : Core :=
  shift_loop xpos (first.toInt.toNat + 1) first p

/-- `plot_pixel` (`plotPixel`). -/
def plot_pixel (p : Core) : Core :=
  let xpos := p.xpos.toNat.toInt32
  let tileword := p.tileword
  let wy_hit := p.we_master || (p.wy2 == p.ly && win_en p)
  let p :=
    if p.wx.toNat.toInt32 == xpos && wy_hit && xpos < 167 then
      if p.win_draw_state == 0 && win_en p then
        { p with win_draw_state := WIN_DRAW_START ||| WIN_DRAW_STARTED, win_ypos := p.win_ypos + 1 }
      else if !p.cgb && (p.win_draw_state == 0 || xpos == 166) then
        { p with win_draw_state := p.win_draw_state ||| WIN_DRAW_START }
      else p
    else p
  let mask : UInt32 := if p.lcdc &&& 1 != 0 || p.cgb then 3 else 0
  let twdata := tileword &&& mask
  let i := p.next_sprite.toNat.toInt32 - 1
  let p :=
    if !p.r717_pixels then shift_sprites p i xpos
    else
      let pixel := p.bg_palette[twdata.toNat + (p.attrib &&& 7).toNat * 4]!
      let r : Core × UInt16 :=
        if i ≥ 0 && (p.sp_x.get! i.toInt.toNat).toNat.toInt32 > xpos - 8 then
          mix_sprites p i xpos twdata pixel
        else (p, pixel)
      let p := r.1
      let pixel := r.2
      if xpos ≥ 8 then p.push_pixel (xpos - 8).toUInt32 p.fb_line.toUInt32 pixel else p
  { p with xpos := p.xpos + 1, tileword := tileword >>> 2 }

/-- The skip loop of `plot_pixel_if_no_sprite` and `tile_f5` (at most 11). -/
def skip_sprites_at_x : Nat → Core → Core
  | 0, p => p
  | fuel + 1, p =>
    if p.sp_x.get! p.next_sprite.toNat == p.xpos then
      skip_sprites_at_x fuel { p with next_sprite := p.next_sprite + 1 }
    else p

/-- `plot_pixel_if_no_sprite`. -/
def plot_pixel_if_no_sprite (p : Core) : Core :=
  if p.sp_x.get! p.next_sprite.toNat == p.xpos then
    if !(obj_en p || p.cgb) then plot_pixel (skip_sprites_at_x 11 p) else p
  else plot_pixel p

/-- `check_win`: true when the state has switched to `StartWindowDraw::f0`. -/
def check_win (p : Core) : Core × Bool :=
  if p.win_draw_state &&& WIN_DRAW_START == 0 then (p, false)
  else
    let r := win_start_req p p.xpos.toUInt32 p.win_draw_state
    let p := { p with win_draw_state := r.2 }
    if r.1 then ({ p with state := PState.Win0 }, true) else (p, false)

/-- `end_of_tile`. -/
def end_of_tile (p : Core) : Core :=
  if p.xpos.toUInt32 < XPOS_END then next_call p 1 PState.Tile0 else xpos_end p

-- ---- M3Loop::Tile ----

/-- `tile_inc(next)`. -/
def tile_inc (p : Core) (nx : PState) : Core :=
  let p := plot_pixel_if_no_sprite p
  if p.xpos.toUInt32 == XPOS_END then xpos_end p else next_call p 1 nx

/-- The loop of `whole_tile` (r717 pixels on): 8 calls of `plot_pixel`. -/
def plot_n : Nat → Core → Core
  | 0, p => p
  | n + 1, p => plot_n n (plot_pixel p)

/-- `whole_tile`. -/
def whole_tile (p : Core) : Core × Bool :=
  let x := p.xpos.toUInt32
  if p.cycles < 7 || x + 8 ≥ XPOS_END then (p, false)
  else if (p.sp_x.get! p.next_sprite.toNat).toUInt32 < x + 8 then (p, false)
  else
    let wx := p.wx.toUInt32
    let wy_hit := p.we_master || (p.wy2 == p.ly && win_en p)
    if wy_hit && wx ≥ x && wx < x + 8 && wx < 167 then (p, false)
    else
      let p := { p with tileword := p.ntileword, attrib := p.nattrib, endx := (x + 8).toUInt8 }
      let p :=
        if p.win_draw_state &&& WIN_DRAW_STARTED != 0 then
          let col := ((x.toNat + p.wscx.toNat) / 8) % 32
          fetch_map p (win_map_row p + col)
        else
          let lag : Nat := if p.cgb then 1 else 0
          let col := ((p.scx.toNat + x.toNat + 1 - lag) / 8) &&& 0x1F
          fetch_map p (bg_map_row p + col)
      let p := { p with reg0 := tile_byte p false }
      let r1 := tile_byte p true
      let next_word := tile_word p.reg0 r1 p.nattrib
      let p := if p.r717_pixels then plot_n 8 p else skip_pixels p 8
      ({ p with ntileword := next_word, cycles := p.cycles - 8, state := PState.Tile0 }, true)

/-- `tile_f0` (`Tile::f0`). -/
def tile_f0 (p : Core) : Core :=
  let cw := check_win p
  if cw.2 then cw.1
  else
    let p := cw.1
    let fastr : Core × Bool := if p.r717_pixels then whole_tile p else (p, false)
    if fastr.2 then fastr.1
    else
      let p := fastr.1
      let endx := if XPOS_END ≤ p.xpos.toUInt32 + 8 then XPOS_END else p.xpos.toUInt32 + 8
      let p := { p with tileword := p.ntileword, attrib := p.nattrib, endx := endx.toUInt8 }
      let p :=
        if p.win_draw_state &&& WIN_DRAW_STARTED != 0 then
          let col := ((p.xpos.toNat + p.wscx.toNat) / 8) % 32
          fetch_map p (win_map_row p + col)
        else
          let lag : Nat := if p.cgb then 1 else 0
          let col := ((p.scx.toNat + p.xpos.toNat + 1 - lag) / 8) &&& 0x1F
          fetch_map p (bg_map_row p + col)
      tile_inc p PState.Tile1

/-- `tile_simple(next)` (`Tile::f1`, `f3`). -/
def tile_simple (p : Core) (nx : PState) : Core :=
  let cw := check_win p
  if cw.2 then cw.1 else tile_inc cw.1 nx

/-- `tile_f2`. -/
def tile_f2 (p : Core) : Core :=
  let cw := check_win p
  if cw.2 then cw.1
  else
    let p := cw.1
    tile_inc { p with reg0 := tile_byte p false } PState.Tile3

/-- `tile_f4`. -/
def tile_f4 (p : Core) : Core :=
  let cw := check_win p
  if cw.2 then cw.1
  else
    let p := cw.1
    let r1 := tile_byte p true
    let p := { p with ntileword := tile_word p.reg0 r1 p.nattrib }
    let p := plot_pixel_if_no_sprite p
    if p.xpos.toUInt32 == XPOS_END then xpos_end p else next_call p 1 PState.Tile5

/-- The loop of `tile_f5` (at most 512 iterations). -/
def tile_f5_loop (endx : UInt8) : Nat → Core → Core
  | 0, p => p
  | fuel + 1, p =>
    let cw := check_win p
    if cw.2 then cw.1
    else
      let p := cw.1
      let atSprite := p.sp_x.get! p.next_sprite.toNat == p.xpos
      if atSprite && (obj_en p || p.cgb) then
        { p with current_sprite := p.next_sprite, state := PState.Load0 }
      else
        let p := if atSprite then skip_sprites_at_x 11 p else p
        let p := plot_pixel p
        if p.xpos == endx then
          if endx.toUInt32 < XPOS_END then next_call p 1 PState.Tile0 else xpos_end p
        else
          let p := { p with cycles := p.cycles - 1 }
          if p.cycles < 0 then p else tile_f5_loop endx fuel p

/-- `tile_f5` (`Tile::f5`). -/
def tile_f5 (p : Core) : Core :=
  let endx := p.endx
  tile_f5_loop endx 512 { p with state := PState.Tile5 }

-- ---- M3Loop::LoadSprites ----

/-- `load_inc(next)`. -/
def load_inc (p : Core) (nx : PState) : Core :=
  let p := plot_pixel_if_no_sprite p
  if p.xpos == p.endx then end_of_tile p else next_call p 1 nx

/-- `load_f0`. -/
def load_f0 (p : Core) : Core :=
  let p := { p with reg1 := oam_at p ((p.sp_oampos.get! (cur p)).toNat + 2) }
  next_call p 1 PState.Load1

/-- `load_f1`. -/
def load_f1 (p : Core) : Core :=
  let cw := check_win p
  if cw.2 then cw.1
  else
    let p := cw.1
    let c := cur p
    let p := { p with sp_attrib := p.sp_attrib.set! c (oam_at p ((p.sp_oampos.get! c).toNat + 3)) }
    load_inc p PState.Load2

/-- `load_byte(high)` (`LoadSprites::f2`, `f4`). -/
def load_byte (p : Core) (high : Bool) : Core :=
  let cw := check_win p
  if cw.2 then cw.1
  else
    let p := cw.1
    let a := sprite_row_addr p
    if high then load_inc { p with reg1 := vram_at p (a + 1) } PState.Load5
    else load_inc { p with reg0 := vram_at p a } PState.Load3

/-- `load_f3`. -/
def load_f3 (p : Core) : Core :=
  let cw := check_win p
  if cw.2 then cw.1 else load_inc cw.1 PState.Load4

/-- `load_f5`: the sprite joins the list of sprites being drawn. -/
def load_f5 (p : Core) : Core :=
  let cw := check_win p
  if cw.2 then cw.1
  else
    let p := plot_pixel_if_no_sprite cw.1
    let c := cur p
    let same := c == p.next_sprite.toNat
    let entry := if same then c else p.next_sprite.toNat - 1
    let p :=
      if same then { p with next_sprite := p.next_sprite + 1 }
      else
        { p with sp_x := p.sp_x.set! entry (p.sp_x.get! c),
                 sp_oampos := p.sp_oampos.set! entry (p.sp_oampos.get! c),
                 sp_line := p.sp_line.set! entry (p.sp_line.get! c),
                 sp_attrib := p.sp_attrib.set! entry (p.sp_attrib.get! c) }
    let a := p.sp_attrib.get! entry
    let p := { p with sp_word := p.sp_word.set! entry (tile_word p.reg0 p.reg1 a) }
    let p := { p with sp_x := p.sp_x.set! entry p.xpos }
    if p.xpos == p.endx then end_of_tile p else next_call p 1 PState.Tile5

-- ---- M3Loop::StartWindowDraw ----

/-- `win_inc(next)`. -/
def win_inc (p : Core) (nx : PState) : Core :=
  if !win_en p && p.cgb then
    let p := plot_pixel_if_no_sprite p
    if p.xpos == p.endx then end_of_tile p else next_call p 1 nx
  else next_call p 1 nx

/-- `win_f0` (`StartWindowDraw::f0`). -/
def win_f0 (p : Core) : Core :=
  let p :=
    if p.xpos == p.endx then
      let endx := if XPOS_END ≤ p.xpos.toUInt32 + 8 then XPOS_END else p.xpos.toUInt32 + 8
      { p with tileword := p.ntileword, attrib := p.nattrib, endx := endx.toUInt8 }
    else p
  let p := { p with wscx := 8 - p.xpos }
  let p :=
    if p.win_draw_state &&& WIN_DRAW_STARTED != 0 then fetch_map p (win_map_row p)
    else fetch_map p (bg_map_row p)
  if wx0_extra p p.xpos.toNat.toInt32 p.win_draw_state != 0 then next_call p 2 PState.Win1
  else win_inc p PState.Win1

/-- `win_f2`. -/
def win_f2 (p : Core) : Core :=
  win_inc { p with reg0 := tile_byte p false } PState.Win3

/-- `win_f4`. -/
def win_f4 (p : Core) : Core :=
  let r1 := tile_byte p true
  win_inc { p with ntileword := tile_word p.reg0 r1 p.nattrib } PState.Win5

-- ---- The driver ----

/-- `dispatch`. -/
def dispatch_state (p : Core) : Core :=
  match p.state with
  | .M2Ly0 => m2_ly0 p
  | .M2LyNon0F0 => m2_lynon0_f0 p
  | .M2LyNon0F1 => m2_lynon0_f1 p
  | .M3StartF0 => m3_start_f0 p
  | .M3StartF1 => m3_start_f1 p
  | .Tile0 => tile_f0 p
  | .Tile1 => tile_simple p .Tile2
  | .Tile2 => tile_f2 p
  | .Tile3 => tile_simple p .Tile4
  | .Tile4 => tile_f4 p
  | .Tile5 => tile_f5 p
  | .Load0 => load_f0 p
  | .Load1 => load_f1 p
  | .Load2 => load_byte p false
  | .Load3 => load_f3 p
  | .Load4 => load_byte p true
  | .Load5 => load_f5 p
  | .Win0 => win_f0 p
  | .Win1 => win_inc p .Win2
  | .Win2 => win_f2 p
  | .Win3 => win_inc p .Win4
  | .Win4 => win_f4 p
  | .Win5 => win_inc p .Tile0

/-- `dispatch`: without r717's pixels the tile states take a fast path when they can
(`Fast.tile_state`, the same state); else the state runs itself (`dispatch_state`, the `match`). -/
def dispatch (p : Core) : Core :=
  let f := if !p.r717_pixels then Fast.tile_state p else (p, false)
  if f.2 then f.1 else dispatch_state p

/-- The loop of `run` (`guard < 100000`). -/
def run_loop : Nat → Core → Core
  | 0, p => p
  | fuel + 1, p => if p.cycles ≥ 0 then run_loop fuel (dispatch p) else p

/-- `run`: runs states while the budget lasts. -/
def run (p : Core) : Core := run_loop 100000 p

/-- `update(cc)` (`PPU::update`). -/
def update (p : Core) (cc : UInt64) : Core :=
  let diff := (cc - p.now).toInt64
  let cycles := if p.ds then diff >>> 1 else diff
  let p := { p with now := p.now + shl_ds p cycles.toUInt64 }
  let p := { p with cycles := p.cycles + cycles }
  if p.cycles ≥ 0 then run { p with fb_line := p.ly } else p

-- ---- LCDC ----

/-- `set_lcdc(lcdc, cc)` (`PPU::setLcdc`). -/
def set_lcdc (p : Core) (lcdc : UInt8) (cc : UInt64) : Core :=
  let rising := (p.lcdc ^^^ lcdc) &&& lcdc &&& 0x80 != 0
  let p :=
    if rising then
      let p := { p with now := cc, last_m0_time := 0 }
      let p := Lycnt.reset p 0 cc
      let p := Sprites.enable_display p cc
      let p := { p with we_master := lcdc &&& 0x20 != 0 && p.wy == 0, win_draw_state := 0,
                        state := PState.M3StartF0 }
      { p with cycles := Int64.neg (m3_start_line_cycle p + 2) }
    else if (p.lcdc ^^^ lcdc) &&& 0x20 != 0 then
      if lcdc &&& 0x20 == 0 then
        if p.win_draw_state == WIN_DRAW_STARTED || p.xpos.toUInt32 == XPOS_END then
          { p with win_draw_state := p.win_draw_state &&& ~~~WIN_DRAW_STARTED }
        else p
      else if p.win_draw_state == WIN_DRAW_START then
        { p with win_draw_state := p.win_draw_state ||| WIN_DRAW_STARTED, win_ypos := p.win_ypos + 1 }
      else p
    else p
  let p :=
    if (p.lcdc ^^^ lcdc) &&& 0x04 != 0 then
      let p := if p.lcdc &&& lcdc &&& 0x80 != 0 then Sprites.change p cc else p
      { p with large_sprites_src := lcdc &&& 0x04 != 0 }
    else p
  { p with lcdc := lcdc }

end Ratboy.Ppu.Render
