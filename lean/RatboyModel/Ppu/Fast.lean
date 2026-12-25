/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
-- Derived from Gambatte-Speedrun r717 libgambatte/src/video* (GPL-2.0-only),
-- Copyright (C) 2007 sinamas and contributors.
import RatboyModel.Ppu.RenderBase
/-! Speed paths of the PPU timing core (`crates/ppu/src/fast.rt`). The tables and
`Fast.tile_word` are in `RenderBase.lean`, which `render.rt`'s leaves need. -/

namespace Ratboy.Ppu.Fast
open Ratboy.Ppu Ratboy.Ppu.Render

/-- `run_length`: how many tiles `render::whole_tile` would take one after the other. -/
def run_length (p : Core) : UInt32 :=
  let x0 := p.xpos.toUInt32
  if p.cycles < 7 || x0 + 8 ≥ XPOS_END then 0
  else
    let k := (XPOS_END - 9 - x0) / 8 + 1
    let kb := ((p.cycles - 7) / 8 + 1).toUInt64
    let k := if kb < k.toUInt64 then kb.toUInt32 else k
    let spx := (p.sp_x.get! p.next_sprite.toNat).toUInt32
    if spx < x0 + 8 then 0
    else
      let ks := (spx - x0 - 8) / 8 + 1
      let k := if ks < k then ks else k
      let wx := p.wx.toUInt32
      let wy_hit := p.we_master || (p.wy2 == p.ly && p.lcdc &&& 0x20 != 0)
      if wy_hit && wx < 167 && wx ≥ x0 then
        let kw := (wx - x0) / 8
        if kw < k then kw else k
      else k

/-- `map_addr(x)`: the map address `Tile::f0` fetches at `xpos == x`. -/
def map_addr (p : Core) (x : UInt32) : Nat :=
  if p.win_draw_state &&& WIN_DRAW_STARTED != 0 then
    let col := ((x.toNat + p.wscx.toNat) / 8) % 32
    win_map_row p + col
  else
    let lag : Nat := if p.cgb then 1 else 0
    let col := ((p.scx.toNat + x.toNat + 1 - lag) / 8) &&& 0x1F
    bg_map_row p + col

/-- `map_attrib(x)`. -/
def map_attrib (p : Core) (x : UInt32) : UInt8 := vram_at p (map_addr p x + 0x2000)

/-- `whole_tiles`. -/
def whole_tiles (p : Core) : Core × Bool :=
  let k := run_length p
  if k == 0 then (p, false)
  else
    let x0 := p.xpos.toUInt32
    let last := x0 + 8 * (k - 1)
    let tileword : UInt32 := if k ≥ 2 then 0 else p.ntileword >>> 16
    let p := { p with attrib := if k ≥ 2 then map_attrib p (last - 8) else p.nattrib }
    let a := map_addr p last
    let p := { p with reg1 := vram_at p a }
    let p := { p with nattrib := vram_at p (a + 0x2000) }
    let t := tile_addr p
    let p := { p with reg0 := vram_at p t }
    let r1 := vram_at p (t + 1)
    let p := { p with ntileword := Fast.tile_word p.reg0 r1 p.nattrib }
    let p := { p with endx := (last + 8).toUInt8 }
    let p := skip_pixels p (8 * k)
    let p := { p with tileword := tileword }
    let p := { p with cycles := p.cycles - 8 * k.toUInt64.toInt64 }
    ({ p with state := PState.Tile0 }, true)

/-- `sprite_load`: a sprite fetch (`LoadSprites::f0` to `f5`) at once, from `Tile::f5` where the
next sprite of the list starts at `xpos`, or from `LoadSprites::f0` itself. -/
def sprite_load (p : Core) : Core × Bool :=
  let from_tile := p.state == PState.Tile5
  if p.win_draw_state &&& WIN_DRAW_START != 0 || p.cycles < 5 || p.xpos ≥ p.endx then (p, false)
  else
    let nx := p.next_sprite.toNat
    if p.sp_x.get! nx != p.xpos || !(p.lcdc &&& 0x02 != 0 || p.cgb) then (p, false)
    else if !from_tile && p.current_sprite.toNat != nx then (p, false)
    else
      let p := { p with current_sprite := p.next_sprite }
      let pos := (p.sp_oampos.get! nx).toNat
      let p := { p with reg1 := oam_at p (pos + 2) }
      let p := { p with sp_attrib := p.sp_attrib.set! nx (oam_at p (pos + 3)) }
      let a := sprite_row_addr p
      let p := { p with reg0 := vram_at p a }
      let p := { p with reg1 := vram_at p (a + 1) }
      let p := { p with next_sprite := p.next_sprite + 1 }
      let p := { p with sp_word := p.sp_word.set! nx (Fast.tile_word p.reg0 p.reg1 (p.sp_attrib.get! nx)) }
      let p := { p with sp_x := p.sp_x.set! nx p.xpos }
      ({ p with cycles := p.cycles - 6, state := PState.Tile5 }, true)

/-- `tile_steps(s)`: the tile states from `Tile::f<s>` on, as far as the budget and the tile go, at
once, when no sprite or window start falls in the pixels they plot. -/
def tile_steps (p : Core) (s : UInt32) : Core × Bool :=
  if p.win_draw_state &&& WIN_DRAW_START != 0 || p.cycles < 0 then (p, false)
  else
    let x := p.xpos.toUInt32
    if x ≥ XPOS_END then (p, false)
    else
      let e : UInt32 := if s == 0 then (if XPOS_END ≤ x + 8 then XPOS_END else x + 8) else p.endx.toUInt32
      if e ≤ x then (p, false)
      else
        let pixels := e - x
        let room := p.cycles.toUInt64 + 1
        let n : UInt32 := if pixels.toUInt64 < room then pixels else room.toUInt32
        if (p.sp_x.get! p.next_sprite.toNat).toUInt32 < x + n then (p, false)
        else
          let wx := p.wx.toUInt32
          let wy_hit := p.we_master || (p.wy2 == p.ly && p.lcdc &&& 0x20 != 0)
          if wy_hit && wx < 167 && wx ≥ x && wx < x + n then (p, false)
          else
            let last := s + n - 1
            let p :=
              if s == 0 then
                let p := { p with tileword := p.ntileword, attrib := p.nattrib, endx := e.toUInt8 }
                let a := map_addr p x
                let p := { p with reg1 := vram_at p a }
                { p with nattrib := vram_at p (a + 0x2000) }
              else p
            let p := if s ≤ 2 && last ≥ 2 then { p with reg0 := tile_byte p false } else p
            let p :=
              if s ≤ 4 && last ≥ 4 then
                let r1 := tile_byte p true
                { p with ntileword := Fast.tile_word p.reg0 r1 p.nattrib }
              else p
            let p := skip_pixels p n
            if n == pixels && e ≥ XPOS_END then
              (xpos_end { p with cycles := p.cycles - (n.toUInt64.toInt64 - 1) }, true)
            else if n == pixels then
              ({ p with cycles := p.cycles - n.toUInt64.toInt64, state := PState.Tile0 }, true)
            else
              let k := if s + n ≤ 5 then s + n else 5
              let st : PState :=
                match k.toNat with
                | 1 => .Tile1
                | 2 => .Tile2
                | 3 => .Tile3
                | 4 => .Tile4
                | _ => .Tile5
              ({ p with cycles := p.cycles - n.toUInt64.toInt64, state := st }, true)

/-- `tile_state`: the fast path for the tile states, for a PPU that draws no pixels. -/
def tile_state (p : Core) : Core × Bool :=
  let s? : Option UInt32 :=
    match p.state with
    | .Tile0 => some 0
    | .Tile1 => some 1
    | .Tile2 => some 2
    | .Tile3 => some 3
    | .Tile4 => some 4
    | .Tile5 => some 5
    | _ => none
  match s? with
  | none => if p.state == PState.Load0 then sprite_load p else (p, false)
  | some s =>
    let sl := if s == 5 then sprite_load p else (p, false)
    if sl.2 then sl
    else
      let wt := if s == 0 && p.win_draw_state &&& WIN_DRAW_START == 0 then whole_tiles p else (p, false)
      if wt.2 then wt else tile_steps p s

end Ratboy.Ppu.Fast
