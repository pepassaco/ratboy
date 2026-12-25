/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
-- Derived from Gambatte-Speedrun r717 libgambatte/src/video* (GPL-2.0-only),
-- Copyright (C) 2007 sinamas and contributors.
import RatboyModel.Ppu.Render
/-! When will the PPU reach a given x? (`crates/ppu/src/predict.rt`; Gambatte r717 `ppu.cpp`
`predictCyclesUntilXpos_*`, `PPU::predictedNextXposTime`.) The functions take `&mut Core` in Rattle
(they sort sprite lists), so they return the state with the cycle count.

The recursive functions (`tile`, `win`, `next_line`, `m2_*`, `m3_start_*`) call each other; in
Rattle the chain is bounded (at most one `next_line` and two window starts per prediction), so here
they carry a fuel argument, started at `FUEL` (far above the longest chain, about 12 calls); with no
fuel left they return the cycles so far, which never happens. -/

namespace Ratboy.Ppu.Predict
open Ratboy.Ppu Ratboy.Ppu.Render

def FUEL : Nat := 64

def win_en (p : Core) : Bool := p.lcdc &&& 0x20 != 0

def obj_en (p : Core) : Bool := p.lcdc &&& 0x02 != 0

def min_i32 (a b : Int32) : Int32 := if a < b then a else b

/-- `u8 as i32`. -/
def i32 (x : UInt8) : Int32 := x.toNat.toInt32

/-- `Pos`: the part of a line the tile loop predicts, from a given position. -/
structure Pos where
  xpos : Int32
  endx : Int32
  ly : UInt8
  next_sprite : Nat
  we_master : Bool
  wds : UInt8
  fno : Int32

/-- The loop of `add_sprite_cycles`: (k, prev, sum). -/
def add_loop (p : Core) (ly end_ : Nat) (max_spx first_tile_x : UInt32) :
    Nat → Nat → UInt32 → Int32 → Nat × Int32
  | 0, k, _, sum => (k, sum)
  | fuel + 1, k, prev, sum =>
    if k < end_ then
      let spx := (p.oam_buf.get! ((p.sprite_map.get! (ly * 10 + k)).toNat + 1)).toUInt32
      if spx > max_spx then (k, sum)
      else
        let rel := spx - first_tile_x
        let dist := (rel % 8).toInt32
        let tile_no := rel &&& ~~~7
        let cycles : Int32 := if dist < 5 && tile_no != prev then 11 - dist else 6
        add_loop p ly end_ max_spx first_tile_x fuel (k + 1) tile_no (sum + cycles)
    else (k, sum)

/-- `add_sprite_cycles(ly, start, end, max_spx, first_tile_x, prev_tile, acc)`: the Rattle
`&mut u32` accumulator is returned second. -/
def add_sprite_cycles (p : Core) (ly start end_ : Nat) (max_spx first_tile_x prev_tile : UInt32)
    (acc : UInt32) : Nat × UInt32 :=
  let r := add_loop p ly end_ max_spx first_tile_x (end_ - start) start prev_tile 0
  (r.1, acc + r.2.toUInt32)

/-- `tile_sprites(pos, nwx, tx, c)`. -/
def tile_sprites (p : Core) (pos : Pos) (nwx tx : Int32) (c : UInt32) : Core × UInt32 :=
  let ly := pos.ly.toNat
  let p := Sprites.ensure_sorted p ly
  let end_ := Sprites.num_sprites p ly
  let k := pos.next_sprite
  if k ≥ end_ then (p, c)
  else
    let spx := i32 (p.oam_buf.get! ((p.sprite_map.get! (ly * 10 + k)).toNat + 1))
    let first_tile_x := pos.endx.toUInt32 % 8
    let prev_tile := (pos.xpos.toUInt32 - first_tile_x) &&& ~~~7
    let d := pos.fno + spx - pos.xpos
    let early := d < 5 && spx ≤ nwx
    let cycles := if early then c + (11 - d).toUInt32 else c
    let k := if early then k + 1 else k
    if nwx < tx then
      let r := add_sprite_cycles p ly k end_ nwx.toUInt32 first_tile_x prev_tile cycles
      let r2 := add_sprite_cycles p ly r.1 end_ tx.toUInt32 (nwx + 1).toUInt32 1 r.2
      (p, r2.2)
    else
      let r2 := add_sprite_cycles p ly k end_ tx.toUInt32 first_tile_x prev_tile cycles
      (p, r2.2)

mutual

/-- `tile(pos, tx, c)` (`Tile::predictCyclesUntilXpos_fn`). -/
def tile : Nat → Core → Pos → Int32 → UInt32 → Core × UInt32
  | 0, p, _, _, c => (p, c)
  | fuel + 1, p, pos, tx, c =>
    let ws : Bool × UInt8 :=
      if pos.wds &&& WIN_DRAW_START != 0 then win_start_req p pos.xpos.toUInt32 pos.wds
      else (false, pos.wds)
    let pos := { pos with wds := ws.2 }
    if ws.1 then win fuel p { pos with fno := 0 } tx c
    else if pos.xpos > tx then next_line fuel p pos.wds tx
    else
      let cycles := c + (tx - pos.xpos).toUInt32
      let wx_rel := p.wx.toUInt32 - pos.xpos.toUInt32
      let tx_rel := tx.toUInt32 - pos.xpos.toUInt32
      let wy_hit := pos.we_master || p.wy2 == pos.ly
      let hit := wx_rel < tx_rel && win_en p && wy_hit && pos.wds &&& WIN_DRAW_STARTED == 0 &&
        (p.cgb || p.wx != 166)
      let nwx : Int32 := if hit then i32 p.wx else 0xFF
      let cycles := if hit then cycles + 6 else cycles
      let cycles := if hit && p.wx == 0 && p.scx &&& 7 != 0 then cycles + 1 else cycles
      if obj_en p || p.cgb then tile_sprites p pos nwx tx cycles else (p, cycles)

/-- `win(pos, tx, c)` (`StartWindowDraw::predictCyclesUntilXpos_fn`). -/
def win : Nat → Core → Pos → Int32 → UInt32 → Core × UInt32
  | 0, p, _, _, c => (p, c)
  | fuel + 1, p, pos, tx, c =>
    if pos.xpos > tx then next_line fuel p pos.wds tx
    else
      let cinc : Int32 := 6 - pos.fno
      let cinc := if pos.fno == 0 then cinc + (wx0_extra p pos.xpos pos.wds).toInt32 else cinc
      let xinc := min_i32 cinc (min_i32 pos.endx (tx + 1) - pos.xpos)
      let live_spx := i32 (p.sp_x.get! (if pos.next_sprite < 11 then pos.next_sprite else 10))
      let open_ := !win_en p && p.cgb
      let spr := (obj_en p || p.cgb) && live_spx < pos.xpos + xinc
      let pos := if open_ then { pos with xpos := if spr then live_spx else pos.xpos + xinc } else pos
      let cinc := if open_ && !spr then xinc else cinc
      let cycles := c + cinc.toUInt32
      if pos.xpos ≤ tx then
        tile fuel p { pos with endx := min_i32 (XPOS_END.toInt32) (pos.xpos + 8), fno := 0 } tx cycles
      else (p, cycles - 1)

/-- `next_line(wds, tx)` (`predictCyclesUntilXposNextLine`). -/
def next_line : Nat → Core → UInt8 → Int32 → Core × UInt32
  | 0, p, _, _ => (p, 0)
  | fuel + 1, p, wds_in, tx =>
    let wy_hit := p.we_master || (p.wy2 == p.ly && win_en p)
    let wds :=
      if p.wx == 166 && !p.cgb && p.xpos.toUInt32 < 167 && wy_hit then
        WIN_DRAW_START ||| (if win_en p then WIN_DRAW_STARTED else 0)
      else wds_in
    let d := next_m2_time p - p.now
    let cycles := (if p.ds then d >>> 1 else d).toUInt32
    if p.ly.toUInt64 == VRES - 1 then m2_ly0 fuel p wds tx cycles
    else m2_lynon0_f0 fuel p wds tx cycles

/-- `m3_start_f1(xpos, ly, wm, wds, tx, c)` (`M3Start::predictCyclesUntilXpos_f1`). -/
def m3_start_f1 : Nat → Core → UInt32 → UInt8 → Bool → UInt8 → Int32 → UInt32 → Core × UInt32
  | 0, p, _, _, _, _, _, c => (p, c)
  | fuel + 1, p, xpos, ly, wm, wds, tx, c =>
    let scx := p.scx.toUInt32
    let a := (scx - xpos) % 8
    let b := 80 - xpos
    let wait := if a < b then a else b
    let lag : UInt32 := if p.cgb then 0 else 1
    let lyu := ly.toNat
    let p := Sprites.ensure_sorted p lyu
    let first : UInt32 :=
      if Sprites.num_sprites p lyu > 0 then
        (p.oam_buf.get! ((p.sprite_map.get! (lyu * 10)).toNat + 1)).toUInt32
      else 0xFF
    let x0 := x0_sprite_wait p first
    let cycles := c + wait + lag + x0
    let fno : Int32 := if scx % 8 < 5 then (scx % 8).toInt32 else 5
    let pos : Pos := { xpos := 0, endx := (8 - scx % 8).toInt32, ly := ly, next_sprite := 0,
                       we_master := wm, wds := wds, fno := fno }
    tile fuel p pos tx cycles

/-- `m3_start_f0(ly, wm, wds, tx, c)`. -/
def m3_start_f0 : Nat → Core → UInt8 → Bool → UInt8 → Int32 → UInt32 → Core × UInt32
  | 0, p, _, _, _, _, c => (p, c)
  | fuel + 1, p, ly, wm, wds_in, tx, c =>
    let wds := if wds_in &&& WIN_DRAW_START != 0 && win_en p then WIN_DRAW_STARTED else 0
    m3_start_f1 fuel p 0 ly wm wds tx c

/-- `m2_ly0(wds, tx, c)`. -/
def m2_ly0 : Nat → Core → UInt8 → Int32 → UInt32 → Core × UInt32
  | 0, p, _, _, c => (p, c)
  | fuel + 1, p, wds, tx, c =>
    let wm := win_en p && p.wy == 0
    let wait := (m3_start_line_cycle p - we_master_check_ly0 p).toUInt64.toUInt32
    m3_start_f0 fuel p 0 wm wds tx (c + wait)

/-- `m2_lynon0_f1(wm, wds, tx, c)`. -/
def m2_lynon0_f1 : Nat → Core → Bool → UInt8 → Int32 → UInt32 → Core × UInt32
  | 0, p, _, _, _, c => (p, c)
  | fuel + 1, p, wm_in, wds, tx, c =>
    let ly := p.ly + 1
    let wm := wm_in || (win_en p && ly == p.wy)
    let wait := (456 - WE_MASTER_AFTER + m3_start_line_cycle p).toUInt64.toUInt32
    m3_start_f0 fuel p ly wm wds tx (c + wait)

/-- `m2_lynon0_f0(wds, tx, c)`. -/
def m2_lynon0_f0 : Nat → Core → UInt8 → Int32 → UInt32 → Core × UInt32
  | 0, p, _, _, c => (p, c)
  | fuel + 1, p, wds, tx, c =>
    let wm := p.we_master || (win_en p && p.ly == p.wy)
    let wait := (WE_MASTER_AFTER - WE_MASTER_PRIOR).toUInt64.toUInt32
    m2_lynon0_f1 fuel p wm wds tx (c + wait)

end

/-- `tile_cur(endx, fno, tx, c)`. -/
def tile_cur (p : Core) (endx fno tx : Int32) (c : UInt32) : Core × UInt32 :=
  let pos : Pos := { xpos := i32 p.xpos, endx := endx, ly := p.ly, next_sprite := p.next_sprite.toNat,
                     we_master := p.we_master, wds := p.win_draw_state, fno := fno }
  tile FUEL p pos tx c

/-- `win_cur(endx, fno, tx, c)`. -/
def win_cur (p : Core) (endx fno tx : Int32) (c : UInt32) : Core × UInt32 :=
  let pos : Pos := { xpos := i32 p.xpos, endx := endx, ly := p.ly, next_sprite := p.next_sprite.toNat,
                     we_master := p.we_master, wds := p.win_draw_state, fno := fno }
  win FUEL p pos tx c

/-- `load(fno, tx, c)` (`LoadSprites::predictCyclesUntilXpos_fn`). -/
def load (p : Core) (fno tx : Int32) (c : UInt32) : Core × UInt32 :=
  let spr := obj_en p || p.cgb
  let cycles := if spr then c + (6 - fno).toUInt32 else c
  let nx := if spr then p.next_sprite.toNat + 1 else p.next_sprite.toNat
  let pos : Pos := { xpos := i32 p.xpos, endx := i32 p.endx, ly := p.ly, next_sprite := nx,
                     we_master := p.we_master, wds := p.win_draw_state, fno := 5 }
  tile FUEL p pos tx cycles

/-- `from_state(tx, c)`: the current state's `predictCyclesUntilXpos_f`. -/
def from_state (p : Core) (tx : Int32) (c : UInt32) : Core × UInt32 :=
  let wds := p.win_draw_state
  let wm := p.we_master
  match p.state with
  | .M2Ly0 => m2_ly0 FUEL p wds tx c
  | .M2LyNon0F0 => m2_lynon0_f0 FUEL p wds tx c
  | .M2LyNon0F1 => m2_lynon0_f1 FUEL p wm wds tx c
  | .M3StartF0 =>
    let near : UInt8 := if p.ly_time - p.now < 16 then 1 else 0
    m3_start_f0 FUEL p (p.ly + near) wm wds tx c
  | .M3StartF1 => m3_start_f1 FUEL p p.xpos.toUInt32 p.ly wm wds tx c
  | .Tile0 => tile_cur p (min_i32 (XPOS_END.toInt32) (i32 p.xpos + 8)) 0 tx c
  | .Tile1 => tile_cur p (i32 p.endx) 1 tx c
  | .Tile2 => tile_cur p (i32 p.endx) 2 tx c
  | .Tile3 => tile_cur p (i32 p.endx) 3 tx c
  | .Tile4 => tile_cur p (i32 p.endx) 4 tx c
  | .Tile5 => tile_cur p (i32 p.endx) 5 tx c
  | .Load0 => load p 0 tx c
  | .Load1 => load p 1 tx c
  | .Load2 => load p 2 tx c
  | .Load3 => load p 3 tx c
  | .Load4 => load p 4 tx c
  | .Load5 => load p 5 tx c
  | .Win0 =>
    let endx := if p.xpos == p.endx then min_i32 (XPOS_END.toInt32) (i32 p.xpos + 8) else i32 p.endx
    win_cur p endx 0 tx c
  | .Win1 => win_cur p (i32 p.endx) 1 tx c
  | .Win2 => win_cur p (i32 p.endx) 2 tx c
  | .Win3 => win_cur p (i32 p.endx) 3 tx c
  | .Win4 => win_cur p (i32 p.endx) 4 tx c
  | .Win5 => win_cur p (i32 p.endx) 5 tx c

/-- `predicted_next_xpos_time(xpos)` (`PPU::predictedNextXposTime`). -/
def predicted_next_xpos_time (p : Core) (xpos : UInt32) : Core × UInt64 :=
  let cycles := (Int64.neg p.cycles).toUInt64.toUInt32
  let r := from_state p xpos.toInt32 cycles
  let p := r.1
  (p, p.now + shl_ds p r.2.toUInt64)

end Ratboy.Ppu.Predict
