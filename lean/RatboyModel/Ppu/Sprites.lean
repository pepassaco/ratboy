/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
-- Derived from Gambatte-Speedrun r717 libgambatte/src/video* (GPL-2.0-only),
-- Copyright (C) 2007 sinamas and contributors.
import RatboyModel.Ppu.Lycnt
/-! The OAM scan as Gambatte r717 models it (`crates/ppu/src/sprites.rt`,
`video/sprite_mapper.cpp`). -/

namespace Ratboy.Ppu.Sprites
open Ratboy.Ppu

/-- `schedule(cc)`: line cycle 80. -/
def schedule (p : Core) (cc : UInt64) : UInt64 := Lycnt.next_line_cycle p 80 cc

/-- `to_pos_cycles(cc)`. -/
def to_pos_cycles (p : Core) (cc : UInt64) : UInt32 :=
  let lc := Lycnt.line_cycles p cc + 1
  if lc ≥ 456 then lc - 456 else lc

def min_u32 (a b : UInt32) : UInt32 := if a < b then a else b

def oam_src (p : Core) (i : Nat) : UInt8 := Render.oam_at p i

/-- The loop of `copy_scanned`: `left` iterations from `pos`. -/
def copy_scanned_loop : Nat → UInt32 → Core → Core
  | 0, _, p => p
  | left + 1, pos, p =>
    if pos &&& 1 == 0 then
      let pos := if pos == 80 then 0 else pos
      let k := pos.toNat
      let p := if p.cgb then { p with oam_lsbuf := p.oam_lsbuf.set! (k / 2) p.large_sprites_src } else p
      let p := { p with oam_buf := p.oam_buf.set! k (oam_src p (2 * k)) }
      let p := { p with oam_buf := p.oam_buf.set! (k + 1) (oam_src p (2 * k + 1)) }
      copy_scanned_loop left (pos + 1) p
    else
      let k := (pos / 2).toNat
      let v := (p.oam_lsbuf[k]! && p.cgb) || p.large_sprites_src
      copy_scanned_loop left (pos + 1) { p with oam_lsbuf := p.oam_lsbuf.set! k v }

/-- `copy_scanned(start, distance)`. -/
def copy_scanned (p : Core) (start distance : UInt32) : Core :=
  copy_scanned_loop distance.toNat start p

/-- `reader_update(cc)` (`OamReader::update`). -/
def reader_update (p : Core) (cc : UInt64) : Core :=
  if cc ≤ p.oam_lu then p
  else
    let p :=
      if p.oam_last_change != 0xFF then
        let lulc := to_pos_cycles p p.oam_lu
        let pos := min_u32 lulc 80
        let elapsed := cc - p.oam_lu
        let elapsed := if p.ds then elapsed >>> 1 else elapsed
        let distance : UInt32 :=
          if elapsed < 456 then
            let cclc := to_pos_cycles p cc
            let wrap : UInt32 := if cclc < lulc then 80 else 0
            min_u32 cclc 80 - pos + wrap
          else 80
        let lc := p.oam_last_change.toUInt32
        let wrap2 : UInt32 := if lc ≤ pos then 80 else 0
        let target := lc - pos + wrap2
        let hit := target ≤ distance
        let distance := if hit then target else distance
        let p := if hit then { p with oam_last_change := 0xFF } else p
        copy_scanned p pos distance
      else p
    { p with oam_lu := cc }

/-- `change(cc)` (`OamReader::change`). -/
def change (p : Core) (cc : UInt64) : Core :=
  let p := reader_update p cc
  let lu := p.oam_lu
  { p with oam_last_change := (min_u32 (to_pos_cycles p lu) 80).toUInt8 }

/-- `oam_change_source(dma, cc)`. -/
def oam_change_source (p : Core) (dma : Bool) (cc : UInt64) : Core :=
  { change p cc with oam_dma := dma }

/-- `enable_display(cc)`. -/
def enable_display (p : Core) (cc : UInt64) : Core :=
  let scan : UInt64 := if p.ds then 160 else 80
  { p with oam_buf := bytes 80 0, oam_lsbuf := Array.replicate 40 false,
           oam_lu := cc + scan + 1, oam_last_change := 80 }

/-- `inactive_after_enable(cc)`. -/
def inactive_after_enable (p : Core) (cc : UInt64) : Bool := cc < p.oam_lu

/-- The inner loop of `map_sprites` (at most 200 iterations; stops at `ly == end`). -/
def map_lines : Nat → Nat → Nat → Nat → Core → Core
  | 0, _, _, _, p => p
  | fuel + 1, i, ly, end_, p =>
    let p :=
      if p.sprite_num.get! ly < 0x80 + 10 then
        let n := (p.sprite_num.get! ly - 0x80).toNat
        let p := { p with sprite_map := p.sprite_map.set! (ly * 10 + n) (2 * i).toUInt8 }
        { p with sprite_num := p.sprite_num.set! ly (p.sprite_num.get! ly + 1) }
      else p
    let ly := ly + 1
    if ly == end_ then p else map_lines fuel i ly end_ p

/-- The outer loop of `map_sprites`. -/
def map_entries : Nat → Nat → Core → Core
  | 0, _, p => p
  | fuel + 1, i, p =>
    if i < 40 then
      let height : UInt32 := if p.oam_lsbuf[i]! then 16 else 8
      let bottom := (p.oam_buf.get! (2 * i)).toUInt32 - 17 + height
      let p :=
        if bottom < 143 + height then
          let top : Int64 := bottom.toUInt64.toInt64 + 1 - height.toUInt64.toInt64
          let ly : Nat := if top > 0 then top.toUInt64.toNat else 0
          let end_ := (min_u32 bottom 143 + 1).toNat
          map_lines 200 i ly end_ p
        else p
      map_entries fuel (i + 1) p
    else p

/-- `map_sprites` (`SpriteMapper::mapSprites`). -/
def map_sprites (p : Core) : Core :=
  let p := { p with sprite_num := bytes 144 0x80 }
  let p := map_entries 40 0 p
  { p with next_m0_time := 0 }

/-- The inner loop of `ensure_sorted`: shift entries greater than `ex` up; returns the hole. -/
def sort_shift (ly : Nat) (ex : UInt8) : Nat → Nat → Core → Core × Nat
  | 0, b, p => (p, b)
  | fuel + 1, b, p =>
    if b > 0 && ex < p.oam_buf.get! ((p.sprite_map.get! (ly * 10 + b - 1)).toNat + 1) then
      let p := { p with sprite_map := p.sprite_map.set! (ly * 10 + b) (p.sprite_map.get! (ly * 10 + b - 1)) }
      sort_shift ly ex fuel (b - 1) p
    else (p, b)

/-- The outer loop of `ensure_sorted`. -/
def sort_loop (ly n : Nat) : Nat → Nat → Core → Core
  | 0, _, p => p
  | fuel + 1, a, p =>
    if a < n then
      let e := p.sprite_map.get! (ly * 10 + a)
      let ex := p.oam_buf.get! (e.toNat + 1)
      let r := sort_shift ly ex (a + 1) a p
      let p := r.1
      let b := r.2
      let p := { p with sprite_map := p.sprite_map.set! (ly * 10 + b) e }
      sort_loop ly n fuel (a + 1) p
    else p

/-- `ensure_sorted(ly)` (`SpriteMapper::sprites`). -/
def ensure_sorted (p : Core) (ly : Nat) : Core :=
  if ly ≥ 144 || p.sprite_num.get! ly &&& 0x80 == 0 then p
  else
    let p := { p with sprite_num := p.sprite_num.set! ly (p.sprite_num.get! ly &&& 0x7F) }
    let n := (p.sprite_num.get! ly).toNat
    sort_loop ly n n 1 p

/-- `num_sprites(ly)`. -/
def num_sprites (p : Core) (ly : Nat) : Nat :=
  if ly ≥ 144 then 0 else (p.sprite_num.get! ly &&& 0x7F).toNat

/-- `do_event(time)` (`SpriteMapper::doEvent`): returns the next due time. -/
def do_event (p : Core) (time : UInt64) : Core × UInt64 :=
  let p := reader_update p time
  let p := map_sprites p
  (p, if p.oam_last_change != 0xFF then time + Lycnt.line_time p else DISABLED)

end Ratboy.Ppu.Sprites
