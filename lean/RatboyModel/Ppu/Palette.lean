/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
-- Derived from Gambatte-Speedrun r717 libgambatte/src/video* (GPL-2.0-only),
-- Copyright (C) 2007 sinamas and contributors.
import RatboyModel.Ppu.Types
/-! Palettes as Gambatte r717 keeps them (`crates/ppu/src/palette.rt`). -/

namespace Ratboy.Ppu.Palette
open Ratboy.Ppu

/-- `set_dmg`: four entries from a DMG palette register and four DMG colours. -/
def set_dmg (p : Core) (which data : UInt8) : Core :=
  go 4 0 p
where
  go : Nat → Nat → Core → Core
    | 0, _, p => p
    | fuel + 1, i, p =>
      if i < 4 then
        let shade := ((data >>> (2 * i).toUInt8) &&& 3).toNat
        let p := match which with
          | 0 => { p with bg_palette := p.bg_palette.set! i (p.dmg_colors[shade]!) }
          | 1 => { p with sp_palette := p.sp_palette.set! i (p.dmg_colors[4 + shade]!) }
          | _ => { p with sp_palette := p.sp_palette.set! (4 + i) (p.dmg_colors[8 + shade]!) }
        go fuel (i + 1) p
      else p

/-- `ram_color(ram, i)`. -/
def ram_color (ram : ByteArray) (i : Nat) : UInt16 :=
  ((ram.get! (2 * i)).toUInt16 ||| ((ram.get! (2 * i + 1)).toUInt16 <<< 8)) &&& 0x7FFF

/-- The loop of `refresh_palettes` (CGB mode). -/
def refresh_cgb : Nat → Nat → Core → Core
  | 0, _, p => p
  | fuel + 1, i, p =>
    if i < 32 then
      let p := { p with bg_palette := p.bg_palette.set! i (ram_color p.bg_pal i) }
      let p := { p with sp_palette := p.sp_palette.set! i (ram_color p.obj_pal i) }
      refresh_cgb fuel (i + 1) p
    else p

/-- `refresh_palettes`. -/
def refresh_palettes (p : Core) : Core :=
  if p.cgb && !p.cgb_dmg then refresh_cgb 32 0 p
  else
    let b := p.bg_pal.get! 0
    let o0 := p.obj_pal.get! 0
    let o1 := p.obj_pal.get! 1
    let p := set_dmg p 0 b
    let p := set_dmg p 1 o0
    set_dmg p 2 o1

/-- The loops of `power_on_palettes`. -/
def power_on_bg : Nat → Nat → Core → Core
  | 0, _, p => p
  | fuel + 1, i, p =>
    if i < 64 then
      power_on_bg fuel (i + 1) { p with bg_pal := p.bg_pal.set! i (if i &&& 1 == 0 then 0xFF else 0x7F) }
    else p

def power_on_dmg : Nat → Nat → Core → Core
  | 0, _, p => p
  | fuel + 1, k, p =>
    if k < 12 then
      power_on_dmg fuel (k + 1) { p with dmg_colors := p.dmg_colors.set! k (k &&& 3).toUInt16 }
    else p

/-- `power_on_palettes`. -/
def power_on_palettes (p : Core) : Core :=
  let p := power_on_bg 64 0 p
  let p := power_on_dmg 12 0 p
  let p := if !p.cgb then
      { p with bg_pal := p.bg_pal.set! 0 p.io_bgp,
               obj_pal := (p.obj_pal.set! 0 p.io_obp0).set! 1 p.io_obp1 }
    else p
  refresh_palettes p

/-- The loops of `copy_cgb_palettes_to_dmg`. -/
def copy_bg : Nat → Nat → Core → Core
  | 0, _, p => p
  | fuel + 1, i, p =>
    if i < 4 then
      let c := (p.bg_pal.get! (2 * i)).toUInt16 ||| ((p.bg_pal.get! (2 * i + 1)).toUInt16 <<< 8)
      copy_bg fuel (i + 1) { p with dmg_colors := p.dmg_colors.set! i c }
    else p

def copy_obj : Nat → Nat → Core → Core
  | 0, _, p => p
  | fuel + 1, k, p =>
    if k < 8 then
      let c := (p.obj_pal.get! (2 * k)).toUInt16 ||| ((p.obj_pal.get! (2 * k + 1)).toUInt16 <<< 8)
      copy_obj fuel (k + 1) { p with dmg_colors := p.dmg_colors.set! (k + 4) c }
    else p

/-- `copy_cgb_palettes_to_dmg`. -/
def copy_cgb_palettes_to_dmg (p : Core) : Core :=
  copy_obj 8 0 (copy_bg 4 0 p)

/-- `dmg_palette_change(which, data)`. -/
def dmg_palette_change (p : Core) (which data : UInt8) : Core :=
  let p := match which with
    | 0 => { p with bg_pal := p.bg_pal.set! 0 data }
    | 1 => { p with obj_pal := p.obj_pal.set! 0 data }
    | _ => { p with obj_pal := p.obj_pal.set! 1 data }
  set_dmg p which data

/-- `cgb_color_change(bg, index, data)`. -/
def cgb_color_change (p : Core) (bg : Bool) (index : Nat) (data : UInt8) : Core :=
  let i := index &&& 63
  if bg then
    let p := { p with bg_pal := p.bg_pal.set! i data }
    { p with bg_palette := p.bg_palette.set! (i / 2) (ram_color p.bg_pal (i / 2)) }
  else
    let p := { p with obj_pal := p.obj_pal.set! i data }
    { p with sp_palette := p.sp_palette.set! (i / 2) (ram_color p.obj_pal (i / 2)) }

/-- `cgb_sp_color(attrib, spdata)`. -/
def cgb_sp_color (p : Core) (attrib : UInt8) (spdata : UInt32) : UInt16 :=
  let base : Nat :=
    if !p.cgb_dmg then (attrib &&& 7).toNat * 4
    else if attrib &&& 0x10 != 0 then 4
    else 0
  p.sp_palette[base + spdata.toNat]!

end Ratboy.Ppu.Palette
