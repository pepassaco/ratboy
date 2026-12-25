/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
-- The formulas are SameBoy's (Core/memory.c, MIT, Copyright (c) 2015-2024 Lior Halphon), as in
-- crates/ppu/src/oam_bug.rt.
import RatboyModel.Ppu.Lcd
/-! The DMG OAM corruption bug (`crates/ppu/src/oam_bug.rt`). One Lean function per Rattle
function, same names (conventions: `Ppu/Types.lean`). -/

namespace Ratboy.Ppu.OamBug

open Ratboy.Ppu

def byte_at (p : Core) (i : Nat) : UInt8 :=
  if i < 160 then p.oam.get! i
  else if i - 160 < 96 then p.extra_oam.get! (i - 160)
  else 0

def set_byte (p : Core) (i : Nat) (v : UInt8) : Core :=
  if i < 160 then { p with oam := p.oam.set! i v }
  else if i - 160 < 96 then { p with extra_oam := p.extra_oam.set! (i - 160) v }
  else p

def word (p : Core) (i : Nat) : UInt16 :=
  (byte_at p i).toUInt16 ||| ((byte_at p (i + 1)).toUInt16 <<< 8)

def set_word (p : Core) (i : Nat) (v : UInt16) : Core :=
  set_byte (set_byte p i (v &&& 0xFF).toUInt8) (i + 1) (v >>> 8).toUInt8

def glitch (a b c : UInt16) : UInt16 := ((a ^^^ c) &&& (b ^^^ c)) ^^^ c

def glitch_read (a b c : UInt16) : UInt16 := b ||| (a &&& c)

def glitch_read_secondary (a b c d : UInt16) : UInt16 := (b &&& (a ||| c ||| d)) ||| (a &&& c &&& d)

def glitch_tertiary (which : UInt8) (a b c d e : UInt16) : UInt16 :=
  match which with
  | 1 => c ||| (a &&& b &&& d &&& e)
  | 2 => (c &&& (a ||| b ||| d ||| e)) ||| (a &&& b &&& d &&& e)
  | _ => (c &&& (a ||| b ||| d ||| e)) ||| (b &&& d &&& e)

def glitch_quaternary (b c d e f g h : UInt16) : UInt16 :=
  (e &&& (h ||| g ||| (~~~d &&& f) ||| c ||| b)) ||| (c &&& g &&& h)

/-- `accessed_row`: the OAM row the scan reads in the M-cycle of this access; 0xFF outside mode 2. -/
def accessed_row (p : Core) : UInt8 :=
  if p.lcdc &&& 0x80 == 0 then 0xFF
  else
    let pos0 := Lycnt.line_cycles p p.cc + 4
    let wrap := pos0 ≥ 456
    let pos := if wrap then pos0 - 456 else pos0
    let line0 := p.ly.toUInt64
    let line := if wrap then (if line0 + 1 ≥ LINES_PER_FRAME then 0 else line0 + 1) else line0
    if line ≥ VRES || pos ≥ 80 then 0xFF else ((pos / 4) * 8).toUInt8

def scan_row (p : Core) : Option Nat :=
  let row := p.accessed_oam_row
  if row == 0xFF || row < 8 then none else some row.toNat

/-- The `while i < 8` loop of `write_corruption`, from `i`. -/
def write_corruption_go (row : Nat) : Nat → Nat → Core → Core
  | 0, _, p => p
  | n + 1, i, p => write_corruption_go row n (i + 1) (set_byte p (row + i) (byte_at p (row - 8 + i)))

def write_corruption (p : Core) : Core :=
  match scan_row p with
  | none => p
  | some row =>
    let v := glitch (word p row) (word p (row - 8)) (word p (row - 4))
    write_corruption_go row 6 2 (set_word p row v)

/-- `copy_row`. -/
def copy_row_go (src dst : Nat) : Nat → Nat → Core → Core
  | 0, _, p => p
  | n + 1, i, p => copy_row_go src dst n (i + 1) (set_byte p (dst + i) (byte_at p (src + i)))

def copy_row (p : Core) (src dst : Nat) : Core := copy_row_go src dst 8 0 p

def secondary (p : Core) (row : Nat) : Core :=
  if row ≥ 0x98 then p
  else
    let v := glitch_read_secondary (word p (row - 16)) (word p (row - 8)) (word p row) (word p (row - 4))
    copy_row (set_word p (row - 8) v) (row - 8) (row - 16)

def tertiary (p : Core) (row : Nat) (which : UInt8) : Core :=
  if row ≥ 0x98 then p
  else
    let v := glitch_tertiary which (word p row) (word p (row - 4)) (word p (row - 8))
      (word p (row - 16)) (word p (row - 32))
    let p := set_word p (row - 8) v
    copy_row (copy_row p (row - 8) (row - 16)) (row - 8) (row - 32)

def quaternary (p : Core) (row : Nat) : Core :=
  if row ≥ 0x98 then p
  else
    let v := glitch_quaternary (word p row) (word p (row - 4)) (word p (row - 6)) (word p (row - 8))
      (word p (row - 14)) (word p (row - 16)) (word p (row - 32))
    let p := set_word p (row - 8) v
    copy_row (copy_row p (row - 8) (row - 16)) (row - 8) (row - 32)

def read_corruption (p : Core) : Core :=
  match scan_row p with
  | none => p
  | some row =>
    let p :=
      if row &&& 0x18 == 0x10 then secondary p row
      else if row &&& 0x18 == 0x00 then
        if row == 0x40 then quaternary p row
        else if row == 0x20 then tertiary p row 2
        else if row == 0x60 then tertiary p row 3
        else tertiary p row 1
      else
        let v := glitch_read (word p row) (word p (row - 8)) (word p (row - 4))
        set_word (set_word p (row - 8) v) row v
    let p := copy_row p (row - 8) row
    if row == 0x80 then copy_row p row 0 else p

/-- The `while i < 8` loop of `edge_read` (row 0 case). -/
def edge_read_go (base : Nat) : Nat → Nat → Core → Core
  | 0, _, p => p
  | n + 1, i, p => edge_read_go base n (i + 1) (set_byte p i (byte_at p (base + i)))

def edge_read_last (p : Core) (a : Nat) : Core :=
  let target := (a &&& 7) ||| 0x98
  let wa := word p 0x9C
  let wb := word p (target &&& 0xFE)
  let wc := word p (a &&& 0xF8)
  let p :=
    match a &&& 7 with
    | 0 | 1 => set_word p (target &&& 0xFE) ((wa &&& wb) ||| (wa &&& wc) ||| (wb &&& wc))
    | 2 | 3 =>
      let wc2 := word p (a &&& 0xFE)
      set_word p (target &&& 0xFE) ((wa &&& wb) ||| (wa &&& wc2) ||| (wb &&& wc2))
    | 4 | 5 => p
    | _ => set_word p (target &&& 0xFE) (glitch_read wa wb wc)
  copy_row p 0x98 (a &&& 0xF8)

def edge_read (p : Core) (addr : UInt16) : Core :=
  let a := (addr &&& 0xFF).toNat
  if a ≥ 0xA0 then p
  else if p.accessed_oam_row == 0 then
    let v := glitch_read (word p 0) (word p (a &&& 0xF8)) (word p (a &&& 0xFE))
    let p := set_word (set_word p (a &&& 0xF8) v) 0 v
    edge_read_go (a &&& 0xF8) 6 2 p
  else if p.accessed_oam_row == 0xA0 then edge_read_last p a
  else p

/-- `trigger`: entry point for `Ppu::oam_bug`. -/
def trigger (p : Core) (addr : UInt16) (kind : UInt8) : Core :=
  if p.cgb || addr < 0xFE00 || addr > 0xFEFF then p
  else
    let p := { p with accessed_oam_row := accessed_row p }
    let cc := p.cc
    let w := Lcd.oam_writable p cc
    let write_blocked := !w.2
    let r := Lcd.oam_readable w.1 cc
    let read_blocked := !r.2
    let p := r.1
    if kind == 0 then
      if write_blocked then read_corruption p
      else if !p.oam_dma && read_blocked then edge_read p addr
      else p
    else if kind == 1 && !write_blocked then p
    else write_corruption p

/-- The first `while i < 8` loop of `dmg_edge_write` (row 0xA0). -/
def dmg_edge_write_go1 (ai : Nat) : Nat → Nat → Core → Core
  | 0, _, p => p
  | n + 1, i, p =>
    let dst := (ai &&& 0xF8) + i
    let v :=
      if (i &&& 6) != (ai &&& 6) then p.oam.get! (0x98 + i)
      else
        ((glitch (p.oam.get! dst).toUInt16 (p.oam.get! 0x9C).toUInt16 (p.oam.get! (0x98 + i)).toUInt16)
          &&& 0xFF).toUInt8
    dmg_edge_write_go1 ai n (i + 1) { p with oam := p.oam.set! dst v }

/-- The second `while i < 8` loop of `dmg_edge_write` (row 0). -/
def dmg_edge_write_go2 (b : Nat) : Nat → Nat → Core → Core
  | 0, _, p => p
  | n + 1, i, p => dmg_edge_write_go2 b n (i + 1) { p with oam := p.oam.set! i (p.oam.get! (b + i)) }

/-- `dmg_edge_write`: a DMG CPU write to OAM that is not blocked, at the scan's edges. -/
def dmg_edge_write (p : Core) (a v : UInt8) : Core :=
  let ai := a.toNat
  if ai < 0xA0 then
    let p := if p.accessed_oam_row == 0xA0 then dmg_edge_write_go1 ai 8 0 p else p
    let p := { p with oam := p.oam.set! ai v }
    if p.accessed_oam_row == 0 then
      let b := ai &&& 0xF8
      let g0 := glitch (p.oam.get! 0).toUInt16 (p.oam.get! b).toUInt16 (p.oam.get! (ai &&& 0xFE)).toUInt16
      let p := { p with oam := p.oam.set! 0 (g0 &&& 0xFF).toUInt8 }
      let g1 := glitch (p.oam.get! 1).toUInt16 (p.oam.get! (b + 1)).toUInt16
        (p.oam.get! ((ai &&& 0xFE) ||| 1)).toUInt16
      let p := { p with oam := p.oam.set! 1 (g1 &&& 0xFF).toUInt8 }
      dmg_edge_write_go2 b 6 2 p
    else p
  else if p.accessed_oam_row == 0 then { p with oam := p.oam.set! (ai &&& 7) v }
  else p

end Ratboy.Ppu.OamBug
