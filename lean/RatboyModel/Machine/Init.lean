/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
-- Derived from Gambatte-Speedrun r717 libgambatte/src/initstate.cpp (GPL-2.0-only),
-- Copyright (C) 2007 sinamas and contributors.
import RatboyModel.Gb.Console
/-! The power-on memory contents (`crates/gb/src/init.rt`): the `--poweron` file layout
(`InitData::parse`) and the documented built-in pattern (`InitData::builtin`). -/

namespace Ratboy.Machine

open Ratboy.Gb

def FILE_SIZE : Nat := 0xC280

def filled (n : Nat) (v : UInt8) : ByteArray := ⟨Array.replicate n v⟩

/-- `InitData::parse`: none unless the file has exactly `FILE_SIZE` bytes. -/
def InitData.parse (b : ByteArray) : Option InitData :=
  if b.size != FILE_SIZE then none
  else some
    { wram := b.extract 0 0x8000, vram := b.extract 0x8000 0xC000, fe00 := b.extract 0xC000 0xC100,
      io := b.extract 0xC100 0xC200, bg_pal := b.extract 0xC200 0xC240,
      obj_pal := b.extract 0xC240 0xC280 }

/-- `cgb_wram`: byte `i` of bank 0. -/
def cgb_wram_byte (i : Nat) : UInt8 :=
  let col := i % 16
  let v : UInt8 := if i < 0x800 then (if col < 8 then 0xFF else 0x00) else if col < 8 then 0x00 else 0xFF
  if i ≥ 0xE00 then (if col == 2 then 0xFF else if col == 10 then 0x00 else v) else v

def cgb_wram : ByteArray :=
  ⟨Array.ofFn (n := 0x8000) fun k =>
    let bank := k.val / 0x1000
    if bank == 2 then 0 else cgb_wram_byte (k.val % 0x1000)⟩

/-- `dmg_wram`: 256-byte stripes, inverted in the second 2 KiB, bank 1 a copy; the rest zero. -/
def dmg_wram : ByteArray :=
  ⟨Array.ofFn (n := 0x8000) fun k =>
    if k.val ≥ 0x2000 then 0
    else
      let i := k.val % 0x1000
      let stripe := (i >>> 8) % 2 == 1
      let second := decide (i ≥ 0x800)
      if stripe != second then 0xFF else 0x00⟩

def builtin_regs : List (Nat × UInt8) :=
  [(0x00, 0xCF), (0x01, 0x00), (0x02, 0x7C), (0x04, 0x00), (0x05, 0x00), (0x06, 0x00), (0x07, 0xF8),
   (0x0F, 0xE1), (0x40, 0x00), (0x41, 0x00), (0x42, 0x00), (0x43, 0x00), (0x45, 0x00), (0x47, 0xFC),
   (0x4A, 0x00), (0x4B, 0x00), (0x4D, 0x7E), (0x4F, 0xFE), (0x56, 0x3E), (0x70, 0xF8), (0x72, 0x8F),
   (0x73, 0x00)]

def builtin_io (model : Model) : ByteArray :=
  let io := builtin_regs.foldl (fun io (a, v) => io.set! a v) (filled 0x100 0xFF)
  let io := io.set! 0x72 0x00
  let io := io.set! 0x74 0x00
  let io := io.set! 0x75 0x8F
  -- OAM DMA register: $00 on a CGB, $FF on a DMG (Pan Docs "Power Up Sequence").
  let io := io.set! 0x46 (match model with | .Cgb => 0x00 | .Dmg => 0xFF)
  let io := (List.range 0x80).foldl (fun io i => io.set! (0x80 + i) 0) io
  (List.range 0x10).foldl (fun io i => io.set! (0x30 + i) (if i % 2 == 0 then 0x00 else 0xFF)) io

/-- `InitData::builtin`. -/
def InitData.builtin (model : Model) : InitData :=
  { wram := match model with | .Cgb => cgb_wram | .Dmg => dmg_wram
    vram := filled 0x4000 0, fe00 := filled 0x100 0, io := builtin_io model
    bg_pal := ⟨Array.ofFn (n := 0x40) fun k => if k.val % 2 == 0 then 0xFF else 0x7F⟩
    obj_pal := filled 0x40 0 }

end Ratboy.Machine
