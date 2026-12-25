/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
-- Derived from Gambatte-Speedrun r717 libgambatte/src/video* (GPL-2.0-only),
-- Copyright (C) 2007 sinamas and contributors.
import RatboyModel.Ppu.Lycnt
/-! The leaves of the PPU proper (`crates/ppu/src/render.rt`) that `fast.rt` also calls, and the
tile-word tables of `fast.rt`. The state functions are in `Render.lean`. -/

namespace Ratboy.Ppu.Fast

def EXPAND : Array UInt16 := #[
  0x0000, 0x4000, 0x1000, 0x5000, 0x0400, 0x4400, 0x1400, 0x5400,
  0x0100, 0x4100, 0x1100, 0x5100, 0x0500, 0x4500, 0x1500, 0x5500,
  0x0040, 0x4040, 0x1040, 0x5040, 0x0440, 0x4440, 0x1440, 0x5440,
  0x0140, 0x4140, 0x1140, 0x5140, 0x0540, 0x4540, 0x1540, 0x5540,
  0x0010, 0x4010, 0x1010, 0x5010, 0x0410, 0x4410, 0x1410, 0x5410,
  0x0110, 0x4110, 0x1110, 0x5110, 0x0510, 0x4510, 0x1510, 0x5510,
  0x0050, 0x4050, 0x1050, 0x5050, 0x0450, 0x4450, 0x1450, 0x5450,
  0x0150, 0x4150, 0x1150, 0x5150, 0x0550, 0x4550, 0x1550, 0x5550,
  0x0004, 0x4004, 0x1004, 0x5004, 0x0404, 0x4404, 0x1404, 0x5404,
  0x0104, 0x4104, 0x1104, 0x5104, 0x0504, 0x4504, 0x1504, 0x5504,
  0x0044, 0x4044, 0x1044, 0x5044, 0x0444, 0x4444, 0x1444, 0x5444,
  0x0144, 0x4144, 0x1144, 0x5144, 0x0544, 0x4544, 0x1544, 0x5544,
  0x0014, 0x4014, 0x1014, 0x5014, 0x0414, 0x4414, 0x1414, 0x5414,
  0x0114, 0x4114, 0x1114, 0x5114, 0x0514, 0x4514, 0x1514, 0x5514,
  0x0054, 0x4054, 0x1054, 0x5054, 0x0454, 0x4454, 0x1454, 0x5454,
  0x0154, 0x4154, 0x1154, 0x5154, 0x0554, 0x4554, 0x1554, 0x5554,
  0x0001, 0x4001, 0x1001, 0x5001, 0x0401, 0x4401, 0x1401, 0x5401,
  0x0101, 0x4101, 0x1101, 0x5101, 0x0501, 0x4501, 0x1501, 0x5501,
  0x0041, 0x4041, 0x1041, 0x5041, 0x0441, 0x4441, 0x1441, 0x5441,
  0x0141, 0x4141, 0x1141, 0x5141, 0x0541, 0x4541, 0x1541, 0x5541,
  0x0011, 0x4011, 0x1011, 0x5011, 0x0411, 0x4411, 0x1411, 0x5411,
  0x0111, 0x4111, 0x1111, 0x5111, 0x0511, 0x4511, 0x1511, 0x5511,
  0x0051, 0x4051, 0x1051, 0x5051, 0x0451, 0x4451, 0x1451, 0x5451,
  0x0151, 0x4151, 0x1151, 0x5151, 0x0551, 0x4551, 0x1551, 0x5551,
  0x0005, 0x4005, 0x1005, 0x5005, 0x0405, 0x4405, 0x1405, 0x5405,
  0x0105, 0x4105, 0x1105, 0x5105, 0x0505, 0x4505, 0x1505, 0x5505,
  0x0045, 0x4045, 0x1045, 0x5045, 0x0445, 0x4445, 0x1445, 0x5445,
  0x0145, 0x4145, 0x1145, 0x5145, 0x0545, 0x4545, 0x1545, 0x5545,
  0x0015, 0x4015, 0x1015, 0x5015, 0x0415, 0x4415, 0x1415, 0x5415,
  0x0115, 0x4115, 0x1115, 0x5115, 0x0515, 0x4515, 0x1515, 0x5515,
  0x0055, 0x4055, 0x1055, 0x5055, 0x0455, 0x4455, 0x1455, 0x5455,
  0x0155, 0x4155, 0x1155, 0x5155, 0x0555, 0x4555, 0x1555, 0x5555]

def EXPAND_FLIP : Array UInt16 := #[
  0x0000, 0x0001, 0x0004, 0x0005, 0x0010, 0x0011, 0x0014, 0x0015,
  0x0040, 0x0041, 0x0044, 0x0045, 0x0050, 0x0051, 0x0054, 0x0055,
  0x0100, 0x0101, 0x0104, 0x0105, 0x0110, 0x0111, 0x0114, 0x0115,
  0x0140, 0x0141, 0x0144, 0x0145, 0x0150, 0x0151, 0x0154, 0x0155,
  0x0400, 0x0401, 0x0404, 0x0405, 0x0410, 0x0411, 0x0414, 0x0415,
  0x0440, 0x0441, 0x0444, 0x0445, 0x0450, 0x0451, 0x0454, 0x0455,
  0x0500, 0x0501, 0x0504, 0x0505, 0x0510, 0x0511, 0x0514, 0x0515,
  0x0540, 0x0541, 0x0544, 0x0545, 0x0550, 0x0551, 0x0554, 0x0555,
  0x1000, 0x1001, 0x1004, 0x1005, 0x1010, 0x1011, 0x1014, 0x1015,
  0x1040, 0x1041, 0x1044, 0x1045, 0x1050, 0x1051, 0x1054, 0x1055,
  0x1100, 0x1101, 0x1104, 0x1105, 0x1110, 0x1111, 0x1114, 0x1115,
  0x1140, 0x1141, 0x1144, 0x1145, 0x1150, 0x1151, 0x1154, 0x1155,
  0x1400, 0x1401, 0x1404, 0x1405, 0x1410, 0x1411, 0x1414, 0x1415,
  0x1440, 0x1441, 0x1444, 0x1445, 0x1450, 0x1451, 0x1454, 0x1455,
  0x1500, 0x1501, 0x1504, 0x1505, 0x1510, 0x1511, 0x1514, 0x1515,
  0x1540, 0x1541, 0x1544, 0x1545, 0x1550, 0x1551, 0x1554, 0x1555,
  0x4000, 0x4001, 0x4004, 0x4005, 0x4010, 0x4011, 0x4014, 0x4015,
  0x4040, 0x4041, 0x4044, 0x4045, 0x4050, 0x4051, 0x4054, 0x4055,
  0x4100, 0x4101, 0x4104, 0x4105, 0x4110, 0x4111, 0x4114, 0x4115,
  0x4140, 0x4141, 0x4144, 0x4145, 0x4150, 0x4151, 0x4154, 0x4155,
  0x4400, 0x4401, 0x4404, 0x4405, 0x4410, 0x4411, 0x4414, 0x4415,
  0x4440, 0x4441, 0x4444, 0x4445, 0x4450, 0x4451, 0x4454, 0x4455,
  0x4500, 0x4501, 0x4504, 0x4505, 0x4510, 0x4511, 0x4514, 0x4515,
  0x4540, 0x4541, 0x4544, 0x4545, 0x4550, 0x4551, 0x4554, 0x4555,
  0x5000, 0x5001, 0x5004, 0x5005, 0x5010, 0x5011, 0x5014, 0x5015,
  0x5040, 0x5041, 0x5044, 0x5045, 0x5050, 0x5051, 0x5054, 0x5055,
  0x5100, 0x5101, 0x5104, 0x5105, 0x5110, 0x5111, 0x5114, 0x5115,
  0x5140, 0x5141, 0x5144, 0x5145, 0x5150, 0x5151, 0x5154, 0x5155,
  0x5400, 0x5401, 0x5404, 0x5405, 0x5410, 0x5411, 0x5414, 0x5415,
  0x5440, 0x5441, 0x5444, 0x5445, 0x5450, 0x5451, 0x5454, 0x5455,
  0x5500, 0x5501, 0x5504, 0x5505, 0x5510, 0x5511, 0x5514, 0x5515,
  0x5540, 0x5541, 0x5544, 0x5545, 0x5550, 0x5551, 0x5554, 0x5555]

/-- `fast::tile_word(lo, hi, attrib)`. -/
def tile_word (lo hi attrib : UInt8) : UInt32 :=
  if attrib &&& 0x20 != 0 then
    (EXPAND_FLIP[lo.toNat]!).toUInt32 + (EXPAND_FLIP[hi.toNat]!).toUInt32 * 2
  else
    (EXPAND[lo.toNat]!).toUInt32 + (EXPAND[hi.toNat]!).toUInt32 * 2

end Ratboy.Ppu.Fast

namespace Ratboy.Ppu

/-- `Ppu::push_pixel` (lib.rt): queues a pixel for the next `flush`. -/
def Core.push_pixel (p : Core) (x y : UInt32) (color : UInt16) : Core :=
  if p.pend_n.toNat < 32 then
    let i := p.pend_n.toNat
    let v := x.toUInt64 ||| (y.toUInt64 <<< 8) ||| (color.toUInt64 <<< 16)
    { p with pend_px := p.pend_px.set! i v, pend_n := p.pend_n + 1 }
  else p

end Ratboy.Ppu

namespace Ratboy.Ppu.Render
open Ratboy.Ppu

def XPOS_END : UInt32 := 168
def WIN_DRAW_START : UInt8 := 1
def WIN_DRAW_STARTED : UInt8 := 2
def MAX_M3START_CYCLES : UInt32 := 80

/-- `m3_start_line_cycle`: 83 DMG, 84 CGB. -/
def m3_start_line_cycle (p : Core) : Int64 := if p.cgb then 84 else 83

/-- `we_master_check_ly0`: 1 DMG, 2 CGB. -/
def we_master_check_ly0 (p : Core) : Int64 := if p.cgb then 2 else 1

def WE_MASTER_PRIOR : Int64 := 450
def WE_MASTER_AFTER : Int64 := 454

/-- `next_call(cycles, s)`. -/
def next_call (p : Core) (cycles : Int64) (s : PState) : Core :=
  { p with cycles := p.cycles - cycles, state := s }

def win_en (p : Core) : Bool := p.lcdc &&& 0x20 != 0

def obj_en (p : Core) : Bool := p.lcdc &&& 0x02 != 0

/-- The loop of `expand`. -/
def expand_loop (byte : UInt8) (xflip : Bool) : Nat → UInt32 → UInt32 → UInt32
  | 0, _, w => w
  | fuel + 1, k, w =>
    if k < 8 then
      let bit := if xflip then (byte >>> k.toUInt8) &&& 1 else (byte >>> (7 - k).toUInt8) &&& 1
      expand_loop byte xflip fuel (k + 1) (w ||| (bit.toUInt32 <<< (2 * k)))
    else w

/-- `expand(byte, xflip)`. -/
def expand (byte : UInt8) (xflip : Bool) : UInt32 := expand_loop byte xflip 8 0 0

/-- `render::tile_word` (by table, `fast::tile_word`). -/
def tile_word (lo hi attrib : UInt8) : UInt32 := Fast.tile_word lo hi attrib

/-- `tile_word_slow`. -/
def tile_word_slow (lo hi attrib : UInt8) : UInt32 :=
  let f := attrib &&& 0x20 != 0
  expand lo f + expand hi f * 2

/-- `tile_addr`: the VRAM index of the low tile data byte `tile_byte` reads. -/
def tile_addr (p : Core) : Nat :=
  let yoffset : UInt32 :=
    if p.win_draw_state &&& WIN_DRAW_STARTED != 0 then p.win_ypos.toUInt32
    else p.scy.toUInt32 + p.ly.toUInt32
  let flip : UInt32 := if p.nattrib &&& 0x40 != 0 then 7 else 0
  let row := (yoffset &&& 7) ^^^ flip
  let bank : Nat := if p.nattrib &&& 0x08 != 0 then 0x2000 else 0
  let low_table := p.reg1 &&& 0x80 != 0 || p.lcdc &&& 0x10 != 0
  let base : Nat := if low_table then 0 else 0x1000
  bank + base + p.reg1.toNat * 16 + row.toNat * 2

/-- `tile_byte`: the tile data byte for tile `reg1` with attributes `nattrib`. -/
def tile_byte (p : Core) (high : Bool) : UInt8 :=
  vram_at p (tile_addr p + (if high then 1 else 0))

/-- `bg_map_row`. -/
def bg_map_row (p : Core) : Nat :=
  let sel : Nat := if p.lcdc &&& 0x08 != 0 then 0x400 else 0
  let y := (p.scy.toNat + p.ly.toNat) &&& 0xF8
  0x1800 + sel + y * 4

/-- `win_map_row`. -/
def win_map_row (p : Core) : Nat :=
  let sel : Nat := if p.lcdc &&& 0x40 != 0 then 0x400 else 0
  0x1800 + sel + (p.win_ypos.toNat &&& 0xF8) * 4

/-- `fetch_map(a)`. -/
def fetch_map (p : Core) (a : Nat) : Core :=
  { p with reg1 := vram_at p a, nattrib := vram_at p (a + 0x2000) }

/-- `x0_sprite_wait(first_spx)`. -/
def x0_sprite_wait (p : Core) (first_spx : UInt32) : UInt32 :=
  if first_spx != 0 || !(obj_en p || p.cgb) then 0
  else
    let s := (p.scx &&& 7).toUInt32
    if s < 5 then s else 5

/-- `next_m2_time`. -/
def next_m2_time (p : Core) : UInt64 :=
  let nm2 : UInt64 :=
    if p.ly.toUInt64 < VRES - 1 then WE_MASTER_PRIOR.toUInt64
    else 456 * (154 - p.ly.toUInt64) + (we_master_check_ly0 p).toUInt64
  p.ly_time - Lycnt.line_time p + shl_ds p nm2

/-- `xpos_end`: mode 3 is over. -/
def xpos_end (p : Core) : Core :=
  let p := { p with last_m0_time := p.now - shl_ds p p.cycles.toUInt64 }
  let nextm2 := next_m2_time p
  let cycles : Int64 :=
    if p.now ≥ nextm2 then
      let d := p.now - nextm2
      UInt64.toInt64 (if p.ds then d >>> 1 else d)
    else
      let d := nextm2 - p.now
      Int64.neg (UInt64.toInt64 (if p.ds then d >>> 1 else d))
  let p := { p with cycles := cycles }
  let nx := if p.ly.toUInt64 == VRES - 1 then PState.M2Ly0 else PState.M2LyNon0F0
  next_call p 0 nx

/-- `win_start_req(xpos, wds)`: the Rattle `&mut u8` argument is returned second. -/
def win_start_req (p : Core) (xpos : UInt32) (wds : UInt8) : Bool × UInt8 :=
  let wds1 := if xpos < 167 || p.cgb then wds &&& WIN_DRAW_STARTED else wds
  let start := if xpos < 167 || p.cgb then wds1 != 0 else false
  let wds2 := if !win_en p then wds1 &&& ~~~WIN_DRAW_STARTED else wds1
  (start, wds2)

/-- `wx0_extra(xpos, wds)`. -/
def wx0_extra (p : Core) (xpos : Int32) (wds : UInt8) : UInt32 :=
  if p.wx == 0 && xpos == 1 && p.scx &&& 7 != 0 && wds &&& WIN_DRAW_STARTED != 0 && win_en p then 1
  else 0

/-- The loop of `skip_pixels`. -/
def skip_loop (x0 : Int32) (n : UInt32) : Nat → Int32 → Int32 → Core → Core
  | 0, _, _, p => p
  | fuel + 1, i, min_x, p =>
    if i ≥ 0 then
      let k := i.toInt.toNat
      let sx := (p.sp_x.get! k).toNat.toInt32
      let min_x := if sx < min_x then sx else min_x
      let count := min_x + 8 - x0
      if count ≤ 0 then p
      else
        let c := if count.toUInt32 > n then n else count.toUInt32
        let w := if 2 * c ≥ 32 then 0 else p.sp_word[k]! >>> (2 * c)
        skip_loop x0 n fuel (i - 1) min_x { p with sp_word := p.sp_word.set! k w }
    else p

/-- `skip_pixels(n)`. -/
def skip_pixels (p : Core) (n : UInt32) : Core :=
  let x0 := p.xpos.toNat.toInt32
  let i := p.next_sprite.toNat.toInt32 - 1
  let p := skip_loop x0 n (p.next_sprite.toNat + 1) i 1000 p
  { p with xpos := p.xpos + n.toUInt8,
           tileword := if 2 * n ≥ 32 then 0 else p.tileword >>> (2 * n) }

/-- `cur`. -/
def cur (p : Core) : Nat := p.current_sprite.toNat

/-- `x & !16` on `usize`. -/
def clear16 (x : Nat) : Nat := x - (x &&& 16)

/-- `sprite_row_addr`. -/
def sprite_row_addr (p : Core) : Nat :=
  let c := cur p
  let attrib := p.sp_attrib.get! c
  let line := (p.sp_line.get! c).toNat
  let spline := (if attrib &&& 0x40 != 0 then line ^^^ 15 else line) * 2
  let bank : Nat := if p.cgb && attrib &&& 0x08 != 0 then 0x2000 else 0
  let t := p.reg1.toNat * 16
  let a := if p.lcdc &&& 0x04 != 0 then clear16 t ||| spline else t ||| clear16 spline
  bank + a

end Ratboy.Ppu.Render
