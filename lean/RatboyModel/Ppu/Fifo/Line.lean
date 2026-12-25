/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
-- Ported from SameBoy Core/display.c (MIT, Copyright (c) 2015-2024 Lior Halphon), as
-- crates/ppu/src/fifo/line.rt is; THIRD_PARTY_NOTICES.md.
import RatboyModel.Ppu.Fifo.Mode3
/-! The pipeline's line: position, window-Y checks, the OAM scan, the start of mode 3
(`fifo/line.rt`). Conventions: `Types.lean`. -/

namespace Ratboy.Ppu.Fifo.Line
open Ratboy.Ppu

/-- `line::MODE3_START`. -/
def MODE3_START : UInt16 := 89

/-- `line::position`: the line and dot (0..455) of the dot that starts at `t` (reads only the LY
counter, not the pipeline). -/
def position (p : Ppu) (t : UInt64) : UInt8 × UInt16 :=
  let lt : UInt64 := if p.ds then 912 else 456
  let ly0 := p.ly.toUInt64
  let ly1 : UInt64 :=
    if t < p.ly_time then
      let d := p.ly_time - t
      if d > lt then
        let k := (d - 1) / lt
        (ly0 + 154 * (1 + k / 154) - k) % 154
      else ly0
    else
      let k := (t - p.ly_time) / lt + 1
      (ly0 + k) % 154
  let d1 : UInt64 :=
    if t < p.ly_time then
      let d := p.ly_time - t
      if d > lt then
        let k := (d - 1) / lt
        d - k * lt
      else d
    else
      let k := (t - p.ly_time) / lt + 1
      p.ly_time + k * lt - t
  let back : UInt64 := if p.ds then (d1 - 1) >>> 1 else d1 - 1
  let lc := satSub 455 back
  let off : UInt32 := if p.cgb then LINE_OFFSET_CGB else LINE_OFFSET
  let dot0 := lc + off.toUInt64
  let ly2 : UInt64 := if dot0 ≥ 456 then (ly1 + 1) % 154 else ly1
  let dot : UInt64 := if dot0 ≥ 456 then dot0 - 456 else dot0
  (ly2.toUInt8, dot.toUInt16)

/-- `line::mode3_start_dot`. -/
def mode3_start_dot (p : Ppu) (f : Fifo) : UInt16 :=
  if !f.first_line then MODE3_START
  else if p.cgb then LINE_OFFSET_CGB.toUInt16 + 83
  else LINE_OFFSET.toUInt16 + 84

/-- `line::next_line`. -/
def next_line (l : UInt8) : UInt8 := if l ≥ 153 then 0 else l + 1

/-- `line::idle_dots`: how many of the coming dots have nothing to do. -/
def idle_dots (p : Ppu) (f : Fifo) : UInt16 :=
  if !f.synced || f.m3 || f.wy_check_pending || f.dot ≥ 455 then 0
  else
    let nd := f.dot + 1
    if f.line ≥ 144 then 456 - nd
    else
      let m3 := mode3_start_dot p f
      if nd < 4 then 4 - nd
      else if nd > 84 && nd < m3 then m3 - nd
      else if nd > m3 then 456 - nd
      else 0

/-- `line::skip`: steps over `k` idle dots. -/
def skip (_p : Ppu) (f : Fifo) (k : UInt16) : Fifo := { f with dot := f.dot + k }

/-- `line::resync`: the position jumped. -/
def resync (p : Ppu) (f : Fifo) (d : UInt16) : Fifo :=
  let f : Fifo := { f with synced := true }
  let f := Mode3.stop p f
  let f : Fifo := if d > 4 then { f with n_vis := 0 } else f
  { f with position_in_line := 0xF0, line_has_fractional_scrolling := false }

/-- `line::wy_compare_line`. -/
def wy_compare_line (p : Ppu) (f : Fifo) : UInt8 :=
  if (p.cgb && !p.ds) || f.dot ≥ 3 then f.line
  else if f.line == 0 then 0 else f.line - 1

/-- `line::wy_check`. -/
def wy_check (_p : Ppu) (f : Fifo) (line : UInt8) : Fifo :=
  if (f.lcdc &&& 0x20) != 0 && f.wy == line then { f with wy_triggered := true } else f

/-- `line::line_start`: dot 0. -/
def line_start (p : Ppu) (f : Fifo) (v : Video) : Fifo × Video :=
  let r : Fifo × Video :=
    if f.m3 then
      let prev : UInt8 := if f.line == 0 then 153 else f.line - 1
      Mode3.abort_line p f prev v
    else (f, v)
  let f := r.1
  let f : Fifo := if f.first_line && f.line != 0 then { f with first_line := false } else f
  let f : Fifo := if f.line == 0 then { f with wy_triggered := false, window_y := 0xFF } else f
  let f : Fifo := if f.line < 144 then wy_check p f (wy_compare_line p f) else f
  (f, r.2)

/-- `line::scheduled_wy_check`. -/
def scheduled_wy_check (p : Ppu) (f : Fifo) : Fifo :=
  let f : Fifo := { f with wy_check_pending := false }
  if f.wy_triggered || f.line ≥ 144 then f
  else
    let f := wy_check p f (wy_compare_line p f)
    if f.wy_triggered && f.m3 && p.cgb && !p.ds then { f with wy_just_checked := true } else f

/-- The search loop of `add_object` (`j` from 0 while `j < n`, stop at `vis_x[j] <= x`). -/
def find_slot (x : UInt8) (n : Nat) : Nat → Nat → Fifo → Nat
  | 0, j, _ => j
  | fuel + 1, j, f =>
    if j < n then
      if f.vis_x.get! j ≤ x then j else find_slot x n fuel (j + 1) f
    else j

/-- The shifting loop of `add_object` (`k` from `n` down while `k > j`). -/
def shift_up (j : Nat) : Nat → Nat → Fifo → Fifo
  | 0, _, f => f
  | fuel + 1, k, f =>
    if k > j then
      shift_up j fuel (k - 1)
        { f with vis_idx := f.vis_idx.set! k (f.vis_idx.get! (k - 1)),
                 vis_x := f.vis_x.set! k (f.vis_x.get! (k - 1)),
                 vis_y := f.vis_y.set! k (f.vis_y.get! (k - 1)) }
    else f

/-- `line::add_object` (SameBoy `add_object_from_index`). -/
def add_object (p : Ppu) (f : Fifo) (index : Nat) : Fifo :=
  let latch := p.oam_dma && !p.cpu_halted
  let y : UInt8 := if latch then f.scan_y else Render.oam_at p.toCore (index * 4)
  let x : UInt8 := if latch then f.scan_x else Render.oam_at p.toCore (index * 4 + 1)
  let f : Fifo := if latch then f else { f with scan_y := y, scan_x := x }
  if f.n_vis == 10 then f
  else
    let h : Int := if (f.lcdc &&& 0x04) != 0 then 16 else 8
    let top : Int := (y.toNat : Int) - 16
    let line : Int := (f.line.toNat : Int)
    if top > line || top + h ≤ line then f
    else
      let n := f.n_vis.toNat
      let j := find_slot x n n 0 f
      let f := shift_up j n n f
      { f with vis_idx := f.vis_idx.set! j index.toUInt8, vis_x := f.vis_x.set! j x,
               vis_y := f.vis_y.set! j y, n_vis := (n + 1).toUInt8 }

/-- `line::scan_dot`: an OAM scan dot (`d` even, 4..=84). -/
def scan_dot (p : Ppu) (f : Fifo) (d : UInt16) : Fifo :=
  let f : Fifo :=
    if d == 4 then
      let l := f.line
      { wy_check p f l with n_vis := 0 }
    else f
  if f.first_line then f
  else if p.cgb then
    let i := (d - 4) / 2
    if i < 40 then add_object p f i.toNat else f
  else if d ≥ 6 then add_object p f ((d - 6) / 2).toNat
  else f

/-- `line::dot`: one dot of the pipeline, the dot starting at `t`. -/
def dot (p : Ppu) (f : Fifo) (t : UInt64) (v : Video) : Fifo × Video :=
  let counting := f.synced && f.dot != 455
  let pos := position p t
  let ln : UInt8 := if counting then f.line else pos.1
  let d : UInt16 := if counting then f.dot + 1 else pos.2
  let f : Fifo :=
    if !f.synced || (d == 0 && ln != next_line f.line) || (d != 0 && f.dot == 455) then
      resync p f d
    else f
  let f : Fifo := { f with line := ln, dot := d }
  let r : Fifo × Video := if d == 0 then line_start p f v else (f, v)
  let v := r.2
  let f : Fifo := if r.1.wy_check_pending then scheduled_wy_check p r.1 else r.1
  if ln ≥ 144 then (f, v)
  else if f.m3 then Mode3.tick p f v
  else
    let f : Fifo := if d ≥ 4 && d ≤ 84 && (d &&& 1) == 0 then scan_dot p f d else f
    if d == mode3_start_dot p f then Mode3.start p f v else (f, v)

end Ratboy.Ppu.Fifo.Line
