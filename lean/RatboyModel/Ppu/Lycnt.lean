/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
-- Derived from Gambatte-Speedrun r717 libgambatte/src/video* (GPL-2.0-only),
-- Copyright (C) 2007 sinamas and contributors.
import RatboyModel.Ppu.Types
/-! LY and line timing (`crates/ppu/src/lycnt.rt`, Gambatte r717 `video/ly_counter.cpp`). -/

namespace Ratboy.Ppu.Lycnt
open Ratboy.Ppu

/-- `line_time`: 456, or 912 at double speed. -/
def line_time (p : Core) : UInt64 := if p.ds then 912 else 456

/-- `line_cycles(cc)`. -/
def line_cycles (p : Core) (cc : UInt64) : UInt32 :=
  let d := p.ly_time - cc
  let d := if p.ds then d >>> 1 else d
  (456 - d).toUInt32

/-- `frame_cycles(cc)`. -/
def frame_cycles (p : Core) (cc : UInt64) : UInt64 :=
  p.ly.toUInt64 * 456 + (line_cycles p cc).toUInt64

/-- `next_line_cycle(line_cycle, cc)`. -/
def next_line_cycle (p : Core) (line_cycle cc : UInt64) : UInt64 :=
  let tmp := p.ly_time + Render.shl_ds p line_cycle
  if tmp - cc > line_time p then tmp - line_time p else tmp

/-- `next_frame_cycle(frame_cycle, cc)`. -/
def next_frame_cycle (p : Core) (frame_cycle cc : UInt64) : UInt64 :=
  let ahead := (153 - p.ly.toUInt64) * 456 + frame_cycle
  let tmp := p.ly_time + Render.shl_ds p ahead
  let frame := Render.shl_ds p FRAME_CYCLES
  if tmp - cc > frame then tmp - frame else tmp

/-- `reset(video_cycles, last_update)`. -/
def reset (p : Core) (video_cycles last_update : UInt64) : Core :=
  let ly := video_cycles / 456
  let p := { p with ly := ly.toUInt8 }
  let rest := 456 - (video_cycles - ly * 456)
  { p with ly_time := last_update + Render.shl_ds p rest }

/-- `ly_event`: LY increments. -/
def ly_event (p : Core) : Core :=
  let ly := p.ly + 1
  let ly := if ly.toUInt64 == LINES_PER_FRAME then 0 else ly
  let p := { p with ly := ly }
  { p with ly_time := p.ly_time + line_time p }

end Ratboy.Ppu.Lycnt
