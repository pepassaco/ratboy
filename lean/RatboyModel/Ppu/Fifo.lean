/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
-- Ported from SameBoy Core/display.c (MIT, Copyright (c) 2015-2024 Lior Halphon), as
-- crates/ppu/src/fifo.rt is; THIRD_PARTY_NOTICES.md.
import RatboyModel.Ppu.Fifo.Base
import RatboyModel.Ppu.Fifo.Pixel
import RatboyModel.Ppu.Fifo.Fetch
import RatboyModel.Ppu.Fifo.Mode3
import RatboyModel.Ppu.Fifo.Queue
import RatboyModel.Ppu.Fifo.Line
/-! The pixel pipeline (`fifo.rt`): it makes every pixel and feeds nothing back. Every function of
it returns only the new `Fifo` (and the picture): the rest of `Ppu` is read, never written
(conventions in `Types.lean`). The constants of `fifo.rt` are in `Fifo/Base.lean`. -/

namespace Ratboy.Ppu.Fifo
open Ratboy.Ppu

/-- `fifo::load_registers`: the pipeline's registers from the timing core; forgets queued writes. -/
def load_registers (p : Ppu) (f : Fifo) : Fifo :=
  { f with lcdc := p.io_lcdc, scx := p.io_scx, scy := p.io_scy, bgp := p.io_bgp,
           obp0 := p.io_obp0, obp1 := p.io_obp1, wy := p.io_wy, wx := p.io_wx, q_n := 0,
           cc := p.cc, synced := false }

/-- `fifo::follow`: apply what is queued and stand at the clock. -/
def follow (p : Ppu) (f : Fifo) : Fifo :=
  let f := Queue.apply_all p f
  { f with cc := p.cc, synced := false, m3 := false }

/-- The `while p.fifo.cc + step <= target` loop of `run`. Each iteration moves `cc` on by at least
`step`, so `(target - cc) / step` iterations bound it. -/
def run_loop (p : Ppu) (target step : UInt64) : Nat → Fifo → Video → Fifo × Video
  | 0, f, v => (f, v)
  | fuel + 1, f, v =>
    if f.cc + step ≤ target then
      let f : Fifo :=
        if f.q_n == 0 && (f.lcdc &&& 0x80) != 0 then
          let idle := (Line.idle_dots p f).toUInt64
          let room := (target - f.cc) / step - 1
          let k := if idle < room then idle else room
          if k > 0 then Line.skip p { f with cc := f.cc + k * step } k.toUInt16 else f
        else f
      let start := f.cc
      let f : Fifo := if f.q_n != 0 then Queue.apply_due p f start else f
      let f : Fifo := { f with cc := start + step }
      let r : Fifo × Video :=
        if (f.lcdc &&& 0x80) != 0 then Line.dot p f start v else ({ f with synced := false }, v)
      run_loop p target step fuel r.1 r.2
    else (f, v)

/-- `fifo::run`: runs the pipeline up to `LAG` behind the clock; with rendering off it only follows
the clock. -/
def run (p : Ppu) (f : Fifo) (v : Video) : Fifo × Video :=
  let target := satSub p.cc LAG
  if !p.render then (follow p f, v)
  else
    let step : UInt64 := if p.ds then 2 else 1
    if (f.lcdc &&& 0x80) == 0 && f.q_n == 0 then
      ({ f with cc := if f.cc < target then target else f.cc, synced := false }, v)
    else
      let fuel : Nat := if f.cc ≤ target then ((target - f.cc) / step).toNat else 0
      run_loop p target step fuel f v

end Ratboy.Ppu.Fifo
