/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
-- Ported from SameBoy Core/sm83_cpu.c `cycle_write` conflict maps and Core/display.c
-- (MIT, Copyright (c) 2015-2024 Lior Halphon), as crates/ppu/src/fifo/queue.rt is;
-- THIRD_PARTY_NOTICES.md.
import RatboyModel.Ppu.Fifo.Mode3
/-! When a CPU register write reaches the pixel pipeline (`fifo/queue.rt`). Conventions:
`Types.lean`. `queue::apply` is `«apply»`. -/

namespace Ratboy.Ppu.Fifo.Queue
open Ratboy.Ppu

def K_LCDC : UInt8 := 0
def K_SCX : UInt8 := 1
def K_SCY : UInt8 := 2
def K_BGP : UInt8 := 3
def K_OBP0 : UInt8 := 4
def K_OBP1 : UInt8 := 5
def K_WY : UInt8 := 6
def K_WX : UInt8 := 7
def K_LCDC_DMG1 : UInt8 := 11
def K_LCDC_DMG2 : UInt8 := 12
def K_WX_DMG : UInt8 := 13
def K_WX_DMG_END : UInt8 := 14
def K_LCDC_CGB : UInt8 := 15
def K_TSG_END : UInt8 := 16
def K_LCDC_CGBDS1 : UInt8 := 17
def K_LCDC_CGBDS2 : UInt8 := 18
def K_TSG_START : UInt8 := 19
def K_LCDC_CGB_OBJ : UInt8 := 21
def K_SCX_HI : UInt8 := 20

/-- `queue::lcd_on`: line 0 has no OAM scan, the window starts over. -/
def lcd_on (p : Ppu) (f : Fifo) : Fifo :=
  let f : Fifo := { f with first_line := true, window_y := 0xFF, wy_triggered := false,
                           wx_triggered := false, n_vis := 0, position_in_line := 0xF0,
                           line_has_fractional_scrolling := false }
  let f := Mode3.stop p f
  { f with synced := false }

/-- `queue::set_lcdc`: LCDC as the pipeline sees it changes. -/
def set_lcdc (p : Ppu) (f : Fifo) (v : UInt8) : Fifo :=
  let old := f.lcdc
  let f : Fifo :=
    if (v &&& 0x80) != 0 && (old &&& 0x80) == 0 then lcd_on p f
    else if (v &&& 0x80) == 0 && (old &&& 0x80) != 0 then
      { f with m3 := false, wy_triggered := false, synced := false }
    else f
  let f : Fifo :=
    if !p.cgb && (v &&& 0x20) == 0 && (old &&& 0x20) != 0 && !f.m3 then
      { f with wx_triggered := false }
    else f
  let f : Fifo :=
    if !p.cgb && (v &&& 0x20) != 0 && (old &&& 0x20) == 0 && f.win_pending != 0
        && !f.wx_triggered then
      { f with wx_triggered := true, window_tile_x := 1, window_y := f.window_y + 1 }
    else f
  let f : Fifo :=
    if !p.cgb && (old &&& 0x02) != 0 && (v &&& 0x02) == 0 && f.during_object_fetch then
      { f with object_fetch_aborted := true }
    else f
  { f with lcdc := v, wy_check_pending := true }

/-- `queue::apply_lcdc_kind`: the LCDC steps. -/
def apply_lcdc_kind (p : Ppu) (f : Fifo) (kind v : UInt8) : Fifo :=
  let old := f.lcdc
  if kind == K_LCDC_DMG1 then
    let f : Fifo := { f with lcdc_conflict_old := old }
    let o0 : UInt8 := (old &&& 0xA3) ||| (v &&& 0x5C)
    let o1 : UInt8 :=
      if (v &&& 0x02) == 0 && (f.position_in_line == 0 || f.during_object_fetch) then
        o0 &&& ~~~0x02
      else o0
    let o2 : UInt8 :=
      if (v &&& 0x01) == 0 && f.position_in_line == 0 then o1 &&& ~~~0x01 else o1
    set_lcdc p f (o2 ||| (v &&& 0x01))
  else if kind == K_LCDC_DMG2 then
    let f := set_lcdc p f v
    let was := f.lcdc_conflict_old
    if (was &&& 0x20) != 0 && (v &&& 0x20) == 0 && f.window_is_being_fetched then
      { f with disable_window_pixel_insertion_glitch := true }
    else f
  else if kind == K_LCDC_CGB then set_lcdc p f ((v &&& ~~~0x04) ||| (old &&& 0x04))
  else if kind == K_LCDC_CGB_OBJ then set_lcdc p f ((old &&& ~~~0x04) ||| (v &&& 0x04))
  else if kind == K_TSG_END then { f with tile_sel_glitch := false }
  else if kind == K_TSG_START then
    if ((v ^^^ old) &&& 0x10) != 0 then { f with tile_sel_glitch := true } else f
  else if kind == K_LCDC_CGBDS1 then
    set_lcdc p { f with tile_sel_glitch := ((v ^^^ old) &&& 0x10) != 0 }
      ((v &&& ~~~0x81) ||| (old &&& 0x81))
  else
    -- K_LCDC_CGBDS2
    set_lcdc p { f with tile_sel_glitch := false } v

/-- `queue::apply`. -/
def «apply» (p : Ppu) (f : Fifo) (kind v : UInt8) : Fifo :=
  if kind == K_LCDC then set_lcdc p f v
  else if kind == K_SCX then { f with scx := v }
  else if kind == K_SCX_HI then { f with scx := (f.scx &&& 7) ||| (v &&& 0xF8) }
  else if kind == K_SCY then { f with scy := v }
  else if kind == K_BGP then { f with bgp := v }
  else if kind == K_OBP0 then { f with obp0 := v }
  else if kind == K_OBP1 then { f with obp1 := v }
  else if kind == K_WY then { f with wy := v, wy_check_pending := true }
  else if kind == K_WX then Fetch.update_wx_glitch p { f with wx := v }
  else if kind == K_WX_DMG then { f with wx := v, wx_just_changed := true }
  else if kind == K_WX_DMG_END then { f with wx_just_changed := false }
  else apply_lcdc_kind p f kind v

/-- The shifting loop of `pop_front` (`i` from 1 while `i < n`). -/
def pop_shift (n : Nat) : Nat → Nat → Fifo → Fifo
  | 0, _, f => f
  | fuel + 1, i, f =>
    if i < n then
      pop_shift n fuel (i + 1)
        { f with q_due := f.q_due.set! (i - 1) f.q_due[i]!,
                 q_kind := f.q_kind.set! (i - 1) (f.q_kind.get! i),
                 q_val := f.q_val.set! (i - 1) (f.q_val.get! i) }
    else f

/-- `queue::pop_front`: applies the oldest queued effect. -/
def pop_front (p : Ppu) (f : Fifo) : Fifo :=
  let n := f.q_n.toNat
  if n == 0 then f
  else
    let kind := f.q_kind.get! 0
    let v := f.q_val.get! 0
    let f := pop_shift n n 1 f
    let f : Fifo := { f with q_n := (n - 1).toUInt8 }
    «apply» p f kind v

/-- The shifting loop of `push` (`while i > 0 && q_due[i - 1] > due`): the new FIFO and `i`. -/
def push_shift (due : UInt64) : Nat → Nat → Fifo → Fifo × Nat
  | 0, i, f => (f, i)
  | fuel + 1, i, f =>
    if i > 0 && f.q_due[i - 1]! > due then
      push_shift due fuel (i - 1)
        { f with q_due := f.q_due.set! i f.q_due[i - 1]!,
                 q_kind := f.q_kind.set! i (f.q_kind.get! (i - 1)),
                 q_val := f.q_val.set! i (f.q_val.get! (i - 1)) }
    else (f, i)

/-- `queue::push`: queues one effect in due-time order (stable); with rendering off it is applied
at once, and a full queue applies its oldest first. -/
def push (p : Ppu) (f : Fifo) (due : UInt64) (kind v : UInt8) : Fifo :=
  if !p.render then «apply» p f kind v
  else
    let f : Fifo := if f.q_n.toNat == QUEUE then pop_front p f else f
    let n := f.q_n.toNat
    let r := push_shift due n n f
    let i := r.2
    let f := r.1
    { f with q_due := f.q_due.set! i due, q_kind := f.q_kind.set! i kind,
             q_val := f.q_val.set! i v, q_n := (n + 1).toUInt8 }

/-- `queue::palette`. -/
def palette (p : Ppu) (f : Fifo) (a : UInt64) (set v : UInt8) : Fifo :=
  if !p.cgb then push p f (satSub a 2) set v
  else if !p.ds then push p f (satSub a 1) set v
  else push p f a set v

/-- `queue::cpu_write`: a CPU write to a PPU register at the clock queues its effects. -/
def cpu_write (p : Ppu) (f : Fifo) (addr : UInt16) (v : UInt8) : Fifo :=
  let a := p.cc
  let dmg := !p.cgb
  let ds := p.ds
  if addr == 0xFF40 then
    if dmg then
      let f := push p f (satSub a 2) K_LCDC_DMG1 v
      push p f (satSub a 1) K_LCDC_DMG2 v
    else if !ds then
      let f := push p f a K_TSG_START v
      let f := push p f a K_LCDC_CGB v
      let f := push p f (a + 1) K_LCDC_CGB_OBJ v
      push p f (a + 1) K_TSG_END 0
    else
      let f := push p f (satSub a 2) K_LCDC_CGBDS1 v
      push p f a K_LCDC_CGBDS2 v
  else if addr == 0xFF42 then
    push p f (if dmg || ds then satSub a 2 else a) K_SCY v
  else if addr == 0xFF43 then
    let at_ : UInt64 := if dmg then satSub a 1 else if ds then satSub a 2 else a
    let f : Fifo := if dmg then push p f (satSub a 2) K_SCX_HI v else f
    push p f at_ K_SCX v
  else if addr == 0xFF47 then palette p f a K_BGP v
  else if addr == 0xFF48 then palette p f a K_OBP0 v
  else if addr == 0xFF49 then palette p f a K_OBP1 v
  else if addr == 0xFF4A then push p f a K_WY v
  else if addr == 0xFF4B then
    if dmg then
      let f := push p f a K_WX_DMG v
      push p f (a + 1) K_WX_DMG_END 0
    else if !ds then push p f (a + 1) K_WX v
    else push p f a K_WX v
  else f

/-- The loop of `apply_due`. -/
def apply_due_loop (p : Ppu) (t : UInt64) : Nat → Fifo → Fifo
  | 0, f => f
  | fuel + 1, f =>
    if f.q_n != 0 && f.q_due[0]! ≤ t then apply_due_loop p t fuel (pop_front p f) else f

/-- `queue::apply_due`: applies every effect due at or before `t`. -/
def apply_due (p : Ppu) (f : Fifo) (t : UInt64) : Fifo := apply_due_loop p t f.q_n.toNat f

/-- The loop of `apply_all`. -/
def apply_all_loop (p : Ppu) : Nat → Fifo → Fifo
  | 0, f => f
  | fuel + 1, f => if f.q_n != 0 then apply_all_loop p fuel (pop_front p f) else f

/-- `queue::apply_all`: applies everything queued. -/
def apply_all (p : Ppu) (f : Fifo) : Fifo := apply_all_loop p f.q_n.toNat f

end Ratboy.Ppu.Fifo.Queue
