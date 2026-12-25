/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
-- Derived from Gambatte-Speedrun r717 libgambatte/src/video.cpp and memory.cpp (GPL-2.0-only),
-- Copyright (C) 2007 sinamas and contributors.
import RatboyModel.Ppu.Predict
import RatboyModel.Ppu.Irqs
/-! The LCD around the PPU (`crates/ppu/src/lcd.rt`): its events, the register paths and their
timing, VRAM/OAM/palette blocking, STAT and LY as read. One Lean function per Rattle function, same
names (conventions: `Ppu/Types.lean`). -/

namespace Ratboy.Ppu.Lcd

open Ratboy.Ppu

def dsu (p : Core) : UInt64 := if p.ds then 1 else 0

def cgbu (p : Core) : UInt64 := if p.cgb then 1 else 0

/-- `p.ev[i] = v`. -/
def set_ev (p : Core) (i : Nat) (v : UInt64) : Core := { p with ev := p.ev.set! i v }

/-- `flag_irq`: raises IF bits; `time` is the interrupt's due time (0 = now). -/
def flag_irq (p : Core) (bits : UInt8) (time : UInt64) : Core :=
  { p with irq := p.irq ||| bits, irq_time := if time < p.irq_time then time else p.irq_time }

/-- `flag_hdma_video`: only while the CPU is not halted. -/
def flag_hdma_video (p : Core) : Core :=
  if !p.cpu_halted then { p with hdma_request := true, hblank_edge := true } else p

/-! ## Schedules -/

def mode1_irq_schedule (p : Core) (cc : UInt64) : UInt64 :=
  Lycnt.next_frame_cycle p (144 * 456 - 2) cc

def mode2_irq_schedule (p : Core) (stat : UInt8) (cc : UInt64) : UInt64 :=
  if stat &&& 0x20 == 0 then DISABLED
  else
    let last_m2 : UInt64 := 143 * 456 + 452
    let ly0_m2 : UInt64 := 153 * 456 + 454
    let fc := Lycnt.frame_cycles p cc
    if fc - last_m2 < ly0_m2 - last_m2 || stat &&& 0x08 != 0 then
      Lycnt.next_frame_cycle p ly0_m2 cc
    else
      Lycnt.next_line_cycle p 452 cc

/-! ## The event loop (needs `update`, which `m0_time_of_current_line` uses) -/

/-- The loop of `next_mem_event` over `ev[i..]`. -/
def next_mem_event_go (p : Core) : Nat → Nat → UInt64 → Nat → UInt64 × Nat
  | 0, _, best, idx => (best, idx)
  | n + 1, i, best, idx =>
    if p.evAt i ≤ best then next_mem_event_go p n (i + 1) (p.evAt i) i
    else next_mem_event_go p n (i + 1) best idx

/-- `next_mem_event`: the earliest, the highest index among equals. -/
def next_mem_event (p : Core) : UInt64 × Nat := next_mem_event_go p NUM_EVENTS 0 DISABLED 0

def inc_ly (ly : UInt8) : UInt8 := if ly == 153 then 0 else ly + 1

/-- `mode3_cycles_change`. -/
def mode3_cycles_change (p : Core) : Core :=
  let p := { p with next_m0_time := 0 }
  let p :=
    if p.evAt EV_M0IRQ != DISABLED && p.evAt EV_M0IRQ > p.now then
      let r := Predict.predicted_next_xpos_time p 166
      set_ev r.1 EV_M0IRQ r.2
    else p
  if p.evAt EV_HDMA != DISABLED && p.evAt EV_HDMA > p.last_m0_time then
    let r := Predict.predicted_next_xpos_time p 167
    set_ev { r.1 with next_m0_time := r.2 } EV_HDMA r.2
  else p

/-- `mode2_irq_event`. -/
def mode2_irq_event (p : Core) (t : UInt64) : Core :=
  let ly := if p.ev_ly - t < 16 then inc_ly p.ly else p.ly
  let stat := p.stat_reg
  let lyc := p.lyc_src
  let r := Irqs.ms_do_m2 p ly stat lyc
  let p := if r.2 then flag_irq r.1 2 t else r.1
  let next : UInt64 :=
    if p.stat_reg &&& 0x08 == 0 then
      if ly == 0 then 456 - 2 else if ly == 144 then 456 + 456 * 9 + 2 else 456
    else FRAME_CYCLES
  set_ev p EV_M2IRQ (t + Render.shl_ds p next)

/-- `mem_event`. -/
def mem_event (p : Core) (idx : Nat) (t : UInt64) : Core :=
  match idx with
  | 2 => -- EV_M1IRQ
    let stat := p.stat_reg
    let r := Irqs.ms_do_m1 p stat
    let p := flag_irq r.1 (if r.2 then 3 else 1) t
    let p := set_ev p EV_M1IRQ (t + Render.shl_ds p FRAME_CYCLES)
    { p with vblank_edge := true }
  | 3 => -- EV_LYCIRQ
    let r := Irqs.lyc_do_event p
    let p := if r.2 then flag_irq r.1 2 t else r.1
    set_ev p EV_LYCIRQ p.lyc_time
  | 4 => -- EV_SPRITEMAP
    let r := Sprites.do_event p t
    mode3_cycles_change (set_ev r.1 EV_SPRITEMAP r.2)
  | 5 => -- EV_HDMA
    let p := flag_hdma_video p
    let r := Predict.predicted_next_xpos_time p 167
    set_ev { r.1 with next_m0_time := r.2 } EV_HDMA r.2
  | 6 => mode2_irq_event p t -- EV_M2IRQ
  | 7 => -- EV_M0IRQ
    let ly := p.ly
    let stat := p.stat_reg
    let lyc := p.lyc_src
    let r := Irqs.ms_do_m0 p ly stat lyc
    let p := if r.2 then flag_irq r.1 2 t else r.1
    if p.stat_reg &&& 0x08 != 0 then
      let r := Predict.predicted_next_xpos_time p 166
      set_ev r.1 EV_M0IRQ r.2
    else set_ev p EV_M0IRQ DISABLED
  | 0 => -- EV_ONESHOT_STATIRQ
    set_ev (flag_irq p 2 0) EV_ONESHOT_STATIRQ DISABLED
  | _ => -- EV_ONESHOT_UPDATEWY2
    let p := mode3_cycles_change { p with wy2 := p.wy }
    set_ev p EV_ONESHOT_UPDATEWY2 DISABLED

/-- The `while guard < 10000` loop of `update`. -/
def update_loop : Nat → Core → UInt64 → Core
  | 0, p, _ => p
  | fuel + 1, p, cc =>
    let me := next_mem_event p
    let ly_first := p.ev_ly ≤ me.1
    let t := if ly_first then p.ev_ly else me.1
    if cc < t then p
    else
      let p := Render.update p t
      let p :=
        if ly_first then
          let p := Lycnt.ly_event p
          { p with ev_ly := p.ly_time }
        else mem_event p me.2 t
      update_loop fuel p cc

/-- `LCD::update(cc)`: runs the PPU and the events due up to `cc`, in order. -/
def update (p : Core) (cc : UInt64) : Core :=
  if p.lcdc &&& 0x80 == 0 then p
  else Render.update (update_loop 10000 p cc) cc

/-- `m0_time_of_current_line`. -/
def m0_time_of_current_line (p : Core) (cc : UInt64) : Core × UInt64 :=
  let p :=
    if cc ≥ p.next_m0_time then
      let r := Predict.predicted_next_xpos_time (update p cc) 167
      { r.1 with next_m0_time := r.2 }
    else p
  (p, if p.next_m0_time < p.ly_time then p.next_m0_time else p.last_m0_time)

/-- `hdma_period` (`isHdmaPeriod`). -/
def hdma_period (p : Core) (m0 cc : UInt64) : Bool :=
  p.ly.toUInt64 < VRES && cc + 3 + 3 * dsu p < p.ly_time && cc ≥ m0

def is_hdma_period (p : Core) (cc : UInt64) : Core × Bool :=
  if p.lcdc &&& 0x80 == 0 then (p, false)
  else
    let r := m0_time_of_current_line (update p cc) cc
    (r.1, hdma_period r.1 r.2 cc)

/-- `enable_hdma` (`LCD::enableHdma`). -/
def enable_hdma (p : Core) : Core :=
  let cc := p.cc
  if p.lcdc &&& 0x80 == 0 then { p with hdma_request := true }
  else
    let r := m0_time_of_current_line (update p cc) cc
    let p := if hdma_period r.1 r.2 (cc + 4) then flag_hdma_video r.1 else r.1
    set_ev p EV_HDMA p.next_m0_time

/-- `schedule_all`. -/
def schedule_all (p : Core) (cc : UInt64) (from_m0 : Bool) : Core :=
  let r := Predict.predicted_next_xpos_time p 167
  let p := { r.1 with next_m0_time := r.2 }
  let p := Irqs.lyc_reschedule p cc
  let p := { p with ev_ly := p.ly_time }
  let p := set_ev p EV_SPRITEMAP (Sprites.schedule p cc)
  let p := set_ev p EV_LYCIRQ p.lyc_time
  let p := set_ev p EV_M1IRQ (mode1_irq_schedule p cc)
  let stat := p.stat_reg
  let p := set_ev p EV_M2IRQ (mode2_irq_schedule p stat cc)
  let m0_on := if from_m0 then p.evAt EV_M0IRQ != DISABLED else p.stat_reg &&& 0x08 != 0
  let p :=
    if m0_on then
      let r := Predict.predicted_next_xpos_time p 166
      set_ev r.1 EV_M0IRQ r.2
    else p
  if p.evAt EV_HDMA != DISABLED then set_ev p EV_HDMA p.next_m0_time else p

/-- `speed_change` (`LCD::speedChange(cc)`). -/
def speed_change (p : Core) (cc : UInt64) : Core :=
  let p := update p cc
  let now0 := p.now
  let vc := if p.lcdc &&& 0x80 != 0 then Lycnt.frame_cycles p now0 else 0
  let p := { p with now := now0 - dsu p }
  let p := Sprites.reader_update p now0
  let p := { p with oam_lu := p.oam_lu - (now0 - p.now) }
  let p := { p with ds := !p.ds }
  let now := p.now
  let p := Lycnt.reset p vc now
  if p.lcdc &&& 0x80 != 0 then schedule_all p now true else p

/-! ## STAT and LYC -/

/-- `time_to_next_ly`: Gambatte's `int timeToNextLy = lyCounter.time() - cc`. -/
def time_to_next_ly (p : Core) (cc : UInt64) : Int64 :=
  (p.ly_time - cc).toUInt32.toInt32.toInt64

/-- `lyc_cmp_ly` (`getLycCmpLy`). -/
def lyc_cmp_ly (p : Core) (cc : UInt64) : UInt8 × Int64 :=
  let t := time_to_next_ly p cc
  let line := (Lycnt.line_time p).toInt64
  let ds := (dsu p).toInt64
  if p.ly.toUInt64 == LINES_PER_FRAME - 1 then
    let t := t - (line - 6 - 6 * ds)
    if t ≤ 0 then (0, t + line) else (p.ly, t)
  else
    let t := t - (2 + 2 * ds)
    if t ≤ 0 then (p.ly + 1, t + line) else (p.ly, t)

/-- `stat_triggers_m2_cgb`. -/
def stat_triggers_m2_cgb (p : Core) (old data ly : UInt8) (t : Int64) : Bool :=
  if old &&& 0x20 != 0 || data &&& (0x20 ||| 0x08) != 0x20 then false
  else
    let ds := (dsu p).toInt64
    if ly.toUInt64 < VRES - 1 then t ≤ (456 - 452) * (1 + ds) && t > 2
    else if ly.toUInt64 == VRES - 1 then t ≤ (456 - 452) * (1 + ds) && t > 4 + 2 * ds
    else if ly.toUInt64 == LINES_PER_FRAME - 1 then t ≤ (456 - 454) * (1 + ds) && t > 2
    else false

/-- `stat_triggers_m0_lyc_m1_cgb`. -/
def stat_triggers_m0_lyc_m1_cgb (p : Core) (old data : UInt8) (lycperiod : Bool) (cc : UInt64) :
    Bool :=
  let ly := p.ly.toUInt64.toInt64
  let t := time_to_next_ly p cc
  let ds := (dsu p).toInt64
  let m1_inv : Int64 := 456 - ((144 * 456 - 2) % 456)
  let lyc_irq := lycperiod && data &&& 0x40 != 0
  if ly < 143 || (ly == 143 && t > m1_inv * (1 + ds)) then
    let near : Int64 := if ly < 143 then 4 + 4 * ds else 4 + 2 * ds
    if p.evAt EV_M0IRQ < p.ly_time || t ≤ near then lyc_irq
    else if old &&& 0x08 != 0 then false
    else data &&& 0x08 != 0 || lyc_irq
  else if old &&& 0x10 != 0 && (ly < 153 || t > 3 + 3 * ds) then false
  else (data &&& 0x10 != 0 && (ly < 153 || t > 4 + 2 * ds)) || lyc_irq

/-- `stat_triggers_cgb`. -/
def stat_triggers_cgb (p : Core) (old data : UInt8) (cc : UInt64) : Bool :=
  if data &&& ~~~old &&& (0x40 ||| 0x20 ||| 0x10 ||| 0x08) == 0 then false
  else
    let ly := p.ly
    let t := time_to_next_ly p cc
    let c := lyc_cmp_ly p cc
    let lycperiod := c.1 == p.lyc_src && c.2 > 2
    if lycperiod && old &&& 0x40 != 0 then false
    else stat_triggers_m0_lyc_m1_cgb p old data lycperiod cc || stat_triggers_m2_cgb p old data ly t

/-- `stat_triggers_dmg`. -/
def stat_triggers_dmg (p : Core) (old : UInt8) (cc : UInt64) : Core × Bool :=
  let lyc_hit := (lyc_cmp_ly p cc).1 == p.lyc_src
  if p.ly.toUInt64 < VRES then
    let upper : UInt64 := 456 - 80 - 160
    let m0 := p.evAt EV_M0IRQ
    let cond := m0 == DISABLED && p.ly_time - cc < upper
    let r := if cond then Predict.predicted_next_xpos_time (update p cc) 166 else (p, m0)
    let p := r.1
    let m0 := r.2
    if m0 == DISABLED || m0 < p.ly_time then (p, lyc_hit && old &&& 0x40 == 0)
    else (p, old &&& 0x08 == 0 && !(lyc_hit && old &&& 0x40 != 0))
  else (p, old &&& 0x10 == 0 && !(lyc_hit && old &&& 0x40 != 0))

/-- `lcdstat_change` (`LCD::lcdstatChange`). -/
def lcdstat_change (p : Core) (data : UInt8) (cc : UInt64) : Core :=
  let p := update p cc
  let old := p.stat_reg
  let p := { p with stat_reg := data }
  let p := Irqs.lyc_stat_change p data cc
  let p :=
    if p.lcdc &&& 0x80 != 0 then
      let p :=
        if data &&& 0x08 != 0 && p.evAt EV_M0IRQ == DISABLED then
          let r := Predict.predicted_next_xpos_time (update p cc) 166
          set_ev r.1 EV_M0IRQ r.2
        else p
      let p := set_ev p EV_M2IRQ (mode2_irq_schedule p data cc)
      let p := set_ev p EV_LYCIRQ p.lyc_time
      let r := if p.cgb then (p, stat_triggers_cgb p old data cc) else stat_triggers_dmg p old cc
      if r.2 then flag_irq r.1 2 0 else r.1
    else p
  Irqs.ms_stat_change p data cc

/-- `write_stat`: a CPU write to FF41. -/
def write_stat (p : Core) (data : UInt8) (cc : UInt64) : Core :=
  let p := lcdstat_change p data cc
  let mask : UInt8 := if p.cgb then data else 0xFF
  let p :=
    if p.io_lcdc &&& 0x80 == 0 && p.io_stat &&& 0x04 != 0 && (~~~p.io_stat &&& 0x40 &&& mask) != 0
    then flag_irq p 2 0 else p
  { p with io_stat := (p.io_stat &&& 0x87) ||| (data &&& 0x78) }

/-- `lyc_trigger_blocked`. -/
def lyc_trigger_blocked (p : Core) (data : UInt8) (cc : UInt64) : Bool :=
  let t := time_to_next_ly p cc
  if p.ly.toUInt64 < VRES then
    p.stat_reg &&& 0x08 != 0 && p.evAt EV_M0IRQ > p.ly_time && data == p.ly
  else
    let near : Int64 := 2 + 2 * (dsu p).toInt64 + 2 * (cgbu p).toInt64
    p.stat_reg &&& 0x10 != 0 && !(p.ly.toUInt64 == LINES_PER_FRAME - 1 && t ≤ near)

/-- `lyc_triggers`. -/
def lyc_triggers (p : Core) (old data : UInt8) (cc : UInt64) : Bool :=
  if p.stat_reg &&& 0x40 == 0 || data.toUInt64 ≥ LINES_PER_FRAME || lyc_trigger_blocked p data cc then
    false
  else
    let c := lyc_cmp_ly p cc
    let ly := c.1
    let t := c.2
    let near : Int64 := 4 + 4 * (dsu p).toInt64 + 2 * (cgbu p).toInt64
    if t ≤ near then
      if old == ly && t > 2 * (cgbu p).toInt64 then false
      else data == inc_ly ly
    else data == ly

/-- `lyc_change` (`LCD::lycRegChange`). -/
def lyc_change (p : Core) (data : UInt8) (cc : UInt64) : Core :=
  let old := p.lyc_src
  if data == old then p
  else
    let p := update p cc
    let p := Irqs.lyc_lyc_change p data cc
    let p := Irqs.ms_lyc_change p data cc
    if p.lcdc &&& 0x80 != 0 then
      let p := set_ev p EV_LYCIRQ p.lyc_time
      if lyc_triggers p old data cc then
        if p.cgb && !p.ds then set_ev p EV_ONESHOT_STATIRQ (cc + 5) else flag_irq p 2 0
      else p
    else p

/-- `get_stat` (`LCD::getStat`): the mode bits and the LY=LYC flag as read at `cc`. -/
def get_stat (p : Core) (lyc : UInt8) (cc : UInt64) : Core × UInt8 :=
  if p.lcdc &&& 0x80 == 0 then (p, 0)
  else
    let p := update p cc
    let t := time_to_next_ly p cc
    let line : Int64 := 456 - (if p.ds then t >>> (1 : Int64) else t)
    let frame : Int64 := p.ly.toUInt64.toInt64 * 456 + line
    let vstart : Int64 := (VRES * 456).toInt64
    let fend : Int64 := FRAME_CYCLES.toInt64
    let in_vblank := frame ≥ vstart - 3 && frame < fend - 3
    let in_m2 := line < 77 || line ≥ 456 - 3
    let r := if !in_vblank && !in_m2 then m0_time_of_current_line p cc else (p, 0)
    let p := r.1
    let stat : UInt8 :=
      if in_vblank then
        if frame ≥ vstart - 2 && frame < fend - 4 + (dsu p).toInt64 then 1 else 0
      else if in_m2 then
        if !Sprites.inactive_after_enable p (cc + 1) then 2 else 0
      else if cc + 2 < r.2 && !Sprites.inactive_after_enable p (cc + 1) then 3 else 0
    let c := lyc_cmp_ly p cc
    (p, if lyc == c.1 && c.2 > 2 then stat ||| 0x04 else stat)

/-- `ly_value`: the LY register at `cc` from the LY counter as it stands. -/
def ly_value (p : Core) (cc : UInt64) : UInt8 :=
  let ly := p.ly
  let ahead := p.ly_time - cc
  if ly.toUInt64 == LINES_PER_FRAME - 1 then
    if ahead ≤ 2 * 456 - 2 then 0 else ly
  else if ahead ≤ 10 && ahead ≤ 6 + 4 * dsu p then
    let glitch := ahead == 6 + 4 * dsu p || (!p.ds && ahead == 5)
    if glitch then ly &&& (ly + 1) else ly + 1
  else ly

/-- `get_ly_reg` (`LCD::getLyReg`). -/
def get_ly_reg (p : Core) (cc : UInt64) : Core × UInt8 :=
  if p.lcdc &&& 0x80 == 0 then (p, 0)
  else
    let p := if cc ≥ p.ly_time then update p cc else p
    (p, ly_value p cc)

/-! ## Blocking -/

def inactive (p : Core) (cc : UInt64) : Bool := Sprites.inactive_after_enable p cc

def vram_readable (p : Core) (cc : UInt64) : Core × Bool :=
  let p := update p cc
  if p.lcdc &&& 0x80 == 0 || p.ly.toUInt64 ≥ VRES then (p, true)
  else if inactive p (cc + 1 - cgbu p + dsu p) then (p, true)
  else if (Lycnt.line_cycles p cc).toUInt64 + dsu p < 76 + 3 * cgbu p then (p, true)
  else
    let r := m0_time_of_current_line p cc
    (r.1, cc + 2 ≥ r.2)

def vram_writable (p : Core) (cc : UInt64) : Core × Bool :=
  let p := update p cc
  if p.lcdc &&& 0x80 == 0 || p.ly.toUInt64 ≥ VRES then (p, true)
  else if inactive p (cc + 1 - cgbu p + dsu p) then (p, true)
  else if (Lycnt.line_cycles p cc).toUInt64 + dsu p < 79 then (p, true)
  else
    let r := m0_time_of_current_line p cc
    (r.1, cc + 2 ≥ r.2)

def cgbp_accessible (p : Core) (cc : UInt64) : Core × Bool :=
  let p := update p cc
  if p.lcdc &&& 0x80 == 0 || p.ly.toUInt64 ≥ VRES || inactive p cc then (p, true)
  else if (Lycnt.line_cycles p cc).toUInt64 + dsu p < 80 then (p, true)
  else
    let r := m0_time_of_current_line p cc
    (r.1, cc ≥ r.2 + 2)

def oam_readable (p : Core) (cc : UInt64) : Core × Bool :=
  if p.lcdc &&& 0x80 == 0 || inactive p (cc + 4) then (p, true)
  else
    let p := update p cc
    let ly := p.ly.toUInt64
    if (Lycnt.line_cycles p cc).toUInt64 + 4 - dsu p ≥ 456 then
      (p, ly ≥ VRES - 1 && ly < LINES_PER_FRAME - 1)
    else if ly ≥ VRES then (p, true)
    else
      let r := m0_time_of_current_line p cc
      (r.1, cc + 2 ≥ r.2)

def oam_writable (p : Core) (cc : UInt64) : Core × Bool :=
  if p.lcdc &&& 0x80 == 0 || inactive p (cc + 4 + dsu p) then (p, true)
  else
    let p := update p cc
    let ly := p.ly.toUInt64
    let lc := (Lycnt.line_cycles p cc).toUInt64
    if lc + 3 + cgbu p ≥ 456 then (p, ly ≥ VRES - 1 && ly < LINES_PER_FRAME - 1)
    else if ly ≥ VRES then (p, true)
    else
      let r := m0_time_of_current_line p cc
      (r.1, cc + 2 ≥ r.2 || (lc == 76 && !p.cgb))

/-! ## Scroll and window registers -/

def scx_change (p : Core) (v : UInt8) (cc : UInt64) : Core :=
  mode3_cycles_change { update p (cc + 2 * cgbu p) with scx := v }

def scy_change (p : Core) (v : UInt8) (cc : UInt64) : Core :=
  { update p (cc + 2 * cgbu p) with scy := v }

def wx_change (p : Core) (v : UInt8) (cc : UInt64) : Core :=
  mode3_cycles_change { update p (cc + 1 + cgbu p) with wx := v }

/-- `wy_change` (`LCD::wyChange`). -/
def wy_change (p : Core) (v : UInt8) (cc : UInt64) : Core :=
  let p := { update p (cc + 1 + cgbu p) with wy := v }
  if p.cgb && p.lcdc &&& 0x80 != 0 then set_ev p EV_ONESHOT_UPDATEWY2 (cc + 6 - dsu p)
  else
    let p := update p (cc + 2)
    mode3_cycles_change { p with wy2 := p.wy }

/-- `oam_change` (`LCD::oamChange(cc)`): a CPU write to OAM. -/
def oam_change (p : Core) (cc : UInt64) : Core :=
  if p.lcdc &&& 0x80 != 0 then
    let p := Sprites.change (update p cc) cc
    set_ev p EV_SPRITEMAP (Sprites.schedule p cc)
  else p

/-! ## LCDC -/

/-- `lcdc_change` (`LCD::lcdcChange`). -/
def lcdc_change (p : Core) (data : UInt8) (cc : UInt64) : Core :=
  let old := p.lcdc
  if (old ^^^ data) &&& 0x80 != 0 then
    let p := Render.set_lcdc (update p cc) data cc
    if data &&& 0x80 != 0 then
      let p := Irqs.lyc_lcd_reset p
      let p := { p with ms_lyc := p.lyc_src }
      let hdma := p.evAt EV_HDMA
      let p := { p with ev := (Array.replicate 8 DISABLED).set! EV_HDMA hdma }
      schedule_all p cc false
    else { p with ev := Array.replicate 8 DISABLED }
  else if data &&& 0x80 != 0 then
    if p.cgb then
      let p := update p (cc + 1)
      let p := Render.set_lcdc p ((old &&& ~~~(0x10 : UInt8)) ||| (data &&& 0x10)) (cc + 1)
      let p := update p (cc + 2)
      let p := Render.set_lcdc p data (cc + 2)
      let p := if (old ^^^ data) &&& 0x04 != 0 then set_ev p EV_SPRITEMAP (Sprites.schedule p (cc + 2)) else p
      if (old ^^^ data) &&& 0x20 != 0 then mode3_cycles_change p else p
    else
      let p := update p cc
      let p := Render.set_lcdc p ((old &&& 0x04) ||| (data &&& ~~~(0x04 : UInt8))) cc
      let p :=
        if (old ^^^ data) &&& 0x04 != 0 then
          let p := Render.set_lcdc (update p (cc + 2)) data (cc + 2)
          set_ev p EV_SPRITEMAP (Sprites.schedule p (cc + 2))
        else p
      if (old ^^^ data) &&& (0x20 ||| 0x02) != 0 then mode3_cycles_change p else p
  else Render.set_lcdc (update p cc) data cc

/-- `write_lcdc`: a CPU write to FF40. -/
def write_lcdc (p : Core) (data : UInt8) (cc : UInt64) : Core :=
  if p.io_lcdc == data then p
  else
    let p :=
      if (p.io_lcdc ^^^ data) &&& 0x80 != 0 then
        let r := if data &&& 0x80 != 0 then (p, p.io_stat) else get_stat p p.io_lyc cc
        let p := r.1
        let stat := r.2
        let hdma_was := p.evAt EV_HDMA != DISABLED
        let p := lcdc_change p data cc
        let p := { p with io_stat := p.io_stat &&& 0xF8 }
        if data &&& 0x80 != 0 then
          if p.io_stat &&& 0x40 != 0 && p.io_lyc == 0 && stat &&& 0x04 == 0 then flag_irq p 2 0 else p
        else
          let p := { p with io_stat := p.io_stat ||| (stat &&& 0x04) }
          let frame := Render.shl_ds p FRAME_CYCLES
          let p := { p with off_cycles := frame - Render.shl_ds p (4 * 456) }
          if hdma_was then { p with hdma_request := true } else p
      else lcdc_change p data cc
    { p with io_lcdc := data }

/-! ## CPU access -/

def vram_index (p : Core) (addr : UInt16) : Nat :=
  let bank : Nat := if p.vram_bank != 0 && p.vram.size > 0x2000 then 0x2000 else 0
  bank + (addr &&& 0x1FFF).toNat

/-- `read_color` (`cgbBgColorRead` / `cgbSpColorRead`). -/
def read_color (p : Core) (bg : Bool) (cc : UInt64) : Core × UInt8 :=
  if !p.cgb then (p, 0xFF)
  else
    let r := cgbp_accessible p cc
    if !r.2 then (r.1, 0xFF)
    else if bg then (r.1, r.1.bg_pal.get! (r.1.io_bcps &&& 0x3F).toNat)
    else (r.1, r.1.obj_pal.get! (r.1.io_ocps &&& 0x3F).toNat)

def read_reg (p : Core) (addr : UInt16) (cc : UInt64) : Core × UInt8 :=
  match addr with
  | 0xFF40 => (p, p.io_lcdc)
  | 0xFF41 =>
    let r := get_stat p p.io_lyc cc
    (r.1, p.io_stat ||| r.2)
  | 0xFF42 => (p, p.io_scy)
  | 0xFF43 => (p, p.io_scx)
  | 0xFF44 => get_ly_reg p cc
  | 0xFF45 => (p, p.io_lyc)
  | 0xFF46 => (p, p.io_dma)
  | 0xFF47 => (p, p.io_bgp)
  | 0xFF48 => (p, p.io_obp0)
  | 0xFF49 => (p, p.io_obp1)
  | 0xFF4A => (p, p.io_wy)
  | 0xFF4B => (p, p.io_wx)
  | 0xFF4F => (p, p.io_vbk)
  | 0xFF68 => (p, p.io_bcps)
  | 0xFF6A => (p, p.io_ocps)
  | 0xFF69 => read_color p true cc
  | 0xFF6B => read_color p false cc
  | 0xFF6C => (p, p.io_opri)
  | _ => (p, 0xFF)

/-- `cpu_read`: a CPU read at the clock. -/
def cpu_read (p : Core) (addr : UInt16) : Core × UInt8 :=
  let cc := p.cc
  if addr ≥ 0x8000 && addr ≤ 0x9FFF then
    let r := vram_readable p cc
    if !r.2 then (r.1, 0xFF) else (r.1, r.1.vram.get! (vram_index r.1 addr))
  else if addr ≥ 0xFE00 && addr ≤ 0xFEFF then
    let r := oam_readable p cc
    if !r.2 || r.1.oam_dma then (r.1, 0xFF)
    else
      let a := (addr &&& 0xFF).toNat
      (r.1, if a < 160 then r.1.oam.get! a else r.1.extra_oam.get! (a - 160))
  else read_reg p addr cc

/-- `write_dmg_palette`: BGP/OBP0/OBP1. -/
def write_dmg_palette (p : Core) (which v : UInt8) (cc : UInt64) : Core :=
  let p := if !p.cgb || p.cgb_dmg then Palette.dmg_palette_change (update p cc) which v else p
  match which with
  | 0 => { p with io_bgp := v }
  | 1 => { p with io_obp0 := v }
  | _ => { p with io_obp1 := v }

/-- `write_color`: BCPD/OCPD. -/
def write_color (p : Core) (bg : Bool) (v : UInt8) (cc : UInt64) : Core :=
  if !p.cgb then p
  else
    let reg := if bg then p.io_bcps else p.io_ocps
    let index := (reg &&& 0x3F).toNat
    let current := if bg then p.bg_pal.get! index else p.obj_pal.get! index
    let p :=
      if current != v then
        let r := cgbp_accessible p cc
        if r.2 then Palette.cgb_color_change (update r.1 cc) bg index v else r.1
      else p
    let step : UInt8 := if p.cgb_dmg then 0 else reg >>> 7
    let next := (reg &&& ~~~(0x3F : UInt8)) ||| ((index.toUInt8 + step) &&& 0x3F)
    if bg then { p with io_bcps := next } else { p with io_ocps := next }

def write_reg (p : Core) (addr : UInt16) (v : UInt8) (cc : UInt64) : Core :=
  match addr with
  | 0xFF40 => write_lcdc p v cc
  | 0xFF41 => write_stat p v cc
  | 0xFF42 => { scy_change p v cc with io_scy := v }
  | 0xFF43 => { scx_change p v cc with io_scx := v }
  | 0xFF45 => { lyc_change p v cc with io_lyc := v }
  | 0xFF46 => { p with io_dma := v }
  | 0xFF47 => write_dmg_palette p 0 v cc
  | 0xFF48 => write_dmg_palette p 1 v cc
  | 0xFF49 => write_dmg_palette p 2 v cc
  | 0xFF4A => { wy_change p v cc with io_wy := v }
  | 0xFF4B => { wx_change p v cc with io_wx := v }
  | 0xFF4F => if p.cgb && !p.cgb_dmg then { p with vram_bank := v &&& 1, io_vbk := 0xFE ||| v } else p
  | 0xFF68 => if p.cgb then { p with io_bcps := v ||| 0x40 } else p
  | 0xFF6A => if p.cgb then { p with io_ocps := v ||| 0x40 } else p
  | 0xFF69 => write_color p true v cc
  | 0xFF6B => write_color p false v cc
  | 0xFF6C => if p.cgb then { p with io_opri := v ||| 0xFE } else p
  | _ => p

/-- `cpu_write`: a CPU write at the clock. -/
def cpu_write (p : Core) (addr : UInt16) (v : UInt8) : Core :=
  let cc := p.cc
  if addr ≥ 0x8000 && addr ≤ 0x9FFF then
    let r := vram_writable p cc
    if r.2 then
      let p := update r.1 cc
      { p with vram := p.vram.set! (vram_index p addr) v }
    else r.1
  else if addr ≥ 0xFE00 && addr ≤ 0xFEFF then
    let a := (addr &&& 0xFF).toNat
    let r := oam_writable p cc
    if r.2 && !r.1.oam_dma && (a < 160 || r.1.cgb) then
      let p := oam_change r.1 cc
      if a < 160 then { p with oam := p.oam.set! a v }
      else { p with extra_oam := p.extra_oam.set! (a - 160) v }
    else r.1
  else write_reg p addr v cc

/-! ## Post-boot state -/

/-- The `while pos < 4 && marks[pos] <= lc` loop of `position_state`. -/
def count_marks : List Int64 → Int64 → Nat
  | [], _ => 0
  | m :: ms, lc => if m ≤ lc then count_marks ms lc + 1 else 0

/-- `position_state` (`PPU::loadState`'s `lineCycleStates`). -/
def position_state (p : Core) (vc : UInt64) : Core :=
  let m3s := Render.m3_start_line_cycle p
  let lc := (vc % 456).toInt64
  if vc < 143 * 456 + m3s.toUInt64 + 80 then
    let pos := count_marks [m3s, m3s + 80, Render.WE_MASTER_PRIOR, Render.WE_MASTER_AFTER] lc
    let at_ : Int64 :=
      match pos with
      | 0 => m3s
      | 1 => m3s + 80
      | 2 => Render.WE_MASTER_PRIOR
      | 3 => Render.WE_MASTER_AFTER
      | _ => m3s + 456
    let st : PState :=
      match pos with
      | 1 => .M3StartF1
      | 2 => .M2LyNon0F0
      | 3 => .M2LyNon0F1
      | _ => .M3StartF0
    let p := { p with state := st, cycles := lc - at_ }
    if pos == 1 then { p with xpos := (lc - m3s + 1).toUInt64.toUInt8, cycles := -1 } else p
  else
    { p with cycles := vc.toInt64 - FRAME_CYCLES.toInt64 - Render.we_master_check_ly0 p,
             state := .M2Ly0 }

/-- `post_boot`: positions an LCD-on state at video cycle `vc`. -/
def post_boot (p : Core) (compat : Bool) (vc : UInt64) : Core :=
  let cc := p.cc
  let p := { p with io_lcdc := 0x91, lcdc := 0x91, io_bgp := 0xFC }
  let p := if !p.cgb then Palette.dmg_palette_change p 0 0xFC else p
  let p := if compat && p.cgb then { p with cgb_dmg := true } else p
  let p := { p with now := cc }
  let p := Lycnt.reset p vc cc
  let p := { p with oam_lu := cc }
  let p := Sprites.change p cc
  let p := Sprites.map_sprites p
  let p := { p with win_ypos := 0xFF, wy2 := p.wy, xpos := 0, endx := 8, last_m0_time := cc - 1234 }
  let p := position_state p vc
  let p := { p with stat_reg := p.io_stat, lyc_src := p.io_lyc, lyc_stat_src := p.io_stat,
                    lyc_cur := p.io_lyc, lyc_stat_cur := p.io_stat, ms_lyc := p.io_lyc,
                    ms_stat := p.io_stat }
  let now := p.now
  let r := Predict.predicted_next_xpos_time p 167
  let p := { r.1 with next_m0_time := r.2 }
  let p := Irqs.lyc_reschedule p now
  let p := { p with ev := Array.replicate 8 DISABLED }
  let p := { p with ev_ly := p.ly_time }
  let p := set_ev p EV_SPRITEMAP (Sprites.schedule p now)
  let p := set_ev p EV_LYCIRQ p.lyc_time
  let p := set_ev p EV_M1IRQ (mode1_irq_schedule p now)
  let stat := p.stat_reg
  let p := set_ev p EV_M2IRQ (mode2_irq_schedule p stat now)
  let p := if p.stat_reg &&& 0x08 != 0 then set_ev p EV_M0IRQ now else p
  Palette.refresh_palettes p

end Ratboy.Ppu.Lcd
