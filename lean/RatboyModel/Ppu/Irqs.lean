/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
-- Derived from Gambatte-Speedrun r717 libgambatte/src/video* (GPL-2.0-only),
-- Copyright (C) 2007 sinamas and contributors.
import RatboyModel.Ppu.Lycnt
/-! The LY=LYC interrupt and the mode-interrupt blocking state (`crates/ppu/src/irqs.rt`;
Gambatte r717 `video/lyc_irq.cpp`, `video/mstat_irq.h`). -/

namespace Ratboy.Ppu.Irqs
open Ratboy.Ppu

/-- `schedule(stat, lyc, cc)`. -/
def schedule (p : Core) (stat lyc : UInt8) (cc : UInt64) : UInt64 :=
  if stat &&& 0x40 != 0 && lyc.toUInt64 < LINES_PER_FRAME then
    let fc : UInt64 := if lyc != 0 then lyc.toUInt64 * 456 - 2 else 153 * 456 + 6
    Lycnt.next_frame_cycle p fc cc
  else DISABLED

def blocked_by_m2_or_m1 (ly stat : UInt8) : Bool :=
  if ly ≤ 144 && ly > 0 then stat &&& 0x20 != 0 else stat &&& 0x10 != 0

/-- `LycIrq::regChange`. -/
def lyc_reg_change (p : Core) (stat lyc : UInt8) (cc : UInt64) : Core :=
  let time_src := schedule p stat lyc cc
  let p := { p with lyc_stat_src := stat, lyc_src := lyc }
  let p := if time_src < p.lyc_time then { p with lyc_time := time_src } else p
  let ahead := p.lyc_time - cc
  if p.cgb then
    let limit : UInt64 := if p.ds then 10 else 6
    let p := if ahead > limit || (time_src != p.lyc_time && ahead > 2) then
      { p with lyc_cur := lyc } else p
    if ahead > 2 then { p with lyc_stat_cur := stat } else p
  else
    let p := if ahead > 4 || time_src != p.lyc_time then { p with lyc_cur := lyc } else p
    { p with lyc_stat_cur := stat }

def lyc_stat_change (p : Core) (stat : UInt8) (cc : UInt64) : Core :=
  lyc_reg_change p stat p.lyc_src cc

def lyc_lyc_change (p : Core) (lyc : UInt8) (cc : UInt64) : Core :=
  lyc_reg_change p p.lyc_stat_src lyc cc

/-- `LycIrq::doEvent`: whether the LYC interrupt fires now. -/
def lyc_do_event (p : Core) : Core × Bool :=
  let flag :=
    if (p.lyc_stat_cur ||| p.lyc_stat_src) &&& 0x40 != 0 then
      let cmp : UInt8 := if p.ly.toUInt64 == LINES_PER_FRAME - 1 then 0 else p.ly + 1
      p.lyc_cur == cmp && !blocked_by_m2_or_m1 p.lyc_cur p.lyc_stat_cur
    else false
  let p := { p with lyc_cur := p.lyc_src, lyc_stat_cur := p.lyc_stat_src }
  let t := p.lyc_time
  ({ p with lyc_time := schedule p p.lyc_stat_cur p.lyc_cur t }, flag)

/-- `LycIrq::reschedule`. -/
def lyc_reschedule (p : Core) (cc : UInt64) : Core :=
  let a := schedule p p.lyc_stat_cur p.lyc_cur cc
  let b := schedule p p.lyc_stat_src p.lyc_src cc
  { p with lyc_time := if a < b then a else b }

/-- `LycIrq::lcdReset`. -/
def lyc_lcd_reset (p : Core) : Core :=
  { p with lyc_stat_cur := p.lyc_stat_src, lyc_cur := p.lyc_src }

def min3 (a b c : UInt64) : UInt64 :=
  let m := if a < b then a else b
  if m < c then m else c

/-- `MStatIrqEvent::lycRegChange`. -/
def ms_lyc_change (p : Core) (lyc : UInt8) (cc : UInt64) : Core :=
  let m0 := p.evAt EV_M0IRQ
  let m2 := p.evAt EV_M2IRQ
  let first := if m0 < m2 then m0 else m2
  let t := cc + (if p.cgb then 5 else 0) + 1 - (if p.ds then 1 else 0)
  if t < first then { p with ms_lyc := lyc } else p

/-- `MStatIrqEvent::statRegChange`. -/
def ms_stat_change (p : Core) (stat : UInt8) (cc : UInt64) : Core :=
  let first := min3 (p.evAt EV_M0IRQ) (p.evAt EV_M1IRQ) (p.evAt EV_M2IRQ)
  let t := cc + (if p.cgb then 2 else 0)
  if t < first then { p with ms_stat := stat } else p

/-- `doM0Event`. -/
def ms_do_m0 (p : Core) (ly stat lyc : UInt8) : Core × Bool :=
  let flag := (stat ||| p.ms_stat) &&& 0x08 != 0 && (p.ms_stat &&& 0x40 == 0 || ly != p.ms_lyc)
  ({ p with ms_lyc := lyc, ms_stat := stat }, flag)

/-- `doM1Event`. -/
def ms_do_m1 (p : Core) (stat : UInt8) : Core × Bool :=
  let flag := stat &&& 0x10 != 0 && p.ms_stat &&& (0x20 ||| 0x08) == 0
  ({ p with ms_stat := stat }, flag)

/-- `doM2Event`. -/
def ms_do_m2 (p : Core) (ly stat lyc : UInt8) : Core × Bool :=
  let blocked_m1 := ly == 0 && p.ms_stat &&& 0x10 != 0
  let prev : UInt8 := if ly == 0 then 0 else ly - 1
  let blocked_lyc := p.ms_stat &&& 0x40 != 0 && prev == p.ms_lyc
  let flag := !blocked_m1 && !blocked_lyc
  ({ p with ms_lyc := lyc, ms_stat := stat }, flag)

end Ratboy.Ppu.Irqs
