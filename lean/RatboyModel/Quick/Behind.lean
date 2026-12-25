/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
-- Derived from Gambatte-Speedrun r717 libgambatte/src/memory.cpp (GPL-2.0-only),
-- Copyright (C) 2007 sinamas and contributors.
import RatboyModel.Gb.ClockTick
import RatboyModel.Quick.Timer
/-! Catching up (`crates/quick/src/behind.rt`), transliterated over the console record, and the
catch-up invariant: **`sync` and `apu_flush` are the T-cycles of `Gb::cycle`** (`Clock.run_t`), and
those T-cycles commute with everything the CPU does to plain memory in the meantime.

The PPU and APU are behind interfaces; what quick relies on in them beyond their single steps is
stated as `BulkPpu`, `QuietPpu` and `BulkApu`. -/

namespace Ratboy.Quick.Behind

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Timer

/-- The PPU fields `behind.rt` reads and writes. -/
class QuickPpu (P : Type) extends DmaPpu P where
  lcdc : P → UInt8
  ds : P → Bool
  irq : P → UInt8
  off_cycles : P → UInt64
  ev : P → Nat → UInt64
  ev_ly : P → UInt64
  /-- `cc += s`, and `off_cycles += s` while the LCD is off. -/
  skip : P → UInt64 → P

class QuickApu (A : Type) extends ClockApu A where
  run : A → UInt64 → A
  /-- The units `run` is meant for (the concrete APU: `Apu.WF`); `BulkApu` speaks of these only. -/
  wf : A → Prop := fun _ => True

variable {P A : Type} [QuickPpu P] [QuickApu A]

def CHUNK : Nat := 24
def DISABLED : UInt64 := 0xFFFFFFFFFFFFFFFF
def FRAME_CYCLES : UInt64 := 70224
def NUM_EVENTS : Nat := 8
def EV_ONESHOT_STATIRQ : Nat := 0
def EV_ONESHOT_UPDATEWY2 : Nat := 1
def EV_M1IRQ : Nat := 2
def EV_LYCIRQ : Nat := 3
def EV_SPRITEMAP : Nat := 4
def EV_HDMA : Nat := 5
def EV_M2IRQ : Nat := 6
def EV_M0IRQ : Nat := 7

/-- What `Quick` keeps about the parts that are behind. -/
structure Lag where
  synced : UInt64
  cart_at : UInt64
  apu_owed : UInt64
deriving Repr, DecidableEq, Inhabited

def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => iter f n (f x)

/-! ## `behind.rt` -/

def phase_at (gb : Gb P A) (q : Lag) (t : UInt64) : Nat :=
  (gb.tick_phase.toNat + (t - q.synced).toNat) % 256

/-- How many ticks in `(a, a + len]` have a phase that is a multiple of `m`, `p` the phase at
`a`. -/
def hits (p len m : Nat) : Nat :=
  let first := m - p % m
  if len < first then 0 else 1 + (len - first) / m

/-- The tick of the `k`-th dot (`k ≥ 1`) after tick `now`. -/
def dot_tick (now : UInt64) (p : Nat) (k : UInt64) : UInt64 :=
  let first : UInt64 := if p % 2 == 0 then 2 else 1
  now + first + 2 * (k - 1)

def serial : Nat → Gb P A → Gb P A
  | 0, gb => gb
  | n + 1, gb =>
    if !gb.serial.active then gb
    else
      let r := gb.serial.tick
      serial n { gb with serial := r.1, iflag := if r.2 then gb.iflag ||| 0x08 else gb.iflag }

def cart_sync (q : Lag) (gb : Gb P A) : Lag × Gb P A :=
  let now := gb.counters.ticks
  if now == q.cart_at then (q, gb)
  else
    let n := hits (phase_at gb q q.cart_at) (now - q.cart_at).toNat 256
    ({ q with cart_at := now }, { gb with cart := iter Cart.Cart.tick n gb.cart })

def apu_flush (q : Lag) (gb : Gb P A) : Lag × Gb P A :=
  ({ q with apu_owed := 0 },
   if q.apu_owed > 0 then { gb with apu := QuickApu.run gb.apu q.apu_owed } else gb)

def min_ev (p : P) : Nat → UInt64 → UInt64
  | 0, best => best
  | i + 1, best =>
    let best := min_ev p i best
    if QuickPpu.ev p i < best then QuickPpu.ev p i else best

def ds_step (gb : Gb P A) : Nat := if QuickPpu.ds gb.ppu then 2 else 1

/-- Dots until the PPU's next own event, at least 1. -/
def dots_to_event (gb : Gb P A) : Nat :=
  let p := gb.ppu
  if QuickPpu.irq p != 0 then 1
  else
    let step : UInt64 := if QuickPpu.ds p then 2 else 1
    let best :=
      if QuickPpu.lcdc p &&& 0x80 == 0 then
        let frame := if QuickPpu.ds p then FRAME_CYCLES * 2 else FRAME_CYCLES
        DmaPpu.cc p + (if frame ≤ QuickPpu.off_cycles p then 0 else frame - QuickPpu.off_cycles p)
      else min_ev p NUM_EVENTS DISABLED
    let best :=
      if gb.ppu_irq_hold != 0 && decide (gb.ppu_irq_due < best) then gb.ppu_irq_due else best
    if best == DISABLED then DISABLED.toNat
    else if best ≤ DmaPpu.cc p then 1
    else (best - DmaPpu.cc p + step - 1).toNat / step.toNat

/-- `after_dot`: the end of `clock.rt`'s `dot`, without the APU tick. -/
def after_dot (gb : Gb P A) : Gb P A :=
  let gb := take_ppu_irqs gb
  if DmaPpu.vblank_started gb.ppu then count_frame gb else gb

/-- One dot of the PPU side, as `Clock.dot` does it (the APU's tick aside). -/
def ppu_dot (gb : Gb P A) : Gb P A := after_dot { gb with ppu := DmaPpu.dot gb.ppu }

/-- The loop of `ppu_dots`; `chunk`: a picture is wanted. Every pass takes a dot, so `fuel = left`
is enough. -/
def ppu_dots_loop (chunk : Bool) : Nat → Nat → Gb P A → Gb P A
  | 0, _, gb => gb
  | fuel + 1, left, gb =>
    if left = 0 then gb
    else
      let k := min (dots_to_event gb) left
      let k := if chunk && QuickPpu.lcdc gb.ppu &&& 0x80 != 0 && decide (k > CHUNK) then CHUNK else k
      let skip := UInt64.ofNat (ds_step gb * (k - 1))
      ppu_dots_loop chunk fuel (left - k)
        (ppu_dot { gb with ppu := QuickPpu.skip gb.ppu skip })

def ppu_dots (chunk : Bool) (n : Nat) (gb : Gb P A) : Gb P A := ppu_dots_loop chunk n n gb

/-- The timer and serial port of `sync` (unless STOP mode stands them still). -/
def counters_sync (nt : Nat) (gb : Gb P A) : Gb P A :=
  if !gb.stop_mode then
    let r := Quick.Timer.run gb.timer nt
    serial nt { gb with timer := r.1, iflag := if r.2 then gb.iflag ||| 0x04 else gb.iflag }
  else gb

/-- Everything but the CPU and the APU to `counters.ticks`. -/
def sync (chunk : Bool) (q : Lag) (gb : Gb P A) : Lag × Gb P A :=
  let now := gb.counters.ticks
  if now == q.synced then (q, gb)
  else
    let c := cart_sync q gb
    let len := (now - q.synced).toNat
    let p := c.2.tick_phase.toNat
    let nt := len / ticks_per_t c.2
    let gb := counters_sync nt c.2
    let dots := hits p len 2
    let gb := ppu_dots chunk dots gb
    -- the sound unit stands still in STOP mode
    ({ c.1 with apu_owed := if c.2.stop_mode then c.1.apu_owed else c.1.apu_owed + UInt64.ofNat dots,
                synced := now },
     { gb with tick_phase := UInt8.ofNat (p + len) })

/-- `if (ev i) < ev then ev i else ev`. -/
def take_ev (p : P) (ev : UInt64) (i : Nat) : UInt64 :=
  if QuickPpu.ev p i < ev then QuickPpu.ev p i else ev

/-- `stat_event`: the first LCD event at or after `start` that can raise the STAT request, or move
one that can. -/
def stat_event (p : P) (start : UInt64) : UInt64 :=
  let ev := [EV_ONESHOT_STATIRQ, EV_M1IRQ, EV_LYCIRQ, EV_M2IRQ, EV_M0IRQ, EV_HDMA].foldl
    (take_ev p) start
  if QuickPpu.ev p EV_M0IRQ != DISABLED || QuickPpu.ev p EV_HDMA != DISABLED then
    take_ev p (take_ev p ev EV_SPRITEMAP) EV_ONESHOT_UPDATEWY2
  else ev

/-- The PPU part of `next_event_for`: the event it waits for, in PPU clocks. -/
def next_ppu_ev (gb : Gb P A) (ie : UInt8) : UInt64 :=
  let p := gb.ppu
  let ev :=
    if QuickPpu.lcdc p &&& 0x80 == 0 then
      let frame := if QuickPpu.ds p then FRAME_CYCLES * 2 else FRAME_CYCLES
      DmaPpu.cc p + (if frame ≤ QuickPpu.off_cycles p then 0 else frame - QuickPpu.off_cycles p)
    else
      let ev := QuickPpu.ev p EV_M1IRQ
      if ie &&& 0x02 != 0 then stat_event p ev else ev
  if gb.ppu_irq_hold != 0 && decide (gb.ppu_irq_due < ev) then gb.ppu_irq_due else ev

/-- The dot (counted from `synced`) at which the PPU may next be seen; `none`: never. -/
def next_ppu_dot (gb : Gb P A) (ie : UInt8) : Option UInt64 :=
  if QuickPpu.irq gb.ppu != 0 then some 1
  else
    let ev := next_ppu_ev gb ie
    let step : UInt64 := if QuickPpu.ds gb.ppu then 2 else 1
    if ev != DISABLED then
      some (if ev ≤ DmaPpu.cc gb.ppu then 1 else (ev - DmaPpu.cc gb.ppu + step - 1) / step)
    else none

def earlier (a b : UInt64) : UInt64 := if a < b then a else b

def next_timer (gb : Gb P A) (now : UInt64) (ie : UInt8) : UInt64 :=
  let tpt : UInt64 := if gb.double_speed then 1 else 2
  let t : UInt64 :=
    if ie &&& 0x04 != 0 && gb.timer.tac &&& 4 != 0 then
      match Quick.Timer.until_overflow gb.timer with
      | some n => now + UInt64.ofNat n * tpt
      | none => now + 1
    else DISABLED
  if gb.timer.reload != .Idle then earlier (now + 1) t else t

def next_serial (gb : Gb P A) (now : UInt64) (ie : UInt8) : UInt64 :=
  let tpt : UInt64 := if gb.double_speed then 1 else 2
  if ie &&& 0x08 != 0 && gb.serial.active then now + gb.serial.left.toUInt64 * tpt else DISABLED

/-- `next_event_for`: the first tick at or after which the CPU might see something new. -/
def next_event_for (gb : Gb P A) (q : Lag) (ie : UInt8) : UInt64 :=
  let now := q.synced
  let ppu := match next_ppu_dot gb ie with
    | some k => dot_tick now gb.tick_phase.toNat k
    | none => DISABLED
  earlier (earlier ppu (next_timer gb now ie)) (next_serial gb now ie)

def next_event (gb : Gb P A) (q : Lag) : UInt64 := next_event_for gb q gb.ie

/-! ## What quick relies on in the PPU and the APU -/

/-- The clock room the PPU laws assume: the PPU clock stays below `ROOM` over the dots they cover
(no invariant kept by every dot can bound the clock, so the bound is a hypothesis of each law). -/
def ROOM : Nat := 2 ^ 60

/-- Skipping to the next event: the dot after `j` dots without an event is one dot from the skipped
clock. (`j + 1` dots are not `j` dots that only move the clock: an LCD-on dot also advances the
renderer; `Ppu::catch_up` is what makes the two sides equal.) `Good` is whatever invariant of the
console the PPU needs; every dot keeps it.

For the concrete PPU this is equality on the machine-visible state: instantiate `P` with the PPU
without its picture data (which feeds nothing back). -/
structure BulkPpu (Good : Gb P A → Prop) : Prop where
  good_dot : ∀ gb, Good gb → (DmaPpu.cc gb.ppu).toNat + 2 < ROOM → Good (ppu_dot gb)
  /-- A dot moves the PPU clock by at most 2. -/
  cc_dot : ∀ gb, Good gb → (DmaPpu.cc (ppu_dot gb).ppu).toNat ≤ (DmaPpu.cc gb.ppu).toNat + 2
  quiet : ∀ (gb : Gb P A) (j : Nat), Good gb → (DmaPpu.cc gb.ppu).toNat + 2 * (j + 1) < ROOM →
    j + 1 ≤ dots_to_event gb →
    iter ppu_dot (j + 1) gb =
      ppu_dot { gb with ppu := QuickPpu.skip gb.ppu (UInt64.ofNat (ds_step gb * j)) }
  /-- Nor does `Good` depend on what the other parts do. -/
  frame : ∀ (gb : Gb P A) t s f c, Good gb → Good { gb with timer := t, serial := s, iflag := f, cart := c }

/-- Before the dot `next_ppu_dot` names, no dot sets a bit of IF that `ie` enables, and no frame
ends. -/
def QuietPpu (Good : Gb P A → Prop) : Prop :=
  ∀ (gb : Gb P A) (ie : UInt8) (d : Nat), Good gb → (DmaPpu.cc gb.ppu).toNat + 2 * d < ROOM →
    (∀ k, next_ppu_dot gb ie = some k → d < k.toNat) →
    (iter ppu_dot d gb).iflag &&& ie = gb.iflag &&& ie ∧
      (iter ppu_dot d gb).counters.frames = gb.counters.frames

/-- Nor do those dots put an interrupt IE enables on hold (HALT's check reads `IE & (IF | hold)`). -/
def QuietHold (Good : Gb P A → Prop) : Prop :=
  ∀ (gb : Gb P A) (ie : UInt8) (d : Nat), Good gb → (DmaPpu.cc gb.ppu).toNat + 2 * d < ROOM →
    (∀ k, next_ppu_dot gb ie = some k → d < k.toNat) →
    (iter ppu_dot d gb).ppu_irq_hold &&& ie = gb.ppu_irq_hold &&& ie

/-- `Apu::run` is that many ticks, on the units `QuickApu.wf` admits, and a tick keeps them. -/
structure BulkApu (A : Type) [QuickApu A] : Prop where
  run : ∀ (a : A) (n : UInt64), QuickApu.wf a → QuickApu.run a n = iter ClockApu.tick n.toNat a
  tick : ∀ a : A, QuickApu.wf a → QuickApu.wf (ClockApu.tick a)

end Ratboy.Quick.Behind
