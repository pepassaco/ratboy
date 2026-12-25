/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
-- Derived from Gambatte-Speedrun r717 libgambatte/src/memory.cpp (GPL-2.0-only),
-- Copyright (C) 2007 sinamas and contributors.
import RatboyModel.Quick.Lib
import RatboyModel.Gb.Power
/-! # crates/quick/src/lib.rt: the loop

`quick::run` as a Lean function, one definition per Rust function (after the speed round of
2026-12-25), on top of `Lib.lean` (the step decisions) and lean-quick's `Behind.lean` (the
catch-up). `block::run` is a parameter `Blk`: lean-quick models it in `Block*.lean`.

`Quick::stats` is left out (host-facing, never read by the machine). `Output` is the console
glue's (`serial`); the picture is the PPU's (`chunk` is `Output::want_video`). -/

namespace Ratboy.Quick.Loop

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Quick.Behind Ratboy.Quick.Lib

variable {P A : Type} [LibPpu P] [QuickApu A]

/-- What a run keeps besides the console (lib.rt `Quick`, without `stats`). -/
structure Quick where
  lag : Lag
  next_event : UInt64
  rom_lo : Nat
  rom_hi : Nat
  wram_hi : Nat
  boot : Bool
  if_until : UInt64
  if_valid : Bool

/-- `block::run`'s signature: `(q, gb, mt, limit, room, pending, single)` to the M-cycles run and
the console after them. -/
abbrev Blk (P A : Type) := Quick → Gb P A → UInt64 → UInt64 → UInt64 → UInt8 → Bool → Nat × Gb P A

/-- `remap`. -/
def remap (q : Quick) (gb : Gb P A) : Quick :=
  { q with boot := gb.boot_mapped, rom_lo := gb.cart.rom_offset 0x0000,
           rom_hi := gb.cart.rom_offset 0x4000, wram_hi := wram_index gb 0xD000 }

/-- `resynced`: after a whole `Gb::cycle`, nothing is behind. -/
def resynced (q : Quick) (gb : Gb P A) : Quick :=
  let t := gb.counters.ticks
  let lag : Lag := { synced := t, cart_at := t, apu_owed := 0 }
  remap { q with if_valid := false, lag := lag, next_event := next_event gb lag } gb

/-- `catch_up`. -/
def catch_up (chunk : Bool) (q : Quick) (gb : Gb P A) : Quick × Gb P A :=
  let (lag, gb) := sync chunk q.lag gb
  ({ q with if_valid := false, lag := lag, next_event := next_event gb lag }, gb)

/-- `settle`. -/
def settle (chunk : Bool) (q : Quick) (gb : Gb P A) : Quick × Gb P A :=
  let (lag, gb) := sync chunk q.lag gb
  let (lag, gb) := cart_sync lag gb
  let (lag, gb) := apu_flush lag gb
  ({ q with lag := lag }, { gb with ppu := DmaPpu.set_halted gb.ppu (held gb) })

/-- `touches_apu`. A halted CPU counts: on DMG `dmg_early_wake` wakes it and reads at PC in the
same M-cycle, and PC may be in the I/O range. -/
def touches_apu (gb : Gb P A) : Bool :=
  let io := match gb.cpu.next with
    | .read a => decide (a ≥ 0xFF00) && decide (a < 0xFF80)
    | .write a _ => decide (a ≥ 0xFF00) && decide (a < 0xFF80)
    | .idle => false
  io || gb.cpu.opcode == 0x10 || gb.cpu.phase == .halted || gb.cpu.phase == .stopped ||
    gb.switch_pause != 0

/-- `behind_cycle`: everything caught up to the access, the PPU told whether the CPU is held
(a quick HALT leaves the flag as it was), `m_cycle_body`; if the M-cycle changed whether the CPU
is held, its dots run before the tail tells the PPU, as `m_cycle`'s `run_t` then tail. -/
def behind_cycle (chunk : Bool) (q : Quick) (gb : Gb P A) (out : Output) : Quick × Gb P A × Output :=
  let q := { q with if_valid := false }
  let (lag, gb) := sync chunk q.lag gb
  let (lag, gb) := cart_sync lag gb
  let (lag, gb) := if touches_apu gb then apu_flush lag gb else (lag, gb)
  let q := { q with lag := lag }
  let wrote := match gb.cpu.next with
    | .write _ _ => gb.stall == 0
    | _ => false
  let h := held gb
  let gb := { gb with ppu := DmaPpu.set_halted gb.ppu h }
  let (gb, out, ran) := m_cycle_body gb out
  if ran then
    let gb := { gb with counters := { gb.counters with ticks := gb.counters.ticks + m_ticks gb } }
    let (lag, gb) := if held gb != h then sync chunk q.lag gb else (q.lag, gb)
    let q := { q with lag := lag }
    let gb := m_cycle_tail gb
    let q := { q with next_event := next_event gb q.lag }
    (if wrote then remap q gb else q, gb, out)
  else
    let (lag, gb) := apu_flush q.lag gb
    let q := { q with lag := lag }
    let gb := m_cycle_tail (m_cycle_hdma gb)
    (resynced q gb, gb, out)

/-- `wram_at`. -/
def wram_at (q : Quick) (a : UInt16) : Nat :=
  let off := (a &&& 0x1FFF).toNat
  if off < 0x1000 then off else q.wram_hi + (off - 0x1000)

/-- `ppu_cc_now`. -/
def ppu_cc_now (q : Quick) (gb : Gb P A) : UInt64 :=
  let dots := hits gb.tick_phase.toNat (gb.counters.ticks - q.lag.synced).toNat 2
  let step : UInt64 := if QuickPpu.ds gb.ppu then 2 else 1
  DmaPpu.cc gb.ppu + step * UInt64.ofNat dots

/-- `ly_now`. -/
def ly_now (q : Quick) (gb : Gb P A) : Option UInt8 :=
  if QuickPpu.lcdc gb.ppu &&& 0x80 == 0 then some 0
  else
    let cc := ppu_cc_now q gb
    if cc ≥ LibPpu.ly_time gb.ppu then none else some (LibPpu.ly_value gb.ppu cc)

/-- `ppu::VRES`. -/
def VRES : UInt64 := 144

/-- `vram_until`. -/
def vram_until (q : Quick) (gb : Gb P A) : UInt64 :=
  let p := gb.ppu
  if LibPpu.render p then 0
  else if QuickPpu.lcdc p &&& 0x80 == 0 then 0xFFFFFFFFFFFFFFFF
  else
    let h := if LibPpu.ly_time p ≤ LibPpu.wake p then LibPpu.ly_time p else LibPpu.wake p
    if (LibPpu.ly p).toUInt64 < VRES || h ≤ DmaPpu.cc p then 0
    else
      let step : UInt64 := if QuickPpu.ds p then 2 else 1
      let k := (h - DmaPpu.cc p + step - 1) / step
      dot_tick q.lag.synced gb.tick_phase.toNat k

/-- `if_exact`: whether IF is exact in every bit, and the cache. -/
def if_exact (q : Quick) (gb : Gb P A) : Bool × Quick :=
  let q := if !q.if_valid then { q with if_until := next_event_for gb q.lag 0x1F, if_valid := true } else q
  (decide (gb.counters.ticks < q.if_until), q)

/-- The read part of `quick_cycle`: the byte, or `none` (not plain); it may catch up the cartridge
or fill the IF cache. -/
def quick_read (q : Quick) (gb : Gb P A) (a : UInt16) : Option (UInt8 × Quick × Gb P A) :=
  if a < 0x8000 then
    if q.boot then some (read_other gb a, q, gb)
    else
      let base := if a < 0x4000 then q.rom_lo else q.rom_hi
      some (gb.cart.rom.get! (base + (a &&& 0x3FFF).toNat), q, gb)
  else if decide (a ≥ 0xC000) && decide (a < 0xFE00) then some (gb.wram.get! (wram_at q a), q, gb)
  else if decide (a ≥ 0xFF80) && decide (a < 0xFFFF) then some (gb.hram.get! (a - 0xFF80).toNat, q, gb)
  else if a == 0xFFFF then some (gb.ie, q, gb)
  else if decide (a ≥ 0xA000) && decide (a < 0xC000) then
    let (lag, gb) := cart_sync q.lag gb
    some (gb.cart.read a, { q with lag := lag }, gb)
  else if a == 0xFF0F then
    let (ok, q) := if_exact q gb
    if ok then some (0xE0 ||| gb.iflag, q, gb) else none
  else if a == 0xFF44 then
    match ly_now q gb with
    | some v => some (v, q, gb)
    | none => none
  else none

/-- The write part of `quick_cycle`, or `none`. -/
def quick_write (q : Quick) (gb : Gb P A) (a : UInt16) (v : UInt8) : Option (Quick × Gb P A) :=
  if decide (a ≥ 0xC000) && decide (a < 0xFE00) then some (q, { gb with wram := gb.wram.set! (wram_at q a) v })
  else if decide (a ≥ 0xFF80) && decide (a < 0xFFFF) then
    some (q, { gb with hram := gb.hram.set! (a - 0xFF80).toNat v })
  else if decide (a ≥ 0x8000) && decide (a < 0xA000) && decide (gb.counters.ticks < vram_until q gb) then
    let i := LibPpu.vram_index gb.ppu a
    some (q, { gb with ppu := PpuPort.set_vram gb.ppu ((PpuPort.vram gb.ppu).set! i v) })
  else if a < 0x8000 || (decide (a ≥ 0xA000) && decide (a < 0xC000)) then
    let (lag, gb) := cart_sync q.lag gb
    let gb := { gb with cart := gb.cart.write a v }
    let q := { q with lag := lag }
    some (if a < 0x8000 then remap q gb else q, gb)
  else none

/-- `quick_cycle`: one M-cycle of a running CPU on plain memory, or `none` with nothing changed. -/
def quick_cycle (q : Quick) (gb : Gb P A) (m : UInt64) : Option (Quick × Gb P A) :=
  let phase := gb.cpu.phase
  let fetch := phase == .fetch
  let refuse :=
    (if phase == .interrupt then decide (gb.cpu.step ≥ 4) else !fetch && gb.cpu.opcode == 0x10) ||
    (match gb.cpu.idu_addr with
     | some a => !gb.config.is_cgb && decide (a ≥ 0xFE00) && decide (a ≤ 0xFEFF)
     | none => false)
  if refuse then none
  else
    let access : Option (UInt8 × Quick × Gb P A) :=
      match gb.cpu.next with
      | .read a => match quick_read q gb a with
        | some (d, q, gb) => if fetch && d == 0x10 then none else some (d, q, gb)
        | none => none
      | .write a v => (quick_write q gb a v).map (fun r => (0xFF, r.1, r.2))
      | .idle => some (0xFF, q, gb)
    match access with
    | none => none
    | some (d, q, gb) =>
      let c := gb.counters
      let ins := if fetch then c.instructions + 1 else c.instructions
      let gb := { gb with counters := { c with cycles := c.cycles + 1, instructions := ins } }
      let gb := complete gb d
      some (q, { gb with counters := { gb.counters with ticks := gb.counters.ticks + m } })

/-- `dma_cycle`: one M-cycle in the middle of an OAM DMA with the CPU in HRAM, its T-cycles left
behind; never while a picture is wanted. -/
def dma_cycle (gb : Gb P A) : Option (Gb P A) :=
  let d := gb.dma
  if d.start_pos != 0 || decide (d.pos ≥ 159) || d.src == .Sram || !runnable gb || gb.stall != 0 ||
    LibPpu.render gb.ppu then none
  else
    let fetch := gb.cpu.phase == .fetch
    let pending := gb.ie &&& gb.iflag &&& 0x1F
    if (fetch && gb.cpu.ime && pending != 0) || (!fetch && gb.cpu.opcode == 0x10) then none
    else
      let acc : Option (UInt8 × Option (UInt16 × UInt8)) :=
        match gb.cpu.next with
        | .read a =>
          if a < 0xFF80 || a == 0xFFFF then none
          else
            let v := gb.hram.get! (a - 0xFF80).toNat
            if fetch && v == 0x10 then none else some (v, none)
        | .write a v => if a < 0xFF80 || a == 0xFFFF then none else some (0xFF, some (a, v))
        | .idle => some (0xFF, none)
      match acc with
      | none => none
      | some (data, store) =>
        let c := gb.counters
        let ins := if fetch then c.instructions + 1 else c.instructions
        let gb := { gb with counters := { c with cycles := c.cycles + 1, instructions := ins } }
        let gb := Dma.begin gb
        let gb := match store with
          | some (a, v) => { gb with hram := gb.hram.set! (a - 0xFF80).toNat v }
          | none => gb
        let gb := complete gb data
        some { gb with counters := { gb.counters with ticks := gb.counters.ticks + m_ticks gb } }

/-- `quick_run`'s loop, at most `fuel` passes (`cycles_to(gb, limit, stop)` in the Rust). -/
def quick_loop (blk : Blk P A) (stop : Stop) (limit : UInt64) (look : Bool) (m : UInt64)
    (pending : UInt8) : Nat → Nat → Quick → Gb P A → Quick × Gb P A
  | 0, _, q, gb => (q, gb)
  | fuel + 1, passes, q, gb =>
    if !(decide (gb.counters.ticks < limit) && decide (gb.counters.cycles < stop.cycles)) then (q, gb)
    else
      let passes := passes + 1
      let atFetch := gb.cpu.phase == .fetch
      if atFetch && look && decide (passes > 1) && decide (stop.opcode ≤ 0xFF) && !plain_pc gb.cpu.pc then
        (q, gb)
      else if atFetch && look && decide (passes > 1) && at_stop_pc gb stop then (q, gb)
      else
        let ran : Option (Gb P A) :=
          if atFetch then
            let room := stop.cycles - gb.counters.cycles
            let (n, gb') := blk q gb m limit room pending look
            if n > 0 then some gb' else none
          else none
        match ran with
        | some gb' => quick_loop blk stop limit look m pending fuel passes q gb'
        | none =>
          match quick_cycle q gb m with
          | none => (q, gb)
          | some (q, gb) =>
            let p := gb.cpu.phase
            if !(p == .fetch || p == .exec || p == .interrupt) then (q, gb)
            else quick_loop blk stop limit look m pending fuel passes q gb

/-- `quick_run`. -/
def quick_run (blk : Blk P A) (q : Quick) (gb : Gb P A) (stop : Stop) : Quick × Gb P A :=
  let limit := if stop.ticks < q.next_event then stop.ticks else q.next_event
  let look := decide (stop.pc ≤ 0xFFFF) || decide (stop.opcode ≤ 0xFF)
  let m := m_ticks gb
  let pending := gb.ie &&& gb.iflag &&& 0x1F
  quick_loop blk stop limit look m pending (cycles_to gb limit stop) 0 q gb

/-- The whole `Gb::cycle` (lib.rt's slow path and the first M-cycle of a run). -/
def whole (input : Input) (gb : Gb P A) (out : Output) : Gb P A × Output :=
  Ratboy.Gb.cycle m_cycle gb input out

/-- `step`. -/
def step (chunk : Bool) (blk : Blk P A) (q : Quick) (gb : Gb P A) (input : Input) (out : Output)
    (stop : Stop) : Quick × Gb P A × Output :=
  let fast : Option (Quick × Gb P A) :=
    if input.power && gb.powered && gb.dma.running && plain_but_dma gb input then
      (dma_cycle gb).map (fun g => (q, g))
    else if input.power && gb.powered && plain gb input then
      if gb.stall > 0 then (skip_stall gb q.next_event stop).map (fun g => (q, g))
      else if gb.cpu.phase == .halted then
        match skip_halt gb q.next_event stop with
        | some g => some (q, g)
        | none => (halted_cycle gb).map (fun g => (q, g))
      else
        let gbr : Option (Gb P A) := if runnable gb then some gb else leave_halt gb
        match gbr with
        | some g =>
          let (q', g') := quick_run blk q g stop
          if g'.counters.cycles != gb.counters.cycles then some (q', g') else none
        | none => none
    else none
  match fast with
  | some (q, gb) => (q, gb, out)
  | none =>
    if input.power && gb.powered && gb.joypad.buttons == input.buttons && !hdma_on gb then
      behind_cycle chunk q gb out
    else
      let (q, gb) := settle chunk q gb
      let (gb, out) := whole input gb out
      (resynced q gb, gb, out)

end Ratboy.Quick.Loop
