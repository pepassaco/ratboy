/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
-- Derived from Gambatte-Speedrun r717 libgambatte/src/memory.cpp (GPL-2.0-only),
-- Copyright (C) 2007 sinamas and contributors.
import RatboyModel.Gb.ClockTick
/-! CGB VRAM DMA (`crates/gb/src/hdma.rt`), one function per Rust function. -/

namespace Ratboy.Gb.Hdma

open Ratboy.Gb

variable {P A : Type} [DmaPpu P] [ClockApu A]

/-- The PPU's sticky request, read and cleared. -/
def take_request (gb : Gb P A) : Gb P A × Bool :=
  let (p, r) := DmaPpu.take_hdma_request gb.ppu
  ({ gb with ppu := p }, r)

/-- `hdma_period`. -/
def hdma_period (gb : Gb P A) : Gb P A × Bool :=
  let (p, r) := DmaPpu.hdma_period gb.ppu
  ({ gb with ppu := p }, r)

/-- `poll`. -/
def poll (gb : Gb P A) : Gb P A :=
  let (gb, r) := take_request gb
  if r && !held gb && !gb.hdma.was_halted then { gb with hdma := { gb.hdma with request := .Hblank } }
  else gb

/-- `track_halt`: HALT begins. -/
def halt_entry (gb : Gb P A) : Gb P A :=
  let st : UInt8 := if gb.hdma.request == .Hblank then 2 else gb.hdma.halt_snapshot
  { gb with hdma := { gb.hdma with halt_state := st, request := .None } }

/-- `track_halt`: HALT ends. -/
def halt_exit (gb : Gb P A) : Gb P A :=
  let enabled := DmaPpu.hdma_enabled gb.ppu
  let ask := enabled && gb.hdma.halt_state == 0
  let period := ask && (hdma_period gb).2
  let gb := if ask then (hdma_period gb).1 else gb
  let gb :=
    if period || gb.hdma.halt_state == 2 then
      { gb with hdma := { gb.hdma with request := .Hblank, short := gb.hdma.halt_state == 2 } }
    else gb
  { gb with hdma := { gb.hdma with halt_state := 0 } }

/-- `track_halt`, once per M-cycle. -/
def track_halt (gb : Gb P A) : Gb P A :=
  let gb := poll gb
  let h := held gb
  let gb :=
    if h && !gb.hdma.was_halted then halt_entry gb
    else if !h && gb.hdma.was_halted then halt_exit gb
    else gb
  { gb with hdma := { gb.hdma with was_halted := h } }

/-- Whether HBlank DMA is enabled inside an HBlank period. -/
def enabled_in_period (gb : Gb P A) : Gb P A × Bool :=
  if DmaPpu.hdma_enabled gb.ppu then hdma_period gb else (gb, false)

/-- `halt_check`. -/
def halt_check (gb : Gb P A) : Gb P A :=
  if gb.hdma.request == .Hblank then { gb with hdma := { gb.hdma with halt_snapshot := 2 } }
  else
    let (gb, high) := enabled_in_period gb
    { gb with hdma := { gb.hdma with halt_snapshot := if high then 1 else 0 } }

/-- STOP's second byte, read at the STOP, runs as an opcode after the pause. -/
def keep_prefetch (gb : Gb P A) : Gb P A :=
  let pc := gb.cpu.pc - 1
  let gb := { gb with cpu := { gb.cpu with pc := pc } }
  let (gb, v) := read_plain gb pc
  { gb with hdma := { gb.hdma with halt_opcode := v, prefetched := true } }

/-- `speed_switch`: the pause counts as HALT for HBlank DMA. -/
def speed_switch (gb : Gb P A) : Gb P A :=
  let gb := poll gb
  let skip := gb.hdma.request == .Hblank
  let (gb, high) := enabled_in_period gb
  let ds := gb.double_speed
  let st : UInt8 := if skip && ds then 2 else if high then 1 else 0
  let gb := { gb with hdma := { gb.hdma with halt_state := st, was_halted := true } }
  let gb := if skip then keep_prefetch gb else gb
  if !(skip && !ds) && gb.hdma.request == .Hblank then
    { gb with hdma := { gb.hdma with request := .None } }
  else gb

/-- `write5`, with HBlank DMA enabled: bit 7 clear stops it. -/
def write5_stop (gb : Gb P A) (v : UInt8) : Gb P A :=
  if v &&& 0x80 == 0 then
    let gb := { gb with hdma := { gb.hdma with ff55 := gb.hdma.ff55 ||| 0x80, off_active := false } }
    if DmaPpu.hdma_enabled gb.ppu then { gb with ppu := DmaPpu.disable_hdma gb.ppu } else gb
  else gb

/-- `write5`, with no HBlank DMA enabled. -/
def write5_new (gb : Gb P A) (v : UInt8) : Gb P A :=
  if v &&& 0x80 != 0 then
    if DmaPpu.lcd_on gb.ppu then poll { gb with ppu := DmaPpu.enable_hdma gb.ppu }
    else { gb with hdma := { gb.hdma with request := .Hblank, off_active := true } }
  else { gb with hdma := { gb.hdma with request := .General } }

/-- `write5`, $FF55. -/
def write5 (gb : Gb P A) (v : UInt8) : Gb P A :=
  let gb := { gb with hdma := { gb.hdma with ff55 := v &&& 0x7F } }
  if DmaPpu.hdma_enabled gb.ppu || gb.hdma.off_active then write5_stop gb v else write5_new gb v

/-- `write`, $FF51-$FF55. -/
def write (gb : Gb P A) (addr : UInt16) (v : UInt8) : Gb P A :=
  if addr == 0xFF51 then
    { gb with hdma := { gb.hdma with src := (v.toUInt16 <<< 8) ||| (gb.hdma.src &&& 0x00FF) } }
  else if addr == 0xFF52 then
    { gb with hdma := { gb.hdma with src := (gb.hdma.src &&& 0xFF00) ||| (v &&& 0xF0).toUInt16 } }
  else if addr == 0xFF53 then
    { gb with hdma := { gb.hdma with dst := (v.toUInt16 <<< 8) ||| (gb.hdma.dst &&& 0x00FF) } }
  else if addr == 0xFF54 then
    { gb with hdma := { gb.hdma with dst := (gb.hdma.dst &&& 0xFF00) ||| (v &&& 0xF0).toUInt16 } }
  else write5 gb v

/-- The bytes of a service: now, left for later, and FF55 (bit 7 set if the destination counter
would pass $FFFF). -/
def lengths (h : Hdma) : Nat × Nat × UInt8 :=
  let total := ((h.ff55 &&& 0x7F).toNat + 1) * 16
  let len := if h.request == .Hblank then 16 else total
  let cut := decide (h.dst.toNat + len ≥ 0x10000)
  let len' := if cut then 0x10000 - h.dst.toNat else len
  (len', total - len', if cut then h.ff55 ||| 0x80 else h.ff55)

/-- `start`: the fetch's read has been made (`opcode`). -/
def start (gb : Gb P A) (opcode : UInt8) : Gb P A :=
  let (len, after, ff55) := lengths gb.hdma
  let after := if !DmaPpu.lcd_on gb.ppu && !gb.hdma.off_active then 0 else after
  { gb with
    hdma := { gb.hdma with ff55 := ff55, bytes_left := len.toUInt16, after_len := after.toUInt16,
                           fetched := opcode, copying := true }
    ppu := DmaPpu.set_hdma_in_progress gb.ppu true }

/-- `read_source`: what the DMA reads at `src`. Nothing drives VRAM's range, and $E000-$FFFF
selects the cartridge RAM at $A000-$BFFF (TCAGBD 9.6.3). -/
def read_source (gb : Gb P A) (src : UInt16) : UInt8 :=
  if src &&& 0xE000 == 0x8000 then 0xFF
  else if decide (src ≥ 0xE000) then gb.cart.read (src - 0x4000)
  else read_other gb src

/-- `copy_byte`. `bus::write_plain` of a VRAM address is the PPU's write. -/
def copy_byte (gb : Gb P A) (oam_step : Bool) : Gb P A :=
  let src := gb.hdma.src
  let v := read_source gb src
  let gb := { gb with hdma := { gb.hdma with src := src + 1 } }
  let gb := if oam_step then Dma.step_during_hdma gb src v else gb
  let dst : UInt16 := 0x8000 ||| (gb.hdma.dst &&& 0x1FFF)
  let gb := { gb with hdma := { gb.hdma with dst := gb.hdma.dst + 1 } }
  let gb := { gb with ppu := PpuPort.write gb.ppu dst v }
  { gb with hdma := { gb.hdma with bytes_left := gb.hdma.bytes_left - 1 } }

/-- One byte if any is left. -/
def copy_if (gb : Gb P A) (oam_step : Bool) : Gb P A :=
  if gb.hdma.bytes_left > 0 then copy_byte gb oam_step else gb

/-- The T-cycles and bytes of one held M-cycle. -/
def copy_window (gb : Gb P A) : Gb P A :=
  if gb.double_speed then copy_if (Clock.run_t Clock.M_T gb) true
  else
    let gb := copy_if (Clock.run_t (Clock.M_T / 2) gb) false
    copy_if (Clock.run_t (Clock.M_T - Clock.M_T / 2) gb) true

/-- `copy_cycle`: true once the last byte has moved. -/
def copy_cycle (gb : Gb P A) : Gb P A × Bool :=
  let gb := copy_window gb
  (gb, gb.hdma.bytes_left == 0)

/-- FF55 after a service. -/
def finish_ff55 (gb : Gb P A) : UInt8 :=
  let old := gb.hdma.ff55
  let blocks : UInt8 := (gb.hdma.after_len / 16).toUInt8
  if held gb then old ||| 0x80 else (blocks - 1) ||| (old &&& 0x80)

/-- HBlank DMA switches off once FF55 bit 7 is set. -/
def switch_off (gb : Gb P A) : Gb P A :=
  if gb.hdma.ff55 &&& 0x80 != 0 then
    let gb := { gb with hdma := { gb.hdma with off_active := false } }
    if DmaPpu.hdma_enabled gb.ppu then { gb with ppu := DmaPpu.disable_hdma gb.ppu } else gb
  else gb

/-- `finish`. -/
def finish (gb : Gb P A) : Gb P A :=
  let gb := { gb with hdma := { gb.hdma with copying := false, tail := false, short := false,
                                             request := .None } }
  let gb := (take_request gb).1
  let gb := { gb with ppu := DmaPpu.set_hdma_in_progress gb.ppu false }
  switch_off { gb with hdma := { gb.hdma with ff55 := finish_ff55 gb } }

/-- `lcd_turned_on`: after an LCDC write. -/
def lcd_turned_on (gb : Gb P A) : Gb P A :=
  if gb.hdma.off_active && DmaPpu.lcd_on gb.ppu then
    let gb := { gb with hdma := { gb.hdma with off_active := false } }
    poll { gb with ppu := DmaPpu.enable_hdma gb.ppu }
  else gb

/-- What `bus.rt` calls in `dma.rt`, `hdma.rt` and `clock.rt` (docs/lean.md "Console glue"). -/
def hooks : BusHooks P A where
  in_conflict_area := Dma.in_conflict_area
  conflict_read := Dma.conflict_read
  conflict_write := Dma.conflict_write
  dma_write := Dma.write
  hdma_write := write
  lcd_turned_on := lcd_turned_on
  take_ppu_irqs := Clock.take_ppu_irqs

end Ratboy.Gb.Hdma
