/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
-- Derived from Gambatte-Speedrun r717 libgambatte/src/memory.cpp (GPL-2.0-only),
-- Copyright (C) 2007 sinamas and contributors.
import RatboyModel.Gb.Bus
/-! OAM DMA (`crates/gb/src/dma.rt`), one function per Rust function, on the console record of
`Gb/Console.lean`. Also here: `DmaPpu`, the PPU operations that DMA, the pauses and the M-cycle use
beyond `PpuPort`, and `held` (of `clock.rt`). The theorems hold for every PPU that satisfies their
stated assumptions, so the model does not depend on the PPU's code. -/

namespace Ratboy.Gb

class DmaPpu (P : Type) extends PpuPort P where
  /-- `take_hdma_request`: the sticky HBlank request, read and cleared. -/
  take_hdma_request : P → P × Bool
  enable_hdma : P → P
  disable_hdma : P → P
  hdma_enabled : P → Bool
  /-- `hdma_period` (r717 `LCD::isHdmaPeriod`); may catch the LCD up. -/
  hdma_period : P → P × Bool
  lcd_on : P → Bool
  set_oam_dma : P → Bool → P
  dma_write : P → UInt8 → UInt8 → P
  vram_bank : P → UInt8
  set_hdma_in_progress : P → Bool → P
  set_halted : P → Bool → P
  set_stopped : P → Bool → P
  set_double_speed : P → Bool → P
  oam_bug : P → UInt16 → UInt8 → P
  dot : P → P
  vblank_started : P → Bool
  /-- Fills the frame buffer with one colour (`blit`). No default: a missing field is an error. -/
  paint : P → UInt16 → P
  cc : P → UInt64
  irq_cc : P → UInt64
  irq_lines : P → P × UInt8

/-- `ApuPort` plus the APU's tick of one dot and its speed setting. -/
class ClockApu (A : Type) extends ApuPort A where
  tick : A → A
  set_double_speed : A → Bool → A

variable {P A : Type}

/-- r717 `intreq_.halted()`: HALT, a speed switch's pause, or STOP mode (`clock.rt` `held`). -/
def held (gb : Gb P A) : Bool :=
  gb.cpu.phase == .halted ||
    (gb.cpu.phase == .stopped && (decide (gb.switch_pause > 0) || gb.stop_mode))

namespace Dma

variable [DmaPpu P]

def OAM_SIZE : UInt8 := 160

/-- `source_of`. -/
def source_of (v : UInt8) (cgb : Bool) : DmaSrc :=
  if v < 0xA0 then (if v < 0x80 then .Rom else .Vram)
  else if !cgb || v < 0xE0 then (if v < 0xC0 then .Sram else .Wram)
  else .Invalid

/-- `in_conflict_area`: one bit per 4 KiB page. -/
def in_conflict_area (src : DmaSrc) (cgb : Bool) (addr : UInt16) : Bool :=
  if addr ≥ 0xFE00 then false
  else
    let map : UInt16 := match src with
      | .Off => 0
      | .Rom => 0xFCFF
      | .Sram => 0xFCFF
      | .Vram => 0x0300
      | .Wram => if cgb then 0xF000 else 0xFCFF
      | .Invalid => if cgb then 0xFCFF else 0x0000
    (map >>> (addr >>> 12)) &&& 1 != 0

/-- `source_byte`: byte `i` of the current source. -/
def source_byte (gb : Gb P A) (i : UInt8) : UInt8 :=
  let addr : UInt16 := (gb.dma.reg.toUInt16 <<< 8) ||| i.toUInt16
  match gb.dma.src with
  | .Rom => gb.cart.read addr
  | .Sram => gb.cart.read addr
  | .Vram =>
    let vram := PpuPort.vram gb.ppu
    let bank := if DmaPpu.vram_bank gb.ppu != 0 && decide (vram.size > 0x2000) then 0x2000 else 0
    -- `Ppu::vram_byte`: $FF beyond the chip's banks
    let at_ := bank + (addr &&& 0x1FFF).toNat
    if at_ < vram.size then vram.get! at_ else 0xFF
  | .Wram => gb.wram.get! (wram_index gb (0xC000 ||| (addr &&& 0x1FFF)))
  | .Invalid => 0xFF
  | .Off => 0xFF

/-- The position advances; the requested start makes it 0. -/
def advance (gb : Gb P A) : Gb P A :=
  let gb := { gb with dma := { gb.dma with pos := gb.dma.pos + 1 } }
  if gb.dma.pos == gb.dma.start_pos then
    { gb with dma := { gb.dma with pos := 0, start_pos := 0 }, ppu := DmaPpu.set_oam_dma gb.ppu true }
  else gb

/-- Position 160 ends the transfer, unless a restart is pending. -/
def finish_dma (gb : Gb P A) : Gb P A :=
  let gb := { gb with ppu := DmaPpu.set_oam_dma gb.ppu false }
  if gb.dma.start_pos == 0 then
    { gb with dma := { gb.dma with pos := 0xFE, src := .Off, running := false } }
  else gb

/-- `step`. -/
def step (gb : Gb P A) : Gb P A :=
  let gb := advance gb
  if gb.dma.pos < OAM_SIZE then
    { gb with ppu := DmaPpu.dma_write gb.ppu gb.dma.pos (source_byte gb gb.dma.pos) }
  else if gb.dma.pos == OAM_SIZE then finish_dma gb
  else gb

/-- `begin`: the DMA's step of an M-cycle, before the CPU's access. -/
def «begin» (gb : Gb P A) : Gb P A :=
  let h := held gb
  let skip := gb.dma.halted_before
  let gb := { gb with dma := { gb.dma with halted_before := h } }
  if !gb.dma.running || skip then gb else step gb

/-- The write of `step_during_hdma`: OAM[source & $FF], or the CGB-C RAM past it (none on the
Game Boy Advance family). -/
def hdma_oam_write (gb : Gb P A) (src : UInt16) (v : UInt8) : Gb P A :=
  let i := (src &&& 0xFF).toNat
  if i < 160 then { gb with ppu := PpuPort.set_oam gb.ppu ((PpuPort.oam gb.ppu).set! i v) }
  else { gb with fea0 := if gb.config.is_agb then gb.fea0 else gb.fea0.set! (i - 160) v }

/-- `step_during_hdma`: the byte on the bus is the HDMA's. -/
def step_during_hdma (gb : Gb P A) (src : UInt16) (v : UInt8) : Gb P A :=
  if !gb.dma.running || held gb then gb
  else
    let gb := advance gb
    if gb.dma.pos < OAM_SIZE then hdma_oam_write gb src v
    else if gb.dma.pos == OAM_SIZE then finish_dma gb
    else gb

/-- `write`: the CPU writes $FF46. -/
def write (gb : Gb P A) (v : UInt8) : Gb P A :=
  { gb with dma := { gb.dma with reg := v, running := true, start_pos := gb.dma.pos + 2,
                                 src := source_of v gb.config.is_cgb } }

def cgb_conflict_wram (gb : Gb P A) (addr : UInt16) : Nat :=
  let page : UInt16 := if (gb.dma.reg >>> 4) &&& 1 != 0 then 0xD000 else 0xC000
  wram_index gb (page ||| (addr &&& 0x0FFF))

def set_oam_at (gb : Gb P A) (i : Nat) (v : UInt8) : Gb P A :=
  { gb with ppu := PpuPort.set_oam gb.ppu ((PpuPort.oam gb.ppu).set! i v) }

/-- `conflict_read`. -/
def conflict_read (gb : Gb P A) (addr : UInt16) : Gb P A × UInt8 :=
  let cgb := gb.config.is_cgb
  let pos := gb.dma.pos.toNat
  if cgb && gb.dma.src != .Wram && addr ≥ 0xC000 then (gb, gb.wram.get! (cgb_conflict_wram gb addr))
  else
    let v := (PpuPort.oam gb.ppu).get! pos
    if cgb && gb.dma.src == .Vram then (set_oam_at gb pos 0, v) else (gb, v)

/-- `conflict_write`. -/
def conflict_write (gb : Gb P A) (addr : UInt16) (v : UInt8) : Gb P A :=
  let cgb := gb.config.is_cgb
  let pos := gb.dma.pos.toNat
  if cgb then
    if addr < 0xC000 then set_oam_at gb pos (if gb.dma.src != .Vram then v else 0)
    else if gb.dma.src != .Wram then
      { gb with wram := gb.wram.set! (cgb_conflict_wram gb addr) v }
    else gb
  else
    let old := (PpuPort.oam gb.ppu).get! pos
    set_oam_at gb pos (if gb.dma.src == .Wram then old &&& v else v)

end Dma
end Ratboy.Gb
