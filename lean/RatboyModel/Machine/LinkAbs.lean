/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Spec.GbMachine
import RatboyModel.Spec.GbClock
import RatboyModel.Machine.Classes
import RatboyModel.Cpu.Link
import RatboyModel.Cart.Link
import RatboyModel.Timer.Link
import RatboyModel.Gb.DmaLink
import RatboyModel.Gb.HdmaLink
import RatboyModel.Gb.ConsoleLink
/-! The whole console as the specification's record (`crates/gb/specs/GbMachine.antt`, the Lean
twin of `GbMachineAbs.antt`), and the model's PPU and APU operations as the specification's
dictionaries. The chips stay what they are (`GbCore P A` keeps `P` and `A`): the link of
`Gb::cycle` is one theorem for every PPU and APU, as `Machine.cycle` is. -/

namespace Ratboy.Machine.Link

open Ratboy.Gb RatboyModel.Spec

variable {P A : Type}

def absConfig (c : PowerOn) : GbMachine.GbConfig :=
  { cgb := c.model == .Cgb, counter := c.counter.toNat, agb := c.is_agb }

def absInit (d : InitData) : GbMachine.GbInit :=
  { wram := Cart.bytes d.wram, vram := Cart.bytes d.vram, fe00 := Cart.bytes d.fe00,
    io := Cart.bytes d.io, bg_pal := Cart.bytes d.bg_pal, obj_pal := Cart.bytes d.obj_pal }

def absCounters (c : Counters) : GbMachine.GbCounters :=
  { ticks := c.ticks.toNat, cycles := c.cycles.toNat, frames := c.frames.toNat,
    vblanks := c.vblanks.toNat, instructions := c.instructions.toNat, resets := c.resets.toNat }

/-- `GbMachineAbs.gb`. -/
def absG (g : Gb P A) : GbMachine.GbCore P A :=
  { config := absConfig g.config, init := absInit g.init, boot := Cart.bytes g.boot,
    counters := absCounters g.counters, cpu := Cpu.abs g.cpu, ppu := g.ppu, apu := g.apu,
    cart := Cart.absCart g.cart, wram := Cart.bytes g.wram, hram := Cart.bytes g.hram,
    fea0 := Cart.bytes g.fea0, ie := g.ie.toNat, iflag := g.iflag.toNat,
    timer := Timer.absTimer g.timer, dma := Dma.absDma g.dma, hdma := Hdma.absHdma g.hdma,
    serial := absSerial g.serial, joypad := absJoypad g.joypad, svbk := g.svbk.toNat,
    key0 := g.key0.toNat, double_speed := g.double_speed, speed_armed := g.speed_armed,
    switch_pause := g.switch_pause.toNat, counter_reset_due := g.counter_reset_due,
    stop_mode := g.stop_mode, stall := g.stall.toNat, boot_mapped := g.boot_mapped,
    cgb_mode := g.cgb_mode, ff72 := g.ff72.toNat, ff73 := g.ff73.toNat, ff74 := g.ff74.toNat,
    ff75 := g.ff75.toNat, rp := g.rp.toNat, powered := g.powered,
    tick_phase := g.tick_phase.toNat, lcd_off_dots := g.lcd_off_dots.toNat,
    ppu_irq_hold := g.ppu_irq_hold.toNat, ppu_irq_due := g.ppu_irq_due.toNat,
    blank_lcd := g.blank_lcd, irq_time := g.irq_time.toNat, halt_cycles := g.halt_cycles.toNat }

/-- A list of numbers as bytes (each taken modulo 256). -/
def toBytes (l : List Nat) : ByteArray := ⟨(l.map Nat.toUInt8).toArray⟩

/-- The model's PPU operations as the specification's port dictionary. `render` and `set_render`
are constant: the model has no render switch (it only turns pixel output off). -/
def portOf (P : Type) [MachinePpu P] : GbMachine.GbPpuPort P :=
  { cc := fun p => (DmaPpu.cc p).toNat,
    irq_cc := fun p => (DmaPpu.irq_cc p).toNat,
    irq_lines := fun p => (DmaPpu.irq_lines p).1,
    irq_lines_result := fun p => (DmaPpu.irq_lines p).2.toNat,
    take_hdma := fun p => (DmaPpu.take_hdma_request p).1,
    take_hdma_result := fun p => (DmaPpu.take_hdma_request p).2,
    vblank_started := fun p => DmaPpu.vblank_started p,
    lcd_on := fun p => DmaPpu.lcd_on p,
    hdma_enabled := fun p => DmaPpu.hdma_enabled p,
    dma_write := fun p i v => DmaPpu.dma_write p i.toUInt8 v.toUInt8,
    set_compat := fun p on => PpuPort.set_compat p on,
    set_halted := fun p on => DmaPpu.set_halted p on,
    set_stopped := fun p on => DmaPpu.set_stopped p on,
    set_hdma_in_progress := fun p on => DmaPpu.set_hdma_in_progress p on,
    disable_hdma := fun p => DmaPpu.disable_hdma p,
    load_palettes := fun p bg obj => PpuPort.load_palettes p (toBytes bg) (toBytes obj),
    load_extra_oam := fun p b => PpuPort.load_extra_oam p (toBytes b),
    render := fun _ => true,
    vram := fun p => Cart.bytes (PpuPort.vram p),
    set_vram := fun p v => PpuPort.set_vram p (toBytes v),
    vram_bank := fun p => (DmaPpu.vram_bank p).toNat,
    oam := fun p => Cart.bytes (PpuPort.oam p),
    set_oam := fun p v => PpuPort.set_oam p (toBytes v),
    paint := fun p c => DmaPpu.paint p c.toUInt16 }

/-- The model's timing-core PPU operations as the specification's dictionary. -/
def coreOf (P : Type) [MachinePpu P] : GbMachine.GbPpuCore P :=
  { dot := fun p => DmaPpu.dot p,
    sync_ahead := fun p n => PpuPort.sync_ahead p n.toUInt8,
    read := fun p a => (PpuPort.read p a.toUInt16).1,
    read_result := fun p a => (PpuPort.read p a.toUInt16).2.toNat,
    peek := fun p a => (PpuPort.peek p a.toUInt16).toNat,
    write := fun p a v => PpuPort.write p a.toUInt16 v.toUInt8,
    oam_bug := fun p a k => DmaPpu.oam_bug p a.toUInt16 k.toUInt8,
    hdma_period := fun p => (DmaPpu.hdma_period p).1,
    hdma_period_result := fun p => (DmaPpu.hdma_period p).2,
    enable_hdma := fun p => DmaPpu.enable_hdma p,
    set_oam_dma := fun p on => DmaPpu.set_oam_dma p on,
    set_double_speed := fun p on => DmaPpu.set_double_speed p on,
    set_render := fun p _ => p,
    oam_read_blocked := fun p => (PpuPort.oam_read_blocked p).1,
    oam_read_blocked_result := fun p => (PpuPort.oam_read_blocked p).2,
    oam_write_blocked := fun p => (PpuPort.oam_write_blocked p).1,
    oam_write_blocked_result := fun p => (PpuPort.oam_write_blocked p).2 }

/-- The model's APU operations as the specification's dictionary. -/
def apuOf (A : Type) [MachineApu A] : GbMachine.GbApuOps A :=
  { tick := fun a => ClockApu.tick a,
    read := fun a addr => (ApuPort.read a addr.toUInt16).toNat,
    write := fun a addr v => ApuPort.write a addr.toUInt16 v.toUInt8,
    div_reset := fun a => ApuPort.div_reset a,
    set_double_speed := fun a on => ClockApu.set_double_speed a on,
    pcm12 := fun a => (ApuPort.pcm12 a).toNat,
    pcm34 := fun a => (ApuPort.pcm34 a).toNat }

end Ratboy.Machine.Link
