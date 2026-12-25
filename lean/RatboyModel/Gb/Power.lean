/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
-- Derived from Gambatte-Speedrun r717 libgambatte/src/initstate.cpp (GPL-2.0-only),
-- Copyright (C) 2007 sinamas and contributors.
import RatboyModel.Gb.Bus
/-! Power-on, the post-boot state, power-off and hard reset (`crates/gb/src/power.rt`, and
`Gb::cycle` / `Gb::hard_reset` of `lib.rt`), one function per Rust function. The AGB boot ROM
patch of `prepare_boot` and the `agb` branches are dead code in Rust (`false`) and left out. -/

namespace Ratboy.Gb

variable {P A : Type} [PpuPort P] [ApuPort A]

def prepare_boot (boot : ByteArray) : ByteArray :=
  if boot.size == 0 then boot
  else if boot.size == 0x800 then
    boot.extract 0 0x100 ++ ⟨Array.replicate 0x100 0⟩ ++ boot.extract 0x100 0x800
  else boot

/-- `copy_into`: the first `min` bytes of `src` over `dst`. -/
def copy_into (dst src : ByteArray) : ByteArray :=
  let n := if dst.size < src.size then dst.size else src.size
  (List.range n).foldl (fun d i => d.set! i (src.get! i)) dst

def Cart_header_byte (c : Cart.Cart) (addr : UInt16) : UInt8 := c.rom.get! (addr.toNat % c.rom.size)

def post_boot_regs (model : Model) (compat : Bool) : Cpu.Cpu :=
  let r : Cpu.Cpu :=
    { a := 0x01, f := 0xB0, b := 0x00, c := 0x13, d := 0x00, e := 0xD8, h := 0x01, l := 0x4D,
      sp := 0xFFFE, pc := 0x0100, ime := false }
  match model with
  | .Dmg => r
  | .Cgb =>
    if compat then { r with a := 0x11, f := 0x80, b := 0, c := 0, d := 0x00, e := 0x08, h := 0x00, l := 0x7C }
    else { r with a := 0x11, f := 0x80, b := 0, c := 0, d := 0xFF, e := 0x56, h := 0x00, l := 0x0D }

/-- `Cpu::with_regs` on a record holding the registers. -/
def cpu_with_regs (r : Cpu.Cpu) : Cpu.Cpu :=
  Cpu.jump_to
    { Cpu.power_on with
      a := r.a, f := r.f &&& 0xF0, b := r.b, c := r.c, d := r.d, e := r.e, h := r.h, l := r.l,
      sp := r.sp, ime := r.ime } r.pc

def ppu_regs : List UInt16 := [0xFF42, 0xFF43, 0xFF45, 0xFF47, 0xFF48, 0xFF49, 0xFF4A, 0xFF4B]

/-- The PPU part of `apply_io`. -/
def apply_io_ppu (gb : Gb P A) (init : InitData) : Gb P A :=
  let p := ppu_regs.foldl (fun p a => PpuPort.write p a (init.io.get! (a &&& 0xFF).toNat)) gb.ppu
  { gb with ppu := if gb.config.is_cgb then PpuPort.load_palettes p init.bg_pal init.obj_pal else p }

/-- `apply_io`: the bytes of the IO dump that are console state. -/
def apply_io (gb : Gb P A) (init : InitData) : Gb P A :=
  let io := init.io
  let gb : Gb P A :=
    { gb with
      joypad := { gb.joypad with select := io.get! 0x00 &&& 0x30 }
      serial := { gb.serial with sb := io.get! 0x01, sc := io.get! 0x02 &&& 0x83 }
      timer := { gb.timer with tima := io.get! 0x05, tma := io.get! 0x06, tac := io.get! 0x07 &&& 7 }
      iflag := io.get! 0x0F &&& 0x1F
      speed_armed := gb.config.is_cgb && io.get! 0x4D &&& 1 != 0
      rp := io.get! 0x56 &&& 0xC1
      key0 := io.get! 0x4C
      svbk := io.get! 0x70 &&& 7
      ff72 := io.get! 0x72
      ff73 := io.get! 0x73
      ff74 := io.get! 0x74
      ff75 := io.get! 0x75 &&& 0x70
      hram := (List.range 127).foldl (fun h i => h.set! i (io.get! (0x80 + i))) gb.hram
      ie := io.get! 0xFF
      dma := { gb.dma with reg := io.get! 0x46 } }
  apply_io_ppu gb init

def write_palette (p : P) (spec : UInt16) (index : UInt8) (colours : List UInt16) : P :=
  -- each byte's index is written: in compatibility mode it does not auto-increment
  let base : UInt8 := 0x80 ||| (index * 8)
  colours.zipIdx.foldl
    (fun p (c : UInt16 × Nat) =>
      let at_ : UInt8 := base + 2 * c.2.toUInt8
      let p := PpuPort.write p spec at_
      let p := PpuPort.write p (spec + 1) (c.1 &&& 0xFF).toUInt8
      let p := PpuPort.write p spec (at_ + 1)
      PpuPort.write p (spec + 1) (c.1 >>> 8).toUInt8)
    p

/-- The PPU of `post_boot`: the post-boot PPU with the power-on VRAM and OAM kept, and the DMG
compatibility palettes. -/
def post_boot_ppu (old : P) (cgb compat : Bool) (ly : UInt8) (dot : UInt16) : P :=
  let p : P := PpuPort.post_boot cgb compat ly dot
  let p := PpuPort.set_oam (PpuPort.set_vram p (PpuPort.vram old)) (PpuPort.oam old)
  let p :=
    if compat then
      let p := PpuPort.write p 0xFF6C 0x01
      let p := write_palette p 0xFF68 0 [0x7FFF, 0x1BEF, 0x6180, 0x0000]
      let p := write_palette p 0xFF6A 0 [0x7FFF, 0x421F, 0x1CF2, 0x0000]
      write_palette p 0xFF6A 1 [0x7FFF, 0x421F, 0x1CF2, 0x0000]
    else p
  PpuPort.set_compat p compat

/-- The state a boot ROM leaves, for a run without one. -/
def post_boot (gb : Gb P A) : Gb P A :=
  let cgb := gb.config.is_cgb
  let compat := cgb && Cart_header_byte gb.cart 0x0143 &&& 0x80 == 0
  let cpu := { cpu_with_regs (post_boot_regs gb.config.model compat) with gambatte_halt := true }
  let counter : UInt16 := match gb.config.model with | .Dmg => 0xABCC | .Cgb => 0x1EA0
  let ly : UInt8 := match gb.config.model with | .Dmg => 153 | .Cgb => 144
  let dot : UInt16 := match gb.config.model with | .Dmg => 396 | .Cgb => 164
  { gb with
    cpu := cpu
    boot_mapped := false
    cgb_mode := cgb && !compat
    key0 := if compat then 0x04 else Cart_header_byte gb.cart 0x0143
    timer := { gb.timer with counter := counter }
    ppu := post_boot_ppu gb.ppu cgb compat ly dot
    apu := ApuPort.boot_handover gb.apu
    iflag := 0x01
    serial := { gb.serial with sc := if cgb then 0x01 else 0x00 }
    joypad := { gb.joypad with select := 0x00 }
    speed_armed := false
    svbk := 0 }

def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

/-- The PPU as `fresh` builds it before `apply_io`. -/
def fresh_ppu (cgb : Bool) (init : InitData) : P :=
  let p : P := PpuPort.power_on cgb
  let p := PpuPort.set_vram p (copy_into (PpuPort.vram p) init.vram)
  let p := PpuPort.set_oam p (copy_into (PpuPort.oam p) (init.fe00.extract 0 160))
  PpuPort.load_extra_oam p (init.fe00.extract 160 256)

/-- The machine as power comes up. -/
def fresh (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn)
    (counters : Counters) : Gb P A :=
  let cgb := config.is_cgb
  let has_boot : Bool := boot.size > 0
  let gb : Gb P A :=
    { config := config, init := init, boot := boot, counters := counters
      cpu := { Cpu.power_on with gambatte_halt := true }
      ppu := fresh_ppu cgb init
      apu := ApuPort.power_on config (init.io.extract 0x30 0x40)
      cart := cart
      wram := copy_into (zeros (if cgb then 0x8000 else 0x2000)) init.wram
      hram := zeros 127
      fea0 := copy_into (zeros 96) (init.fe00.extract 160 256)
      timer := Timer.Timer.power_on config.counter
      joypad := Joypad.power_on
      serial := Serial.idle
      boot_mapped := has_boot
      cgb_mode := cgb }
  let gb := apply_io gb init
  if !has_boot then post_boot gb else gb

/-- Power comes back: everything but the cartridge's RAM and RTC returns to its power-on value.
Like the tick phase and `blank_lcd`, the picture (`carry_output`) stays. -/
def power_up (gb : Gb P A) : Gb P A :=
  let cart := gb.cart.power_cycle
  let counters := { gb.counters with resets := gb.counters.resets + 1 }
  let next : Gb P A := fresh cart gb.boot gb.init gb.config counters
  { next with tick_phase := gb.tick_phase, blank_lcd := gb.blank_lcd,
              ppu := PpuPort.carry_output next.ppu gb.ppu }

/-- Acts on the power line at the start of an M-cycle; true when the machine runs it. -/
def settle (gb : Gb P A) (power : Bool) : Gb P A × Bool :=
  if gb.powered then
    if power then (gb, true)
    else ({ gb with powered := false, cart := gb.cart.power_cycle, lcd_off_dots := 0 }, false)
  else if !power then (gb, false)
  else (power_up gb, true)

/-- A power cycle that takes no time. -/
def hard_reset (gb : Gb P A) : Gb P A :=
  power_up { gb with powered := false, cart := gb.cart.power_cycle }

/-- Between instructions. -/
def at_boundary (gb : Gb P A) : Bool :=
  let pending : Bool := gb.stall == 0 && gb.ie &&& gb.iflag &&& 0x1F != 0
  if pending && (gb.cpu.phase == .halted || (Cpu.at_fetch gb.cpu && gb.cpu.ime)) then false
  else
    Cpu.at_fetch gb.cpu || gb.cpu.phase == .halted || gb.cpu.phase == .stopped ||
      gb.cpu.phase == .locked || decide (gb.stall > 0)

def FRAME_DOTS : UInt32 := 70224

/-- One of the eight ticks of `off_cycle`. -/
def off_tick (gb : Gb P A) : Gb P A :=
  let phase := gb.tick_phase + 1
  { gb with tick_phase := phase, cart := if phase == 0 then gb.cart.tick else gb.cart }

def off_ticks : Nat → Gb P A → Gb P A
  | 0, gb => gb
  | n + 1, gb => off_ticks n (off_tick gb)

/-- One M-cycle with the power off: only the cartridge's crystal runs. -/
def off_cycle (gb : Gb P A) : Gb P A :=
  let gb := off_ticks 8 gb
  let dots := gb.lcd_off_dots + 4
  let counters :=
    { gb.counters with ticks := gb.counters.ticks + 8, cycles := gb.counters.cycles + 1 }
  if dots ≥ FRAME_DOTS then
    { gb with
      lcd_off_dots := dots - FRAME_DOTS
      counters := { counters with frames := counters.frames + 1 } }
  else { gb with lcd_off_dots := dots, counters := counters }

/-- `Gb::cycle`, with the powered M-cycle (`clock::m_cycle`) as a parameter. -/
def cycle (m_cycle : Gb P A → Output → Gb P A × Output) (gb : Gb P A) (input : Input)
    (out : Output) : Gb P A × Output :=
  let gb := { gb with joypad := { gb.joypad with buttons := input.buttons } }
  let (gb, run) := settle gb input.power
  if run then m_cycle gb out else (off_cycle gb, out)

/-- `Gb::power_on`. -/
def power_on (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn) : Gb P A :=
  fresh cart (prepare_boot boot) init config {}

end Ratboy.Gb
