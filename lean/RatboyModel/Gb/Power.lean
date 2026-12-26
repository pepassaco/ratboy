/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
-- Derived from Gambatte-Speedrun r717 libgambatte/src/initstate.cpp (GPL-2.0-only),
-- Copyright (C) 2007 sinamas and contributors.
import RatboyModel.Gb.Boot
import RatboyModel.Gb.Bus
/-! Power-on, the post-boot state, power-off and hard reset (`crates/gb/src/power.rt`, and
`Gb::cycle` / `Gb::hard_reset` of `lib.rt`), one function per Rust function, the Game Boy Advance
family's boot hand-over (`PowerOn.is_agb`) included. -/

namespace Ratboy.Gb

variable {P A : Type} [PpuPort P] [ApuPort A]

/-- `cgb_tail`: $F2-$FF are the CGB boot ROM's last instructions,
`jr +2; nop; nop; call nn; xor a; ldh [$70],a; ld a,$11; ldh [$50],a`. -/
def cgb_tail (b : ByteArray) : Bool :=
  decide (0x100 ≤ b.size) && b.get! 0xF2 == 0x18 && b.get! 0xF3 == 2 && b.get! 0xF4 == 0x00 &&
    b.get! 0xF5 == 0x00 && b.get! 0xF6 == 0xCD && b.get! 0xF9 == 0xAF && b.get! 0xFA == 0xE0 &&
    b.get! 0xFB == 0x70 && b.get! 0xFC == 0x3E && b.get! 0xFD == 0x11 && b.get! 0xFE == 0xE0 &&
    b.get! 0xFF == 0x50

/-- The Game Boy Advance ending of a CGB boot ROM image:
`jr +1; nop; call nn; xor a; ldh [$70],a; inc b; ld a,$11; ldh [$50],a`. -/
def agb_ending (b : ByteArray) : ByteArray :=
  let lo := b.get! 0xF7
  let hi := b.get! 0xF8
  let b := ((b.set! 0xF3 1).set! 0xF4 0x00).set! 0xF5 0xCD
  let b := ((b.set! 0xF6 lo).set! 0xF7 hi).set! 0xF8 0xAF
  let b := ((b.set! 0xF9 0xE0).set! 0xFA 0x70)
  b.set! 0xFB 0x04

def prepare_boot (boot : ByteArray) (config : PowerOn) : ByteArray :=
  let b :=
    if boot.size == 0 then boot
    else if boot.size == 0x800 then
      boot.extract 0 0x100 ++ ⟨Array.replicate 0x100 0⟩ ++ boot.extract 0x100 0x800
    else boot
  if config.is_agb && cgb_tail b then agb_ending b else b

/-- `copy_into`: the first `min` bytes of `src` over `dst`. -/
def copy_into (dst src : ByteArray) : ByteArray :=
  let n := if dst.size < src.size then dst.size else src.size
  (List.range n).foldl (fun d i => d.set! i (src.get! i)) dst

def Cart_header_byte (c : Cart.Cart) (addr : UInt16) : UInt8 := c.rom.get! (addr.toNat % c.rom.size)

/-- The flags of `inc b` from `b` with C clear: Z when it wraps, H when the low nibble carries. -/
def inc_f (b : UInt8) : UInt8 :=
  (if b == 0xFF then 0x80 else 0x00) ||| (if b &&& 0x0F == 0x0F then 0x20 else 0x00)

/-- The Game Boy Advance boot ROM's last `inc b`. -/
def agb_inc (r : Cpu.Cpu) (agb : Bool) : Cpu.Cpu :=
  if agb then { r with f := inc_f r.b, b := r.b + 1 } else r

def post_boot_regs (model : Model) (agb compat : Bool) (checksum title_b : UInt8) : Cpu.Cpu :=
  let r : Cpu.Cpu :=
    { a := 0x01, f := if checksum == 0 then 0x80 else 0xB0, b := 0x00, c := 0x13, d := 0x00,
      e := 0xD8, h := 0x01, l := 0x4D, sp := 0xFFFE, pc := 0x0100, ime := false }
  match model with
  | .Dmg => r
  | .Cgb =>
    agb_inc (if compat then
      let logo : Bool := title_b == 0x43 || title_b == 0x58
      { r with a := 0x11, f := 0x80, b := title_b, c := 0, d := 0x00, e := 0x08,
               h := if logo then 0x99 else 0x00, l := if logo then 0x1A else 0x7C }
    else { r with a := 0x11, f := 0x80, b := 0, c := 0, d := 0xFF, e := 0x56, h := 0x00, l := 0x0D })
      agb

/-- `agb_t`: the T-cycles a Game Boy Advance-family boot ROM takes beyond the CGB's. -/
def agb_t (agb : Bool) : UInt32 := if agb then 4 else 0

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

def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

def set_bytes (b : ByteArray) (at_ : Nat) (values : List UInt8) : ByteArray :=
  values.zipIdx.foldl (fun b (v : UInt8 × Nat) => b.set! (at_ + v.2) v.1) b

/-- OAM, WRAM bank 2 and the background palettes, as a CGB boot ROM clears them. -/
def boot_clear (gb : Gb P A) : Gb P A :=
  let oam := zeros (PpuPort.oam gb.ppu).size
  let wram := (List.range 0x1000).foldl
    (fun w i => if 0x2000 + i < w.size then w.set! (0x2000 + i) 0 else w) gb.wram
  let white : ByteArray := ⟨(Array.range 64).map fun i => if i % 2 == 1 then 0x7F else 0xFF⟩
  { gb with ppu := PpuPort.load_palettes (PpuPort.set_oam gb.ppu oam) white (zeros 1), wram := wram }

def double_bits (n : UInt8) : UInt8 :=
  (List.range 4).foldl
    (fun r i => if n &&& ((1 : UInt8) <<< i.toUInt8) != 0 then r ||| ((3 : UInt8) <<< (2 * i.toUInt8)) else r) (0 : UInt8)

/-- HRAM and VRAM as the boot ROM leaves them. -/
def boot_memory (gb : Gb P A) (dmg_cart : Bool) (title_b : UInt8) : Gb P A :=
  let cgb := gb.config.is_cgb
  let logo : Bool := title_b == 0x43 || title_b == 0x58
  let logo_byte (i : Nat) : UInt8 := Cart_header_byte gb.cart (0x0104 + i.toUInt16)
  let hram :=
    if cgb then
      let h := set_bytes gb.hram 0 ((List.range 48).map logo_byte)
      let tail : List UInt8 :=
        if !dmg_cart then [0x71, 0x02, 0x4D, 0x01, 0xC1, 0xFF, 0x0D, 0x00, 0xD3, 0x05, 0xF9, 0x00]
        else if logo then [0x71, 0x02, 0x4D, 0x01, 0x00, 0xFF, 0x0D, 0x00, 0x03, 0x06, 0xF9, 0x00]
        else [0x71, 0x02, 0x4D, 0x01, 0x00, 0xFF, 0x0D, 0x00, 0xF5, 0x05, 0xF9, 0x00]
      set_bytes h 0x72 tail
    else set_bytes gb.hram 0x7A [0x39, 0x01, 0x2E, 0x00]
  let vram := zeros (PpuPort.vram gb.ppu).size
  let vram := (List.range 48).foldl
    (fun v i =>
      let b := logo_byte i
      let hi := double_bits (b >>> 4)
      let lo := double_bits (b &&& 0x0F)
      let at_ := 0x10 + i * 8
      (((v.set! at_ hi).set! (at_ + 2) hi).set! (at_ + 4) lo).set! (at_ + 6) lo)
    vram
  let vram :=
    if !cgb || (dmg_cart && logo) then
      let v := set_bytes vram 0x1904 ((List.range 12).map fun i => 0x01 + i.toUInt8)
      let v := set_bytes v 0x1924 ((List.range 12).map fun i => 0x0D + i.toUInt8)
      v.set! 0x1910 0x19
    else vram
  { gb with hram := hram, ppu := PpuPort.set_vram gb.ppu vram }

/-- The palettes the boot ROM writes, then the LCD switched on and run to $0100. -/
def boot_ppu (gb : Gb P A) (choice : BootChoice) (dmg_cart : Bool) : Gb P A :=
  let p := PpuPort.write gb.ppu 0xFF47 0xFC
  let p :=
    if dmg_cart then
      let p := PpuPort.write p 0xFF6C 0x01
      let p := write_palette p 0xFF68 0 choice.bg
      let p := write_palette p 0xFF6A 0 choice.obj0
      let p := write_palette p 0xFF6A 1 choice.obj1
      let p := PpuPort.write p 0xFF68 0x88
      PpuPort.write p 0xFF6A 0x90
    else p
  { gb with ppu := PpuPort.boot_lcd p (choice.lcd_dots + agb_t gb.config.is_agb).toNat }

def header_sum (c : Cart.Cart) : UInt8 :=
  (List.range 16).foldl (fun s i => s + Cart_header_byte c (0x0134 + i.toUInt16)) 0

/-- `post_boot` up to the memories: the mode byte, the CPU and the system counter. -/
def boot_start (gb : Gb P A) (dmg_cart : Bool) (choice : BootChoice) : Gb P A :=
  let cgb := gb.config.is_cgb
  let flag := Cart_header_byte gb.cart 0x0143
  let gb : Gb P A := if cgb then { gb with key0 := if dmg_cart then 0x04 else flag } else gb
  let compat : Bool := cgb && gb.key0 &&& 0x04 != 0
  let checksum := Cart_header_byte gb.cart 0x014D
  let agb := gb.config.is_agb
  let cpu := { cpu_with_regs (post_boot_regs gb.config.model agb dmg_cart checksum choice.title_b) with
    gambatte_halt := true }
  let base : UInt16 := if cgb then 0x1EA0 else 0xABCC
  { gb with cpu := cpu, boot_mapped := false, cgb_mode := cgb && !compat
            timer := { gb.timer with counter := base + choice.extra_t.toUInt16 + (agb_t agb).toUInt16 } }

/-- `post_boot` after the PPU ran: the chips' and the console's latches. -/
def boot_finish (gb : Gb P A) (dmg_cart : Bool) (choice : BootChoice) : Gb P A :=
  let cgb := gb.config.is_cgb
  let compat : Bool := cgb && gb.key0 &&& 0x04 != 0
  let later := agb_t gb.config.is_agb
  -- the Game Boy Advance boot ROM's last `call` is one byte earlier: $F8 left at $FFFC
  let hram := if gb.config.is_agb then gb.hram.set! 0x7C 0xF8 else gb.hram
  let gb : Gb P A :=
    { gb with ppu := PpuPort.set_compat gb.ppu compat
              apu := ApuPort.boot_handover_after gb.apu (choice.extra_t + later) (choice.chime_t + later)
              iflag := 0x01, hram := hram }
  -- the CGB boot ROM's last VRAM DMA
  let gb : Gb P A := if cgb then { gb with hdma := { gb.hdma with src := 0xD430, dst := 0x99D0 } } else gb
  let gb : Gb P A := if dmg_cart then { gb with joypad := { gb.joypad with select := 0x30 } } else gb
  let gb : Gb P A := { gb with speed_armed := false }
  if cgb then { gb with svbk := 0 } else gb

/-- The state a boot ROM leaves, for a run without one. -/
def post_boot (gb : Gb P A) : Gb P A :=
  let cgb := gb.config.is_cgb
  let dmg_cart : Bool := cgb && Cart_header_byte gb.cart 0x0143 &&& 0x80 == 0
  let choice := boot_choice (header_sum gb.cart) (Cart_header_byte gb.cart 0x0137)
    (Cart_header_byte gb.cart 0x014B) (Cart_header_byte gb.cart 0x0144)
    (Cart_header_byte gb.cart 0x0145) cgb dmg_cart
  let gb := boot_start gb dmg_cart choice
  let gb := if cgb then boot_clear gb else gb
  let gb := boot_memory gb dmg_cart choice.title_b
  let gb := boot_ppu gb choice dmg_cart
  boot_finish gb dmg_cart choice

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
  fresh cart (prepare_boot boot config) init config {}

end Ratboy.Gb
