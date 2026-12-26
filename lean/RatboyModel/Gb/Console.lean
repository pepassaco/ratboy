/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
-- Derived from Gambatte-Speedrun r717 libgambatte/src/memory.cpp and initstate.cpp
-- (GPL-2.0-only), Copyright (C) 2007 sinamas and contributors.
import RatboyModel.Cart.Cart
import RatboyModel.Cpu.Core
import RatboyModel.Timer
/-! The console record (`crates/gb/src/lib.rt` `Gb`) and the plain data of its parts, shared by
every file of `RatboyModel/Gb/`. Only data and the interfaces of the chips that are not modelled
live here; the functions are in the files that mirror the Rust ones.

The PPU and the APU are type parameters `P` and `A` with the operations the console glue uses
(`PpuPort`, `ApuPort`). Theorems hold for every implementation of them, unless they state an
assumption on one. -/

namespace Ratboy.Gb

inductive Model where
  | Dmg
  | Cgb
deriving Repr, DecidableEq, Inhabited

structure PowerOn where
  model : Model := .Cgb
  counter : UInt16 := 8
  /-- A Game Boy Advance-family console running Game Boy software (effective only on a CGB). -/
  agb : Bool := false
deriving Repr, DecidableEq, Inhabited

def PowerOn.is_cgb (p : PowerOn) : Bool := p.model == .Cgb
/-- `PowerOn::is_agb`: a Game Boy Advance-family console, `agb` on a CGB. -/
def PowerOn.is_agb (p : PowerOn) : Bool := p.agb && p.model == .Cgb
/-- CGB-C (3) or DMG-B (1). -/
def PowerOn.revision (p : PowerOn) : UInt8 := match p.model with | .Cgb => 3 | .Dmg => 1

structure Input where
  buttons : UInt8 := 0
  power : Bool := true
deriving Repr, DecidableEq, Inhabited

/-- What leaves the machine, as far as the console glue produces it. -/
structure Output where
  serial : List UInt8 := []
deriving Repr, Inhabited

structure Counters where
  ticks : UInt64 := 0
  cycles : UInt64 := 0
  frames : UInt64 := 0
  vblanks : UInt64 := 0
  instructions : UInt64 := 0
  resets : UInt64 := 0
deriving Repr, DecidableEq, Inhabited

/-- `init.rt` `InitData`: the power-on memory contents. -/
structure InitData where
  wram : ByteArray
  vram : ByteArray
  fe00 : ByteArray
  io : ByteArray
  bg_pal : ByteArray
  obj_pal : ByteArray

/-! ## OAM DMA and HDMA data (`dma.rt`, `hdma.rt`); their functions are in `Dma`/`Hdma` -/

inductive DmaSrc where
  | Off | Rom | Sram | Vram | Wram | Invalid
deriving Repr, DecidableEq, Inhabited

structure OamDma where
  reg : UInt8 := 0xFF
  pos : UInt8 := 0xFE
  start_pos : UInt8 := 0
  running : Bool := false
  src : DmaSrc := .Off
  halted_before : Bool := false
deriving Repr, DecidableEq, Inhabited

def OamDma.busy (d : OamDma) : Bool := d.running && d.pos < 160

inductive Request where
  | None | Hblank | General
deriving Repr, DecidableEq, Inhabited

structure Hdma where
  src : UInt16 := 0
  dst : UInt16 := 0
  ff55 : UInt8 := 0xFF
  request : Request := .None
  copying : Bool := false
  bytes_left : UInt16 := 0
  after_len : UInt16 := 0
  tail : Bool := false
  resume : Bool := false
  fetched : UInt8 := 0
  was_halted : Bool := false
  halt_state : UInt8 := 0
  halt_snapshot : UInt8 := 0
  short : Bool := false
  no_irq : Bool := false
  halt_opcode : UInt8 := 0
  prefetched : Bool := false
  off_active : Bool := false
deriving Repr, DecidableEq, Inhabited

/-! ## Serial and joypad data -/

structure Serial where
  sb : UInt8 := 0
  sc : UInt8 := 0
  active : Bool := false
  left : UInt32 := 0
  cnt : UInt8 := 8
  fast : Bool := false
deriving Repr, DecidableEq, Inhabited

structure Joypad where
  select : UInt8 := 0x30
  buttons : UInt8 := 0
  lines : UInt8 := 0x0F
deriving Repr, DecidableEq, Inhabited

/-! ## The chips that are not modelled -/

/-- The PPU operations used by the bus and by power-on (`crates/ppu`). -/
class PpuPort (P : Type) where
  power_on : (cgb : Bool) → P
  post_boot : (cgb compat : Bool) → (ly : UInt8) → (dot : UInt16) → P
  /-- A CPU read; r717's LCD catches up, so it may change the PPU. -/
  read : P → UInt16 → P × UInt8
  peek : P → UInt16 → UInt8
  write : P → UInt16 → UInt8 → P
  /-- `&mut self` in Rattle: the PPU catches up first, so the new PPU comes back too. -/
  oam_read_blocked : P → P × Bool
  oam_write_blocked : P → P × Bool
  vram : P → ByteArray
  set_vram : P → ByteArray → P
  oam : P → ByteArray
  set_oam : P → ByteArray → P
  load_extra_oam : P → ByteArray → P
  load_palettes : P → ByteArray → ByteArray → P
  set_compat : P → Bool → P
  /-- `power.rt` `boot_ppu` from `set_render(false)` on: the LCD switched on (LCDC = $91) and
  run for `dots` dots, the picture thrown away, pending interrupt and HDMA requests dropped. -/
  boot_lcd : P → (dots : Nat) → P
  sync_ahead : P → UInt8 → P
  /-- What a power cycle keeps of the old unit: the picture, which in Rattle is the host's
  `Output`, not the PPU. A PPU without one keeps nothing. -/
  carry_output : (fresh old : P) → P

/-- The APU operations used by the bus and by power-on (`crates/apu`). -/
class ApuPort (A : Type) where
  /-- `Apu::with_model(apu_model(config), wave)`. -/
  power_on : PowerOn → ByteArray → A
  post_boot : (cgb : Bool) → A
  /-- `Apu::boot_handover_after`: from power-on to what the boot ROM hands over, `extra`
  T-cycles later than the plain case, channel 1 as `chime` of them leave it. -/
  boot_handover_after : A → (extra chime : UInt32) → A
  read : A → UInt16 → UInt8
  write : A → UInt16 → UInt8 → A
  pcm12 : A → UInt8
  pcm34 : A → UInt8
  div_reset : A → A

/-! ## The machine -/

structure Gb (P A : Type) where
  config : PowerOn
  init : InitData
  boot : ByteArray
  counters : Counters
  cpu : Cpu.Cpu
  ppu : P
  apu : A
  cart : Cart.Cart
  wram : ByteArray
  hram : ByteArray
  fea0 : ByteArray
  ie : UInt8 := 0
  iflag : UInt8 := 0
  timer : Timer.Timer
  dma : OamDma := {}
  hdma : Hdma := {}
  serial : Serial := {}
  joypad : Joypad := {}
  svbk : UInt8 := 0
  key0 : UInt8 := 0
  double_speed : Bool := false
  speed_armed : Bool := false
  switch_pause : UInt32 := 0
  counter_reset_due : Bool := false
  stop_mode : Bool := false
  stall : UInt32 := 0
  boot_mapped : Bool
  cgb_mode : Bool
  ff72 : UInt8 := 0
  ff73 : UInt8 := 0
  ff74 : UInt8 := 0
  ff75 : UInt8 := 0
  rp : UInt8 := 0
  powered : Bool := true
  tick_phase : UInt8 := 0
  lcd_off_dots : UInt32 := 0
  ppu_irq_hold : UInt8 := 0
  ppu_irq_due : UInt64 := 0
  blank_lcd : Bool := false
  irq_time : UInt64 := 0
  halt_cycles : UInt32 := 0

end Ratboy.Gb
