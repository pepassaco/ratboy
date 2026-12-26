/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
-- Derived from Gambatte-Speedrun r717 libgambatte/src/memory.cpp (GPL-2.0-only),
-- Copyright (C) 2007 sinamas and contributors.
import RatboyModel.Gb.Serial
import RatboyModel.Gb.Joypad
/-! The CPU's address space (`crates/gb/src/bus.rt`), one function per Rust function.

The calls `bus.rt` makes into `dma.rt`, `hdma.rt` and `clock.rt` are the fields of `BusHooks`
(docs/lean.md "Console glue: ownership"); theorems say what they need of them (`BusHooks.Frame`
in `Console` theorem files). -/

namespace Ratboy.Gb

variable {P A : Type}

/-- The functions of `dma.rt`, `hdma.rt` and `clock.rt` that the bus calls. -/
structure BusHooks (P A : Type) where
  in_conflict_area : DmaSrc → (cgb : Bool) → (addr : UInt16) → Bool
  conflict_read : Gb P A → UInt16 → Gb P A × UInt8
  conflict_write : Gb P A → UInt16 → UInt8 → Gb P A
  /-- `dma::write` ($FF46). -/
  dma_write : Gb P A → UInt8 → Gb P A
  /-- `hdma::write` ($FF51-$FF55). -/
  hdma_write : Gb P A → UInt16 → UInt8 → Gb P A
  lcd_turned_on : Gb P A → Gb P A
  take_ppu_irqs : Gb P A → Gb P A

def is_ppu_register (addr : UInt16) : Bool :=
  (addr ≥ 0xFF40 && addr ≤ 0xFF4B && addr != 0xFF46) || addr == 0xFF4F ||
    (addr ≥ 0xFF68 && addr ≤ 0xFF6C)

def boot_read (gb : Gb P A) (addr : UInt16) : Option UInt8 :=
  if !gb.boot_mapped then none
  else
    let a := addr.toNat
    let len := gb.boot.size
    let mapped : Bool :=
      if len > 0x100 then decide (a < 0x100) || (decide (a ≥ 0x200) && decide (a < len))
      else decide (a < len)
    if mapped then some (gb.boot.get! a) else none

/-- The WRAM offset of $C000-$DFFF and its echo. -/
def wram_index (gb : Gb P A) (addr : UInt16) : Nat :=
  let a := (addr &&& 0x1FFF).toNat
  if a < 0x1000 then a
  else
    let bank : Nat := if gb.cgb_mode then (gb.svbk &&& 7).toNat else 1
    let bank := if bank == 0 then 1 else bank
    let bank := if bank * 0x1000 ≥ gb.wram.size then 1 else bank
    bank * 0x1000 + (a - 0x1000)

def ppu_owned (addr : UInt16) : Bool :=
  (addr ≥ 0x8000 && addr < 0xA000) || (addr ≥ 0xFE00 && addr < 0xFEA0) || is_ppu_register addr

/-- OCPD and OPRI are hidden on a CGB in DMG compatibility mode. -/
def compat_hidden (gb : Gb P A) (addr : UInt16) : Bool :=
  (addr == 0xFF6B || addr == 0xFF6C) && gb.config.is_cgb && !gb.cgb_mode && !gb.boot_mapped

/-- The byte of `fea0` a CGB-C access to $FEA0-$FEFF reaches (bits 3-4 ignored); 0 below, where
`bus.rt` saturates. -/
def unusable_index (addr : UInt16) : Nat := (addr &&& 0xFFE7).toNat - 0xFEA0

/-- $FEA0-$FEFF on CGB revision E and the Game Boy Advance family: the high nibble of the address's
low byte, twice. -/
def unusable_echo (addr : UInt16) : UInt8 :=
  let n := addr.toUInt8 &&& 0xF0
  n ||| (n >>> 4)

/-- `bus.rt` `read_unusable` (its `revision() >= 5 || is_agb()` as two tests). -/
def read_unusable (gb : Gb P A) (addr : UInt16) : UInt8 :=
  match gb.config.model with
  | .Dmg => 0x00
  | .Cgb =>
    if gb.config.is_agb then unusable_echo addr
    else if gb.config.revision ≥ 5 then unusable_echo addr
    else gb.fea0.get! (unusable_index addr)

/-- `speed::read_key1`. -/
def read_key1 (gb : Gb P A) : UInt8 :=
  if !gb.config.is_cgb then 0xFF
  else 0x7E ||| (if gb.double_speed then 0x80 else 0) ||| (if gb.speed_armed then 1 else 0)

variable [PpuPort P] [ApuPort A]

def write_unusable (gb : Gb P A) (addr : UInt16) (v : UInt8) : Gb P A :=
  if gb.config.model == .Cgb && !gb.config.is_agb && gb.config.revision < 5 then
    let r := PpuPort.oam_write_blocked gb.ppu
    let gb := { gb with ppu := r.1 }
    if r.2 then gb else { gb with fea0 := gb.fea0.set! (unusable_index addr) v }
  else gb

/-- The I/O registers of `read_high`. The `match`es of the I/O functions are on the offset from
$FF00: large literal patterns are slow to reason about. -/
def read_io (gb : Gb P A) (addr : UInt16) : UInt8 :=
  let cgb_hw := gb.config.is_cgb
  let cgb := gb.cgb_mode
  match (addr - 0xFF00).toNat with
  | 0x00 => gb.joypad.read
  | 0x01 => gb.serial.sb
  | 0x02 => gb.serial.read_sc gb.cgb_mode
  | 0x04 => gb.timer.div
  | 0x05 => gb.timer.tima
  | 0x06 => gb.timer.tma
  | 0x07 => gb.timer.read_tac
  | 0x0F => 0xE0 ||| gb.iflag
  | 0x46 => gb.dma.reg
  | 0x4C => if cgb then gb.key0 else 0xFF
  | 0x4D => if cgb then read_key1 gb else 0xFF
  | 0x55 => if cgb then gb.hdma.ff55 else 0xFF
  | 0x56 => if cgb then (gb.rp &&& 0xC1) ||| 0x3E else 0xFF
  | 0x70 => if cgb then 0xF8 ||| gb.svbk else 0xFF
  | 0x72 => if cgb_hw then gb.ff72 else 0xFF
  | 0x73 => if cgb_hw then gb.ff73 else 0xFF
  | 0x74 => if cgb then gb.ff74 else 0xFF
  | 0x75 => if cgb_hw then 0x8F ||| gb.ff75 else 0xFF
  | 0x76 => if cgb_hw then ApuPort.pcm12 gb.apu else 0xFF
  | 0x77 => if cgb_hw then ApuPort.pcm34 gb.apu else 0xFF
  | _ => 0xFF

def read_high (gb : Gb P A) (addr : UInt16) : UInt8 :=
  if addr ≥ 0xFF80 && addr < 0xFFFF then gb.hram.get! (addr - 0xFF80).toNat
  else if addr == 0xFFFF then gb.ie
  else if addr ≥ 0xFF10 && addr < 0xFF40 then ApuPort.read gb.apu addr
  else read_io gb addr

/-- Everything the PPU does not answer. -/
def read_other (gb : Gb P A) (addr : UInt16) : UInt8 :=
  if addr < 0x8000 then
    match boot_read gb addr with
    | some v => v
    | none => gb.cart.read addr
  else if addr < 0xC000 then gb.cart.read addr
  else if addr < 0xFE00 then gb.wram.get! (wram_index gb addr)
  else if addr < 0xFF00 then read_unusable gb addr
  else read_high gb addr

/-- A read with no DMA conflict. -/
def read_plain (gb : Gb P A) (addr : UInt16) : Gb P A × UInt8 :=
  if compat_hidden gb addr then (gb, 0xFF)
  else if ppu_owned addr then
    let (p, v) := PpuPort.read gb.ppu addr
    ({ gb with ppu := p }, v)
  else if addr ≥ 0xFEA0 && addr < 0xFF00 then
    let r := PpuPort.oam_read_blocked gb.ppu
    let gb := { gb with ppu := r.1 }
    if r.2 then (gb, 0xFF) else (gb, read_other gb addr)
  else (gb, read_other gb addr)

/-- What the address holds now, with no side effect. -/
def peek_plain (gb : Gb P A) (addr : UInt16) : UInt8 :=
  if compat_hidden gb addr then 0xFF
  else if ppu_owned addr then PpuPort.peek gb.ppu addr
  else read_other gb addr

/-- The serial part of `write_if`: a transfer due within `ahead` T-cycles ends first. -/
def write_if_serial (gb : Gb P A) (ahead : UInt32) : Gb P A :=
  if gb.serial.active && gb.serial.left ≤ ahead then
    let s := ({ gb.serial with left := 1 }).tick
    { gb with serial := s.1, iflag := if s.2 then gb.iflag ||| 0x08 else gb.iflag }
  else gb

/-- The timer part of `write_if`: a timer request that close counts as sent. -/
def write_if_timer (gb : Gb P A) (ahead : UInt32) : Gb P A :=
  let t := gb.timer
  if t.reload == .Overflowed && !t.irq_sent && t.reload_t.toUInt32 ≤ ahead + 1 then
    { gb with timer := { t with irq_sent := true } }
  else gb

/-- `write_if`: the two parts above, then the PPU is synced and its requests taken, then `v`
is stored over IF. -/
def write_if (h : BusHooks P A) (gb : Gb P A) (v : UInt8) : Gb P A :=
  let ahead : UInt32 := if gb.double_speed then 2 else 1
  let gb1 := write_if_timer (write_if_serial gb ahead) ahead
  let gb2 := h.take_ppu_irqs { gb1 with ppu := PpuPort.sync_ahead gb1.ppu ahead.toUInt8 }
  { gb2 with ppu_irq_hold := 0, iflag := v &&& 0x1F }

/-- A DIV write. -/
def write_div (gb : Gb P A) : Gb P A :=
  let (t, edges) := gb.timer.write_div (Timer.apu_bit gb.double_speed) 0
  { gb with
    timer := t
    iflag := if edges.irq then gb.iflag ||| 0x04 else gb.iflag
    apu := ApuPort.div_reset gb.apu
    serial := gb.serial.div_reset }

/-- $FF50: bit 0 unmaps the boot ROM and latches DMG compatibility mode. -/
def write_ff50 (gb : Gb P A) (v : UInt8) : Gb P A :=
  if !gb.boot_mapped then gb
  else if v &&& 1 == 0 then gb
  else
    let compat := gb.config.is_cgb && gb.key0 &&& 0x04 != 0
    { gb with
      boot_mapped := false
      cgb_mode := gb.config.is_cgb && !compat
      ppu := PpuPort.set_compat gb.ppu compat }

/-- The serial and timer registers of `write_io`. -/
def write_io_low (h : BusHooks P A) (gb : Gb P A) (addr : UInt16) (v : UInt8) (out : Output) :
    Gb P A × Output :=
  match (addr - 0xFF00).toNat with
  | 0x00 => (joypad_write gb v, out)
  | 0x01 => ({ gb with serial := { gb.serial with sb := v } }, out)
  | 0x02 =>
    let (s, sent) := gb.serial.write_sc v gb.cgb_mode gb.timer.counter
    ({ gb with serial := s },
      match sent with | some b => { out with serial := out.serial ++ [b] } | none => out)
  | 0x04 => (write_div gb, out)
  | 0x05 => ({ gb with timer := gb.timer.write_tima v }, out)
  | 0x06 => ({ gb with timer := gb.timer.write_tma v }, out)
  | 0x07 =>
    let (t, irq) := gb.timer.write_tac v gb.config.is_agb
    ({ gb with timer := t, iflag := if irq then gb.iflag ||| 0x04 else gb.iflag }, out)
  | _ => (write_if h gb v, out)

/-- The other registers of `write_io`. -/
def write_io_high (h : BusHooks P A) (gb : Gb P A) (addr : UInt16) (v : UInt8) : Gb P A :=
  let cgb_hw := gb.config.is_cgb
  match (addr - 0xFF00).toNat with
  | 0x46 => h.dma_write gb v
  | 0x4C => if gb.boot_mapped then { gb with key0 := v } else gb
  | 0x4D => if gb.cgb_mode then { gb with speed_armed := v &&& 1 != 0 } else gb
  | 0x50 => write_ff50 gb v
  | 0x51 | 0x52 | 0x53 | 0x54 | 0x55 =>
    if gb.cgb_mode then h.hdma_write gb addr v else gb
  | 0x56 => if gb.cgb_mode then { gb with rp := v &&& 0xC1 } else gb
  | 0x70 => if gb.cgb_mode then { gb with svbk := v &&& 7 } else gb
  | 0x72 => if cgb_hw then { gb with ff72 := v } else gb
  | 0x73 => if cgb_hw then { gb with ff73 := v } else gb
  | 0x74 => if gb.cgb_mode then { gb with ff74 := v } else gb
  | 0x75 => if cgb_hw then { gb with ff75 := v &&& 0x70 } else gb
  | _ => gb

/-- The addresses `write_io_low` handles (`write_if` for $FF0F). -/
def is_low_io (addr : UInt16) : Bool :=
  [0xFF00, 0xFF01, 0xFF02, 0xFF04, 0xFF05, 0xFF06, 0xFF07, 0xFF0F].contains addr.toNat

def write_io (h : BusHooks P A) (gb : Gb P A) (addr : UInt16) (v : UInt8) (out : Output) :
    Gb P A × Output :=
  if is_low_io addr then write_io_low h gb addr v out else (write_io_high h gb addr v, out)

/-- A write with no DMA conflict. -/
def write_plain (h : BusHooks P A) (gb : Gb P A) (addr : UInt16) (v : UInt8) (out : Output) :
    Gb P A × Output :=
  if addr < 0x8000 then ({ gb with cart := gb.cart.write addr v }, out)
  else if addr < 0xA000 then ({ gb with ppu := PpuPort.write gb.ppu addr v }, out)
  else if addr < 0xC000 then ({ gb with cart := gb.cart.write addr v }, out)
  else if addr < 0xFE00 then ({ gb with wram := gb.wram.set! (wram_index gb addr) v }, out)
  else if addr < 0xFEA0 then ({ gb with ppu := PpuPort.write gb.ppu addr v }, out)
  else if addr < 0xFF00 then (write_unusable gb addr v, out)
  else if addr ≥ 0xFF80 && addr < 0xFFFF then
    ({ gb with hram := gb.hram.set! (addr - 0xFF80).toNat v }, out)
  else if addr == 0xFFFF then ({ gb with ie := v }, out)
  else if addr ≥ 0xFF10 && addr < 0xFF40 then ({ gb with apu := ApuPort.write gb.apu addr v }, out)
  else if is_ppu_register addr then
    let gb := { gb with ppu := PpuPort.write gb.ppu addr v }
    (if addr == 0xFF40 then h.lcd_turned_on gb else gb, out)
  else write_io h gb addr v out

/-- A CPU read in this M-cycle, with the OAM DMA conflicts. -/
def cpu_read (h : BusHooks P A) (gb : Gb P A) (addr : UInt16) : Gb P A × UInt8 :=
  if gb.dma.busy && addr ≥ 0xFE00 && addr < 0xFF00 then (gb, 0xFF)
  else if gb.dma.busy && h.in_conflict_area gb.dma.src gb.config.is_cgb addr then
    h.conflict_read gb addr
  else read_plain gb addr

/-- A CPU write in this M-cycle. -/
def cpu_write (h : BusHooks P A) (gb : Gb P A) (addr : UInt16) (v : UInt8) (out : Output) :
    Gb P A × Output :=
  if gb.dma.busy && addr ≥ 0xFE00 && addr < 0xFF00 then (gb, out)
  else if gb.dma.busy && h.in_conflict_area gb.dma.src gb.config.is_cgb addr then
    (h.conflict_write gb addr v, out)
  else write_plain h gb addr v out

end Ratboy.Gb
