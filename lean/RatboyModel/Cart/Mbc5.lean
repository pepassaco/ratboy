/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
/-! An MBC5 cartridge (`crates/cart`: `mbc5.rt`, `window.rt`, the MBC5 paths of `lib.rt`).
The target game is MBC5 + RAM + battery (header byte $0147 = $1B). -/

namespace Ratboy.Cart

/-- The mapper registers. `has_rumble` is a board fact, not a register. -/
structure Mbc5 where
  ram_enable : Bool := false
  bank_low : UInt8 := 1
  bank_top : UInt8 := 0
  ram_bank : UInt8 := 0
  has_rumble : Bool := false
  motor : Bool := false
deriving Repr, DecidableEq, Inhabited

def Mbc5.new (has_rumble : Bool) : Mbc5 := { has_rumble := has_rumble }

def Mbc5.write (m : Mbc5) (addr : UInt16) (v : UInt8) : Mbc5 :=
  match (addr >>> 12).toNat with
  | 0 | 1 => { m with ram_enable := v == 0x0A }
  | 2 => { m with bank_low := v }
  | 3 => { m with bank_top := v &&& 0x01 }
  | 4 | 5 =>
    if m.has_rumble then { m with motor := v &&& 0x08 != 0, ram_bank := v &&& 0x07 }
    else { m with ram_bank := v &&& 0x0F }
  | _ => m

/-- Bank 0 is a real choice on MBC5. -/
def Mbc5.bank_high (m : Mbc5) : Nat := m.bank_top.toNat * 256 + m.bank_low.toNat

/-- The RAM offset behind $A000-$BFFF, or `none` if nothing is driven. -/
def Mbc5.window (m : Mbc5) (ram_len : Nat) (addr : UInt16) : Option Nat :=
  if !m.ram_enable || ram_len == 0 then none
  else some ((m.ram_bank.toNat * 0x2000 + (addr &&& 0x1FFF).toNat) % ram_len)

/-- A cartridge in the slot. `rom` is never written. The loader (not modelled) pads it to a
power of two of at least two 16 KiB banks, so an index is always in range. -/
structure Cart where
  rom : ByteArray
  mbc : Mbc5
  ram : ByteArray
  battery : Bool

def BANK : Nat := 0x4000

/-- The ROM offset that `addr` ($0000-$7FFF) reads now. -/
def Cart.rom_offset (c : Cart) (addr : UInt16) : Nat :=
  let bank := if addr < 0x4000 then 0 else c.mbc.bank_high
  (bank % (c.rom.size / BANK)) * BANK + (addr &&& 0x3FFF).toNat

/-- `none` where the cartridge drives nothing (open bus). -/
def Cart.read_driven (c : Cart) (addr : UInt16) : Option UInt8 :=
  if addr < 0x8000 then some (c.rom.get! (c.rom_offset addr))
  else if 0xA000 ≤ addr && addr < 0xC000 then
    (c.mbc.window c.ram.size addr).map c.ram.get!
  else none

def Cart.read (c : Cart) (addr : UInt16) : UInt8 := (c.read_driven addr).getD 0xFF

/-- A CPU write to $0000-$7FFF (registers) or $A000-$BFFF (RAM). -/
def Cart.write (c : Cart) (addr : UInt16) (v : UInt8) : Cart :=
  if addr < 0x8000 then { c with mbc := c.mbc.write addr v }
  else if 0xA000 ≤ addr && addr < 0xC000 then
    match c.mbc.window c.ram.size addr with
    | some i => { c with ram := c.ram.set! i v }
    | none => c
  else c

/-- The console loses power: the mapper returns to its power-on value; battery RAM stays,
other RAM is refilled with $FF. -/
def Cart.power_cycle (c : Cart) : Cart :=
  { c with
    mbc := Mbc5.new c.mbc.has_rumble
    ram := if c.battery then c.ram else ⟨Array.replicate c.ram.size 0xFF⟩ }

/-! ## Facts -/

/-- Battery RAM is untouched by losing power. -/
theorem Cart.power_cycle_keeps_battery_ram (c : Cart) (h : c.battery = true) :
    c.power_cycle.ram = c.ram := by
  simp [Cart.power_cycle, h]

theorem Cart.power_cycle_rom (c : Cart) : c.power_cycle.rom = c.rom := rfl

/-- Losing power twice is losing it once. -/
theorem Cart.power_cycle_idem (c : Cart) : c.power_cycle.power_cycle = c.power_cycle := by
  cases h : c.battery <;> simp [Cart.power_cycle, Mbc5.new, h, ByteArray.size]

/-- After power-up RAM is disabled: a stray write cannot reach the save. -/
theorem Cart.write_after_power_cycle_keeps_ram (c : Cart) (addr : UInt16) (v : UInt8) :
    (c.power_cycle.write addr v).ram = c.power_cycle.ram := by
  unfold Cart.write
  split
  · rfl
  · split
    · simp [Cart.power_cycle, Mbc5.window, Mbc5.new]
    · rfl

/-- With RAM disabled no write of any kind changes RAM. -/
theorem Cart.write_disabled_keeps_ram (c : Cart) (addr : UInt16) (v : UInt8)
    (h : c.mbc.ram_enable = false) : (c.write addr v).ram = c.ram := by
  unfold Cart.write
  split
  · rfl
  · split
    · simp [Mbc5.window, h]
    · rfl

/-- No write changes the ROM. -/
theorem Cart.write_rom (c : Cart) (addr : UInt16) (v : UInt8) : (c.write addr v).rom = c.rom := by
  unfold Cart.write
  split
  · rfl
  · split
    · split <;> rfl
    · rfl

/-- Writes never change the size of RAM. -/
theorem Cart.write_ram_size (c : Cart) (addr : UInt16) (v : UInt8) :
    (c.write addr v).ram.size = c.ram.size := by
  unfold Cart.write
  split
  · rfl
  · split
    · split
      · simp [ByteArray.set!, ByteArray.size]
      · rfl
    · rfl

end Ratboy.Cart
