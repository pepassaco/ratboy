/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Cart.Window
import RatboyModel.Cart.Rtc
/-! MBC1 (and MBC1M), MBC2, MBC3/30, HuC1 and ROM-only boards: `mbc1.rt`, `mbc2.rt`, `mbc3.rt`,
`huc1.rt` and `r717::Plain` of `crates/cart`, hardware behaviour only (the Rattle `r717` flag is
always false). -/

namespace Ratboy.Cart

/-- ROM only, possibly with RAM; the hardware has no register. -/
structure Plain where
  enable : Bool := false
deriving Repr, DecidableEq, Inhabited

def Plain.write (m : Plain) (_addr : UInt16) (_v : UInt8) : Plain := m

def Plain.window (_m : Plain) (ram_len : Nat) (addr : UInt16) : Window := ram_window ram_len 0 addr

structure Mbc1 where
  ram_enable : Bool := false
  bank1 : UInt8 := 1
  bank2 : UInt8 := 0
  mode : Bool := false
  multicart : Bool := false
deriving Repr, DecidableEq, Inhabited

def Mbc1.power_cycle (m : Mbc1) : Mbc1 := { multicart := m.multicart }

def Mbc1.write (m : Mbc1) (addr : UInt16) (v : UInt8) : Mbc1 :=
  match (addr >>> 13).toNat with
  | 0 => { m with ram_enable := v &&& 0x0F == 0x0A }
  | 1 =>
    let b := v &&& 0x1F
    { m with bank1 := if b == 0 then 1 else b }
  | 2 => { m with bank2 := v &&& 0x03 }
  | _ => { m with mode := v &&& 0x01 != 0 }

def Mbc1.high (m : Mbc1) : Nat := if m.multicart then m.bank2.toNat * 16 else m.bank2.toNat * 32

def Mbc1.bank_low (m : Mbc1) : Nat := if m.mode then m.high else 0

def Mbc1.bank_high (m : Mbc1) : Nat :=
  let mask : UInt8 := if m.multicart then 0x0F else 0x1F
  m.high ||| (m.bank1 &&& mask).toNat

def Mbc1.window (m : Mbc1) (ram_len : Nat) (addr : UInt16) : Window :=
  if !m.ram_enable then .Open
  else ram_window ram_len (if m.mode then m.bank2.toNat else 0) addr

structure Mbc2 where
  ram_enable : Bool := false
  bank : UInt8 := 1
deriving Repr, DecidableEq, Inhabited

def Mbc2.write (m : Mbc2) (addr : UInt16) (v : UInt8) : Mbc2 :=
  if 0x4000 ≤ addr then m
  else if addr &&& 0x0100 == 0 then { m with ram_enable := v &&& 0x0F == 0x0A }
  else
    let b := v &&& 0x0F
    { m with bank := if b == 0 then 1 else b }

def Mbc2.window (m : Mbc2) (_ram_len : Nat) (addr : UInt16) : Window :=
  if m.ram_enable then .Nibble (addr &&& 0x01FF).toNat else .Open

structure Mbc3 where
  ram_enable : Bool := false
  bank : UInt8 := 1
  select : UInt8 := 0
  mbc30 : Bool := false
  has_rtc : Bool := false
  rtc : Rtc := {}
deriving Repr, DecidableEq, Inhabited

def Mbc3.power_cycle (m : Mbc3) : Mbc3 :=
  { m with ram_enable := false, bank := 1, select := 0, rtc := { m.rtc with armed := false } }

/-- A write to $6000-$7FFF: only $00 then $01 latches. -/
def Mbc3.latch_write (r : Rtc) (v : UInt8) : Rtc :=
  { (if r.armed && v == 1 then r.latch else r) with armed := v == 0 }

def Mbc3.write (m : Mbc3) (addr : UInt16) (v : UInt8) : Mbc3 :=
  match (addr >>> 13).toNat with
  | 0 => { m with ram_enable := v &&& 0x0F == 0x0A }
  | 1 => { m with bank := if m.mbc30 then v else v &&& 0x7F }
  | 2 => { m with select := v &&& 0x0F }
  | _ => if m.has_rtc then { m with rtc := Mbc3.latch_write m.rtc v } else m

def Mbc3.bank_high (m : Mbc3) (_banks : Nat) : Nat := if m.bank == 0 then 1 else m.bank.toNat

def Mbc3.window (m : Mbc3) (ram_len : Nat) (addr : UInt16) : Window :=
  if !m.ram_enable then .Open
  else
    let banks := ram_len / 0x2000
    if m.has_rtc && 8 ≤ m.select then
      if m.select ≤ 0x0C then .Rtc (m.select - 8) else .Open
    else if m.has_rtc && banks ≤ m.select.toNat then .Open
    else ram_window ram_len (m.select &&& 0x07).toNat addr

structure Huc1 where
  ir_mode : Bool := false
  bank : UInt8 := 1
  ram_bank : UInt8 := 0
  led : Bool := false
deriving Repr, DecidableEq, Inhabited

def Huc1.bank_high (m : Huc1) : Nat := m.bank.toNat

def Huc1.write (m : Huc1) (addr : UInt16) (v : UInt8) : Huc1 :=
  match (addr >>> 13).toNat with
  | 0 => { m with ir_mode := v &&& 0x0F == 0x0E }
  | 1 => { m with bank := v &&& 0x3F }
  | 2 => { m with ram_bank := v &&& 0x03 }
  | _ => m

def Huc1.window (m : Huc1) (ram_len : Nat) (addr : UInt16) : Window :=
  if m.ir_mode then .Ir else ram_window ram_len m.ram_bank.toNat addr

end Ratboy.Cart
