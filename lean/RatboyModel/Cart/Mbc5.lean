/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Cart.Window
/-! MBC5 (`crates/cart/src/mbc5.rt`). -/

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

def Mbc5.window (m : Mbc5) (ram_len : Nat) (addr : UInt16) : Window :=
  if !m.ram_enable then .Open else ram_window ram_len m.ram_bank.toNat addr

end Ratboy.Cart
