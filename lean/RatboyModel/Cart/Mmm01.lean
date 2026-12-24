/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Cart.Window
/-! MMM01 (`crates/cart/src/mmm01.rt`). UNPINNED there: no test ROM. -/

namespace Ratboy.Cart

structure Mmm01 where
  r0 : UInt8 := 0
  r1 : UInt8 := 1
  r2 : UInt8 := 0
  r3 : UInt8 := 0
deriving Repr, DecidableEq, Inhabited

def Mmm01.mapped (m : Mmm01) : Bool := m.r0 &&& 0x40 != 0
def Mmm01.rom_mask (m : Mmm01) : UInt8 := (m.r3 >>> 1) &&& 0x1E
def Mmm01.ram_mask (m : Mmm01) : UInt8 := (m.r0 >>> 4) &&& 0x03

def Mmm01.write (m : Mmm01) (addr : UInt16) (v : UInt8) : Mmm01 :=
  let free := !m.mapped
  match (addr >>> 13).toNat with
  | 0 => { m with r0 := if free then v &&& 0x7F else (m.r0 &&& 0x70) ||| (v &&& 0x0F) }
  | 1 =>
    let r1 := if free then (m.r1 &&& 0x1F) ||| (v &&& 0x60) else m.r1
    let lock := m.rom_mask
    { m with r1 := (r1 &&& (lock ||| 0x60)) ||| (v &&& 0x1F &&& ~~~lock) }
  | 2 =>
    let r2 := if free then (m.r2 &&& 0x03) ||| (v &&& 0x7C) else m.r2
    let lock := m.ram_mask
    { m with r2 := (r2 &&& (lock ||| 0x7C)) ||| (v &&& 0x03 &&& ~~~lock) }
  | _ =>
    let r3 := if free then (m.r3 &&& 0x01) ||| (v &&& 0x7E) else m.r3
    let r3 := if m.r2 &&& 0x40 == 0 then (r3 &&& 0x7E) ||| (v &&& 0x01) else r3
    { m with r3 := r3 }

def Mmm01.multiplex (m : Mmm01) : Bool := m.r3 &&& 0x40 != 0
def Mmm01.mode (m : Mmm01) : Bool := m.r3 &&& 0x01 != 0
def Mmm01.mid (m : Mmm01) : Nat := ((m.r1 >>> 5) &&& 0x03).toNat
def Mmm01.high (m : Mmm01) : Nat := ((m.r2 >>> 4) &&& 0x03).toNat

def Mmm01.ram_low (m : Mmm01) : Nat :=
  if m.mode then (m.r2 &&& 0x03).toNat else (m.r2 &&& m.ram_mask).toNat

def Mmm01.bank_low (m : Mmm01) : Nat :=
  if !m.mapped then 0x1FE
  else
    let five := (m.r1 &&& m.rom_mask).toNat
    let middle := if m.multiplex then m.ram_low else m.mid
    five ||| (middle <<< 5) ||| (m.high <<< 7)

def Mmm01.bank_high (m : Mmm01) : Nat :=
  if !m.mapped then 0x1FF
  else
    let low := m.r1 &&& 0x1F
    let five := if low &&& ~~~m.rom_mask == 0 then low ||| 1 else low
    let middle := if m.multiplex then (m.r2 &&& 0x03).toNat else m.mid
    five.toNat ||| (middle <<< 5) ||| (m.high <<< 7)

def Mmm01.window (m : Mmm01) (ram_len : Nat) (addr : UInt16) : Window :=
  if m.r0 &&& 0x0F != 0x0A then .Open
  else
    let low := if m.multiplex then m.mid else m.ram_low
    let bank := low ||| (((m.r2 >>> 2) &&& 0x03).toNat <<< 2)
    ram_window ram_len bank addr

end Ratboy.Cart
