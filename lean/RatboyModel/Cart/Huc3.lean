/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Cart.Window
/-! HuC3 (`crates/cart/src/huc3.rt`): banking and a microcontroller with a clock behind a
mailbox. All of it is UNPINNED there (no hardware test ROM). Hardware behaviour only. -/

namespace Ratboy.Cart

def TICKS_PER_MINUTE : UInt32 := 1966080

structure Huc3 where
  mode : UInt8 := 0
  bank : UInt8 := 1
  ram_bank : UInt8 := 0
  /-- 256 nibbles. $10-$12: minute of day; $13-$15: day. -/
  io : ByteArray := ⟨Array.replicate 256 0⟩
  index : UInt8 := 0
  mailbox : UInt8 := 0
  high_read_only : Bool := true
  sub : UInt32 := 0

def Huc3.power_cycle (m : Huc3) : Huc3 :=
  { m with mode := 0, bank := 1, ram_bank := 0, index := 0, mailbox := 0, high_read_only := true }

def Huc3.bank_high (m : Huc3) (_banks : Nat) : Nat := m.bank.toNat

def Huc3.write (m : Huc3) (addr : UInt16) (v : UInt8) : Huc3 :=
  match (addr >>> 13).toNat with
  | 0 => { m with mode := v &&& 0x0F }
  | 1 => { m with bank := v &&& 0x7F }
  | 2 => { m with ram_bank := v &&& 0x03 }
  | _ => m

def Huc3.window (m : Huc3) (ram_len : Nat) (addr : UInt16) : Window :=
  match m.mode.toNat with
  | 0x0 =>
    match ram_window ram_len m.ram_bank.toNat addr with
    | .Ram i => .RamRo i
    | _ => .Open
  | 0xA => ram_window ram_len m.ram_bank.toNat addr
  | 0xB | 0xC | 0xD | 0xE => .Huc3
  | _ => .Open

def Huc3.register (m : Huc3) : UInt8 :=
  match m.mode.toNat with
  | 0xB | 0xC => 0x80 ||| m.mailbox
  | 0xD => 0xFF
  | _ => 0xC0

/-- `for i in 0..7 { io[to + i] = io[from + i] }`. -/
def copy7 (io : ByteArray) (frm to : Nat) : ByteArray :=
  (List.range 7).foldl (fun io i => io.set! (to + i) (io.get! (frm + i))) io

def Huc3.extended (m : Huc3) (arg : UInt8) : Huc3 :=
  let m :=
    if arg == 0 then { m with io := copy7 m.io 0x10 0 }
    else if arg == 1 then { m with io := copy7 m.io 0 0x10, sub := 0 }
    else m
  { m with high_read_only := arg == 2, mailbox := 0x61 }

def Huc3.execute (m : Huc3) : Huc3 :=
  let arg := m.mailbox &&& 0x0F
  match (m.mailbox >>> 4).toNat with
  | 1 =>
    { m with mailbox := (m.mailbox &&& 0x70) ||| (m.io.get! m.index.toNat &&& 0x0F),
             index := m.index + 1 }
  | 3 =>
    let io := if m.index < 0x20 || !m.high_read_only then m.io.set! m.index.toNat arg else m.io
    { m with io := io, index := m.index + 1 }
  | 4 => { m with index := (m.index &&& 0xF0) ||| arg }
  | 5 => { m with index := (m.index &&& (0x0F : UInt8)) ||| (arg <<< (4 : UInt8)) }
  | 6 => m.extended arg
  | _ => m

def Huc3.write_register (m : Huc3) (v : UInt8) : Huc3 :=
  match m.mode.toNat with
  | 0xB => { m with mailbox := v &&& 0x7F }
  | 0xD => if v &&& 0x01 == 0 then m.execute else m
  | _ => m

/-- The 12-bit number in three nibbles. -/
def Huc3.field (m : Huc3) (at_ : Nat) : Nat :=
  (m.io.get! at_ &&& (0x0F : UInt8)).toNat + (m.io.get! (at_ + 1) &&& (0x0F : UInt8)).toNat * 16 +
    (m.io.get! (at_ + 2) &&& (0x0F : UInt8)).toNat * 256

def Huc3.set_field (m : Huc3) (at_ v : Nat) : Huc3 :=
  { m with io := ((m.io.set! at_ (UInt8.ofNat (v % 16))).set! (at_ + 1)
      (UInt8.ofNat (v / 16 % 16))).set! (at_ + 2) (UInt8.ofNat (v / 256 % 16)) }

def Huc3.advance_minutes (m : Huc3) (n : Nat) : Huc3 :=
  if n == 0 then m
  else
    let total := m.field 0x10 + n % 1440
    let days := m.field 0x13 + n / 1440 + total / 1440
    (m.set_field 0x10 (total % 1440)).set_field 0x13 days

def Huc3.tick (m : Huc3) : Huc3 :=
  let sub := m.sub + 1
  if TICKS_PER_MINUTE ≤ sub then Huc3.advance_minutes { m with sub := 0 } 1
  else { m with sub := sub }

def Huc3.advance (m : Huc3) (ticks : Nat) : Huc3 :=
  let per := 1966080
  let total := m.sub.toNat + ticks % per
  Huc3.advance_minutes { m with sub := UInt32.ofNat (total % per) } (ticks / per + total / per)

end Ratboy.Cart
