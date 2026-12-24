/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Cart.Cart
/-! Battery save files (`crates/cart/src/save.rt`): `.sav` and the two `.rtc` forms. -/

namespace Ratboy.Cart

def MBC2_SAV : Nat := 0x2000

def push_be (out : ByteArray) (v bytes : Nat) : ByteArray :=
  (List.range bytes).foldl (fun o i => o.push (UInt8.ofNat (v / 256 ^ (bytes - 1 - i) % 256))) out

def byte (data : ByteArray) (at_ : Nat) : UInt8 := if at_ < data.size then data.get! at_ else 0

def be (data : ByteArray) (at_ bytes : Nat) : Nat :=
  (List.range bytes).foldl (fun v i => v * 256 + (byte data (at_ + i)).toNat) 0

def Cart.has_clock (c : Cart) : Bool :=
  match c.mbc with
  | .Mbc3 m => m.has_rtc
  | .Huc3 _ => true
  | _ => false

def Cart.sram (c : Cart) : ByteArray :=
  if !c.battery then ByteArray.empty
  else match c.mbc with
    | .Mbc2 _ => ⟨Array.ofFn (n := MBC2_SAV) fun i => 0xF0 ||| c.ram.get! (i.val % 512)⟩
    | _ => c.ram

def Cart.load_sram (c : Cart) (data : ByteArray) : Cart :=
  if !c.battery then c
  else
    let nibbles := match c.mbc with
      | .Mbc2 _ => true
      | _ => false
    let n := min c.ram.size data.size
    let ram := (List.range n).foldl
      (fun r i => r.set! i (if nibbles then data.get! i &&& 0x0F else data.get! i)) c.ram
    { c with ram := ram }

def Cart.rtc_full (c : Cart) : ByteArray :=
  let now := c.rtc_stamp.toNat
  match c.mbc with
  | .Mbc3 m =>
    if m.has_rtc then
      let r := m.rtc
      let o := push_be ByteArray.empty now 8
      let o := ((((o.push (r.days_high &&& 0xC1)).push r.days_low).push (r.hours &&& 0x1F)).push
        (r.minutes &&& 0x3F)).push (r.seconds &&& 0x3F)
      let o := push_be o (r.sub.toNat * 128) 4
      let l := r.latched
      ((((o.push (l.days_high &&& 0xC1)).push l.days_low).push (l.hours &&& 0x1F)).push
        (l.minutes &&& 0x3F)).push (l.seconds &&& 0x3F)
    else ByteArray.empty
  | .Huc3 m =>
    let o := push_be (push_be ByteArray.empty now 8) (m.sub.toNat * 128) 4
    ⟨o.data ++ m.io.data⟩
  | _ => ByteArray.empty

def Cart.rtc (c : Cart) : ByteArray := c.rtc_full

def Cart.clock_time (c : Cart) : Option (Nat × Nat) :=
  match c.mbc with
  | .Mbc3 m => if m.has_rtc then some (m.rtc.seconds_counted, m.rtc.sub.toNat) else none
  | .Huc3 m =>
    some (m.field 0x13 * 86400 + m.field 0x10 * 60 + m.sub.toNat / 32768, m.sub.toNat % 32768)
  | _ => none

def Cart.rtc_r717 (c : Cart) (now : UInt64) : ByteArray :=
  match c.clock_time with
  | some (secs, sub) =>
    let part := sub * 1000000 / 32768
    let borrow : UInt64 := if 0 < part then 1 else 0
    let base := now - UInt64.ofNat secs - borrow
    push_be (push_be ByteArray.empty (base.toNat % 4294967296) 4)
      (if 0 < part then 1000000 - part else 0) 4
  | none => ByteArray.empty

def Cart.load_rtc_r717 (c : Cart) (data : ByteArray) (now : UInt64) : Cart :=
  if data.size < 4 then c
  else
    let base := UInt64.ofNat (be data 0 4)
    let usec := if 8 ≤ data.size then be data 4 4 % 1000000 else 0
    let borrow : UInt64 := if 0 < usec then 1 else 0
    let secs := (now - base - borrow).toNat % 4294967296
    let part := if 0 < usec then 1000000 - usec else 0
    let sub := (part * 32768 + 999999) / 1000000 % 32768
    match c.mbc with
    | .Mbc3 m =>
      if m.has_rtc then
        { c with mbc := .Mbc3 { m with rtc := m.rtc.set_counted secs (UInt32.ofNat sub) } }
      else c
    | .Huc3 m =>
      let m := (m.set_field 0x10 (secs / 60 % 1440)).set_field 0x13 (secs / 86400)
      { c with mbc := .Huc3 { m with sub := UInt32.ofNat (secs % 60 * 32768 + sub) } }
    | _ => c

/-- The registers of a current-form `.rtc` file. -/
def load_rtc_mbc3 (r : Rtc) (data : ByteArray) : Rtc :=
  { r with
    days_high := byte data 8 &&& 0xC1
    days_low := byte data 9
    hours := byte data 10 &&& 0x1F
    minutes := byte data 11 &&& 0x3F
    seconds := byte data 12 &&& 0x3F
    sub := UInt32.ofNat (be data 13 4 % 0x400000 / 128)
    latched := ⟨byte data 21 &&& 0x3F, byte data 20 &&& 0x3F, byte data 19 &&& 0x1F,
      byte data 18, byte data 17 &&& 0xC1⟩ }

def Cart.load_rtc (c : Cart) (data : ByteArray) : Cart :=
  if data.size < 4 || !c.has_clock then c
  else if data.size ≤ 8 then c.load_rtc_r717 data c.rtc_stamp
  else
    let c := { c with rtc_stamp := UInt64.ofNat (be data 0 8) }
    match c.mbc with
    | .Mbc3 m =>
      if 22 ≤ data.size then { c with mbc := .Mbc3 { m with rtc := load_rtc_mbc3 m.rtc data } }
      else c
    | .Huc3 m =>
      if 12 ≤ data.size then
        let sub := UInt32.ofNat (be data 8 4 % 0xF000000 / 128)
        let io : ByteArray := ⟨Array.ofFn (n := 256) fun i => byte data (12 + i.val)⟩
        { c with mbc := .Huc3 { m with sub := sub, io := io } }
      else c
    | _ => c

end Ratboy.Cart
