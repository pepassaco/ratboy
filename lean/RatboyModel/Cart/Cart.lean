/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Cart.Mbc
import RatboyModel.Cart.Mbc5
import RatboyModel.Cart.Huc3
import RatboyModel.Cart.Mmm01
/-! A cartridge in the slot (`crates/cart`: `lib.rt`, `header.rt`, `key.rt`). One Lean function
per Rust function, same names. The header keeps only what chooses the board. -/

namespace Ratboy.Cart

def BANK : Nat := 0x4000

inductive Mbc where
  | Plain (m : Plain)
  | Mbc1 (m : Mbc1)
  | Mbc2 (m : Mbc2)
  | Mbc3 (m : Mbc3)
  | Mbc5 (m : Mbc5)
  | Huc1 (m : Huc1)
  | Huc3 (m : Huc3)
  | Mmm01 (m : Mmm01)

structure Header where
  cart_type : UInt8 := 0
  ram_size_code : UInt8 := 0

/-- `rom` is never written. -/
structure Cart where
  rom : ByteArray
  header : Header := {}
  mbc : Mbc
  ram : ByteArray
  battery : Bool
  rtc_stamp : UInt64 := 0

/-! ## Loading -/

inductive CartError where
  | TooSmall
  | UnknownMbc (kind : UInt8)
  | BadSize
deriving Repr, DecidableEq

/-- Doubles 32 KiB until it holds `len` bytes (`len` is at most 8 MiB). -/
def pad_size (len : Nat) : Nat → Nat → Nat
  | 0, size => size
  | fuel + 1, size => if size < len then pad_size len fuel (size * 2) else size

/-- `n` bytes `v`, built by doubling: an `Array` of a ROM's size would take 8 bytes a cell. -/
def filled (n : Nat) (v : UInt8) : ByteArray :=
  let rec go : Nat → ByteArray → ByteArray
    | 0, b => b
    | fuel + 1, b => if b.size < n then go fuel (b ++ b) else b
  (go 64 (ByteArray.empty.push v)).extract 0 n

def pad (rom : ByteArray) : ByteArray :=
  let size := pad_size rom.size 16 (2 * BANK)
  rom ++ filled (size - rom.size) 0xFF

def header_checksum_ok (rom : ByteArray) (base : Nat) : Bool :=
  if rom.size < base + 0x150 then false
  else
    let sum := (List.range' 0x134 (0x14D - 0x134)).foldl
      (fun s i => s - rom.get! (base + i) - 1) (0 : UInt8)
    sum == rom.get! (base + 0x14D)

def same_logo (rom : ByteArray) (a b : Nat) : Bool :=
  (List.range' 0x104 0x30).all fun i => rom.get! (a + i) == rom.get! (b + i)

def mmm01_at_end (rom : ByteArray) : Bool :=
  if rom.size ≤ 2 * BANK || !header_checksum_ok rom 0 then false
  else
    let base := rom.size - 2 * BANK
    let kind := rom.get! (base + 0x147)
    header_checksum_ok rom base && same_logo rom 0 base && 0x0B ≤ kind && kind ≤ 0x0D

def menu_to_end (rom : ByteArray) : ByteArray :=
  let cut := 2 * BANK
  rom.extract cut rom.size ++ rom.extract 0 cut

def is_multicart (rom : ByteArray) : Bool :=
  32 * BANK ≤ rom.size && header_checksum_ok rom 0 && header_checksum_ok rom (16 * BANK) &&
    same_logo rom 0 (16 * BANK)

def ram_banks (code : UInt8) : Nat :=
  match code.toNat with
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 4
  | 4 => 16
  | 5 => 8
  | _ => 4

def battery_of (kind : UInt8) : Bool :=
  [0x03, 0x06, 0x09, 0x0D, 0x0F, 0x10, 0x13, 0x1B, 0x1E, 0xFE, 0xFF].contains kind.toNat

def mbc3_of (kind : UInt8) (rom_len banks : Nat) : Mbc :=
  .Mbc3 { mbc30 := 128 * BANK < rom_len || 4 < banks, has_rtc := kind == 0x0F || kind == 0x10 }

def build (kind : UInt8) (rom : ByteArray) (banks : Nat) : Except CartError Mbc :=
  match kind.toNat with
  | 0x00 | 0x08 | 0x09 => .ok (.Plain {})
  | 0x01 | 0x02 | 0x03 => .ok (.Mbc1 { multicart := is_multicart rom })
  | 0x05 | 0x06 => .ok (.Mbc2 {})
  | 0x0B | 0x0C | 0x0D => .ok (.Mmm01 {})
  | 0x0F | 0x10 | 0x11 | 0x12 | 0x13 => .ok (mbc3_of kind rom.size banks)
  | 0x19 | 0x1A | 0x1B => .ok (.Mbc5 (Ratboy.Cart.Mbc5.new false))
  | 0x1C | 0x1D | 0x1E => .ok (.Mbc5 (Ratboy.Cart.Mbc5.new true))
  | 0xFE => .ok (.Huc3 {})
  | 0xFF => .ok (.Huc1 {})
  | _ => .error (.UnknownMbc kind)

/-- Bytes of RAM the board has, and what a byte of it holds with no save data. -/
def ram_shape (header : Header) (mbc : Mbc) : Nat × UInt8 :=
  match mbc with
  | .Mbc2 _ => (512, 0x0F)
  | _ => (ram_banks header.ram_size_code * 0x2000, 0xFF)

def Cart.new (image : ByteArray) : Except CartError Cart :=
  if image.size < 0x150 then .error .TooSmall
  else if 512 * BANK < image.size then .error .BadSize
  else
    let rom := pad image
    let (rom, base) :=
      if mmm01_at_end rom then (rom, rom.size - 2 * BANK)
      else if 0x0B ≤ rom.get! 0x147 && rom.get! 0x147 ≤ 0x0D && 2 * BANK < rom.size then
        let r := menu_to_end rom
        (r, r.size - 2 * BANK)
      else (rom, 0)
    let header : Header :=
      { cart_type := rom.get! (base + 0x147), ram_size_code := rom.get! (base + 0x149) }
    match build header.cart_type rom (ram_banks header.ram_size_code) with
    | .error e => .error e
    | .ok mbc =>
      let (ram_len, fill) := ram_shape header mbc
      .ok { rom := rom, header := header, mbc := mbc, ram := ⟨Array.replicate ram_len fill⟩,
            battery := battery_of header.cart_type }

/-! ## The bus -/

def Cart.rom_bank_low (c : Cart) : Nat :=
  match c.mbc with
  | .Mbc1 m => m.bank_low
  | .Mmm01 m => m.bank_low
  | _ => 0

def Cart.rom_bank_high (c : Cart) : Nat :=
  match c.mbc with
  | .Plain _ => 1
  | .Mbc1 m => m.bank_high
  | .Mbc2 m => m.bank.toNat
  | .Mbc3 m => m.bank_high (c.rom.size / BANK)
  | .Mbc5 m => m.bank_high
  | .Huc1 m => m.bank_high
  | .Huc3 m => m.bank_high (c.rom.size / BANK)
  | .Mmm01 m => m.bank_high

def Cart.rom_offset (c : Cart) (addr : UInt16) : Nat :=
  let bank := if addr < 0x4000 then c.rom_bank_low else c.rom_bank_high
  (bank % (c.rom.size / BANK)) * BANK + (addr &&& 0x3FFF).toNat

def Cart.window (c : Cart) (addr : UInt16) : Window :=
  let len := c.ram.size
  match c.mbc with
  | .Plain m => m.window len addr
  | .Mbc1 m => m.window len addr
  | .Mbc2 m => m.window len addr
  | .Mbc3 m => m.window len addr
  | .Mbc5 m => m.window len addr
  | .Huc1 m => m.window len addr
  | .Huc3 m => m.window len addr
  | .Mmm01 m => m.window len addr

def Cart.read_window (c : Cart) (w : Window) : Option UInt8 :=
  match w with
  | .Open => none
  | .Ram i => some (c.ram.get! i)
  | .RamRo i => some (c.ram.get! i)
  | .Nibble i => some (0xF0 ||| c.ram.get! i)
  | .Rtc reg => match c.mbc with
    | .Mbc3 m => some (m.rtc.read reg)
    | _ => none
  | .Ir => some 0xC0
  | .Huc3 => match c.mbc with
    | .Huc3 m => some m.register
    | _ => none

/-- `none` where the cartridge drives nothing (open bus). -/
def Cart.read_driven (c : Cart) (addr : UInt16) : Option UInt8 :=
  if addr < 0x8000 then some (c.rom.get! (c.rom_offset addr))
  else if 0xA000 ≤ addr && addr < 0xC000 then c.read_window (c.window addr)
  else none

def Cart.read (c : Cart) (addr : UInt16) : UInt8 := (c.read_driven addr).getD 0xFF

def Cart.write_register (c : Cart) (addr : UInt16) (v : UInt8) : Cart :=
  { c with mbc := match c.mbc with
    | .Plain m => .Plain (m.write addr v)
    | .Mbc1 m => .Mbc1 (m.write addr v)
    | .Mbc2 m => .Mbc2 (m.write addr v)
    | .Mbc3 m => .Mbc3 (m.write addr v)
    | .Mbc5 m => .Mbc5 (m.write addr v)
    | .Huc1 m => .Huc1 (m.write addr v)
    | .Huc3 m => .Huc3 (m.write addr v)
    | .Mmm01 m => .Mmm01 (m.write addr v) }

def Cart.write_window (c : Cart) (w : Window) (v : UInt8) : Cart :=
  match w with
  | .Open => c
  | .Ram i => { c with ram := c.ram.set! i v }
  | .RamRo _ => c
  | .Nibble i => { c with ram := c.ram.set! i (v &&& 0x0F) }
  | .Rtc reg => match c.mbc with
    | .Mbc3 m => { c with mbc := .Mbc3 { m with rtc := m.rtc.write reg v } }
    | _ => c
  | .Ir => match c.mbc with
    | .Huc1 m => { c with mbc := .Huc1 { m with led := v &&& 0x01 != 0 } }
    | _ => c
  | .Huc3 => match c.mbc with
    | .Huc3 m => { c with mbc := .Huc3 (m.write_register v) }
    | _ => c

/-- A CPU write to $0000-$7FFF (registers) or $A000-$BFFF. -/
def Cart.write (c : Cart) (addr : UInt16) (v : UInt8) : Cart :=
  if addr < 0x8000 then c.write_register addr v
  else if 0xA000 ≤ addr && addr < 0xC000 then c.write_window (c.window addr) v
  else c

/-! ## Time and power -/

def Cart.tick (c : Cart) : Cart :=
  match c.mbc with
  | .Mbc3 m => if m.has_rtc then { c with mbc := .Mbc3 { m with rtc := m.rtc.tick } } else c
  | .Huc3 m => { c with mbc := .Huc3 m.tick }
  | _ => c

def Cart.advance (c : Cart) (ticks : Nat) : Cart :=
  match c.mbc with
  | .Mbc3 m =>
    if m.has_rtc then { c with mbc := .Mbc3 { m with rtc := m.rtc.advance ticks } } else c
  | .Huc3 m => { c with mbc := .Huc3 (m.advance ticks) }
  | _ => c

def Cart.reset_registers (c : Cart) : Cart :=
  { c with mbc := match c.mbc with
    | .Plain _ => .Plain {}
    | .Mbc1 m => .Mbc1 m.power_cycle
    | .Mbc2 _ => .Mbc2 {}
    | .Mbc3 m => .Mbc3 m.power_cycle
    | .Mbc5 m => .Mbc5 (Ratboy.Cart.Mbc5.new m.has_rumble)
    | .Huc1 _ => .Huc1 {}
    | .Huc3 m => .Huc3 m.power_cycle
    | .Mmm01 _ => .Mmm01 {} }

/-- The console loses power: the mapper returns to its power-on value; battery RAM and the
clock stay, other RAM is refilled. -/
def Cart.power_cycle (c : Cart) : Cart :=
  let c' := c.reset_registers
  if c.battery then c'
  else { c' with ram := ⟨Array.replicate c.ram.size (ram_shape c.header c'.mbc).2⟩ }

def Cart.rumble (c : Cart) : Bool :=
  match c.mbc with
  | .Mbc5 m => m.motor
  | _ => false

/-! ## The state as bytes (`key.rt`)

The Rattle key also holds the fields only the unreachable r717 behaviour uses; they never leave
their initial values, which are written here as constants (`armed` is used by both). -/

def put_flag (out : ByteArray) (v : Bool) : ByteArray := out.push (if v then 1 else 0)

def put_le (out : ByteArray) (v bytes : Nat) : ByteArray :=
  (List.range bytes).foldl (fun o i => o.push (UInt8.ofNat (v / 256 ^ i % 256))) out

def put_clock (out : ByteArray) (r : Rtc) : ByteArray :=
  let out := ((((out.push r.seconds).push r.minutes).push r.hours).push r.days_low).push r.days_high
  let out := put_le out r.sub.toNat 4
  let l := r.latched
  let out := ((((out.push l.seconds).push l.minutes).push l.hours).push l.days_low).push l.days_high
  put_flag (put_le (put_le out 0 8) 0 8) r.armed

def put_huc3 (out : ByteArray) (m : Huc3) : ByteArray :=
  let out := ((out.push m.mode).push m.bank).push m.ram_bank
  let out : ByteArray := ⟨out.data ++ m.io.data⟩
  let out := put_flag ((out.push m.index).push m.mailbox) m.high_read_only
  let out := put_le out m.sub.toNat 4
  put_le (((out.push 1).push 0).push 2) 0 4

def put_registers (out : ByteArray) : Mbc → ByteArray
  | .Plain m => put_flag out m.enable
  | .Mbc1 m =>
    (put_flag (((put_flag out m.ram_enable).push m.bank1).push m.bank2) m.mode).push 0
  | .Mbc2 m => (put_flag out m.ram_enable).push m.bank
  | .Mbc3 m => put_clock (((put_flag out m.ram_enable).push m.bank).push m.select) m.rtc
  | .Mbc5 m =>
    put_flag ((((put_flag out m.ram_enable).push m.bank_low).push m.bank_top).push m.ram_bank)
      m.motor
  | .Huc1 m =>
    let out := ((put_flag out m.ir_mode).push m.bank).push m.ram_bank
    put_flag (put_flag (put_flag out m.led) false) false
  | .Huc3 m => put_huc3 out m
  | .Mmm01 m => (((out.push m.r0).push m.r1).push m.r2).push m.r3

def Cart.key (c : Cart) : ByteArray :=
  ⟨(put_registers ByteArray.empty c.mbc).data ++ c.ram.data⟩

end Ratboy.Cart
