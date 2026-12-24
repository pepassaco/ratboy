/- ratboy formal model checks. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Cart.Save
import RatboyCheck.Trace
/-! Replays `tools/cartcheck`'s operation streams on the Lean model; the output must be the same
bytes. See `tools/cartcheck/src/main.rt` for the format. -/

open Ratboy.Cart RatboyCheck.Trace

def fnv (b : ByteArray) : Nat :=
  (b.foldl (fun h x => (h ^^^ x.toUInt64) * 0x100000001b3) (0xcbf29ce484222325 : UInt64)).toNat

def hex (b : ByteArray) : String :=
  String.mk (b.toList.flatMap fun x => [hexDigit (x.toNat / 16), hexDigit x.toNat])

def bytes (n : Nat) : Read ByteArray := do
  let mut a : ByteArray := ByteArray.emptyWithCapacity n
  for _ in [0:n] do
    a := a.push (← u8)
  pure a

def cartOp (c : Cart) (code : Nat) : Read (Cart × String) := do
  match code with
  | 0 => let a ← u16; let v ← u8; pure (c.write a v, "w")
  | 1 =>
    let a ← u16
    pure (c, match c.read_driven a with | some v => toString v | none => "-")
  | 2 =>
    let n ← u16
    let mut c := c
    for _ in [0:n.toNat] do
      c := c.tick
    pure (c, "t")
  | 3 => let n ← le 8; pure (c.advance n, "a")
  | 4 => pure (c.power_cycle, "p")
  | 5 =>
    let len ← u16
    let seed ← u8
    let data : ByteArray :=
      ⟨Array.ofFn (n := len.toNat) fun i => UInt8.ofNat (seed.toNat + i.val * 13 + i.val / 256)⟩
    pure (c.load_sram data, "s")
  | 6 => let len ← u16; let data ← bytes len.toNat; pure (c.load_rtc data, "l")
  | 7 =>
    let now ← le 8
    let len ← u16
    let data ← bytes len.toNat
    pure (c.load_rtc_r717 data (UInt64.ofNat now), "l")
  | 8 => let now ← le 8; pure (c, hex (c.rtc_r717 (UInt64.ofNat now)))
  | 9 => pure (c, hex c.rtc)
  | 10 => let s := c.sram; pure (c, s!"{s.size}:{fnv s}")
  | _ => pure (c, s!"{fnv c.key} {c.ram.size} {flag c.rumble} {c.rtc_stamp}")

def image : Read ByteArray := do
  let len ← le 4
  let n ← u16
  let mut rom : ByteArray := filled len 0
  for _ in [0:n.toNat] do
    let off ← le 4
    let v ← u8
    rom := rom.set! off v
  pure rom

partial def cartCases (out : Array String) : Read (Array String) := do
  if !(← more) then return out
  let rom ← image
  let count ← u16
  let mut out := out
  match Cart.new rom with
  | .error e =>
    -- The operations of a refused image are skipped, so the stream stays in step.
    out := out.push (match e with
      | .TooSmall => "small\n" | .UnknownMbc k => s!"unknown {k}\n" | .BadSize => "size\n")
    let _ ← bytes (← le 4)
  | .ok c0 =>
    let mut c := c0
    let _ ← le 4
    out := out.push s!"ok {c.rom.size} {c.ram.size} {flag c.battery}\n"
    for _ in [0:count.toNat] do
      let code ← u8
      let (c', s) ← cartOp c code.toNat
      c := c'
      out := out.push s!"{s} {c.rom_offset 0x0000} {c.rom_offset 0x4000}\n"
  cartCases out

def main : IO UInt32 := RatboyCheck.Trace.run fun _ => cartCases #[]
