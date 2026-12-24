/- ratboy formal model checks. SPDX-License-Identifier: GPL-2.0-only. -/
/-! Reading the little-endian operation streams of `tools/timercheck` and `tools/cartcheck`. -/

namespace RatboyCheck.Trace

structure Cursor where
  buf : ByteArray
  pos : Nat := 0

abbrev Read := StateM Cursor

def u8 : Read UInt8 := do
  let c ← get
  set { c with pos := c.pos + 1 }
  pure (if c.pos < c.buf.size then c.buf.get! c.pos else 0)

def u16 : Read UInt16 := do
  let lo ← u8
  let hi ← u8
  pure (lo.toUInt16 ||| (hi.toUInt16 <<< 8))

def le (n : Nat) : Read Nat := do
  let mut v := 0
  for i in [0:n] do
    v := v + (← u8).toNat * 256 ^ i
  pure v

def more : Read Bool := do
  let c ← get
  pure (c.pos < c.buf.size)

def flag (b : Bool) : String := if b then "1" else "0"

def hexDigit (n : Nat) : Char := "0123456789abcdef".toList[n % 16]!

/-- Reads stdin, runs the handler for the stream's magic, writes what it produced. -/
def run (handlers : UInt8 → Read (Array String)) : IO UInt32 := do
  let input ← (← IO.getStdin).readBinToEnd
  if input.size < 4 then return 2
  let (out, _) := (handlers (input.get! 3)).run { buf := input, pos := 4 }
  let stdout ← IO.getStdout
  stdout.write (String.join out.toList).toUTF8
  return 0

end RatboyCheck.Trace
