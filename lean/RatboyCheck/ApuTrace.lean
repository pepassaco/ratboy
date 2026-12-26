/- ratboy formal model checks. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Apu.State
import RatboyCheck.Trace
/-! The interpreter of `ratboy-apu-check`. Each case's lines are written as soon as it is done. -/

namespace RatboyCheck.ApuTrace

open Ratboy.Apu RatboyCheck.Trace

def u32 : Read Nat := le 4

def model_of (m : UInt8) : ApuModel :=
  match m.toNat with
  | 0 => .Dmg
  | 1 => .CgbB
  | 2 => .CgbC
  | 3 => .CgbD
  | 4 => .CgbE
  | _ => .Agb

def hex (s : String) (b : UInt8) : String :=
  (s.push (hexDigit (b.toNat / 16))).push (hexDigit (b.toNat % 16))

def saved (s : String) (a : Apu) : String := (a.save_state []).foldl hex s

def state (s : String) (a : Apu) : String := Id.run do
  let mut s := saved (s.push ' ') a
  let l := a.levels
  s := s ++ s!" {a.pcm12} {a.pcm34} {l.ch[0]} {l.ch[1]} {l.ch[2]} {l.ch[3]} {l.nr50} {l.nr51} {l.dacs} {l.mix true} {l.mix false} "
  for i in [0:0x30] do
    s := hex s (a.read (0xFF10 + i.toUInt16))
  return s.push '\n'

def save_load (a : Apu) : Read String := do
  let at_ := (← u16).toNat
  let byte ← u8
  let len := (← u16).toNat
  let bytes := a.save_state []
  let bytes := if at_ < bytes.length then bytes.set at_ byte else bytes
  let bytes := bytes.take len
  let (other, pos, ok) := (Apu.power_on false).load_state bytes 0
  pure (saved s!"{flag ok} {pos} " other)

def op (a : Apu) : Read (Apu × String) := do
  let code ← u8
  match code.toNat with
  | 0 =>
    let lo ← u8
    let value ← u8
    pure (a.write (0xFF00 + lo.toUInt16) value, "")
  | 1 =>
    let n ← u32
    let mut a := a
    for _ in [0:n] do
      a := a.tick
    pure (a, "")
  | 2 => let n ← u32; pure (a.run n, "")
  | 3 => pure (a.div_reset, "")
  | 4 => let ds ← u8; pure (a.set_double_speed (ds != 0), "")
  | 5 => let addr ← u16; pure (a, s!"{a.read addr}")
  | _ => let s ← save_load a; pure (a, s)

def start : Read Apu := do
  let kind ← u8
  let model := model_of (← u8)
  let mut wave : Vector UInt8 16 := Vector.replicate 16 0
  for i in [0:16] do
    wave := wave.set! i (← u8)
  pure (match kind.toNat with
    | 0 => Apu.with_model model wave
    | 1 => Apu.post_boot model.is_cgb
    | _ => Apu.power_on model.is_cgb)

def one_case : Read String := do
  let mut a ← start
  let count ← u16
  let mut out := ""
  for _ in [0:count.toNat] do
    let (a', s) ← op a
    a := a'
    out := state (out ++ s) a
  pure out

partial def cases (stdout : IO.FS.Stream) (c : Cursor) : IO Unit := do
  if c.pos < c.buf.size then
    let (out, c) := one_case.run c
    stdout.write out.toUTF8
    cases stdout c

def main_ : IO UInt32 := do
  let input ← (← IO.getStdin).readBinToEnd
  if input.size < 4 then return 2
  cases (← IO.getStdout) { buf := input, pos := 4 }
  return 0

end RatboyCheck.ApuTrace
