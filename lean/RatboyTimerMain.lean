/- ratboy formal model checks. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Gb.Irq
import RatboyCheck.Trace
/-! Replays `tools/timercheck`'s operation streams on the Lean model; the output must be the same
bytes. See `tools/timercheck/src/main.rt` for the formats. -/

open Ratboy.Timer Ratboy.Gb RatboyCheck.Trace

def phaseOf : Reload → Nat
  | .Idle => 0
  | .Overflowed => 1
  | .Reloaded => 2

def nibble (e : Edges) : String :=
  String.singleton (hexDigit ((if e.irq then 1 else 0) + (if e.apu_fall then 2 else 0) +
    (if e.apu_rise then 4 else 0) + (if e.serial_fall then 8 else 0)))

def stateLine (t : Timer) : String :=
  s!" {t.counter} {t.div} {t.tima} {t.tma} {t.tac} {phaseOf t.reload} {t.reload_t} {flag t.irq_sent} {t.read_tac}\n"

def timerOp (t : Timer) (code a b : UInt8) : Timer × String := Id.run do
  let am := apu_bit (a &&& 1 != 0)
  let sm : UInt16 := match ((a >>> 1) &&& 3).toNat with
    | 0 => 0
    | 1 => serial_bit false
    | _ => serial_bit true
  match code.toNat with
  | 0 =>
    let mut t := t
    let mut s := ""
    for _ in [0:b.toNat] do
      let (t', e) := t.tick am sm
      t := t'
      s := s ++ nibble e
    return (t, s)
  | 1 => let (t, e) := t.write_div am sm; return (t, nibble e)
  | 2 => let (t, e) := t.speed_switch_reset am sm; return (t, nibble e)
  | 3 => let (t, e) := t.reset_counter am sm; return (t, nibble e)
  | 4 => let (t, irq) := t.write_tac b (a &&& 1 != 0); return (t, flag irq)
  | 5 => return (t.write_tima b, "")
  | 6 => return (t.write_tma b, "")
  | _ => return ({ t with counter := a.toUInt16 ||| (b.toUInt16 <<< 8) }, "")

partial def timerCases (out : Array String) : Read (Array String) := do
  if !(← more) then return out
  let mut t : Timer := Timer.power_on (← u16)
  t := { t with tima := (← u8) }
  t := { t with tma := (← u8) }
  t := { t with tac := (← u8) &&& 7 }
  let count ← u16
  let mut out := out
  for _ in [0:count.toNat] do
    let code ← u8
    let a ← u8
    let b ← u8
    let (t', s) := timerOp t code a b
    t := t'
    out := out.push (s ++ stateLine t)
  timerCases out

def console (rom : ByteArray) (cgb : Bool) (counter : UInt16) : Mini :=
  let cpu : Ratboy.Cpu.Cpu :=
    { a := 0x11, f := 0x80, d := 0xFF, e := 0x56, l := 0x0D, sp := 0xFFFE, gambatte_halt := true }
  { cpu := Ratboy.Cpu.jump_to cpu 0x100
    irqs := { timer := Timer.power_on counter }
    hram := ⟨Array.replicate 127 0⟩
    rom := rom
    cgb := cgb }

def miniLine (m : Mini) : String :=
  let t := m.irqs.timer
  s!"{m.cpu.pc} {m.cpu.sp} {m.cpu.a} {m.irqs.iflag} {m.irqs.ie} {t.tima} {t.counter} {phaseOf t.reload} {flag t.irq_sent} {flag (m.cpu.phase == .halted)}\n"

partial def consoleCases (out : Array String) : Read (Array String) := do
  if !(← more) then return out
  let cgb := (← u8) != 0
  let counter ← u16
  let cycles ← u16
  let len ← u16
  let mut rom : ByteArray := ⟨Array.replicate 0x8000 0⟩
  for i in [0:len.toNat] do
    rom := rom.set! i (← u8)
  let mut m := console rom cgb counter
  let mut out := out
  for _ in [0:cycles.toNat] do
    m := m.m_cycle
    out := out.push (miniLine m)
  consoleCases out

def main : IO UInt32 :=
  RatboyCheck.Trace.run fun kind => if kind == '0'.toNat.toUInt8 then timerCases #[] else consoleCases #[]
