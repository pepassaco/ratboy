/- ratboy formal model checks. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.Ppu
import RatboyCheck.Trace
/-! The interpreter of `ratboy-ppu-check`: replays `tools/ppucheck`'s operation streams on the
Lean model of the display unit and prints the same trace (format: `tools/ppucheck/src/main.rt`).
Each case's lines are written as soon as it is done. -/

namespace RatboyCheck.PpuTrace

open Ratboy.Ppu RatboyCheck.Trace

/-- FNV-1a, 64 bits. -/
def fnv (b : ByteArray) : UInt64 :=
  b.foldl (fun h x => (h ^^^ x.toUInt64) * 0x100000001b3) 0xcbf29ce484222325

def frameFnv (f : Array UInt16) : UInt64 :=
  f.foldl (fun (h : UInt64) (x : UInt16) =>
    let h := (h ^^^ (x &&& 0xFF).toUInt64) * 0x100000001b3
    (h ^^^ (x >>> 8).toUInt64) * 0x100000001b3) 0xcbf29ce484222325

def hex2 (s : String) (b : UInt8) : String :=
  (s.push (hexDigit (b.toNat / 16))).push (hexDigit (b.toNat % 16))

def hex16 (v : UInt64) : String := Id.run do
  let mut s := ""
  for i in [0:16] do
    s := s.push (hexDigit ((v >>> (4 * (15 - i)).toUInt64).toNat % 16))
  return s

def PEEKS : List UInt16 :=
  [0xFF40, 0xFF41, 0xFF42, 0xFF43, 0xFF44, 0xFF45, 0xFF46, 0xFF47, 0xFF48, 0xFF49, 0xFF4A, 0xFF4B,
   0xFF4F, 0xFF68, 0xFF69, 0xFF6A, 0xFF6B]

def state (s : String) (p : Ppu) (v : Video) (verbose : Bool) : String :=
  let saved := p.save_state .empty
  let key := p.key .empty
  let s := s ++ s!" | {p.cc} {p.irq} {p.irq_cc} {flag p.hblank_started} {flag p.vblank_started} " ++
    s!"{flag p.hdma_enabled} {flag p.lcd_on} {p.next_event_cc} {p.next_mode1_irq_time} | " ++
    s!"{hex16 (fnv saved)} {hex16 (fnv key)} {hex16 (frameFnv v.frame)} {v.pixels} | "
  let s := PEEKS.foldl (fun s a => hex2 s (p.peek a)) s
  let s := if verbose then saved.foldl hex2 (s ++ " | ") else s
  s.push '\n'

def bytesN (n : Nat) : Read ByteArray := do
  let mut b := ByteArray.empty
  for _ in [0:n] do
    b := b.push (← u8)
  pure b

def dots (n : Nat) (p : Ppu) (v : Video) : Ppu × Video := Id.run do
  let mut p := p
  let mut v := v
  for _ in [0:n] do
    let r := p.dot v
    p := r.1
    v := r.2
  return (p, v)

def dots_irq (n : Nat) (p : Ppu) (v : Video) : Ppu × Video × UInt8 := Id.run do
  let mut p := p
  let mut v := v
  let mut bits : UInt8 := 0
  for _ in [0:n] do
    let r := p.dot v
    let q := r.1.irq_lines
    p := q.1
    v := r.2
    bits := bits ||| q.2
  return (p, v, bits)

def save_load (p : Ppu) (cgb : Bool) : Read (Ppu × String) := do
  let at_ := (← u16).toNat
  let byte ← u8
  let len := (← u16).toNat
  let bytes := p.save_state .empty
  let bytes := if at_ < bytes.size then bytes.set! at_ byte else bytes
  let bytes := if bytes.size > len then bytes.extract 0 len else bytes
  match (Ppu.power_on cgb).load_state bytes 0 with
  | some (q, pos) => pure (q, s!" 1 {pos}")
  | none => pure (p, " 0 0")

def op (p : Ppu) (v : Video) (cgb : Bool) : Read (Ppu × Video × String) := do
  let code ← u8
  let c := s!"{code}"
  match code.toNat with
  | 0 => let a ← u16; let x ← u8; pure (p.write a x, v, c)
  | 1 => let n ← u16; let r := dots n.toNat p v; pure (r.1, r.2, c)
  | 2 => let n ← u16; let r := p.catch_up n.toUInt64 v; pure (r.1, r.2, c)
  | 3 => let a ← u16; let r := p.read a; pure (r.1, v, c ++ s!" {r.2}")
  | 4 => let a ← u16; pure (p, v, c ++ s!" {p.peek a}")
  | 5 => let b ← u8; pure (p.set_render (b != 0), v, c)
  | 6 => let b ← u8; pure (p.set_oam_dma (b != 0), v, c)
  | 7 => let i ← u8; let x ← u8; pure (p.dma_write i x, v, c)
  | 8 => let o ← u16; let x ← u8; pure (p.vram_dma_write o x, v, c)
  | 9 => let b ← u8; pure (p.set_compat (b != 0), v, c)
  | 10 => let b ← u8; pure (p.set_double_speed (b != 0), v, c)
  | 11 => let b ← u8; pure (p.set_halted (b != 0), v, c)
  | 12 => pure (p.enable_hdma, v, c)
  | 13 => pure (p.disable_hdma, v, c)
  | 14 => let a ← u16; let k ← u8; pure (p.oam_bug a k, v, c)
  | 15 => let n ← u8; let r := p.sync_ahead n v; pure (r.1, r.2, c)
  | 16 => let due := p.irq_cc; let r := p.irq_lines; pure (r.1, v, c ++ s!" {due} {r.2}")
  | 17 => let r := p.take_hdma_request; pure (r.1, v, c ++ s!" {flag r.2}")
  | 18 => let r := p.hdma_period; pure (r.1, v, c ++ s!" {flag r.2}")
  | 19 => let r := p.stat_mode; pure (r.1, v, c ++ s!" {r.2}")
  | 20 => let r := p.oam_read_blocked; pure (r.1, v, c ++ s!" {flag r.2}")
  | 21 => let r := p.oam_write_blocked; pure (r.1, v, c ++ s!" {flag r.2}")
  | 22 => let bg ← bytesN 64; let obj ← bytesN 64; pure (p.load_palettes bg obj, v, c)
  | 23 => let b ← bytesN 96; pure (p.load_extra_oam b, v, c)
  | 24 => let r ← save_load p cgb; pure (r.1, v, c ++ r.2)
  | 25 => let n ← u16; let r := dots_irq n.toNat p v; pure (r.1, r.2.1, c ++ s!" {r.2.2}")
  | _ => pure (p, v, c)

def one_case : Read String := do
  let kind ← u8
  let cgb := (← u8) != 0
  let compat := (← u8) != 0
  let ly ← u8
  let dot ← u16
  let verbose := (← u8) != 0
  let count ← u16
  let mut p := if kind == 1 then Ppu.post_boot cgb compat ly dot else Ppu.power_on cgb
  let mut v := Video.new
  let mut out := ""
  for _ in [0:count.toNat] do
    let (p', v', s) ← op p v cgb
    p := p'
    v := v'
    out := state (out ++ s) p v verbose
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

end RatboyCheck.PpuTrace
