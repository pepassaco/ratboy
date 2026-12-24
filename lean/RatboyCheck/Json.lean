/- ratboy formal model checks. SPDX-License-Identifier: GPL-2.0-only. -/
/-! A small JSON reader for the SingleStepTests files: integers, strings without escapes,
arrays, objects. Test code only; not part of the model. -/

namespace RatboyCheck

inductive Json where
  | num (n : Nat)
  | str (s : String)
  | arr (a : Array Json)
  | obj (o : Array (String × Json))
  | null
deriving Inhabited

def Json.get? (j : Json) (k : String) : Option Json :=
  match j with
  | .obj o => (o.find? (·.1 == k)).map (·.2)
  | _ => none

def Json.nat : Json → Nat
  | .num n => n
  | _ => 0

def Json.items : Json → Array Json
  | .arr a => a
  | _ => #[]

private def peek (s : ByteArray) (i : Nat) : UInt8 := if h : i < s.size then s[i] else 0

private partial def skip (s : ByteArray) (i : Nat) : Nat :=
  let c := peek s i
  if c == 32 || c == 10 || c == 13 || c == 9 || c == 44 || c == 58 then skip s (i + 1) else i

private partial def number (s : ByteArray) (i acc : Nat) : Nat × Nat :=
  let c := peek s i
  if 48 ≤ c && c ≤ 57 then number s (i + 1) (acc * 10 + (c - 48).toNat) else (acc, i)

private partial def string (s : ByteArray) (i : Nat) (acc : String) : Except String (String × Nat) :=
  let c := peek s i
  if c == 34 then .ok (acc, i + 1)
  else if c == 92 || c == 0 then .error s!"unsupported string at byte {i}"
  else string s (i + 1) (acc.push (Char.ofNat c.toNat))

partial def parseValue (s : ByteArray) (i : Nat) : Except String (Json × Nat) := do
  let i := skip s i
  let c := peek s i
  if c == 34 then
    let (v, j) ← string s (i + 1) ""
    return (.str v, j)
  else if 48 ≤ c && c ≤ 57 then
    let (v, j) := number s i 0
    return (.num v, j)
  else if c == 91 then
    let mut i := skip s (i + 1)
    let mut out : Array Json := #[]
    while peek s i != 93 do
      let (v, j) ← parseValue s i
      out := out.push v
      i := skip s j
    return (.arr out, i + 1)
  else if c == 123 then
    let mut i := skip s (i + 1)
    let mut out : Array (String × Json) := #[]
    while peek s i != 125 do
      let (k, j) ← string s (i + 1) ""
      let (v, j') ← parseValue s (skip s j)
      out := out.push (k, v)
      i := skip s j'
    return (.obj out, i + 1)
  else if c == 110 then return (.null, i + 4)
  else throw s!"unexpected byte {c} at {i}"

end RatboyCheck
