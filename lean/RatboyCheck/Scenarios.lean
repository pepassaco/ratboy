/- ratboy formal model checks. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel
/-! The interrupt, HALT and EI scenarios of `tests/test_cpu.py` (`InterruptTests`), checked
when the project is built. IE and IF are the bytes at $FFFF and $FF0F. -/

namespace RatboyCheck.Scenarios

open Ratboy.Cpu

inductive C where
  | rd (addr : Nat) (data : Nat)
  | wr (addr : Nat) (data : Nat)
  | idle
  /-- An internal cycle in which the VBlank request arrives. -/
  | raise

abbrev Mem := List (UInt16 × UInt8)
def get (m : Mem) (a : UInt16) : UInt8 := (List.lookup a m).getD 0

def go : List C → Cpu → Mem → Option (Cpu × Mem)
  | [], cpu, m => some (cpu, m)
  | c :: rest, cpu, m => do
    let m := match c with
      | .raise => (0xFF0F, get m 0xFF0F ||| 1) :: m
      | _ => m
    let (bus, m) ← match c, pins cpu with
      | .rd a d, .read a' =>
        if a' == a.toUInt16 && get m a' == d.toUInt8 then some (d.toUInt8, m) else none
      | .wr a d, .write a' d' =>
        if a' == a.toUInt16 && d' == d.toUInt8 then some (d', (a', d') :: m) else none
      | .idle, .idle => some (0, m)
      | .raise, .idle => some (0, m)
      | _, _ => none
    let cpu := clock cpu bus ⟨get m 0xFFFF &&& get m 0xFF0F &&& 0x1F⟩
    let (k, cpu) := ack cpu
    let m := match k with
      | some mask => (0xFF0F, get m 0xFF0F &&& ~~~mask) :: m
      | none => m
    go rest cpu m

/-- Runs `code` from `pc` and compares the cycles, PC, SP, B and the final IF. -/
def scenario (code : List Nat) (cycles : List C) (wantPc wantSp : Nat)
    (pc : Nat := 0x100) (sp : Nat := 0xD000) (ime : Bool := false) (ie : Nat := 1)
    (iflag : Nat := 1) (wantIf : Option Nat := none) (wantB : Nat := 0) : Bool :=
  let mem : Mem := (code.zipIdx.map fun (b, i) => ((pc + i).toUInt16, b.toUInt8))
    ++ [(0xFFFF, ie.toUInt8), (0xFF0F, iflag.toUInt8)]
  match go cycles (jump_to { sp := sp.toUInt16, ime := ime } pc.toUInt16) mem with
  | none => false
  | some (cpu, m) =>
    cpu.pc == wantPc.toUInt16 && cpu.sp == wantSp.toUInt16 && cpu.b == wantB.toUInt8 &&
    wantIf.all (fun v => get m 0xFF0F == v.toUInt8)

def dispatch (pc : Nat) (sp : Nat := 0xD000) : List C :=
  [.rd pc 0, .idle, .idle, .wr (sp - 1) (pc / 256), .wr (sp - 2) (pc % 256)]

-- dispatch is five cycles
#guard scenario [0] (dispatch 0x100 ++ [.rd 0x40 0]) 0x41 0xCFFE (ime := true) (wantIf := some 0)
-- priority
#guard scenario [0] (dispatch 0x100) 0x48 0xCFFE (ime := true) (ie := 0x1F) (iflag := 0x16)
  (wantIf := some 0x14)
-- EI takes effect one instruction late
#guard scenario [0xFB, 0, 0] ([.rd 0x100 0xFB, .rd 0x101 0] ++ dispatch 0x102) 0x40 0xCFFE
  (wantIf := some 0)
-- DI after EI blocks
#guard scenario [0xFB, 0xF3, 0, 0] [.rd 0x100 0xFB, .rd 0x101 0xF3, .rd 0x102 0, .rd 0x103 0]
  0x104 0xD000 (wantIf := some 1)
-- RETI enables at once
#guard scenario [0xD9] ([.rd 0x100 0xD9, .rd 0xD000 0, .rd 0xD001 0, .idle] ++ dispatch 0 0xD002)
  0x40 0xD000 (wantIf := some 0)
-- HALT bug: the instruction after HALT runs twice (INC B)
#guard scenario [0x76, 0x04] [.rd 0x100 0x76, .idle, .rd 0x101 4, .rd 0x101 4] 0x102 0xD000
  (wantIf := some 1) (wantB := 2)
-- EI; HALT with a request: the handler returns to the HALT
#guard scenario [0xFB, 0x76]
  [.rd 0x100 0xFB, .rd 0x101 0x76, .idle, .rd 0x101 0x76, .idle, .idle,
   .wr 0xCFFF 1, .wr 0xCFFE 1] 0x40 0xCFFE (wantIf := some 0)
-- HALT wakes without IME
#guard scenario [0x76, 0] [.rd 0x100 0x76, .idle, .idle, .raise, .rd 0x101 0] 0x102 0xD000
  (iflag := 0) (wantIf := some 1)
-- HALT wakes into the dispatch with IME
#guard scenario [0x76, 0] ([.rd 0x100 0x76, .idle, .raise] ++ dispatch 0x101) 0x40 0xCFFE
  (ime := true) (iflag := 0) (wantIf := some 0)
-- the high-byte push into IE cancels the dispatch
#guard scenario [0] [.rd 0x200 0, .idle, .idle, .wr 0xFFFF 2, .wr 0xFFFE 0] 0 0xFFFE
  (pc := 0x200) (sp := 0) (ime := true) (wantIf := some 1)
-- the low-byte push into IE is too late to cancel
#guard scenario [0] [.rd 0x200 0, .idle, .idle, .wr 0 2, .wr 0xFFFF 0] 0x40 0xFFFF
  (pc := 0x200) (sp := 1) (ime := true) (wantIf := some 0)
-- an illegal opcode locks
#guard scenario [0xD3] [.rd 0x100 0xD3, .idle, .idle, .idle] 0x101 0xD000 (wantIf := some 1)

end RatboyCheck.Scenarios
