/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
/-! M-cycle counts and instruction lengths per opcode (gbctr, "Sharp SM83 instruction set";
https://gbdev.io/pandocs/CPU_Instruction_Set.html), counting the opcode fetch. `Timing.lean`
proves the model takes these, and `ratboy-cpu-check` compares them with every SingleStepTests case.
An illegal opcode has 1 (it locks); CB has the entry of its register forms, see `cbCycles`. -/

namespace Ratboy.Cpu

/-- M-cycles when a condition (if any) is false. -/
def cyclesTable : List Nat :=
  [1,3,2,2,1,1,2,1, 5,2,2,2,1,1,2,1,   -- $00
   2,3,2,2,1,1,2,1, 3,2,2,2,1,1,2,1,   -- $10
   2,3,2,2,1,1,2,1, 2,2,2,2,1,1,2,1,   -- $20
   2,3,2,2,3,3,3,1, 2,2,2,2,1,1,2,1,   -- $30
   1,1,1,1,1,1,2,1, 1,1,1,1,1,1,2,1,   -- $40
   1,1,1,1,1,1,2,1, 1,1,1,1,1,1,2,1,   -- $50
   1,1,1,1,1,1,2,1, 1,1,1,1,1,1,2,1,   -- $60
   2,2,2,2,2,2,2,2, 1,1,1,1,1,1,2,1,   -- $70
   1,1,1,1,1,1,2,1, 1,1,1,1,1,1,2,1,   -- $80
   1,1,1,1,1,1,2,1, 1,1,1,1,1,1,2,1,   -- $90
   1,1,1,1,1,1,2,1, 1,1,1,1,1,1,2,1,   -- $A0
   1,1,1,1,1,1,2,1, 1,1,1,1,1,1,2,1,   -- $B0
   2,3,3,4,3,4,2,4, 2,4,3,2,3,6,2,4,   -- $C0
   2,3,3,1,3,4,2,4, 2,4,3,1,3,1,2,4,   -- $D0
   3,3,2,1,1,4,2,4, 4,1,4,1,1,1,2,4,   -- $E0
   3,3,2,1,1,4,2,4, 3,2,4,1,1,1,2,4]   -- $F0

/-- Extra M-cycles of a taken JR cc (1), RET cc (3), JP cc (1) or CALL cc (3). -/
def takenExtra (op : Nat) : Nat :=
  if op == 0x20 || op == 0x28 || op == 0x30 || op == 0x38 then 1
  else if op == 0xC2 || op == 0xCA || op == 0xD2 || op == 0xDA then 1
  else if op == 0xC0 || op == 0xC8 || op == 0xD0 || op == 0xD8 then 3
  else if op == 0xC4 || op == 0xCC || op == 0xD4 || op == 0xDC then 3
  else 0

/-- M-cycles of a CB-prefixed instruction, both fetches included. -/
def cbCycles (cb : Nat) : Nat :=
  if cb % 8 != 6 then 2 else if cb / 64 == 1 then 3 else 4

/-- M-cycles of the instruction with opcode `op`; `cb` is the byte after a CB prefix, `taken`
whether its condition holds. -/
def mcycles (op cb : Nat) (taken : Bool) : Nat :=
  if op == 0xCB then cbCycles cb
  else cyclesTable.getD op 0 + if taken then takenExtra op else 0

/-- Instruction length in bytes. STOP is 2 (1 when an interrupt is pending). -/
def lengthTable : List Nat :=
  [1,3,1,1,1,1,2,1, 3,1,1,1,1,1,2,1,   -- $00
   2,3,1,1,1,1,2,1, 2,1,1,1,1,1,2,1,   -- $10
   2,3,1,1,1,1,2,1, 2,1,1,1,1,1,2,1,   -- $20
   2,3,1,1,1,1,2,1, 2,1,1,1,1,1,2,1,   -- $30
   1,1,1,1,1,1,1,1, 1,1,1,1,1,1,1,1,   -- $40
   1,1,1,1,1,1,1,1, 1,1,1,1,1,1,1,1,   -- $50
   1,1,1,1,1,1,1,1, 1,1,1,1,1,1,1,1,   -- $60
   1,1,1,1,1,1,1,1, 1,1,1,1,1,1,1,1,   -- $70
   1,1,1,1,1,1,1,1, 1,1,1,1,1,1,1,1,   -- $80
   1,1,1,1,1,1,1,1, 1,1,1,1,1,1,1,1,   -- $90
   1,1,1,1,1,1,1,1, 1,1,1,1,1,1,1,1,   -- $A0
   1,1,1,1,1,1,1,1, 1,1,1,1,1,1,1,1,   -- $B0
   1,1,3,3,3,1,2,1, 1,1,3,2,3,3,2,1,   -- $C0
   1,1,3,1,3,1,2,1, 1,1,3,1,3,1,2,1,   -- $D0
   2,1,1,1,1,1,2,1, 2,1,3,1,1,1,2,1,   -- $E0
   2,1,1,1,1,1,2,1, 2,1,3,1,1,1,2,1]   -- $F0

def illegalOpcodes : List Nat :=
  [0xD3, 0xDB, 0xDD, 0xE3, 0xE4, 0xEB, 0xEC, 0xED, 0xF4, 0xFC, 0xFD]

/-- Opcodes after which PC is not "the next instruction": jumps, calls, returns, restarts. -/
def isJump (op : Nat) : Bool :=
  [0x18, 0x20, 0x28, 0x30, 0x38,
   0xC0, 0xC2, 0xC3, 0xC4, 0xC7, 0xC8, 0xC9, 0xCA, 0xCC, 0xCD, 0xCF,
   0xD0, 0xD2, 0xD4, 0xD7, 0xD8, 0xD9, 0xDA, 0xDC, 0xDF,
   0xE7, 0xE9, 0xEF, 0xF7, 0xFF].contains op

end Ratboy.Cpu
