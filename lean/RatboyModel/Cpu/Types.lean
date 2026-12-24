/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
/-! The SM83 state (mirrors `crates/cpu/src/lib.rt`, field for field). -/

namespace Ratboy.Cpu

/-- What the CPU wants from the bus this M-cycle. -/
inductive Access where
  | read (addr : UInt16)
  | write (addr : UInt16) (data : UInt8)
  | idle
deriving Repr, DecidableEq, Inhabited

/-- `IE & IF & 0x1F` as sampled in the M-cycle being finished. -/
structure Irq where
  pending : UInt8
deriving Repr, DecidableEq, Inhabited

inductive Phase where
  | fetch | exec | interrupt | halted | stopped | locked
deriving Repr, DecidableEq, Inhabited

structure Cpu where
  a : UInt8 := 0
  f : UInt8 := 0
  b : UInt8 := 0
  c : UInt8 := 0
  d : UInt8 := 0
  e : UInt8 := 0
  h : UInt8 := 0
  l : UInt8 := 0
  sp : UInt16 := 0
  pc : UInt16 := 0
  ime : Bool := false
  ime_scheduled : Bool := false
  halt_bug : Bool := false
  phase : Phase := .fetch
  next : Access := .read 0
  opcode : UInt8 := 0
  cb_opcode : UInt8 := 0
  step : UInt8 := 0
  z : UInt8 := 0
  w : UInt8 := 0
  irq_latch : UInt8 := 0
  irq_ack : Option UInt8 := none
  joypad_held : Bool := false
  idu_addr : Option UInt16 := none
  /-- HALT as r717 does it (`exec_alu.rt`); set by the console, false for the SingleStepTests. -/
  gambatte_halt : Bool := false
deriving Repr, DecidableEq, Inhabited

end Ratboy.Cpu
