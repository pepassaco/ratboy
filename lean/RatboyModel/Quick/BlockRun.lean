/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.BlockAlu
import Lean.Elab.Tactic
/-! The reference for the block executor: `Cpu.clock` M-cycle by M-cycle against a bus of plain
memory, and the tactic that runs one instruction both ways. -/

namespace Ratboy.Quick.Block

open Ratboy.Cpu

/-- A plain memory: any read function and any write function. -/
structure Bus (M : Type) where
  rd : M → UInt16 → Option UInt8
  wr : M → UInt16 → UInt8 → M

variable {M : Type}

/-- One M-cycle: the CPU's access served by plain memory, then `Cpu.clock`. `none`: the access
is not plain. `v`: VRAM is writable (`Plan.vram`). -/
def busStep (B : Bus M) (v : Bool) (irq : Irq) (x : Cpu × M) : Option (Cpu × M) :=
  match x.1.next with
  | .read a => match B.rd x.2 a with
    | some d => some (Cpu.clock x.1 d irq, x.2)
    | none => none
  | .write a d =>
    if writable { vram := v } a then some (Cpu.clock x.1 0xFF irq, B.wr x.2 a d) else none
  | .idle => some (Cpu.clock x.1 0xFF irq, x.2)

/-- `n` M-cycles of one instruction: every state before the last is still inside it. -/
def busRun (B : Bus M) (v : Bool) (irqs : Nat → Irq) : Nat → Cpu × M → Option (Cpu × M)
  | 0, x => some x
  | n + 1, x => match busStep B v (irqs 0) x with
    | some y =>
      if n = 0 || y.1.phase == .exec then busRun B v (fun k => irqs (k + 1)) n y else none
    | none => none

def apply_writes (B : Bus M) (s : M) (w : List (UInt16 × UInt8)) : M :=
  w.foldl (fun s x => B.wr s x.1 x.2) s

/-- The `match` of `exec`. -/
def dispatch (m : Mem) (c : Cpu) (p : Plan) (op : UInt8) : R :=
  match (op >>> 6).toNat with
  | 0 => low m c p op
  | 1 => load m c p op
  | 2 => alu_r m c p op
  | _ => high m c p op

/-- The CPU right after the fetch of `op`, before the handler. -/
def started (x : Cpu) (a : UInt16) (op : UInt8) : Cpu :=
  { x with opcode := op, step := 0, phase := .exec, next := .read a, idu_addr := some a }

/-- The M-cycles after the fetch end as the block leaves the CPU and memory. -/
def Tail (B : Bus M) (v : Bool) (irqs : Nat → Irq) (s : M) (y : Cpu) (c' : Cpu) (p : Plan) : Prop :=
  (if p.n - 1 = 0 || y.phase == .exec then
    busRun B v (fun k => irqs (k + 1)) (p.n - 1) (y, s) else none) =
  some (finalize c', apply_writes B s p.writes)

def Goal (op : UInt8) : Prop :=
  ∀ (M : Type) (B : Bus M) (v : Bool) (irqs : Nat → Irq) (s : M) (x : Cpu) (a : UInt16) (d : UInt8)
    (c' : Cpu) (p : Plan),
    dispatch ⟨B.rd s⟩ { x with opcode := op } { vram := v } op = (c', p, true) →
    Tail B v irqs s (exec_with (fun c => fetch_inner c d (irqs 0)) (started x a op) d (irqs 0)) c' p

/-- `Goal 0xCB` for one second byte. -/
def GoalCb (cb : UInt8) : Prop :=
  ∀ (M : Type) (B : Bus M) (v : Bool) (irqs : Nat → Irq) (s : M) (x : Cpu) (a : UInt16) (d : UInt8)
    (c' : Cpu) (p : Plan), B.rd s x.pc = some cb →
    dispatch ⟨B.rd s⟩ { x with opcode := 0xCB } { vram := v } 0xCB = (c', p, true) →
    Tail B v irqs s (exec_with (fun c => fetch_inner c d (irqs 0)) (started x a 0xCB) d (irqs 0)) c' p

/-! ## Reducing the opcode arithmetic -/

open Lean Meta Simp in
simproc_decl u8And ((_ : UInt8) &&& _) := fun e => do
  let_expr HAnd.hAnd _ _ _ _ a b := e | return .continue
  let some x ← getUInt8Value? a | return .continue
  let some y ← getUInt8Value? b | return .continue
  let r := toExpr (x &&& y)
  return .visit { expr := r, proof? := some (← mkDecideProof (← mkEq e r)) }

open Lean Meta Simp in
simproc_decl u8Shr ((_ : UInt8) >>> _) := fun e => do
  let_expr HShiftRight.hShiftRight _ _ _ _ a b := e | return .continue
  let some x ← getUInt8Value? a | return .continue
  let some y ← getUInt8Value? b | return .continue
  let r := toExpr (x >>> y)
  return .visit { expr := r, proof? := some (← mkDecideProof (← mkEq e r)) }

/-- Simp otherwise finds `ReflBEq UInt8` through `Std`'s order instances, which use choice. -/
scoped instance (priority := high) u8ReflBEq : ReflBEq UInt8 where
  rfl := beq_iff_eq.mpr rfl

theorem sub_one_one (x : UInt16) : x - 1 - 1 = x - 2 := by
  apply UInt16.toBitVec_inj.mp
  simp only [UInt16.toBitVec_sub, UInt16.toBitVec_ofNat]
  bv_omega

theorem add_one_one (x : UInt16) : x + 1 + 1 = x + 2 := by
  rw [UInt16.add_assoc]; rfl

theorem u8land (a b : UInt8) : UInt8.land a b = a &&& b := rfl
theorem u8shr (a b : UInt8) : UInt8.shiftRight a b = a >>> b := rfl

/-- The block's side: unfold the handler, split on what it reads and checks, drop the rejected
branches. -/
scoped macro "block_side" hex:ident : tactic => `(tactic| (
  simp (config := {decide := true}) only [dispatch, u8And, u8Shr, low, load, alu_r, high, row0,
    indirect, inc_dec_op, high0, high1, high2, high3, prefixed, call, jump, push2, pop2, imm, imm2,
    with_rd, UInt8.reduceToNat, ↓reduceIte, reduceIte, Bool.or_false, Bool.false_or] at $hex:ident
  repeat' split at $hex:ident
  all_goals (try (simp [add_write] at $hex:ident; done))
  all_goals (try simp only [add_write, Prod.mk.injEq, and_true] at $hex:ident)
  all_goals (obtain ⟨h1, h2⟩ := $hex; subst h1 h2)
  all_goals (try simp (config := {decide := true}) only [u8And, u8Shr, UInt8.reduceToNat, pair_eq,
    cond_eq, get_rr_eq, Cpu.get_rr, Cpu.condition, false_and, and_false, Bool.true_and, bne_self_eq_false, Bool.false_and, Bool.false_or, Bool.or_false, Bool.or_eq_true, not_or,
    Bool.not_eq_true', Bool.not_eq_false, false_or, or_false, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at *)))

/-- The CPU's side: run the M-cycles. -/
scoped macro "cpu_side" : tactic => `(tactic| (
  simp [Tail, started, busRun, busStep, apply_writes, add_write,
    finalize, finish, Cpu.clock, Cpu.exec, fetch_done, exec_with, exec_low, exec_load, exec_arith, exec_ctl,
    row0_low, store_sp, jr, stop, load_rr, Cpu.add_hl, load_indirect, inc_rr, Cpu.inc_dec,
    load_imm, Cpu.row0, ret_cond, high_imm, add_sp, load_hl_sp, Cpu.row1, ret, pop_rr, Cpu.row2,
    high_c, absolute, Cpu.jump, Cpu.row3, exec_cb, Cpu.call, call_cond, row5, push_rr, alu_imm,
    rst, lock, read_imm, Cpu.read, Cpu.write, idle, Cpu.pop, push, wz, hi8, lo8, wait,
    u8And, u8Shr, UInt8.reduceToNat, daa_a, daa_c, u8land, u8shr, pair_eq, get_rr_eq, set_rr_eq, get_r_eq, set_r_eq, cond_eq,
    flags_eq, signed_eq, add_hl_eq, sp_offset_eq, shift_eq, inc_dec_eq, arith_eq, daa_eq,
    FZ_eq, FN_eq, FH_eq, FC_eq, sub_one_one, add_one_one, accumulator, Cpu.accumulator, Cpu.arith, Cpu.add, Cpu.sub,
    set_a, logic, carry_in, Cpu.shift, Cpu.step_value, Cpu.inc, Cpu.dec, Cpu.daa, Cpu.sp_offset,
    add_hl_alu, apply, apply_cb, Cpu.bit, or_nh, hl, beq_iff_eq, bne_iff_ne, Cpu.get_r, Cpu.set_r, Cpu.get_rr, Cpu.set_rr, Cpu.condition, *]))

end Ratboy.Quick.Block
