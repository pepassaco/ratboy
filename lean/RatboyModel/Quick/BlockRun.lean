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

/-- ADD HL's flags as an unknown function. The kernel takes half a minute per proof when it can
unfold the comparisons with `0x0FFF` and `0xFFFF` on unknown words. -/
theorem add_hl_abs : ∃ F : UInt8 → UInt16 → UInt16 → UInt8, ∀ c v,
    add_hl_alu c v = { c with f := F c.f (Cpu.hl c) v, h := hi8 (Cpu.hl c + v),
                              l := lo8 (Cpu.hl c + v) } :=
  ⟨fun f x v => Cpu.flags (f &&& FLAG_Z != 0) false (decide ((x &&& 0x0FFF) + (v &&& 0x0FFF) > 0x0FFF))
    (decide (x.toUInt32 + v.toUInt32 > 0xFFFF)), fun _ _ => rfl⟩

/- `Cpu.clock`'s dispatch on the opcode, one branch at a time. With the definitions unfolded by
`simp` instead, the kernel has to see that two of these `match`es are equal by itself, and takes
half a minute per proof. -/
theorem exec_with0 (f : Cpu → Cpu) (c : Cpu) (d : UInt8) (i : Irq)
    (h : (c.opcode >>> 6).toNat = 0) : Cpu.exec_with f c d i = Cpu.exec_low c d i := by
  unfold Cpu.exec_with; simp only [h]
theorem exec_with1 (f : Cpu → Cpu) (c : Cpu) (d : UInt8) (i : Irq)
    (h : (c.opcode >>> 6).toNat = 1) : Cpu.exec_with f c d i = Cpu.exec_load f c d i := by
  unfold Cpu.exec_with; simp only [h]
theorem exec_with2 (f : Cpu → Cpu) (c : Cpu) (d : UInt8) (i : Irq)
    (h : (c.opcode >>> 6).toNat = 2) : Cpu.exec_with f c d i = Cpu.exec_arith c d := by
  unfold Cpu.exec_with; simp only [h]
theorem exec_with3 (f : Cpu → Cpu) (c : Cpu) (d : UInt8) (i : Irq)
    (h : (c.opcode >>> 6).toNat = 3) : Cpu.exec_with f c d i = Cpu.exec_ctl c d := by
  unfold Cpu.exec_with; simp only [h]
theorem exec_ctl0 (c : Cpu) (d : UInt8) (h : (c.opcode &&& 7).toNat = 0) :
    Cpu.exec_ctl c d = Cpu.row0 c d := by
  unfold Cpu.exec_ctl; simp only [h]
theorem exec_ctl1 (c : Cpu) (d : UInt8) (h : (c.opcode &&& 7).toNat = 1) :
    Cpu.exec_ctl c d = Cpu.row1 c d := by
  unfold Cpu.exec_ctl; simp only [h]
theorem exec_ctl2 (c : Cpu) (d : UInt8) (h : (c.opcode &&& 7).toNat = 2) :
    Cpu.exec_ctl c d = Cpu.row2 c d := by
  unfold Cpu.exec_ctl; simp only [h]
theorem exec_ctl3 (c : Cpu) (d : UInt8) (h : (c.opcode &&& 7).toNat = 3) :
    Cpu.exec_ctl c d = Cpu.row3 c d := by
  unfold Cpu.exec_ctl; simp only [h]
theorem exec_ctl4 (c : Cpu) (d : UInt8) (h : (c.opcode &&& 7).toNat = 4) :
    Cpu.exec_ctl c d = Cpu.call_cond c d := by
  unfold Cpu.exec_ctl; simp only [h]
theorem exec_ctl5 (c : Cpu) (d : UInt8) (h : (c.opcode &&& 7).toNat = 5) :
    Cpu.exec_ctl c d = Cpu.row5 c d := by
  unfold Cpu.exec_ctl; simp only [h]
theorem exec_ctl6 (c : Cpu) (d : UInt8) (h : (c.opcode &&& 7).toNat = 6) :
    Cpu.exec_ctl c d = Cpu.alu_imm c d := by
  unfold Cpu.exec_ctl; simp only [h]
theorem exec_ctl7 (c : Cpu) (d : UInt8) (h : (c.opcode &&& 7).toNat = 7) :
    Cpu.exec_ctl c d = Cpu.rst c := by
  unfold Cpu.exec_ctl; simp only [h]

/-- The CPU's side: run the M-cycles. -/
scoped macro "cpu_side" : tactic => `(tactic| (
  obtain ⟨_, _⟩ := add_hl_abs
  simp [Tail, started, busRun, busStep, apply_writes, add_write,
    finalize, finish, Cpu.clock, Cpu.exec, fetch_done, exec_with0, exec_with1, exec_with2, exec_with3, exec_low, exec_load, exec_arith,
    exec_ctl0, exec_ctl1, exec_ctl2, exec_ctl3, exec_ctl4, exec_ctl5, exec_ctl6, exec_ctl7,
    row0_low, store_sp, jr, stop, load_rr, Cpu.add_hl, load_indirect, inc_rr, Cpu.inc_dec,
    load_imm, Cpu.row0, ret_cond, high_imm, add_sp, load_hl_sp, Cpu.row1, ret, pop_rr, Cpu.row2,
    high_c, absolute, Cpu.jump, Cpu.row3, exec_cb, Cpu.call, call_cond, row5, push_rr, alu_imm,
    rst, lock, read_imm, Cpu.read, Cpu.write, idle, Cpu.pop, push, wz, hi8, lo8, wait,
    u8And, u8Shr, UInt8.reduceToNat, daa_a, daa_c, u8land, u8shr, pair_eq, get_rr_eq, set_rr_eq, get_r_eq, set_r_eq, cond_eq,
    flags_eq, signed_eq, add_hl_eq, sp_offset_eq, shift_eq, inc_dec_eq, arith_eq, daa_eq,
    FZ_eq, FN_eq, FH_eq, FC_eq, sub_one_one, add_one_one, accumulator, Cpu.accumulator, Cpu.arith, Cpu.add, Cpu.sub,
    set_a, logic, carry_in, Cpu.shift, Cpu.step_value, Cpu.inc, Cpu.dec, Cpu.daa, Cpu.sp_offset,
    apply, apply_cb, Cpu.bit, or_nh, hl, beq_iff_eq, bne_iff_ne, Cpu.get_r, Cpu.set_r, Cpu.get_rr, Cpu.set_rr, Cpu.condition, *]))

/-! ## The per-opcode proofs -/

/- The equation lemmas of these three match on a computed byte, so generating one takes seconds.
Generated here once, instead of again in each of the proofs that unfold them. -/
run_cmd Lean.Elab.Command.liftTermElabM do
  for n in [``dispatch, ``apply, ``Cpu.apply_cb] do
    discard <| Lean.Meta.getEqnsFor? n

scoped macro "block_op" : tactic => `(tactic| (
  intro M B v irqs s x a d c' p hex
  block_side hex
  all_goals cpu_side))

scoped macro "cb_op" : tactic => `(tactic| (
  intro M B v irqs s x a d c' p hr hex
  simp only [dispatch, u8Shr, UInt8.reduceToNat, high, u8And, high3, prefixed, imm, with_rd, hr] at hex
  block_side hex
  all_goals (try (rename_i h; simp [bne] at h))
  all_goals cpu_side))

/-- The name of a per-opcode theorem: `pre` and the byte as two hex digits. -/
def opName (pre : String) (n : Nat) : Lean.Ident :=
  Lean.mkIdent (.mkSimple (pre ++ String.mk ((Nat.toDigits 16 (256 + n)).tail.map Char.toUpper)))

/-- `opcode_theorems "op" 0x40 : Goal by tac` states `op40 : Goal 0x40` to `op7F : Goal 0x7F`,
each proved by `tac`; `except b` leaves out one byte. -/
scoped syntax "opcode_theorems " str num " : " ident (" except " num)? " by " tacticSeq : command

macro_rules
  | `(opcode_theorems $pre $lo : $G $[except $b]? by $t) => do
    let skip := b.map (·.getNat)
    let cmds ← ((List.range' lo.getNat 64).filter (some · != skip)).toArray.mapM fun n =>
      `(command| theorem $(opName pre.getString n) : $G $(Lean.quote n) := by $t)
    return Lean.mkNullNode cmds

/-- `opcode_table name "op" : Goal` is `Goal (UInt8.ofNat n)` for `n < 256`, from the theorems
`op00` to `opFF`; `except b` leaves out one byte. -/
scoped syntax "opcode_table " ident str " : " ident (" except " num)? : command

macro_rules
  | `(opcode_table $name $pre : $G) => do
    let alts ← (List.range 256).toArray.mapM fun n =>
      `(Lean.Parser.Term.matchAltExpr| | $(Lean.quote n), _ => $(opName pre.getString n))
    let last ← `(Lean.Parser.Term.matchAltExpr| | n + 256, h => absurd h (by omega))
    let alts := alts.push last
    `(command| private theorem $name : ∀ n < 256, $G (UInt8.ofNat n) $alts:matchAlt*)
  | `(opcode_table $name $pre : $G except $b) => do
    let alts ← (List.range 256).toArray.mapM fun n =>
      if n = b.getNat then `(Lean.Parser.Term.matchAltExpr| | $(Lean.quote n), _, h => absurd rfl h)
      else `(Lean.Parser.Term.matchAltExpr| | $(Lean.quote n), _, _ => $(opName pre.getString n))
    let last ← `(Lean.Parser.Term.matchAltExpr| | n + 256, h, _ => absurd h (by omega))
    let alts := alts.push last
    `(command| private theorem $name : ∀ n < 256, n ≠ $b → $G (UInt8.ofNat n) $alts:matchAlt*)

end Ratboy.Quick.Block
