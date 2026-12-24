/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Cpu.Run
import RatboyModel.Cpu.Table
import RatboyModel.Cpu.KernelRfl
/-! Every instruction takes the table's number of M-cycles and leaves PC after its last byte.
STOP and HALT, whose end depends on the interrupt lines, are in `Theorems.lean`. -/

namespace Ratboy.Cpu

/-- The CPU just after the opcode `op` was fetched, before it has done anything. -/
def decoded (c : Cpu) (op : UInt8) : Cpu := { c with opcode := op, step := 0, phase := .exec }

/-- The states at the end of each M-cycle of an instruction: the fetch first. -/
def states (c : Cpu) (ds : Nat → UInt8) (irqs : Nat → Irq) (n : Nat) : List Cpu :=
  (List.range n).map fun k =>
    run (exec c (ds 0) (irqs 0)) (fun i => ds (i + 1)) (fun i => irqs (i + 1)) k

def bump (pc : UInt16) : Nat → UInt16
  | 0 => pc
  | n + 1 => bump pc n + 1

def endPhase (op : Nat) : Phase := if illegalOpcodes.contains op then .locked else .fetch

/-- Cycles `1 .. n-1` are still in the instruction and cycle `n` ends it. -/
abbrev Takes (l : List Cpu) (n : Nat) (last : Phase) : Prop :=
  l.map (·.phase) = List.replicate (n - 1) .exec ++ [last]

/-- PC is past the operands (`c.pc` is already past the opcode). -/
abbrev EndsAt (l : List Cpu) (pc : UInt16) : Prop := (l.getLast?.map (·.pc)) = some pc

/-- Opcodes other than STOP, HALT and CB, with `taken` the truth of the condition field. -/
def OpTiming (op : Nat) : Prop :=
  ∀ (c : Cpu) (ds : Nat → UInt8) (irqs : Nat → Irq) (taken : Bool),
    taken = condition c (UInt8.ofNat op >>> 3) →
    let n := mcycles op 0 taken
    let l := states (decoded c (UInt8.ofNat op)) ds irqs n
    Takes l n (endPhase op) ∧
      (isJump op = false → EndsAt l (bump c.pc (lengthTable.getD op 0 - 1)))

/-- The opcodes whose cycle count does not depend on the flags, STOP, HALT and CB aside. -/
def plain (op : Nat) : Bool := op != 0x10 && op != 0x76 && op != 0xCB && takenExtra op == 0

set_option maxRecDepth 4000 in
theorem plain_timing : ∀ op < 256, plain op = true → OpTiming op := by
  intro op hop
  iterate 256
    cases op with
    | zero =>
      intro hp
      first
        | exact absurd hp (by decide)
        | (intro c ds irqs taken _
           cases taken <;>
             -- `kernel_rfl` is only checked at the end, so the jumps must be tried first.
             -- `kernel_rfl` is only checked at the end, so the jumps must be tried first.
             -- `kernel_rfl` is only checked at the end, so the jumps must be tried first.
             first
               | exact ⟨by kernel_rfl, fun h => absurd h (by decide)⟩
               | exact ⟨by kernel_rfl, fun _ => by kernel_rfl⟩)
    | succ op => ?_
  exact absurd hop (by omega)

/-! ## Conditional instructions

The condition is read at one step; every other cycle computes. -/

private theorem jr_timing (c : Cpu) (ds : Nat → UInt8) (irqs : Nat → Irq) (op : UInt8)
    (h : op = 0x20 ∨ op = 0x28 ∨ op = 0x30 ∨ op = 0x38) (taken : Bool)
    (ht : condition c (op >>> 3) = taken) :
    let n := if taken then 3 else 2
    Takes (states (decoded c op) ds irqs n) n .fetch := by
  have e : clock (exec (decoded c op) (ds 0) (irqs 0)) (ds 1) (irqs 1) =
      jr (exec (decoded c op) (ds 0) (irqs 0)) (ds 1) := by rcases h with rfl | rfl | rfl | rfl <;> kernel_rfl
  have hc : condition (exec (decoded c op) (ds 0) (irqs 0)) ((exec (decoded c op) (ds 0) (irqs 0)).opcode >>> 3) = taken := by
    have hf : (exec (decoded c op) (ds 0) (irqs 0)).f = c.f := by rcases h with rfl | rfl | rfl | rfl <;> kernel_rfl
    have ho : (exec (decoded c op) (ds 0) (irqs 0)).opcode = op := by rcases h with rfl | rfl | rfl | rfl <;> kernel_rfl
    rw [← ht, ho]
    simp only [condition, hf]
  cases taken <;>
  · simp only [Bool.false_eq_true, ↓reduceIte, Takes, states, List.range_succ, List.range_zero,
      List.nil_append, List.cons_append, List.map_cons, List.map_nil, run, Nat.reduceAdd]
    rw [e]
    unfold jr
    rw [hc]
    rcases h with rfl | rfl | rfl | rfl <;> kernel_rfl

private theorem ret_timing (c : Cpu) (ds : Nat → UInt8) (irqs : Nat → Irq) (op : UInt8)
    (h : op = 0xC0 ∨ op = 0xC8 ∨ op = 0xD0 ∨ op = 0xD8) (taken : Bool)
    (ht : condition c (op >>> 3) = taken) :
    let n := if taken then 5 else 2
    Takes (states (decoded c op) ds irqs n) n .fetch := by
  have e : clock (exec (decoded c op) (ds 0) (irqs 0)) (ds 1) (irqs 1) =
      ret_cond (exec (decoded c op) (ds 0) (irqs 0)) (ds 1) := by rcases h with rfl | rfl | rfl | rfl <;> kernel_rfl
  have hc : condition (exec (decoded c op) (ds 0) (irqs 0)) ((exec (decoded c op) (ds 0) (irqs 0)).opcode >>> 3) = taken := by
    have hf : (exec (decoded c op) (ds 0) (irqs 0)).f = c.f := by rcases h with rfl | rfl | rfl | rfl <;> kernel_rfl
    have ho : (exec (decoded c op) (ds 0) (irqs 0)).opcode = op := by rcases h with rfl | rfl | rfl | rfl <;> kernel_rfl
    rw [← ht, ho]
    simp only [condition, hf]
  cases taken <;>
  · simp only [Bool.false_eq_true, ↓reduceIte, Takes, states, List.range_succ, List.range_zero,
      List.nil_append, List.cons_append, List.map_cons, List.map_nil, run, Nat.reduceAdd]
    rw [e]
    unfold ret_cond
    rw [hc]
    rcases h with rfl | rfl | rfl | rfl <;> kernel_rfl

private theorem jp_timing (c : Cpu) (ds : Nat → UInt8) (irqs : Nat → Irq) (op : UInt8)
    (h : op = 0xC2 ∨ op = 0xCA ∨ op = 0xD2 ∨ op = 0xDA) (taken : Bool)
    (ht : condition c (op >>> 3) = taken) :
    let n := if taken then 4 else 3
    Takes (states (decoded c op) ds irqs n) n .fetch := by
  have e : clock (clock (exec (decoded c op) (ds 0) (irqs 0)) (ds 1) (irqs 1)) (ds 2) (irqs 2) =
      jump (clock (exec (decoded c op) (ds 0) (irqs 0)) (ds 1) (irqs 1)) (ds 2) (condition (clock (exec (decoded c op) (ds 0) (irqs 0)) (ds 1) (irqs 1)) ((clock (exec (decoded c op) (ds 0) (irqs 0)) (ds 1) (irqs 1)).opcode >>> 3)) := by rcases h with rfl | rfl | rfl | rfl <;> kernel_rfl
  have hc : condition (clock (exec (decoded c op) (ds 0) (irqs 0)) (ds 1) (irqs 1)) ((clock (exec (decoded c op) (ds 0) (irqs 0)) (ds 1) (irqs 1)).opcode >>> 3) = taken := by
    have hf : (clock (exec (decoded c op) (ds 0) (irqs 0)) (ds 1) (irqs 1)).f = c.f := by rcases h with rfl | rfl | rfl | rfl <;> kernel_rfl
    have ho : (clock (exec (decoded c op) (ds 0) (irqs 0)) (ds 1) (irqs 1)).opcode = op := by rcases h with rfl | rfl | rfl | rfl <;> kernel_rfl
    rw [← ht, ho]
    simp only [condition, hf]
  cases taken <;>
  · simp only [Bool.false_eq_true, ↓reduceIte, Takes, states, List.range_succ, List.range_zero,
      List.nil_append, List.cons_append, List.map_cons, List.map_nil, run, Nat.reduceAdd]
    rw [e, hc]
    rcases h with rfl | rfl | rfl | rfl <;> kernel_rfl

private theorem call_timing (c : Cpu) (ds : Nat → UInt8) (irqs : Nat → Irq) (op : UInt8)
    (h : op = 0xC4 ∨ op = 0xCC ∨ op = 0xD4 ∨ op = 0xDC) (taken : Bool)
    (ht : condition c (op >>> 3) = taken) :
    let n := if taken then 6 else 3
    Takes (states (decoded c op) ds irqs n) n .fetch := by
  have e : clock (clock (exec (decoded c op) (ds 0) (irqs 0)) (ds 1) (irqs 1)) (ds 2) (irqs 2) =
      call (clock (exec (decoded c op) (ds 0) (irqs 0)) (ds 1) (irqs 1)) (ds 2) (condition (clock (exec (decoded c op) (ds 0) (irqs 0)) (ds 1) (irqs 1)) ((clock (exec (decoded c op) (ds 0) (irqs 0)) (ds 1) (irqs 1)).opcode >>> 3)) := by rcases h with rfl | rfl | rfl | rfl <;> kernel_rfl
  have hc : condition (clock (exec (decoded c op) (ds 0) (irqs 0)) (ds 1) (irqs 1)) ((clock (exec (decoded c op) (ds 0) (irqs 0)) (ds 1) (irqs 1)).opcode >>> 3) = taken := by
    have hf : (clock (exec (decoded c op) (ds 0) (irqs 0)) (ds 1) (irqs 1)).f = c.f := by rcases h with rfl | rfl | rfl | rfl <;> kernel_rfl
    have ho : (clock (exec (decoded c op) (ds 0) (irqs 0)) (ds 1) (irqs 1)).opcode = op := by rcases h with rfl | rfl | rfl | rfl <;> kernel_rfl
    rw [← ht, ho]
    simp only [condition, hf]
  cases taken <;>
  · simp only [Bool.false_eq_true, ↓reduceIte, Takes, states, List.range_succ, List.range_zero,
      List.nil_append, List.cons_append, List.map_cons, List.map_nil, run, Nat.reduceAdd]
    rw [e, hc]
    rcases h with rfl | rfl | rfl | rfl <;> kernel_rfl

/-- The sixteen conditional jumps, returns and calls take the table's cycles, taken or not. -/
theorem conditional_timing (c : Cpu) (ds : Nat → UInt8) (irqs : Nat → Irq) (op : Nat)
    (h : takenExtra op ≠ 0) :
    let n := mcycles op 0 (condition c (UInt8.ofNat op >>> 3))
    Takes (states (decoded c (UInt8.ofNat op)) ds irqs n) n .fetch := by
  have h' : op = 0x20 ∨ op = 0x28 ∨ op = 0x30 ∨ op = 0x38 ∨ op = 0xC2 ∨ op = 0xCA ∨ op = 0xD2 ∨
      op = 0xDA ∨ op = 0xC0 ∨ op = 0xC8 ∨ op = 0xD0 ∨ op = 0xD8 ∨ op = 0xC4 ∨ op = 0xCC ∨
      op = 0xD4 ∨ op = 0xDC := by
    unfold takenExtra at h
    repeat' split at h
    all_goals simp_all
    all_goals omega
  generalize ht : condition c (UInt8.ofNat op >>> 3) = taken
  rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> cases taken <;>
  first
    | exact jr_timing c ds irqs _ (by decide) _ ht
    | exact ret_timing c ds irqs _ (by decide) _ ht
    | exact jp_timing c ds irqs _ (by decide) _ ht
    | exact call_timing c ds irqs _ (by decide) _ ht

/-- CB instructions: the second byte decides. -/
def CbTiming (cb : Nat) : Prop :=
  ∀ (c : Cpu) (ds : Nat → UInt8) (irqs : Nat → Irq), ds 1 = UInt8.ofNat cb →
    let n := mcycles 0xCB cb false
    let l := states (decoded c 0xCB) ds irqs n
    Takes l n .fetch ∧ EndsAt l (bump c.pc 1)

private theorem states_second_byte (c : Cpu) (ds : Nat → UInt8) (irqs : Nat → Irq) (n : Nat)
    (x : UInt8) (h : ds 1 = x) :
    states c ds irqs n = states c (fun i => if i = 1 then x else ds i) irqs n := by
  unfold states
  refine List.map_congr_left fun k _ => ?_
  refine run_congr _ _ _ _ _ _ (fun i _ => ?_) (fun _ _ => rfl)
  show ds (i + 1) = if i + 1 = 1 then x else ds (i + 1)
  split
  next hi => rw [hi]; exact h
  next => rfl

set_option maxRecDepth 4000 in
theorem cb_timing : ∀ cb < 256, CbTiming cb := by
  intro cb hcb
  iterate 256
    cases cb with
    | zero =>
      intro c ds irqs h
      dsimp only
      rw [states_second_byte _ _ _ _ _ h]
      exact ⟨by kernel_rfl, by kernel_rfl⟩
    | succ cb => ?_
  exact absurd hcb (by omega)

end Ratboy.Cpu
