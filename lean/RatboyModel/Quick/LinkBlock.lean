/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.BlockAlu
import RatboyModel.Cpu.Link
import RatboyModel.Spec.QuickBlockExec
/-! # The formal link of the block executor (`crates/quick/src/block.rt`)

The model of `Block.lean` is the specification `crates/quick/specs/QuickBlock*.antt`, which the
Rattle compiler proves `block.rt` computes. This file: the abstraction and the shared helpers. -/

namespace Ratboy.Quick.LinkBlock

open Ratboy.Cpu Ratboy.Quick
open RatboyModel RatboyModel.Spec

/-- The address of write `i`; an unused slot is 0, as `plan` leaves it. -/
def waddr (w : List (UInt16 × UInt8)) (i : Nat) : Nat := (w[i]?.map fun x => x.1.toNat).getD 0
def wval (w : List (UInt16 × UInt8)) (i : Nat) : Nat := (w[i]?.map fun x => x.2.toNat).getD 0

/-- `Plan`: two write slots and a count. -/
def absP (p : Block.Plan) : QuickBlock.BPlan :=
  { n := p.n, wa := [waddr p.writes 0, waddr p.writes 1], wv := [wval p.writes 0, wval p.writes 1],
    count := p.writes.length, vram := p.vram }

def absR (r : Block.R) : QuickBlock.BRes :=
  { cpu := abs r.1, plan := absP r.2.1, ok := r.2.2 }

/-- The specification's read function is the model's. -/
def Reads (m : Block.Mem) (rd : Nat → Option Nat) : Prop :=
  ∀ a : UInt16, rd a.toNat = (m.rd a).map UInt8.toNat

theorem took_eq (c : Cpu) (p : Block.Plan) (n : Nat) :
    absR (c, { p with n := n }, true) = QuickBlock.took (abs c) (absP p) n := rfl

theorem fail_eq (c : Cpu) (p : Block.Plan) :
    absR (c, p, false) = QuickBlock.fail (abs c) (absP p) := rfl

theorem add_one (p : Block.Plan) (h : p.writes = []) (a : UInt16) (v : UInt8) :
    absP (Block.add_write p a v) = QuickBlock.add_write (absP p) a.toNat v.toNat := by
  simp [absP, Block.add_write, QuickBlock.add_write, h, waddr, wval]

theorem add_two (p : Block.Plan) (h : p.writes = []) (a b : UInt16) (v w : UInt8) :
    absP (Block.add_write (Block.add_write p a v) b w) =
      QuickBlock.add_write (QuickBlock.add_write (absP p) a.toNat v.toNat) b.toNat w.toNat := by
  simp [absP, Block.add_write, QuickBlock.add_write, h, waddr, wval]

theorem writable_eq (p : Block.Plan) (a : UInt16) :
    Block.writable p a = QuickBlock.writable (absP p) a.toNat := by
  have ge : ∀ k : UInt16, decide (a ≥ k) = Nat.ble k.toNat a.toNat := by
    intro k; rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.ble_eq]; exact UInt16.le_iff_toNat_le
  have lt : ∀ k : UInt16, decide (a < k) = Nat.blt a.toNat k.toNat := by
    intro k; rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.blt_eq]; exact UInt16.lt_iff_toNat_lt
  unfold Block.writable QuickBlock.writable
  rw [ge, lt, ge, lt, ge, lt]
  rfl

theorem beq_nat8 (x y : UInt8) : Nat.beq x.toNat y.toNat = (x == y) := Ratboy.Cpu.beq_nat x y

theorem past_eq (c : Cpu) : abs { c with pc := c.pc + 1 } = QuickBlock.past (abs c) := by
  simp [abs, QuickBlock.past, Spec.Regs.inc16, UInt16.toNat_add]

theorem with_rd_eq {m : Block.Mem} {rd : Nat → Option Nat} (hr : Reads m rd) (a : UInt16)
    (fail : Block.R) (k : UInt8 → Block.R) (fail' : QuickBlock.BRes) (k' : Nat → QuickBlock.BRes)
    (hf : absR fail = fail') (hk : ∀ v, absR (k v) = k' v.toNat) :
    absR (Block.with_rd m a fail k) = QuickBlock.with_rd (rd a.toNat) fail' k' := by
  unfold Block.with_rd
  rw [hr a]
  cases m.rd a with
  | none => exact hf
  | some v => exact hk v

theorem imm_eq {m : Block.Mem} {rd : Nat → Option Nat} (hr : Reads m rd) (c : Cpu) (p : Block.Plan)
    (k : Cpu → UInt8 → Block.R) (k' : Spec.State.Core → Nat → QuickBlock.BRes)
    (hk : ∀ c v, absR (k c v) = k' (abs c) v.toNat) :
    absR (Block.imm m c p k) = QuickBlock.imm rd (abs c) (absP p) k' := by
  unfold Block.imm QuickBlock.imm
  dsimp only
  rw [← past_eq]
  exact with_rd_eq hr _ _ _ _ _ (fail_eq _ _) (fun v => hk _ v)

theorem imm2_eq {m : Block.Mem} {rd : Nat → Option Nat} (hr : Reads m rd) (c : Cpu) (p : Block.Plan)
    (k : Cpu → UInt8 → UInt8 → Block.R)
    (k' : Spec.State.Core → Nat → Nat → QuickBlock.BRes)
    (hk : ∀ c lo hi, absR (k c lo hi) = k' (abs c) lo.toNat hi.toNat) :
    absR (Block.imm2 m c p k) = QuickBlock.imm2 rd (abs c) (absP p) k' := by
  unfold Block.imm2 QuickBlock.imm2
  refine imm_eq hr c p _ _ fun c1 lo => ?_
  exact imm_eq hr c1 p _ _ fun c2 hi => hk c2 lo hi

end Ratboy.Quick.LinkBlock
