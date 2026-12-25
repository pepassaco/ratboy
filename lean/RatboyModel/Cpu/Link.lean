/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Cpu.Core
import RatboyModel.Cpu.KernelRfl
import RatboyModel.Cpu.SpecEq
import RatboyModel.Spec.Step
/-! The model is the specification. `crates/cpu` proves `Cpu::clock` equal to
`specs.step.clock` (exported as `RatboyModel.Spec.Step.clock`); `clock_eq` proves the model's
`clock` equal to it too, so every theorem about the model is about the implementation. -/

namespace Ratboy.Cpu

open RatboyModel
open RatboyModel.Prelude
open RatboyModel.Spec

def absPhase : Phase → State.Phase
  | .fetch => .PFetch | .exec => .PExec | .interrupt => .PInterrupt
  | .halted => .PHalted | .stopped => .PStopped | .locked => .PLocked

def absAccess : Access → State.Access
  | .read a => .ARead a.toNat
  | .write a d => .AWrite a.toNat d.toNat
  | .idle => .AIdle

/-- The model's state as the specification's (`specs/Abs.antt` on the Rattle side). -/
def abs (c : Cpu) : State.Core :=
  { a := c.a.toNat, f := c.f.toNat, b := c.b.toNat, c := c.c.toNat, d := c.d.toNat,
    e := c.e.toNat, h := c.h.toNat, l := c.l.toNat, sp := c.sp.toNat, pc := c.pc.toNat,
    ime := c.ime, ime_scheduled := c.ime_scheduled, halt_bug := c.halt_bug,
    phase := absPhase c.phase, next := absAccess c.next, opcode := c.opcode.toNat,
    cb_opcode := c.cb_opcode.toNat, step := c.step.toNat, z := c.z.toNat, w := c.w.toNat,
    irq_latch := c.irq_latch.toNat, irq_ack := c.irq_ack.map UInt8.toNat,
    joypad_held := c.joypad_held, idu_addr := c.idu_addr.map UInt16.toNat,
    gambatte_halt := c.gambatte_halt }

/-! ## Words and bytes -/

theorem beq_nat (x y : UInt8) : Nat.beq x.toNat y.toNat = (x == y) := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, beq_iff_eq, UInt8.toNat_inj]

theorem hi8_eq (v : UInt16) : (hi8 v).toNat = Spec.Regs.hi8 v.toNat := by
  have := v.toNat_lt
  simp [hi8, Spec.Regs.hi8, UInt16.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  omega

theorem lo8_eq (v : UInt16) : (lo8 v).toNat = Spec.Regs.lo8 v.toNat := by
  simp [lo8, Spec.Regs.lo8]

theorem inc16_eq (v : UInt16) : (v + 1).toNat = Spec.Regs.inc16 v.toNat := by
  simp [UInt16.toNat_add, Spec.Regs.inc16]

theorem dec16_eq (v : UInt16) : (v - 1).toNat = Spec.Regs.dec16 v.toNat := by
  have := v.toNat_lt
  simp only [UInt16.toNat_sub, Spec.Regs.dec16, UInt16.toNat_one]
  omega

theorem step_succ (x : UInt8) : (x + 1).toNat = (x.toNat + 1) % 256 := by
  simp [UInt8.toNat_add]

theorem and_nat (x y : UInt8) : (x &&& y).toNat = Nat.land x.toNat y.toNat := by
  rw [UInt8.toNat_and]; kernel_rfl

/-! ## regs.rt -/

theorem read_abs (c : Cpu) (a : UInt16) : abs (read c a) = Spec.Regs.read (abs c) a.toNat := by
  simp [abs, read, Spec.Regs.read, absAccess, step_succ]

theorem write_abs (c : Cpu) (a : UInt16) (v : UInt8) :
    abs (write c a v) = Spec.Regs.write (abs c) a.toNat v.toNat := by
  simp [abs, write, Spec.Regs.write, absAccess, step_succ]

theorem idle_abs (c : Cpu) : abs (idle c) = Spec.Regs.idle (abs c) := by
  simp [abs, idle, Spec.Regs.idle, absAccess, step_succ]

theorem finish_abs (c : Cpu) : abs (finish c) = Spec.Regs.finish (abs c) := by
  simp [abs, finish, Spec.Regs.finish, absAccess, absPhase]

theorem read_imm_abs (c : Cpu) : abs (read_imm c) = Spec.Regs.read_imm (abs c) := by
  simp [abs, read_imm, read, Spec.Regs.read_imm, Spec.Regs.read, absAccess, Spec.Regs.inc16, UInt16.toNat_add, step_succ]

theorem pop_abs (c : Cpu) : abs (pop c) = Spec.Regs.pop (abs c) := by
  simp [abs, pop, read, Spec.Regs.pop, Spec.Regs.read, absAccess, Spec.Regs.inc16, UInt16.toNat_add, step_succ]

theorem push_abs (c : Cpu) (v : UInt8) : abs (push c v) = Spec.Regs.push (abs c) v.toNat := by
  simp [abs, push, write, Spec.Regs.push, Spec.Regs.write, absAccess, step_succ]
  exact dec16_eq c.sp

theorem wz_eq (c : Cpu) : (wz c).toNat = Spec.Regs.wz (abs c) := pair_eq c.w c.z

theorem hl_eq (c : Cpu) : (hl c).toNat = Spec.Regs.hl (abs c) := pair_eq c.h c.l

private theorem idx (n m : UInt8) (k : Nat) (hm : m.toNat = k) :
    (n &&& m).toNat = Nat.land n.toNat k := by rw [and_nat, hm]

theorem get_rr_eq (c : Cpu) (n : UInt8) : (get_rr c n).toNat = Spec.Regs.get_rr (abs c) n.toNat := by
  have h : (n &&& 3).toNat = Nat.land n.toNat 3 := idx _ _ _ rfl
  have hk : Nat.land n.toNat 3 < 4 := Nat.lt_succ_of_le Nat.and_le_right
  dsimp only [get_rr, Spec.Regs.get_rr]
  rw [h]
  generalize Nat.land n.toNat 3 = k at hk ⊢
  match k, hk with
  | 0, _ => exact pair_eq c.b c.c
  | 1, _ => exact pair_eq c.d c.e
  | 2, _ => exact pair_eq c.h c.l
  | 3, _ => rfl

theorem set_rr_abs (c : Cpu) (n : UInt8) (v : UInt16) :
    abs (set_rr c n v) = Spec.Regs.set_rr (abs c) n.toNat v.toNat := by
  have h : (n &&& 3).toNat = Nat.land n.toNat 3 := idx _ _ _ rfl
  have hk : Nat.land n.toNat 3 < 4 := Nat.lt_succ_of_le Nat.and_le_right
  dsimp only [set_rr, Spec.Regs.set_rr]
  rw [h]
  generalize Nat.land n.toNat 3 = k at hk ⊢
  match k, hk with
  | 0, _ => simp [abs, hi8_eq, lo8_eq]
  | 1, _ => simp [abs, hi8_eq, lo8_eq]
  | 2, _ => simp [abs, hi8_eq, lo8_eq]
  | 3, _ => simp [abs]

theorem get_r_eq (c : Cpu) (n : UInt8) : (get_r c n).toNat = Spec.Regs.get_r (abs c) n.toNat := by
  have h : (n &&& 7).toNat = Nat.land n.toNat 7 := idx _ _ _ rfl
  have hk : Nat.land n.toNat 7 < 8 := Nat.lt_succ_of_le Nat.and_le_right
  dsimp only [get_r, Spec.Regs.get_r]
  rw [h]
  generalize Nat.land n.toNat 7 = k at hk ⊢
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

theorem set_r_abs (c : Cpu) (n v : UInt8) :
    abs (set_r c n v) = Spec.Regs.set_r (abs c) n.toNat v.toNat := by
  have h : (n &&& 7).toNat = Nat.land n.toNat 7 := idx _ _ _ rfl
  have hk : Nat.land n.toNat 7 < 8 := Nat.lt_succ_of_le Nat.and_le_right
  dsimp only [set_r, Spec.Regs.set_r]
  rw [h]
  generalize Nat.land n.toNat 7 = k at hk ⊢
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

theorem condition_eq (c : Cpu) (n : UInt8) :
    condition c n = Spec.Regs.condition (abs c) n.toNat := by
  have h : (n &&& 3).toNat = Nat.land n.toNat 3 := idx _ _ _ rfl
  have hk : Nat.land n.toNat 3 < 4 := Nat.lt_succ_of_le Nat.and_le_right
  have z : (c.f &&& 0x80 == 0) = Nat.beq (Nat.land c.f.toNat 128) 0 := by
    rw [← beq_nat, and_nat]; kernel_rfl
  have cy : (c.f &&& 0x10 == 0) = Nat.beq (Nat.land c.f.toNat 16) 0 := by
    rw [← beq_nat, and_nat]; kernel_rfl
  dsimp only [condition, Spec.Regs.condition]
  rw [h]
  generalize Nat.land n.toNat 3 = k at hk ⊢
  match k, hk with
  | 0, _ => exact z
  | 1, _ => exact congrArg Bool.not z
  | 2, _ => exact cy
  | 3, _ => exact congrArg Bool.not cy

/-! ## alu.rt -/

theorem add_abs (c : Cpu) (v carry : UInt8) (hc : carry.toNat < 2) :
    abs (add c v carry) = Spec.Step.arith_add (abs c) v.toNat carry.toNat := by
  have h := add_eq c v carry hc
  have e : add c v carry = { c with a := (add c v carry).a, f := (add c v carry).f } := rfl
  rw [e]
  simp only [abs, Spec.Step.arith_add, h.1, h.2]

theorem sub_abs (c : Cpu) (v carry : UInt8) (hc : carry.toNat < 2) :
    abs (set_a (sub c v carry)) = Spec.Step.arith_sub (abs c) v.toNat carry.toNat := by
  have h := sub_eq c v carry hc
  have e : set_a (sub c v carry) =
      { c with a := (sub c v carry).2, f := (sub c v carry).1.f } := rfl
  rw [e]
  simp only [abs, Spec.Step.arith_sub, h.1, h.2]

theorem logic_abs (c : Cpu) (r : UInt8) (half : Bool) :
    abs (logic c r half) = Spec.Step.arith_logic (abs c) r.toNat half := by
  have z : (r == 0) = Nat.beq r.toNat 0 := (beq_nat r 0).symm
  have f : (flags (r == 0) false half false).toNat =
      Spec.Alu.flags (Nat.beq r.toNat 0) false half false := by rw [flags_eq, z]
  simp only [abs, logic, Spec.Step.arith_logic, f]

theorem cp_abs (c : Cpu) (v : UInt8) :
    abs (sub c v 0).1 = { abs c with f := Spec.Alu.sub_f c.a.toNat v.toNat 0 } := by
  have h := (sub_eq c v 0 (by decide)).2
  have e : (sub c v 0).1 = { c with f := (sub c v 0).1.f } := rfl
  rw [e]
  simp only [abs, h]
  rfl

theorem carry_lt (c : Cpu) : (carry_in c).toNat < 2 := by
  unfold carry_in; split <;> decide

theorem arith_abs (c : Cpu) (op v : UInt8) :
    abs (arith c op v) = Spec.Step.arith (abs c) op.toNat v.toNat := by
  have h : (op &&& 7).toNat = Nat.land op.toNat 7 := idx _ _ _ rfl
  have hk : Nat.land op.toNat 7 < 8 := Nat.lt_succ_of_le Nat.and_le_right
  have cin : (carry_in c).toNat = Spec.Alu.carry_in (abs c).f := carry_in_eq c
  dsimp only [arith, Spec.Step.arith]
  rw [h]
  generalize Nat.land op.toNat 7 = k at hk ⊢
  match k, hk with
  | 0, _ => exact add_abs c v 0 (by decide)
  | 1, _ => exact (add_abs c v _ (carry_lt c)).trans (by rw [cin])
  | 2, _ => exact sub_abs c v 0 (by decide)
  | 3, _ => exact (sub_abs c v _ (carry_lt c)).trans (by rw [cin])
  | 4, _ => exact (logic_abs c _ true).trans (by rw [and_nat]; rfl)
  | 5, _ => exact (logic_abs c _ false).trans (by rw [UInt8.toNat_xor]; rfl)
  | 6, _ => exact (logic_abs c _ false).trans (by rw [UInt8.toNat_or]; rfl)
  | 7, _ => exact cp_abs c v

theorem inc_abs (c : Cpu) (v : UInt8) : abs (inc c v).1 = Spec.Step.inc_st (abs c) v.toNat := by
  have h := (inc_eq c v).2
  have e : (inc c v).1 = { c with f := (inc c v).1.f } := rfl
  rw [e]; try simp only [abs, Spec.Step.inc_st, h]

theorem dec_abs (c : Cpu) (v : UInt8) : abs (dec c v).1 = Spec.Step.dec_st (abs c) v.toNat := by
  have h := (dec_eq c v).2
  have e : (dec c v).1 = { c with f := (dec c v).1.f } := rfl
  rw [e]; try simp only [abs, Spec.Step.dec_st, h]

theorem add_hl_abs (c : Cpu) (v : UInt16) :
    abs (add_hl_alu c v) = Spec.Step.add_hl (abs c) v.toNat := by
  have h := add_hl_eq c v
  have e : add_hl_alu c v =
      { c with f := (add_hl_alu c v).f, h := (add_hl_alu c v).h, l := (add_hl_alu c v).l } := rfl
  rw [e]; try simp only [abs, Spec.Step.add_hl, h.1, h.2.1, h.2.2]

theorem sp_offset_abs (c : Cpu) (x : UInt8) :
    abs (sp_offset c x).1 = Spec.Step.sp_offset_st (abs c) x.toNat := by
  have h := (sp_offset_eq c x).2
  have e : (sp_offset c x).1 = { c with f := (sp_offset c x).1.f } := rfl
  rw [e]; try simp only [abs, Spec.Step.sp_offset_st, h]

theorem daa_abs (c : Cpu) : abs (daa c) = Spec.Step.daa (abs c) := by
  have h := daa_eq c
  have e : daa c = { c with a := (daa c).a, f := (daa c).f } := rfl
  rw [e]; try simp only [abs, Spec.Step.daa, h.1, h.2]

theorem shift_abs (c : Cpu) (op v : UInt8) :
    abs (shift c op v).1 = Spec.Step.shift_st (abs c) op.toNat v.toNat ∧
    (shift c op v).2.toNat = Spec.Step.shift_res (abs c) op.toNat v.toNat := by
  have h := shift_eq c op v
  have e : (shift c op v).1 = { c with f := (shift c op v).1.f } := rfl
  refine ⟨?_, h.1⟩
  rw [e]; try simp only [abs, Spec.Step.shift_st, h.2]

theorem bit_abs (c : Cpu) (n v : UInt8) : abs (bit c n v) = Spec.Step.bit_st (abs c) n.toNat v.toNat := by
  have h := bit_eq c n v
  have e : bit c n v = { c with f := (bit c n v).f } := rfl
  rw [e]; try simp only [abs, Spec.Step.bit_st, h]

end Ratboy.Cpu

namespace Ratboy.Cpu

open RatboyModel
open RatboyModel.Prelude
open RatboyModel.Spec

/-! ## Small facts -/

theorem nbeq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true e) h

theorem eq8 (x : UInt8) (k : UInt8) : (x == k) = Nat.beq x.toNat k.toNat := (beq_nat x k).symm

theorem ne8 (x : UInt8) (k : UInt8) : (x != k) = !Nat.beq x.toNat k.toNat := by
  show (!(x == k)) = _; rw [eq8]

theorem shr3 (x : UInt8) : (x >>> 3).toNat = x.toNat / 8 := by
  simp [UInt8.toNat_shiftRight, Nat.shiftRight_eq_div_pow]

theorem shr4 (x : UInt8) : (x >>> 4).toNat = x.toNat / 16 := by
  simp [UInt8.toNat_shiftRight, Nat.shiftRight_eq_div_pow]

theorem shr6 (x : UInt8) : (x >>> 6).toNat = x.toNat / 64 := by
  simp [UInt8.toNat_shiftRight, Nat.shiftRight_eq_div_pow]

theorem signed_nat (e : UInt8) : (signed e).toNat = Spec.Alu.signed e.toNat := by
  have h := signed_eq e.toNat e.toNat_lt
  rwa [UInt8.ofNat_toNat] at h

theorem condition_shr (c : Cpu) :
    condition c (c.opcode >>> 3) = Spec.Regs.condition (abs c) (c.opcode.toNat / 8) := by
  rw [condition_eq, shr3]

set_option maxRecDepth 4000 in
private theorem notNat_all : ∀ n < 256, (~~~(UInt8.ofNat n)).toNat = 255 - n := by decide

-- Core's `UInt8.toNat_not` brings in `Classical.choice`.
theorem notNat (x : UInt8) : (~~~x).toNat = 255 - x.toNat := by
  have h := notNat_all x.toNat x.toNat_lt
  rwa [UInt8.ofNat_toNat] at h

theorem nb {x k : Nat} (h : x = k) (m : Nat) : Nat.beq x m = Nat.beq k m := by rw [h]

theorem sb {c : Cpu} {n : Nat} (h : c.step.toNat = n) (k : Nat) :
    Nat.beq (abs c).step k = Nat.beq n k := by
  show Nat.beq c.step.toNat k = _
  rw [h]

/-! ## exec_cb.rt -/

theorem apply_cb_abs (c : Cpu) (v : UInt8) :
    abs (apply_cb c v).1 = Spec.Step.apply_st (abs c) v.toNat ∧
    (apply_cb c v).2.toNat = Spec.Step.apply_res (abs c) v.toNat := by
  have hn : ((c.cb_opcode >>> 3) &&& 7).toNat = Nat.land (c.cb_opcode.toNat / 8) 7 := by
    rw [and_nat, shr3]; kernel_rfl
  have hn7 : Nat.land (c.cb_opcode.toNat / 8) 7 ≤ 7 := Nat.and_le_right
  have hop : (c.cb_opcode >>> 6).toNat = c.cb_opcode.toNat / 64 := shr6 _
  have h64 : c.cb_opcode.toNat / 64 < 4 := by have := c.cb_opcode.toNat_lt; omega
  have hp : 2 ^ Nat.land (c.cb_opcode.toNat / 8) 7 < 256 :=
    Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hn7) (by decide)
  have hs : ((1 : UInt8) <<< ((c.cb_opcode >>> 3) &&& 7)).toNat =
      2 ^ Nat.land (c.cb_opcode.toNat / 8) 7 := by
    rw [UInt8.toNat_shiftLeft, hn,
      Nat.mod_eq_of_lt (by omega : Nat.land (c.cb_opcode.toNat / 8) 7 < 8),
      UInt8.toNat_one, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hp]
  have sh := shift_abs c ((c.cb_opcode >>> 3) &&& 7) v
  have bt := bit_abs c ((c.cb_opcode >>> 3) &&& 7) v
  rw [hn] at sh bt
  have res : (v &&& ~~~((1 : UInt8) <<< ((c.cb_opcode >>> 3) &&& 7))).toNat =
      Nat.land v.toNat (255 - 2 ^ Nat.land (c.cb_opcode.toNat / 8) 7) := by
    rw [and_nat, notNat, hs]
  have set : (v ||| ((1 : UInt8) <<< ((c.cb_opcode >>> 3) &&& 7))).toNat =
      Nat.lor v.toNat (2 ^ Nat.land (c.cb_opcode.toNat / 8) 7) := by
    rw [UInt8.toNat_or, hs]; kernel_rfl
  have cbv : (abs c).cb_opcode = c.cb_opcode.toNat := rfl
  unfold apply_cb
  dsimp only [Spec.Step.apply_st, Spec.Step.apply_res, Spec.Step.cb_bit]
  rw [hop, cbv]
  generalize c.cb_opcode.toNat / 64 = k at h64 ⊢
  match k, h64 with
  | 0, _ => exact sh
  | 1, _ => exact ⟨bt, rfl⟩
  | 2, _ => exact ⟨rfl, res⟩
  | 3, _ => exact ⟨rfl, set⟩

theorem apply_cb_keeps (c : Cpu) (v : UInt8) :
    (apply_cb c v).1.h = c.h ∧ (apply_cb c v).1.l = c.l ∧
    (apply_cb c v).1.cb_opcode = c.cb_opcode := by
  unfold apply_cb
  split <;> exact ⟨rfl, rfl, rfl⟩

theorem exec_cb_abs (c : Cpu) (data : UInt8) :
    abs (exec_cb c data) = Spec.Step.exec_cb (abs c) data.toNat := by
  unfold exec_cb
  dsimp only [Spec.Step.exec_cb]
  match h : c.step.toNat with
  | 0 =>
    simp only [sb h, Nat.beq]
    exact read_imm_abs c
  | 1 =>
    simp only [sb h, Nat.beq]
    have h7 : (data &&& 7).toNat = Nat.land data.toNat 7 := by rw [and_nat]; kernel_rfl
    have t : ((data &&& 7) == 6) = Nat.beq (Nat.land data.toNat 7) 6 := by rw [eq8, h7]; kernel_rfl
    show abs (if (data &&& 7 == 6) = true then _ else _) = Spec.Step.cb_second (abs c) data.toNat
    dsimp only [Spec.Step.cb_second]
    rw [t]
    cases Nat.beq (Nat.land data.toNat 7) 6 with
    | true =>
      show abs (read _ (hl _)) = _
      rw [read_abs, hl_eq]; kernel_rfl
    | false =>
      show abs (finish (set_r _ _ _)) = Spec.Step.cb_reg _ _
      dsimp only [Spec.Step.cb_reg]
      have a := apply_cb_abs { c with cb_opcode := data }
        (get_r { c with cb_opcode := data } (data &&& 7))
      rw [finish_abs, set_r_abs, a.1, a.2, get_r_eq, h7]
      rfl
  | 2 =>
    simp only [sb h, Nat.beq]
    have k := apply_cb_keeps c data
    have a := apply_cb_abs c data
    have t : ((apply_cb c data).1.cb_opcode >>> 6 == 1) =
        Nat.beq (c.cb_opcode.toNat / 64) 1 := by rw [k.2.2, eq8, shr6]; kernel_rfl
    have hl' : hl (apply_cb c data).1 = hl c := by
      show pair _ _ = pair _ _; rw [k.1, k.2.1]
    show abs (if _ then _ else _) = Spec.Step.cb_memory (abs c) data.toNat
    dsimp only [Spec.Step.cb_memory]
    have cbv : (abs c).cb_opcode = c.cb_opcode.toNat := rfl
    rw [t, cbv]
    cases Nat.beq (c.cb_opcode.toNat / 64) 1 with
    | true =>
      show abs (finish _) = Spec.Regs.finish _
      rw [finish_abs, a.1]
    | false =>
      show abs (write _ _ _) = Spec.Regs.write _ _ _
      rw [write_abs, a.1, a.2, hl', hl_eq]
  | _ + 3 =>
    simp only [sb h, Nat.beq]
    exact finish_abs c

/-! ## exec_jump.rt and exec_low.rt -/

theorem store_sp_abs (c : Cpu) (data : UInt8) :
    abs (store_sp c data) = Spec.Step.store_sp (abs c) data.toNat := by
  unfold store_sp
  dsimp only [Spec.Step.store_sp]
  match h : c.step.toNat with
  | 0 =>
    simp only [sb h, Nat.beq]
    exact read_imm_abs c
  | 1 =>
    simp only [sb h, Nat.beq]
    exact read_imm_abs { c with z := data }
  | 2 =>
    simp only [sb h, Nat.beq]
    show abs (write _ (wz _) (lo8 _)) = Spec.Regs.write _ _ _
    rw [write_abs, wz_eq, lo8_eq]; kernel_rfl
  | 3 =>
    simp only [sb h, Nat.beq]
    show abs (write _ (wz _ + 1) (hi8 _)) = Spec.Regs.write _ _ _
    rw [write_abs, inc16_eq, wz_eq, hi8_eq]; kernel_rfl
  | _ + 4 =>
    simp only [sb h, Nat.beq]
    exact finish_abs c

theorem jr_abs (c : Cpu) (data : UInt8) : abs (jr c data) = Spec.Step.jr (abs c) data.toNat := by
  have ho : (abs c).opcode = c.opcode.toNat := rfl
  unfold jr
  dsimp only [Spec.Step.jr]
  rw [ho]
  match h : c.step.toNat with
  | 0 =>
    simp only [sb h, Nat.beq]
    exact read_imm_abs c
  | 1 =>
    simp only [sb h, Nat.beq]
    have t : (c.opcode == 0x18 || condition c (c.opcode >>> 3)) =
        (Nat.beq c.opcode.toNat 24 || Spec.Regs.condition (abs c) (c.opcode.toNat / 8)) := by
      rw [eq8, condition_shr]; kernel_rfl
    show abs (if _ then _ else _) = _
    rw [t]
    cases (Nat.beq c.opcode.toNat 24 || Spec.Regs.condition (abs c) (c.opcode.toNat / 8)) with
    | true =>
      show abs (idle _) = Spec.Step.jr_taken _ _
      dsimp only [Spec.Step.jr_taken]
      rw [idle_abs]
      have p : (c.pc + signed data).toNat = (c.pc.toNat + Spec.Alu.signed data.toNat) % 65536 := by
        rw [UInt16.toNat_add, signed_nat]
      simp only [abs, p]
    | false => exact finish_abs c
  | _ + 2 =>
    simp only [sb h, Nat.beq]
    exact finish_abs c

theorem wait_abs (c : Cpu) (ph : Phase) :
    abs (wait c ph) = Spec.Step.wait (abs c) (absPhase ph) := by
  show abs { idle c with phase := ph } = { Spec.Regs.idle (abs c) with phase := absPhase ph }
  rw [← idle_abs]; kernel_rfl

theorem stop_abs (c : Cpu) (irq : Irq) :
    abs (stop c irq) = Spec.Step.stop (abs c) irq.pending.toNat := by
  have hs : (abs c).step = c.step.toNat := rfl
  have t0 : (c.step == 0) = Nat.beq c.step.toNat 0 := eq8 _ _
  have tp : (irq.pending &&& 0x1F != 0) = !Nat.beq (Nat.land irq.pending.toNat 31) 0 := by
    rw [ne8, and_nat]; kernel_rfl
  have go : ∀ (x : Cpu) (p : Bool),
      abs (if (!x.joypad_held) = true then wait x .stopped
        else if (!p) = true then wait x .halted else finish x) = Spec.Step.stop_go (abs x) p := by
    intro x p
    dsimp only [Spec.Step.stop_go]
    show _ = (match Bool.not x.joypad_held with | true => _ | false => _)
    cases x.joypad_held <;> cases p <;>
      first
        | exact wait_abs x .stopped
        | exact wait_abs x .halted
        | exact finish_abs x
  unfold stop
  dsimp only [Spec.Step.stop]
  rw [hs, t0, tp]
  cases Nat.beq c.step.toNat 0 with
  | true => exact idle_abs c
  | false =>
    cases h : Nat.beq (Nat.land irq.pending.toNat 31) 0 with
    | false => exact go c true
    | true =>
      refine (go { c with pc := c.pc + 1 } false).trans ?_
      have e : abs { c with pc := c.pc + 1 } =
          { abs c with pc := Spec.Regs.inc16 (abs c).pc } := by
        show _ = { abs c with pc := Spec.Regs.inc16 c.pc.toNat }
        rw [← inc16_eq]; kernel_rfl
      rw [e]; kernel_rfl

theorem row0_low_abs (c : Cpu) (data : UInt8) (irq : Irq) :
    abs (row0_low c data irq) = Spec.Step.row0_low (abs c) data.toNat irq.pending.toNat := by
  have ho : (abs c).opcode = c.opcode.toNat := rfl
  unfold row0_low
  dsimp only [Spec.Step.row0_low]
  rw [ho]
  split
  next h => simp only [nb h, Nat.beq]; exact finish_abs c
  next h => simp only [nb h, Nat.beq]; exact store_sp_abs c data
  next h => simp only [nb h, Nat.beq]; exact stop_abs c irq
  next h0 h8 h16 =>
    rw [nbeq_false h0, nbeq_false h8, nbeq_false h16]
    exact jr_abs c data

theorem load_rr_abs (c : Cpu) (data : UInt8) :
    abs (load_rr c data) = Spec.Step.load_rr (abs c) data.toNat := by
  have ho : (abs c).opcode = c.opcode.toNat := rfl
  unfold load_rr
  dsimp only [Spec.Step.load_rr]
  rw [ho]
  match h : c.step.toNat with
  | 0 =>
    simp only [sb h, Nat.beq]
    exact read_imm_abs c
  | 1 =>
    simp only [sb h, Nat.beq]
    exact read_imm_abs { c with z := data }
  | _ + 2 =>
    simp only [sb h, Nat.beq]
    show abs (finish (set_rr _ (c.opcode >>> 4) (wz _))) = Spec.Regs.finish (Spec.Regs.set_rr _ _ _)
    rw [finish_abs, set_rr_abs, shr4, wz_eq]; kernel_rfl

theorem add_hl_op_abs (c : Cpu) : abs (add_hl c) = Spec.Step.add_hl_op (abs c) := by
  have t : (c.step == 0) = Nat.beq (abs c).step 0 := eq8 _ _
  unfold add_hl
  dsimp only [Spec.Step.add_hl_op]
  rw [t]
  cases Nat.beq (abs c).step 0 with
  | true =>
    show abs (idle (add_hl_alu c (get_rr c (c.opcode >>> 4)))) = _
    rw [idle_abs, add_hl_abs, get_rr_eq, shr4]; kernel_rfl
  | false => exact finish_abs c

private theorem pair_idx (c : Cpu) :
    ((c.opcode >>> 4) &&& 3).toNat = Spec.Step.pair_index (abs c) := by
  rw [and_nat, shr4]; kernel_rfl

theorem load_indirect_abs (c : Cpu) (data : UInt8) :
    abs (load_indirect c data) = Spec.Step.load_indirect (abs c) data.toNat := by
  have t0 : (c.step == 0) = Nat.beq (abs c).step 0 := eq8 _ _
  have tl : (c.opcode &&& 0x08 != 0) = !Nat.beq (Nat.land (abs c).opcode 8) 0 := by
    rw [ne8, and_nat]; kernel_rfl
  have hk : Spec.Step.pair_index (abs c) < 4 := Nat.lt_succ_of_le Nat.and_le_right
  have en : (c.opcode >>> 4) &&& 3 = UInt8.ofNat (Spec.Step.pair_index (abs c)) := by
    rw [← pair_idx c, UInt8.ofNat_toNat]
  unfold load_indirect
  dsimp only [Spec.Step.load_indirect]
  rw [t0, tl, en]
  cases Nat.beq (abs c).step 0 with
  | false => cases Nat.beq (Nat.land (abs c).opcode 8) 0 <;> exact finish_abs _
  | true =>
    dsimp only [Spec.Step.indirect_access, Spec.Step.indirect_moved, Spec.Step.indirect_addr]
    have av : c.a.toNat = (abs c).a := rfl
    have u : ∀ (x : Cpu) (a : UInt16),
        abs { x with idu_addr := some a } = { abs x with idu_addr := some a.toNat } :=
      fun _ _ => rfl
    have g0 := get_rr_eq c 0
    have g1 := get_rr_eq c 1
    have up : abs (set_rr c 2 (hl c + 1)) =
        Spec.Regs.set_rr (abs c) 2 (Spec.Regs.inc16 (Spec.Regs.hl (abs c))) := by
      rw [set_rr_abs, inc16_eq, hl_eq]; kernel_rfl
    have down : abs (set_rr c 2 (hl c - 1)) =
        Spec.Regs.set_rr (abs c) 2 (Spec.Regs.dec16 (Spec.Regs.hl (abs c))) := by
      rw [set_rr_abs, dec16_eq, hl_eq]; kernel_rfl
    generalize Spec.Step.pair_index (abs c) = k at hk ⊢
    match k, hk with
    | 0, _ =>
      cases Nat.beq (Nat.land (abs c).opcode 8) 0 with
      | false =>
        show abs (read c (get_rr c 0)) = Spec.Regs.read (abs c) (Spec.Regs.get_rr (abs c) 0)
        rw [read_abs, g0]; kernel_rfl
      | true =>
        show abs (write c (get_rr c 0) c.a) =
          Spec.Regs.write (abs c) (Spec.Regs.get_rr (abs c) 0) (abs c).a
        rw [write_abs, g0]; kernel_rfl
    | 1, _ =>
      cases Nat.beq (Nat.land (abs c).opcode 8) 0 with
      | false =>
        show abs (read c (get_rr c 1)) = Spec.Regs.read (abs c) (Spec.Regs.get_rr (abs c) 1)
        rw [read_abs, g1]; kernel_rfl
      | true =>
        show abs (write c (get_rr c 1) c.a) =
          Spec.Regs.write (abs c) (Spec.Regs.get_rr (abs c) 1) (abs c).a
        rw [write_abs, g1]; kernel_rfl
    | 2, _ =>
      cases Nat.beq (Nat.land (abs c).opcode 8) 0 with
      | false =>
        show abs { read (set_rr c 2 (hl c + 1)) (hl c) with idu_addr := some (hl c) } =
          { Spec.Regs.read (Spec.Regs.set_rr (abs c) 2 (Spec.Regs.inc16 (Spec.Regs.hl (abs c))))
              (Spec.Regs.hl (abs c)) with idu_addr := some (Spec.Regs.hl (abs c)) }
        rw [u, read_abs, up, hl_eq]
      | true =>
        show abs { write (set_rr c 2 (hl c + 1)) (hl c) c.a with idu_addr := some (hl c) } =
          { Spec.Regs.write (Spec.Regs.set_rr (abs c) 2 (Spec.Regs.inc16 (Spec.Regs.hl (abs c))))
              (Spec.Regs.hl (abs c)) (abs c).a with idu_addr := some (Spec.Regs.hl (abs c)) }
        rw [u, write_abs, up, hl_eq, av]
    | 3, _ =>
      cases Nat.beq (Nat.land (abs c).opcode 8) 0 with
      | false =>
        show abs { read (set_rr c 2 (hl c - 1)) (hl c) with idu_addr := some (hl c) } =
          { Spec.Regs.read (Spec.Regs.set_rr (abs c) 2 (Spec.Regs.dec16 (Spec.Regs.hl (abs c))))
              (Spec.Regs.hl (abs c)) with idu_addr := some (Spec.Regs.hl (abs c)) }
        rw [u, read_abs, down, hl_eq]
      | true =>
        show abs { write (set_rr c 2 (hl c - 1)) (hl c) c.a with idu_addr := some (hl c) } =
          { Spec.Regs.write (Spec.Regs.set_rr (abs c) 2 (Spec.Regs.dec16 (Spec.Regs.hl (abs c))))
              (Spec.Regs.hl (abs c)) (abs c).a with idu_addr := some (Spec.Regs.hl (abs c)) }
        rw [u, write_abs, down, hl_eq, av]

theorem inc_rr_abs (c : Cpu) : abs (inc_rr c) = Spec.Step.inc_rr (abs c) := by
  have t0 : (c.step == 0) = Nat.beq (abs c).step 0 := eq8 _ _
  have td : (c.opcode &&& 0x08 == 0) = Nat.beq (Nat.land (abs c).opcode 8) 0 := by
    rw [eq8, and_nat]; kernel_rfl
  unfold inc_rr
  dsimp only [Spec.Step.inc_rr, Spec.Step.inc_rr_value]
  rw [t0]
  cases Nat.beq (abs c).step 0 with
  | false => exact finish_abs c
  | true =>
    have hi := pair_idx c
    have g := get_rr_eq c ((c.opcode >>> 4) &&& 3)
    rw [hi] at g
    have u : ∀ (x : Cpu) (a : UInt16),
        abs { x with idu_addr := some a } = { abs x with idu_addr := some a.toNat } :=
      fun _ _ => rfl
    have e : (if (c.opcode &&& 0x08 == 0) = true then get_rr c ((c.opcode >>> 4) &&& 3) + 1
          else get_rr c ((c.opcode >>> 4) &&& 3) - 1).toNat =
        Spec.Step.inc_rr_value (abs c) := by
      rw [td]
      unfold Spec.Step.inc_rr_value
      dsimp only
      cases Nat.beq (Nat.land (abs c).opcode 8) 0 with
      | true =>
        simp only [↓reduceIte]
        rw [inc16_eq, g]

      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [dec16_eq, g]

    show abs { idle (set_rr c ((c.opcode >>> 4) &&& 3)
          (if (c.opcode &&& 0x08 == 0) = true then get_rr c ((c.opcode >>> 4) &&& 3) + 1
            else get_rr c ((c.opcode >>> 4) &&& 3) - 1)) with
          idu_addr := some (get_rr c ((c.opcode >>> 4) &&& 3)) } =
      { Spec.Regs.idle (Spec.Regs.set_rr (abs c) (Spec.Step.pair_index (abs c))
          (Spec.Step.inc_rr_value (abs c))) with
        idu_addr := some (Spec.Regs.get_rr (abs c) (Spec.Step.pair_index (abs c))) }
    rw [u, idle_abs, set_rr_abs, e, hi, g]

theorem step_value_abs (c : Cpu) (v : UInt8) (down : Bool) :
    abs (step_value c v down).1 = Spec.Step.step_st (abs c) v.toNat down ∧
    (step_value c v down).2.toNat = Spec.Step.step_res v.toNat down := by
  cases down
  · exact ⟨inc_abs c v, (inc_eq c v).1⟩
  · exact ⟨dec_abs c v, (dec_eq c v).1⟩

private theorem reg_idx (c : Cpu) :
    ((c.opcode >>> 3) &&& 7).toNat = Spec.Step.reg_index (abs c) := by
  rw [and_nat, shr3]; kernel_rfl

theorem inc_dec_abs (c : Cpu) (data : UInt8) (down : Bool) :
    abs (inc_dec c data down) = Spec.Step.inc_dec (abs c) data.toNat down := by
  have hn := reg_idx c
  have t6 : ((c.opcode >>> 3) &&& 7 != 6) = !Nat.beq (Spec.Step.reg_index (abs c)) 6 := by
    rw [ne8, hn]; kernel_rfl
  unfold inc_dec
  dsimp only [Spec.Step.inc_dec]
  rw [t6]
  cases Nat.beq (Spec.Step.reg_index (abs c)) 6 with
  | false =>
    show abs (finish (set_r _ _ _)) = Spec.Regs.finish (Spec.Regs.set_r _ _ _)
    have a := step_value_abs c (get_r c ((c.opcode >>> 3) &&& 7)) down
    rw [finish_abs, set_r_abs, a.1, a.2, get_r_eq, hn]
  | true =>
    show abs (match c.step.toNat with | 0 => _ | 1 => _ | _ => _) = _
    match h : c.step.toNat with
    | 0 =>
      simp only [sb h, Nat.beq]
      show abs (read c (hl c)) = Spec.Regs.read (abs c) (Spec.Regs.hl (abs c))
      rw [read_abs, hl_eq]
    | 1 =>
      simp only [sb h, Nat.beq]
      have a := step_value_abs c data down
      show abs (write _ (hl c) _) = Spec.Regs.write _ (Spec.Regs.hl (abs c)) _
      rw [write_abs, a.1, a.2, hl_eq]
    | _ + 2 =>
      simp only [sb h, Nat.beq]
      exact finish_abs c

theorem load_imm_abs (c : Cpu) (data : UInt8) :
    abs (load_imm c data) = Spec.Step.load_imm (abs c) data.toNat := by
  have hn := reg_idx c
  have t6 : ((c.opcode >>> 3) &&& 7 == 6) = Nat.beq (Spec.Step.reg_index (abs c)) 6 := by
    rw [eq8, hn]; kernel_rfl
  unfold load_imm
  dsimp only [Spec.Step.load_imm]
  match h : c.step.toNat with
  | 0 =>
    simp only [sb h, Nat.beq]
    exact read_imm_abs c
  | 1 =>
    simp only [sb h, Nat.beq]
    show abs (if _ then _ else _) = _
    rw [t6]
    cases Nat.beq (Spec.Step.reg_index (abs c)) 6 with
    | true =>
      show abs (write c (hl c) data) = Spec.Regs.write (abs c) (Spec.Regs.hl (abs c)) data.toNat
      rw [write_abs, hl_eq]
    | false =>
      show abs (finish (set_r c _ data)) = Spec.Regs.finish (Spec.Regs.set_r (abs c) _ _)
      rw [finish_abs, set_r_abs, hn]
  | _ + 2 =>
    simp only [sb h, Nat.beq]
    exact finish_abs c

theorem accumulator_abs (c : Cpu) : abs (accumulator c) = Spec.Step.accumulator (abs c) := by
  have hn := reg_idx c
  have hk : Spec.Step.reg_index (abs c) < 8 := Nat.lt_succ_of_le Nat.and_le_right
  unfold accumulator
  dsimp only [Spec.Step.accumulator, Spec.Step.accumulator_st, Spec.Step.rotate_a]
  show abs (finish _) = Spec.Regs.finish _
  rw [finish_abs]
  apply congrArg Spec.Regs.finish
  have sh := shift_abs c ((c.opcode >>> 3) &&& 7) c.a
  rw [hn] at sh ⊢
  have f5 : (c.f ||| (FLAG_N ||| FLAG_H)).toNat = Nat.lor c.f.toNat 96 := by
    rw [UInt8.toNat_or]; kernel_rfl
  have f6 : ((c.f &&& FLAG_Z) ||| FLAG_C).toNat = Nat.lor (Nat.land c.f.toNat 128) 16 := by
    rw [UInt8.toNat_or, and_nat]; kernel_rfl
  have f7 : ((c.f &&& (FLAG_Z ||| FLAG_C)) ^^^ FLAG_C).toNat =
      Nat.xor (Nat.land c.f.toNat 144) 16 := by
    rw [UInt8.toNat_xor, and_nat]; kernel_rfl
  have a5 : (~~~c.a).toNat = 255 - c.a.toNat := by rw [notNat]
  have rot : abs { (shift c ((c.opcode >>> 3) &&& 7) c.a).1 with
        a := (shift c ((c.opcode >>> 3) &&& 7) c.a).2,
        f := (shift c ((c.opcode >>> 3) &&& 7) c.a).1.f &&& ~~~FLAG_Z } =
      { Spec.Step.shift_st (abs c) (Spec.Step.reg_index (abs c)) c.a.toNat with
        a := Spec.Step.shift_res (abs c) (Spec.Step.reg_index (abs c)) c.a.toNat,
        f := Nat.land
          (Spec.Step.shift_st (abs c) (Spec.Step.reg_index (abs c)) c.a.toNat).f 127 } := by
    rw [← sh.1, ← sh.2]
    have m : ((shift c ((c.opcode >>> 3) &&& 7) c.a).1.f &&& ~~~FLAG_Z).toNat =
        Nat.land (shift c ((c.opcode >>> 3) &&& 7) c.a).1.f.toNat 127 := by
      rw [and_nat]; kernel_rfl
    show _ = { abs (shift c ((c.opcode >>> 3) &&& 7) c.a).1 with
      a := (shift c ((c.opcode >>> 3) &&& 7) c.a).2.toNat,
      f := Nat.land (shift c ((c.opcode >>> 3) &&& 7) c.a).1.f.toNat 127 }
    rw [← m]; kernel_rfl
  have av : (abs c).a = c.a.toNat := rfl
  have fv : (abs c).f = c.f.toNat := rfl
  rw [av, fv]
  generalize hr : Spec.Step.reg_index (abs c) = k at hk hn rot ⊢
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ => exact rot
  | 4, _ => exact daa_abs c
  | 5, _ =>
    show _ = { abs c with a := 255 - c.a.toNat, f := Nat.lor c.f.toNat 96 }
    rw [← a5, ← f5]; kernel_rfl
  | 6, _ =>
    show _ = { abs c with f := Nat.lor (Nat.land c.f.toNat 128) 16 }
    rw [← f6]; kernel_rfl
  | 7, _ =>
    show _ = { abs c with f := Nat.xor (Nat.land c.f.toNat 144) 16 }
    rw [← f7]; kernel_rfl

theorem exec_low_abs (c : Cpu) (data : UInt8) (irq : Irq) :
    abs (exec_low c data irq) = Spec.Step.exec_low (abs c) data.toNat irq.pending.toNat := by
  have h7 : (c.opcode &&& 7).toNat = Nat.land (abs c).opcode 7 := by rw [and_nat]; kernel_rfl
  have hk : Nat.land (abs c).opcode 7 < 8 := Nat.lt_succ_of_le Nat.and_le_right
  have t8 : (c.opcode &&& 0x08 == 0) = Nat.beq (Nat.land (abs c).opcode 8) 0 := by
    rw [eq8, and_nat]; kernel_rfl
  unfold exec_low
  dsimp only [Spec.Step.exec_low]
  rw [h7]
  generalize Nat.land (abs c).opcode 7 = k at hk ⊢
  match k, hk with
  | 0, _ => exact row0_low_abs c data irq
  | 1, _ =>
    show abs (if _ then _ else _) = _
    rw [t8]
    cases Nat.beq (Nat.land (abs c).opcode 8) 0 with
    | true => exact load_rr_abs c data
    | false => exact add_hl_op_abs c
  | 2, _ => exact load_indirect_abs c data
  | 3, _ => exact inc_rr_abs c
  | 4, _ => exact inc_dec_abs c data false
  | 5, _ => exact inc_dec_abs c data true
  | 6, _ => exact load_imm_abs c data
  | 7, _ => exact accumulator_abs c

end Ratboy.Cpu

namespace Ratboy.Cpu

open RatboyModel
open RatboyModel.Prelude
open RatboyModel.Spec

private theorem setw (c : Cpu) (x : UInt8) (a : UInt16) :
    abs { c with idu_addr := some a } = { abs c with idu_addr := some a.toNat } := rfl

theorem hi_page (x : UInt8) : (0xFF00 ||| x.toUInt16).toNat = Nat.lor 65280 x.toNat := by
  rw [UInt16.toNat_or, UInt8.toNat_toUInt16]; rfl

/-! ## exec_ctl.rt -/

theorem jumped_abs (c : Cpu) (data : UInt8) :
    abs { c with w := data, pc := wz { c with w := data } } =
      Spec.Step.jumped (abs c) data.toNat := by
  have h : (wz { c with w := data }).toNat = Spec.Alu.pair data.toNat c.z.toNat :=
    pair_eq data c.z
  dsimp only [Spec.Step.jumped]
  simp only [abs, h]

theorem ret_cond_abs (c : Cpu) (data : UInt8) :
    abs (ret_cond c data) = Spec.Step.ret_cond (abs c) data.toNat := by
  unfold ret_cond
  dsimp only [Spec.Step.ret_cond]
  match h : c.step.toNat with
  | 0 => simp only [sb h, Nat.beq]; exact idle_abs c
  | 1 =>
    simp only [sb h, Nat.beq]
    have t : condition c (c.opcode >>> 3) =
        Spec.Regs.condition (abs c) ((abs c).opcode / 8) := condition_shr c
    show abs (if _ then _ else _) = _
    rw [t]
    cases Spec.Regs.condition (abs c) ((abs c).opcode / 8) with
    | true => exact pop_abs c
    | false => exact finish_abs c
  | 2 => simp only [sb h, Nat.beq]; exact pop_abs { c with z := data }
  | 3 =>
    simp only [sb h, Nat.beq]
    show abs (idle _) = Spec.Regs.idle (Spec.Step.jumped _ _)
    rw [idle_abs, jumped_abs]
  | _ + 4 => simp only [sb h, Nat.beq]; exact finish_abs c

theorem high_imm_abs (c : Cpu) (data : UInt8) (load : Bool) :
    abs (high_imm c data load) = Spec.Step.high_imm (abs c) data.toNat load := by
  unfold high_imm
  dsimp only [Spec.Step.high_imm]
  match h : c.step.toNat with
  | 0 => simp only [sb h, Nat.beq]; exact read_imm_abs c
  | 1 =>
    simp only [sb h, Nat.beq]
    cases load with
    | true =>
      show abs (read c _) = Spec.Regs.read (abs c) (Nat.lor 65280 data.toNat)
      rw [read_abs, hi_page]
    | false =>
      show abs (write c _ c.a) = Spec.Regs.write (abs c) (Nat.lor 65280 data.toNat) (abs c).a
      rw [write_abs, hi_page]; rfl
  | _ + 2 =>
    simp only [sb h, Nat.beq]
    cases load
    · exact finish_abs c
    · exact finish_abs { c with a := data }

theorem add_sp_abs (c : Cpu) (data : UInt8) :
    abs (add_sp c data) = Spec.Step.add_sp (abs c) data.toNat := by
  unfold add_sp
  dsimp only [Spec.Step.add_sp]
  match h : c.step.toNat with
  | 0 => simp only [sb h, Nat.beq]; exact read_imm_abs c
  | 1 => simp only [sb h, Nat.beq]; exact idle_abs { c with z := data }
  | 2 =>
    simp only [sb h, Nat.beq]
    show abs (idle { (sp_offset c c.z).1 with sp := (sp_offset c c.z).2 }) =
      Spec.Regs.idle { Spec.Step.sp_offset_st (abs c) (abs c).z with
        sp := Spec.Alu.sp_offset_value (abs c).sp (abs c).z }
    have u : ∀ (x : Cpu) (a : UInt16), abs { x with sp := a } = { abs x with sp := a.toNat } :=
      fun _ _ => rfl
    rw [idle_abs, u, sp_offset_abs, (sp_offset_eq c c.z).1]
    rfl
  | _ + 3 => simp only [sb h, Nat.beq]; exact finish_abs c

theorem load_hl_sp_abs (c : Cpu) (data : UInt8) :
    abs (load_hl_sp c data) = Spec.Step.load_hl_sp (abs c) data.toNat := by
  unfold load_hl_sp
  dsimp only [Spec.Step.load_hl_sp]
  match h : c.step.toNat with
  | 0 => simp only [sb h, Nat.beq]; exact read_imm_abs c
  | 1 =>
    simp only [sb h, Nat.beq]
    show abs (idle (set_rr (sp_offset c data).1 2 (sp_offset c data).2)) =
      Spec.Regs.idle (Spec.Regs.set_rr (Spec.Step.sp_offset_st (abs c) data.toNat) 2
        (Spec.Alu.sp_offset_value (abs c).sp data.toNat))
    rw [idle_abs, set_rr_abs, sp_offset_abs, (sp_offset_eq c data).1]
    rfl
  | _ + 2 => simp only [sb h, Nat.beq]; exact finish_abs c

theorem row0_abs (c : Cpu) (data : UInt8) :
    abs (row0 c data) = Spec.Step.row0 (abs c) data.toNat := by
  have ho : (abs c).opcode = c.opcode.toNat := rfl
  unfold row0
  dsimp only [Spec.Step.row0]
  rw [ho]
  split
  next h => simp only [nb h, Nat.beq]; exact high_imm_abs c data false
  next h => simp only [nb h, Nat.beq]; exact high_imm_abs c data true
  next h => simp only [nb h, Nat.beq]; exact add_sp_abs c data
  next h => simp only [nb h, Nat.beq]; exact load_hl_sp_abs c data
  next h1 h2 h3 h4 =>
    rw [nbeq_false h1, nbeq_false h2, nbeq_false h3, nbeq_false h4]
    exact ret_cond_abs c data

theorem ret_abs (c : Cpu) (data : UInt8) (enable : Bool) :
    abs (ret c data enable) = Spec.Step.ret (abs c) data.toNat enable := by
  unfold ret
  dsimp only [Spec.Step.ret]
  match h : c.step.toNat with
  | 0 => simp only [sb h, Nat.beq]; exact pop_abs c
  | 1 => simp only [sb h, Nat.beq]; exact pop_abs { c with z := data }
  | 2 =>
    simp only [sb h, Nat.beq]
    show abs (idle _) = Spec.Regs.idle (Spec.Step.jumped _ _)
    rw [idle_abs, jumped_abs]
  | _ + 3 =>
    simp only [sb h, Nat.beq]
    cases enable
    · exact finish_abs c
    · exact finish_abs { c with ime := true, ime_scheduled := false }

theorem pop_rr_abs (c : Cpu) (data : UInt8) :
    abs (pop_rr c data) = Spec.Step.pop_rr (abs c) data.toNat := by
  unfold pop_rr
  dsimp only [Spec.Step.pop_rr]
  match h : c.step.toNat with
  | 0 => simp only [sb h, Nat.beq]; exact pop_abs c
  | 1 => simp only [sb h, Nat.beq]; exact pop_abs { c with z := data }
  | _ + 2 =>
    simp only [sb h, Nat.beq]
    have hn : (UInt8.land (UInt8.shiftRight c.opcode 4) 3).toNat =
        Nat.land ((abs c).opcode / 16) 3 := by
      show ((c.opcode >>> 4) &&& 3).toNat = _
      rw [and_nat, shr4]; rfl
    have t : (UInt8.land (UInt8.shiftRight c.opcode 4) 3 == 3) =
        Nat.beq (Nat.land ((abs c).opcode / 16) 3) 3 := by rw [eq8, hn]; rfl
    show abs (if (_ == 3) = true then _ else _) = Spec.Regs.finish (Spec.Step.popped _ _)
    dsimp only [Spec.Step.popped]
    rw [t]
    cases Nat.beq (Nat.land ((abs c).opcode / 16) 3) 3 with
    | true =>
      have f : (c.z &&& 0xF0).toNat = Nat.land c.z.toNat 240 := by rw [and_nat]; rfl
      show abs (finish { c with w := data, a := data, f := c.z &&& 0xF0 }) =
        Spec.Regs.finish { abs c with
          w := data.toNat, a := data.toNat, f := Nat.land (abs c).z 240 }
      rw [finish_abs]
      apply congrArg Spec.Regs.finish
      show _ = { abs c with w := data.toNat, a := data.toNat, f := Nat.land c.z.toNat 240 }
      rw [← f]; rfl
    | false =>
      show abs (finish (set_rr { c with w := data } _ (wz { c with w := data }))) =
        Spec.Regs.finish (Spec.Regs.set_rr { abs c with w := data.toNat }
          (Nat.land ((abs c).opcode / 16) 3) (Spec.Alu.pair data.toNat (abs c).z))
      have w : (wz { c with w := data }).toNat = Spec.Alu.pair data.toNat c.z.toNat :=
        pair_eq data c.z
      rw [finish_abs, set_rr_abs, hn, w]
      rfl

theorem load_sp_hl_abs (c : Cpu) :
    abs (if c.step == 0 then
        let x := idle { c with sp := hl c }
        { x with idu_addr := some x.sp }
      else finish c) = Spec.Step.load_sp_hl (abs c) := by
  have t : (c.step == 0) = Nat.beq (abs c).step 0 := eq8 _ _
  dsimp only [Spec.Step.load_sp_hl]
  rw [t]
  cases Nat.beq (abs c).step 0 with
  | false => exact finish_abs c
  | true =>
    have u : ∀ (x : Cpu) (a : UInt16), abs { x with sp := a } = { abs x with sp := a.toNat } :=
      fun _ _ => rfl
    have v : ∀ (x : Cpu) (a : UInt16),
        abs { x with idu_addr := some a } = { abs x with idu_addr := some a.toNat } :=
      fun _ _ => rfl
    show abs { idle { c with sp := hl c } with idu_addr := some (hl c) } =
      { Spec.Regs.idle { abs c with sp := Spec.Regs.hl (abs c) } with
        idu_addr := some (Spec.Regs.hl (abs c)) }
    rw [v, idle_abs, u, hl_eq]

theorem row1_abs (c : Cpu) (data : UInt8) :
    abs (row1 c data) = Spec.Step.row1 (abs c) data.toNat := by
  have ho : (abs c).opcode = c.opcode.toNat := rfl
  unfold row1
  dsimp only [Spec.Step.row1]
  rw [ho]
  split
  next h => simp only [nb h, Nat.beq]; exact ret_abs c data false
  next h => simp only [nb h, Nat.beq]; exact ret_abs c data true
  next h =>
    simp only [nb h, Nat.beq]
    refine (finish_abs _).trans ?_
    have u : abs { c with pc := hl c } = { abs c with pc := (hl c).toNat } := rfl
    rw [u, hl_eq]
    kernel_rfl
  next h => simp only [nb h, Nat.beq]; exact load_sp_hl_abs c
  next h1 h2 h3 h4 =>
    rw [nbeq_false h1, nbeq_false h2, nbeq_false h3, nbeq_false h4]
    exact pop_rr_abs c data

theorem high_c_abs (c : Cpu) (data : UInt8) (load : Bool) :
    abs (high_c c data load) = Spec.Step.high_c (abs c) data.toNat load := by
  have t : (c.step == 0) = Nat.beq (abs c).step 0 := eq8 _ _
  unfold high_c
  dsimp only [Spec.Step.high_c]
  rw [t]
  cases Nat.beq (abs c).step 0 with
  | true =>
    cases load with
    | true =>
      show abs (read c _) = Spec.Regs.read (abs c) (Nat.lor 65280 c.c.toNat)
      rw [read_abs, hi_page]
    | false =>
      show abs (write c _ c.a) = Spec.Regs.write (abs c) (Nat.lor 65280 c.c.toNat) (abs c).a
      rw [write_abs, hi_page]; rfl
  | false =>
    cases load
    · exact finish_abs c
    · exact finish_abs { c with a := data }

theorem absolute_abs (c : Cpu) (data : UInt8) (load : Bool) :
    abs (absolute c data load) = Spec.Step.absolute (abs c) data.toNat load := by
  unfold absolute
  dsimp only [Spec.Step.absolute]
  match h : c.step.toNat with
  | 0 => simp only [sb h, Nat.beq]; exact read_imm_abs c
  | 1 => simp only [sb h, Nat.beq]; exact read_imm_abs { c with z := data }
  | 2 =>
    simp only [sb h, Nat.beq]
    have w : (wz { c with w := data }).toNat = Spec.Alu.pair data.toNat c.z.toNat :=
      pair_eq data c.z
    dsimp only [Spec.Step.absolute_access]
    cases load with
    | true =>
      show abs (read { c with w := data } (wz { c with w := data })) =
        Spec.Regs.read { abs c with w := data.toNat } (Spec.Alu.pair data.toNat (abs c).z)
      rw [read_abs, w]; rfl
    | false =>
      show abs (write { c with w := data } (wz { c with w := data }) c.a) =
        Spec.Regs.write { abs c with w := data.toNat } (Spec.Alu.pair data.toNat (abs c).z) (abs c).a
      rw [write_abs, w]; rfl
  | _ + 3 =>
    simp only [sb h, Nat.beq]
    cases load
    · exact finish_abs c
    · exact finish_abs { c with a := data }

theorem jump_abs (c : Cpu) (data : UInt8) (taken : Bool) :
    abs (jump c data taken) = Spec.Step.jump (abs c) data.toNat taken := by
  unfold jump
  dsimp only [Spec.Step.jump]
  match h : c.step.toNat with
  | 0 => simp only [sb h, Nat.beq]; exact read_imm_abs c
  | 1 => simp only [sb h, Nat.beq]; exact read_imm_abs { c with z := data }
  | 2 =>
    simp only [sb h, Nat.beq]
    cases taken with
    | true =>
      show abs (idle _) = Spec.Regs.idle (Spec.Step.jumped _ _)
      rw [idle_abs, jumped_abs]
    | false => exact finish_abs { c with w := data }
  | _ + 3 => simp only [sb h, Nat.beq]; exact finish_abs c

theorem row2_abs (c : Cpu) (data : UInt8) :
    abs (row2 c data) = Spec.Step.row2 (abs c) data.toNat := by
  have ho : (abs c).opcode = c.opcode.toNat := rfl
  unfold row2
  dsimp only [Spec.Step.row2]
  rw [ho]
  split
  next h => simp only [nb h, Nat.beq]; exact high_c_abs c data false
  next h => simp only [nb h, Nat.beq]; exact high_c_abs c data true
  next h => simp only [nb h, Nat.beq]; exact absolute_abs c data false
  next h => simp only [nb h, Nat.beq]; exact absolute_abs c data true
  next h1 h2 h3 h4 =>
    rw [nbeq_false h1, nbeq_false h2, nbeq_false h3, nbeq_false h4]
    have t : condition c (c.opcode >>> 3) =
        Spec.Regs.condition (abs c) (c.opcode.toNat / 8) := condition_shr c
    show abs (jump c data _) = Spec.Step.jump _ _ (Spec.Regs.condition _ _)
    rw [t]
    exact jump_abs c data _

theorem lock_abs (c : Cpu) : abs (lock c) = Spec.Step.lock (abs c) := by
  show abs { idle c with phase := .locked } = { Spec.Regs.idle (abs c) with phase := .PLocked }
  rw [← idle_abs]; rfl

theorem row3_abs (c : Cpu) (data : UInt8) :
    abs (row3 c data) = Spec.Step.row3 (abs c) data.toNat := by
  have ho : (abs c).opcode = c.opcode.toNat := rfl
  unfold row3
  dsimp only [Spec.Step.row3]
  rw [ho]
  split
  next h => simp only [nb h, Nat.beq]; exact jump_abs c data true
  next h => simp only [nb h, Nat.beq]; exact exec_cb_abs c data
  next h => simp only [nb h, Nat.beq]; exact (finish_abs _).trans (by kernel_rfl)
  next h =>
    simp only [nb h, Nat.beq]
    refine (finish_abs _).trans (congrArg Spec.Regs.finish ?_)
    have key : ∀ b : Bool, abs { c with ime_scheduled := !b || c.ime_scheduled } =
        (match b with
          | true => abs c
          | false => { abs c with ime_scheduled := true }) := by
      intro b
      cases b <;> rfl
    exact key c.ime
  next h1 h2 h3 h4 =>
    rw [nbeq_false h1, nbeq_false h2, nbeq_false h3, nbeq_false h4]
    exact lock_abs c

theorem call_abs (c : Cpu) (data : UInt8) (taken : Bool) :
    abs (call c data taken) = Spec.Step.call (abs c) data.toNat taken := by
  unfold call
  dsimp only [Spec.Step.call]
  have v : ∀ (x : Cpu) (a : UInt16),
      abs { x with idu_addr := some a } = { abs x with idu_addr := some a.toNat } :=
    fun _ _ => rfl
  have u : ∀ (x : Cpu) (a : UInt16), abs { x with pc := a } = { abs x with pc := a.toNat } :=
    fun _ _ => rfl
  match h : c.step.toNat with
  | 0 => simp only [sb h, Nat.beq]; exact read_imm_abs c
  | 1 => simp only [sb h, Nat.beq]; exact read_imm_abs { c with z := data }
  | 2 =>
    simp only [sb h, Nat.beq]
    cases taken with
    | true =>
      show abs { idle { c with w := data } with idu_addr := some c.sp } =
        { Spec.Regs.idle { abs c with w := data.toNat } with idu_addr := some (abs c).sp }
      rw [v, idle_abs]; rfl
    | false => exact finish_abs { c with w := data }
  | 3 =>
    simp only [sb h, Nat.beq]
    show abs (push c (hi8 c.pc)) = Spec.Regs.push (abs c) (Spec.Regs.hi8 (abs c).pc)
    rw [push_abs, hi8_eq]; rfl
  | 4 =>
    simp only [sb h, Nat.beq]
    show abs { push c (lo8 c.pc) with pc := wz (push c (lo8 c.pc)) } =
      { Spec.Regs.push (abs c) (Spec.Regs.lo8 (abs c).pc) with pc := Spec.Regs.wz (abs c) }
    have w : wz (push c (lo8 c.pc)) = wz c := rfl
    rw [u, push_abs, lo8_eq, w, wz_eq]; rfl
  | _ + 5 => simp only [sb h, Nat.beq]; exact finish_abs c

theorem call_cond_abs (c : Cpu) (data : UInt8) :
    abs (call_cond c data) = Spec.Step.call_cond (abs c) data.toNat := by
  unfold call_cond
  dsimp only [Spec.Step.call_cond]
  have e : (c.opcode >= 0xE0) ↔ Nat.ble 224 (abs c).opcode = true := by
    show (0xE0 : UInt8) ≤ c.opcode ↔ _
    rw [UInt8.le_iff_toNat_le, Nat.ble_eq]; rfl
  simp only [e]
  cases Nat.ble 224 (abs c).opcode with
  | true => exact lock_abs c
  | false =>
    have t : condition c (c.opcode >>> 3) =
        Spec.Regs.condition (abs c) ((abs c).opcode / 8) := condition_shr c
    show abs (call c data _) = Spec.Step.call _ _ (Spec.Regs.condition _ _)
    rw [t]
    exact call_abs c data _

theorem push_rr_abs (c : Cpu) : abs (push_rr c) = Spec.Step.push_rr (abs c) := by
  have hn : ((c.opcode >>> 4) &&& 3).toNat = Nat.land ((abs c).opcode / 16) 3 := by
    rw [and_nat, shr4]; rfl
  have t : ((c.opcode >>> 4) &&& 3 == 3) = Nat.beq (Nat.land ((abs c).opcode / 16) 3) 3 := by
    rw [eq8, hn]; rfl
  have val : (if ((c.opcode >>> 4) &&& 3 == 3) = true then pair c.a c.f
        else get_rr c ((c.opcode >>> 4) &&& 3)).toNat = Spec.Step.push_value (abs c) := by
    rw [t]
    dsimp only [Spec.Step.push_value]
    cases Nat.beq (Nat.land ((abs c).opcode / 16) 3) 3 with
    | true =>
      simp only [↓reduceIte]
      exact pair_eq c.a c.f
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [get_rr_eq, hn]
  have v : ∀ (x : Cpu) (a : UInt16),
      abs { x with idu_addr := some a } = { abs x with idu_addr := some a.toNat } :=
    fun _ _ => rfl
  unfold push_rr
  dsimp only [Spec.Step.push_rr]
  match h : c.step.toNat with
  | 0 =>
    simp only [sb h, Nat.beq]
    show abs { idle c with idu_addr := some c.sp } =
      { Spec.Regs.idle (abs c) with idu_addr := some (abs c).sp }
    rw [v, idle_abs]; rfl
  | 1 =>
    simp only [sb h, Nat.beq]
    show abs (push c (hi8 _)) = Spec.Regs.push (abs c) (Spec.Regs.hi8 (Spec.Step.push_value (abs c)))
    rw [push_abs, hi8_eq, val]
  | 2 =>
    simp only [sb h, Nat.beq]
    show abs (push c (lo8 _)) = Spec.Regs.push (abs c) (Spec.Regs.lo8 (Spec.Step.push_value (abs c)))
    rw [push_abs, lo8_eq, val]
  | _ + 3 => simp only [sb h, Nat.beq]; exact finish_abs c

theorem row5_abs (c : Cpu) (data : UInt8) :
    abs (row5 c data) = Spec.Step.row5 (abs c) data.toNat := by
  have t8 : (c.opcode &&& 0x08 == 0) = Nat.beq (Nat.land (abs c).opcode 8) 0 := by
    rw [eq8, and_nat]; rfl
  have tc : (c.opcode == 0xCD) = Nat.beq (abs c).opcode 205 := eq8 _ _
  unfold row5
  dsimp only [Spec.Step.row5]
  rw [t8, tc]
  cases Nat.beq (Nat.land (abs c).opcode 8) 0 with
  | true => exact push_rr_abs c
  | false =>
    cases Nat.beq (abs c).opcode 205 with
    | true => exact call_abs c data true
    | false => exact lock_abs c

theorem alu_imm_abs (c : Cpu) (data : UInt8) :
    abs (alu_imm c data) = Spec.Step.alu_imm (abs c) data.toNat := by
  have t : (c.step == 0) = Nat.beq (abs c).step 0 := eq8 _ _
  unfold alu_imm
  dsimp only [Spec.Step.alu_imm]
  rw [t]
  cases Nat.beq (abs c).step 0 with
  | true => exact read_imm_abs c
  | false =>
    show abs (finish (arith c _ data)) =
      Spec.Regs.finish (Spec.Step.arith (abs c) ((abs c).opcode / 8) data.toNat)
    rw [finish_abs, arith_abs, shr3]; rfl

theorem rst_abs (c : Cpu) : abs (rst c) = Spec.Step.rst (abs c) := by
  have v : ∀ (x : Cpu) (a : UInt16),
      abs { x with idu_addr := some a } = { abs x with idu_addr := some a.toNat } :=
    fun _ _ => rfl
  have u : ∀ (x : Cpu) (a : UInt16), abs { x with pc := a } = { abs x with pc := a.toNat } :=
    fun _ _ => rfl
  unfold rst
  dsimp only [Spec.Step.rst]
  match h : c.step.toNat with
  | 0 =>
    simp only [sb h, Nat.beq]
    show abs { idle c with idu_addr := some c.sp } =
      { Spec.Regs.idle (abs c) with idu_addr := some (abs c).sp }
    rw [v, idle_abs]; rfl
  | 1 =>
    simp only [sb h, Nat.beq]
    show abs (push c (hi8 c.pc)) = Spec.Regs.push (abs c) (Spec.Regs.hi8 (abs c).pc)
    rw [push_abs, hi8_eq]; rfl
  | 2 =>
    simp only [sb h, Nat.beq]
    show abs { push c (lo8 c.pc) with pc := (c.opcode &&& 0x38).toUInt16 } =
      { Spec.Regs.push (abs c) (Spec.Regs.lo8 (abs c).pc) with pc := Nat.land (abs c).opcode 56 }
    have p : ((c.opcode &&& 0x38).toUInt16).toNat = Nat.land c.opcode.toNat 56 := by
      rw [UInt8.toNat_toUInt16, and_nat]; rfl
    rw [u, push_abs, lo8_eq, p]; rfl
  | _ + 3 => simp only [sb h, Nat.beq]; exact finish_abs c

theorem exec_ctl_abs (c : Cpu) (data : UInt8) :
    abs (exec_ctl c data) = Spec.Step.exec_ctl (abs c) data.toNat := by
  have h7 : (c.opcode &&& 7).toNat = Nat.land (abs c).opcode 7 := by rw [and_nat]; rfl
  have hk : Nat.land (abs c).opcode 7 < 8 := Nat.lt_succ_of_le Nat.and_le_right
  unfold exec_ctl
  dsimp only [Spec.Step.exec_ctl]
  rw [h7]
  generalize Nat.land (abs c).opcode 7 = k at hk ⊢
  match k, hk with
  | 0, _ => exact row0_abs c data
  | 1, _ => exact row1_abs c data
  | 2, _ => exact row2_abs c data
  | 3, _ => exact row3_abs c data
  | 4, _ => exact call_cond_abs c data
  | 5, _ => exact row5_abs c data
  | 6, _ => exact alu_imm_abs c data
  | 7, _ => exact rst_abs c

/-! ## interrupt.rt, exec_alu.rt, lib.rt -/

theorem int_begin_abs (c : Cpu) : abs (int_begin c) = Spec.Step.int_begin (abs c) := by
  have key : ∀ x : Cpu,
      abs { idle { x with ime := false, ime_scheduled := false, phase := .interrupt, step := 0 } with
          idu_addr := some x.sp } =
        { Spec.Regs.idle { abs x with
            ime := false, ime_scheduled := false, phase := .PInterrupt, step := 0 } with
          idu_addr := some (abs x).sp } := by
    intro x
    have v : ∀ (y : Cpu) (a : UInt16),
        abs { y with idu_addr := some a } = { abs y with idu_addr := some a.toNat } :=
      fun _ _ => rfl
    rw [v, idle_abs]; rfl
  dsimp only [Spec.Step.int_begin, Spec.Step.unbug]
  unfold int_begin
  cases h : c.halt_bug with
  | false =>
    have hb : (abs c).halt_bug = false := h
    rw [hb]
    exact key c
  | true =>
    have hb : (abs c).halt_bug = true := h
    rw [hb]
    have e : abs { c with halt_bug := false, pc := c.pc - 1 } =
        { abs c with halt_bug := false, pc := Spec.Regs.dec16 (abs c).pc } := by
      show _ = { abs c with halt_bug := false, pc := Spec.Regs.dec16 c.pc.toNat }
      rw [← dec16_eq]; rfl
    show abs { idle _ with idu_addr := some c.sp } = _
    refine (key { c with halt_bug := false, pc := c.pc - 1 }).trans ?_
    rw [e]

/-- The lowest set bit of the five lines, as the model's search finds it and the specification's
chain does. -/
theorem acknowledge_abs (c : Cpu) (irq : Irq) :
    abs (acknowledge c irq) = Spec.Step.acknowledge (abs c) irq.pending.toNat := by
  have lines : (if (c.sp == 0xFFFF || c.sp == 0xFF0F) = true then c.irq_latch
        else irq.pending &&& 0x1F).toNat = Spec.Step.ack_lines (abs c) irq.pending.toNat := by
    have a : (c.sp == 0xFFFF) = Nat.beq (abs c).sp 65535 := by
      rw [Bool.eq_iff_iff, beq_iff_eq, Nat.beq_eq, ← UInt16.toNat_inj]; rfl
    have b : (c.sp == 0xFF0F) = Nat.beq (abs c).sp 65295 := by
      rw [Bool.eq_iff_iff, beq_iff_eq, Nat.beq_eq, ← UInt16.toNat_inj]; rfl
    rw [a, b]
    dsimp only [Spec.Step.ack_lines]
    cases (Nat.beq (abs c).sp 65535 || Nat.beq (abs c).sp 65295) with
    | true => rfl
    | false =>
      show (irq.pending &&& 0x1F).toNat = Nat.land irq.pending.toNat 31
      rw [and_nat]; rfl
  unfold acknowledge
  dsimp only [Spec.Step.acknowledge]
  rw [← lines]
  generalize (if (c.sp == 0xFFFF || c.sp == 0xFF0F) = true then c.irq_latch
        else irq.pending &&& 0x1F) = l
  have bit : ∀ (m : UInt8), (l &&& m != 0) = !Nat.beq (Nat.land l.toNat m.toNat) 0 := by
    intro m; rw [ne8, and_nat]; rfl
  have s0 : (1 : UInt8) <<< (0 : Nat).toUInt8 = 1 := by decide
  have s1 : (1 : UInt8) <<< (1 : Nat).toUInt8 = 2 := by decide
  have s2 : (1 : UInt8) <<< (2 : Nat).toUInt8 = 4 := by decide
  have s3 : (1 : UInt8) <<< (3 : Nat).toUInt8 = 8 := by decide
  have s4 : (1 : UInt8) <<< (4 : Nat).toUInt8 = 16 := by decide
  dsimp only [Spec.Step.vectored]
  simp only [first_line, Nat.reduceAdd, s0, s1, s2, s3, s4, bit]
  show _ = (match Bool.not (Nat.beq (Nat.land l.toNat (1 : UInt8).toNat) 0) with
    | true => _
    | false => _)
  cases Nat.beq (Nat.land l.toNat (1 : UInt8).toNat) 0 with
  | false => simp only [Bool.not_false, ↓reduceIte]; kernel_rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    show _ = (match Bool.not (Nat.beq (Nat.land l.toNat (2 : UInt8).toNat) 0) with
      | true => _
      | false => _)
    cases Nat.beq (Nat.land l.toNat (2 : UInt8).toNat) 0 with
    | false => simp only [Bool.not_false, ↓reduceIte]; kernel_rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      show _ = (match Bool.not (Nat.beq (Nat.land l.toNat (4 : UInt8).toNat) 0) with
        | true => _
        | false => _)
      cases Nat.beq (Nat.land l.toNat (4 : UInt8).toNat) 0 with
      | false => simp only [Bool.not_false, ↓reduceIte]; kernel_rfl
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        show _ = (match Bool.not (Nat.beq (Nat.land l.toNat (8 : UInt8).toNat) 0) with
          | true => _
          | false => _)
        cases Nat.beq (Nat.land l.toNat (8 : UInt8).toNat) 0 with
        | false => simp only [Bool.not_false, ↓reduceIte]; kernel_rfl
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          show _ = (match Bool.not (Nat.beq (Nat.land l.toNat (16 : UInt8).toNat) 0) with
            | true => _
            | false => _)
          cases Nat.beq (Nat.land l.toNat (16 : UInt8).toNat) 0 with
          | false => simp only [Bool.not_false, ↓reduceIte]; kernel_rfl
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            kernel_rfl

theorem int_step_abs (c : Cpu) (irq : Irq) :
    abs (int_step c irq) = Spec.Step.int_step (abs c) irq.pending.toNat := by
  unfold int_step
  dsimp only [Spec.Step.int_step]
  have last : abs (finish (acknowledge c irq)) =
      Spec.Regs.finish (Spec.Step.acknowledge (abs c) irq.pending.toNat) := by
    rw [finish_abs, acknowledge_abs]
  match h : c.step.toNat with
  | 0 => simp only [sb h, Nat.beq]; exact last
  | 1 => simp only [sb h, Nat.beq]; exact idle_abs c
  | 2 =>
    simp only [sb h, Nat.beq]
    show abs (push c (hi8 c.pc)) = Spec.Regs.push (abs c) (Spec.Regs.hi8 (abs c).pc)
    rw [push_abs, hi8_eq]; rfl
  | 3 =>
    simp only [sb h, Nat.beq]
    have p : (irq.pending &&& 0x1F).toNat = Nat.land irq.pending.toNat 31 := by rw [and_nat]; rfl
    show abs (push { c with irq_latch := irq.pending &&& 0x1F } (lo8 c.pc)) =
      Spec.Regs.push { abs c with irq_latch := Nat.land irq.pending.toNat 31 }
        (Spec.Regs.lo8 (abs c).pc)
    rw [push_abs, lo8_eq, ← p]; rfl
  | _ + 4 => simp only [sb h, Nat.beq]; exact last

private theorem pend (irq : Irq) :
    (irq.pending &&& 0x1F == 0) = Nat.beq (Nat.land irq.pending.toNat 31) 0 := by
  rw [eq8, and_nat]; rfl

theorem to_halted_abs (c : Cpu) :
    abs { idle c with phase := .halted } = Spec.Step.to_halted (abs c) := by
  show _ = { Spec.Regs.idle (abs c) with phase := .PHalted }
  rw [← idle_abs]; rfl

private theorem ifFinish (b : Bool) (x y : Cpu) :
    abs (if b = true then finish x else finish y) =
      Spec.Regs.finish (match b with | true => abs x | false => abs y) := by
  cases b <;> exact finish_abs _

theorem halt_hw_abs (c : Cpu) (irq : Irq) :
    abs (halt_hw c irq) = Spec.Step.halt_hw (abs c) irq.pending.toNat := by
  have t : (c.step == 0) = Nat.beq (abs c).step 0 := eq8 _ _
  unfold halt_hw
  dsimp only [Spec.Step.halt_hw]
  rw [t, pend]
  cases Nat.beq (abs c).step 0 with
  | true => exact idle_abs c
  | false =>
    cases Nat.beq (Nat.land irq.pending.toNat 31) 0 with
    | true => exact to_halted_abs c
    | false =>
      have e : abs { c with pc := c.pc - 1 } =
          { abs c with pc := Spec.Regs.dec16 (abs c).pc } := by
        show _ = { abs c with pc := Spec.Regs.dec16 c.pc.toNat }
        rw [← dec16_eq]; kernel_rfl
      have f : abs { c with halt_bug := true } = { abs c with halt_bug := true } := rfl
      refine (ifFinish c.ime { c with pc := c.pc - 1 } { c with halt_bug := true }).trans
        (congrArg Spec.Regs.finish ?_)
      rw [e, f]
      kernel_rfl

/-- At step 0, HALT does not reach the overlapped fetch. -/
theorem halt_start_abs (again : Cpu → Cpu) (c : Cpu) (irq : Irq) (h : c.step = 0) :
    abs (halt again c irq) = Spec.Step.halt_start (abs c) := by
  have s0 : (c.step == 0) = true := by rw [h]; rfl
  unfold halt halt_hw
  dsimp only [Spec.Step.halt_start]
  rw [s0]
  have key : ∀ b : Bool,
      abs (if (!b) = true then (if true = true then idle c else idle c)
        else (if true = true then read c c.pc else idle c)) =
      (match b with
        | true => Spec.Regs.read (abs c) (abs c).pc
        | false => Spec.Regs.idle (abs c)) := by
    intro b
    cases b
    · exact idle_abs c
    · exact read_abs c c.pc
  refine Eq.trans ?_ (key c.gambatte_halt)
  apply congrArg abs
  cases c.gambatte_halt <;> rfl

theorem load_mem_abs (c : Cpu) (data : UInt8) :
    abs (if c.step == 0 then read c (hl c)
        else finish (set_r c ((c.opcode >>> 3) &&& 7) data)) =
      Spec.Step.load_mem (abs c) data.toNat := by
  have t : (c.step == 0) = Nat.beq (abs c).step 0 := eq8 _ _
  have hd : ((c.opcode >>> 3) &&& 7).toNat = Spec.Step.reg_index (abs c) := by
    rw [and_nat, shr3]; rfl
  dsimp only [Spec.Step.load_mem]
  rw [t]
  cases Nat.beq (abs c).step 0 with
  | true =>
    show abs (read c (hl c)) = Spec.Regs.read (abs c) (Spec.Regs.hl (abs c))
    rw [read_abs, hl_eq]
  | false =>
    show abs (finish (set_r c _ data)) = Spec.Regs.finish (Spec.Regs.set_r (abs c) _ _)
    rw [finish_abs, set_r_abs, hd]

theorem store_mem_abs (c : Cpu) :
    abs (if c.step == 0 then write c (hl c) (get_r c (c.opcode &&& 7)) else finish c) =
      Spec.Step.store_mem (abs c) := by
  have t : (c.step == 0) = Nat.beq (abs c).step 0 := eq8 _ _
  have hs : (c.opcode &&& 7).toNat = Spec.Step.src_index (abs c) := by rw [and_nat]; rfl
  dsimp only [Spec.Step.store_mem]
  rw [t]
  cases Nat.beq (abs c).step 0 with
  | true =>
    show abs (write c (hl c) _) =
      Spec.Regs.write (abs c) (Spec.Regs.hl (abs c)) (Spec.Regs.get_r (abs c) _)
    rw [write_abs, hl_eq, get_r_eq, hs]
  | false => exact finish_abs c

theorem exec_load_abs (again : Cpu → Cpu) (c : Cpu) (data : UInt8) (irq : Irq)
    (halted : State.Core) (hh : c.opcode = 0x76 → abs (halt again c irq) = halted) :
    abs (exec_load again c data irq) = Spec.Step.exec_load (abs c) data.toNat halted := by
  have t76 : (c.opcode == 0x76) = Nat.beq (abs c).opcode 118 := eq8 _ _
  have hs : (c.opcode &&& 7).toNat = Spec.Step.src_index (abs c) := by rw [and_nat]; rfl
  have hd : ((c.opcode >>> 3) &&& 7).toNat = Spec.Step.reg_index (abs c) := by
    rw [and_nat, shr3]; rfl
  have t6 : (c.opcode &&& 7 == 6) = Nat.beq (Spec.Step.src_index (abs c)) 6 := by
    rw [eq8, hs]; rfl
  have d6 : ((c.opcode >>> 3) &&& 7 == 6) = Nat.beq (Spec.Step.reg_index (abs c)) 6 := by
    rw [eq8, hd]; rfl
  unfold exec_load
  dsimp only [Spec.Step.exec_load]
  rw [← t76]
  cases h : (c.opcode == 0x76) with
  | true =>
    simp only [↓reduceIte]
    exact hh (by simpa using h)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [t6]
    cases Nat.beq (Spec.Step.src_index (abs c)) 6 with
    | true => exact load_mem_abs c data
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [d6]
      cases Nat.beq (Spec.Step.reg_index (abs c)) 6 with
      | true => exact store_mem_abs c
      | false =>
        show abs (finish (set_r c _ (get_r c _))) =
          Spec.Regs.finish (Spec.Regs.set_r (abs c) _ (Spec.Regs.get_r (abs c) _))
        rw [finish_abs, set_r_abs, get_r_eq, hs, hd]

theorem exec_arith_abs (c : Cpu) (data : UInt8) :
    abs (exec_arith c data) = Spec.Step.exec_arith (abs c) data.toNat := by
  have hs : (c.opcode &&& 7).toNat = Spec.Step.src_index (abs c) := by rw [and_nat]; rfl
  have hd : ((c.opcode >>> 3) &&& 7).toNat = Spec.Step.reg_index (abs c) := by
    rw [and_nat, shr3]; rfl
  have t6 : (c.opcode &&& 7 != 6) = !Nat.beq (Spec.Step.src_index (abs c)) 6 := by
    rw [ne8, hs]; rfl
  have t : (c.step == 0) = Nat.beq (abs c).step 0 := eq8 _ _
  unfold exec_arith
  dsimp only [Spec.Step.exec_arith]
  rw [t6]
  cases Nat.beq (Spec.Step.src_index (abs c)) 6 with
  | false =>
    show abs (finish (arith c _ (get_r c _))) =
      Spec.Regs.finish (Spec.Step.arith (abs c) _ (Spec.Regs.get_r (abs c) _))
    rw [finish_abs, arith_abs, get_r_eq, hs, hd]
  | true =>
    show abs (if (c.step == 0) = true then _ else _) = _
    rw [t]
    cases Nat.beq (abs c).step 0 with
    | true =>
      show abs (read c (hl c)) = Spec.Regs.read (abs c) (Spec.Regs.hl (abs c))
      rw [read_abs, hl_eq]
    | false =>
      show abs (finish (arith c _ data)) = Spec.Regs.finish (Spec.Step.arith (abs c) _ _)
      rw [finish_abs, arith_abs, hd]

theorem exec_with_abs (again : Cpu → Cpu) (c : Cpu) (data : UInt8) (irq : Irq)
    (halted : State.Core) (hh : c.opcode = 0x76 → abs (halt again c irq) = halted) :
    abs (exec_with again c data irq) =
      Spec.Step.exec_with (abs c) data.toNat irq.pending.toNat halted := by
  have h6 : (c.opcode >>> 6).toNat = (abs c).opcode / 64 := shr6 _
  have hk : (abs c).opcode / 64 < 4 := by
    have := c.opcode.toNat_lt
    show c.opcode.toNat / 64 < 4
    omega
  unfold exec_with
  dsimp only [Spec.Step.exec_with]
  rw [h6]
  generalize e : (abs c).opcode / 64 = k at hk ⊢
  match k, hk with
  | 0, _ => exact exec_low_abs c data irq
  | 1, _ => exact exec_load_abs again c data irq halted hh
  | 2, _ => exact exec_arith_abs c data
  | 3, _ => exact exec_ctl_abs c data

theorem start_instr_abs (c : Cpu) (data : UInt8) :
    abs (start_instr c data) = Spec.Step.start_instr (abs c) data.toNat := by
  have ei : ∀ (b : Bool), abs (if b = true then { c with ime := true, ime_scheduled := false }
      else c) = (match b with
        | true => { abs c with ime := true, ime_scheduled := false }
        | false => abs c) := by
    intro b
    cases b <;> rfl
  have bug : ∀ (b : Bool) (x : Cpu), abs (if b = true then { x with halt_bug := false }
      else { x with pc := x.pc + 1 }) = (match b with
        | true => { abs x with halt_bug := false }
        | false => { abs x with pc := Spec.Regs.inc16 (abs x).pc }) := by
    intro b x
    cases b with
    | true => rfl
    | false =>
      show abs { x with pc := x.pc + 1 } = { abs x with pc := Spec.Regs.inc16 x.pc.toNat }
      rw [← inc16_eq]; kernel_rfl
  have e1 : abs (if c.ime_scheduled = true then { c with ime := true, ime_scheduled := false }
      else c) = Spec.Step.after_ei (abs c) := ei c.ime_scheduled
  have e2 : ∀ x : Cpu, abs (if x.halt_bug = true then { x with halt_bug := false }
      else { x with pc := x.pc + 1 }) = Spec.Step.after_bug (abs x) := fun x => bug x.halt_bug x
  dsimp only [Spec.Step.start_instr]
  rw [← e1, ← e2]
  kernel_rfl

private theorem ints (c : Cpu) (irq : Irq) :
    (c.ime && irq.pending &&& 0x1F != 0) = Spec.Step.interrupts (abs c) irq.pending.toNat := by
  have p : (irq.pending &&& 0x1F != 0) = !Nat.beq (Nat.land irq.pending.toNat 31) 0 := by
    rw [ne8, and_nat]; rfl
  rw [p]; rfl

theorem fetch_inner_abs (c : Cpu) (data : UInt8) (irq : Irq) :
    abs (fetch_inner c data irq) =
      Spec.Step.fetch_inner (abs c) data.toNat irq.pending.toNat := by
  unfold fetch_inner fetch_with
  dsimp only [Spec.Step.fetch_inner]
  rw [ints]
  cases Spec.Step.interrupts (abs c) irq.pending.toNat with
  | true => exact int_begin_abs c
  | false =>
    show abs (exec_with _ (start_instr c data) data irq) = _
    rw [← start_instr_abs]
    exact exec_with_abs _ _ data irq _ (fun _ => halt_start_abs _ _ irq rfl)

theorem halt_abs (c : Cpu) (data : UInt8) (irq : Irq) :
    abs (halt (fun x => fetch_inner x data irq) c irq) =
      Spec.Step.halt (abs c) data.toNat irq.pending.toNat := by
  have t : (c.step == 0) = Nat.beq (abs c).step 0 := eq8 _ _
  have pick : ∀ (b : Bool) (x y : Cpu) (x' y' : State.Core), abs x = x' → abs y = y' →
      abs (if b = true then x else y) = (match b with | true => x' | false => y') := by
    intro b x y x' y' hx hy
    cases b
    · exact hy
    · exact hx
  have r717 : abs (if (c.step == 0) = true then read c c.pc
        else if (irq.pending &&& 0x1F == 0) = true then { idle c with phase := .halted }
        else if c.ime = true then int_begin { c with pc := c.pc - 1 }
        else fetch_inner { c with halt_bug := true } data irq) =
      Spec.Step.halt_r717 (abs c) data.toNat irq.pending.toNat := by
    have e : abs { c with pc := c.pc - 1 } =
        { abs c with pc := Spec.Regs.dec16 (abs c).pc } := by
      show _ = { abs c with pc := Spec.Regs.dec16 c.pc.toNat }
      rw [← dec16_eq]; kernel_rfl
    have i : abs (int_begin { c with pc := c.pc - 1 }) =
        Spec.Step.int_begin { abs c with pc := Spec.Regs.dec16 (abs c).pc } :=
      (int_begin_abs _).trans (congrArg Spec.Step.int_begin e)
    have f := fetch_inner_abs { c with halt_bug := true } data irq
    dsimp only [Spec.Step.halt_r717]
    rw [t, pend]
    exact pick _ _ _ _ _ (read_abs c c.pc)
      (pick _ _ _ _ _ (to_halted_abs c) (pick _ _ _ _ _ i f))
  have key : ∀ b : Bool,
      abs (if (!b) = true then halt_hw c irq else (if (c.step == 0) = true then read c c.pc
        else if (irq.pending &&& 0x1F == 0) = true then { idle c with phase := .halted }
        else if c.ime = true then int_begin { c with pc := c.pc - 1 }
        else fetch_inner { c with halt_bug := true } data irq)) =
      (match b with
        | true => Spec.Step.halt_r717 (abs c) data.toNat irq.pending.toNat
        | false => Spec.Step.halt_hw (abs c) irq.pending.toNat) := by
    intro b
    cases b
    · exact halt_hw_abs c irq
    · exact r717
  exact key c.gambatte_halt

theorem exec_abs (c : Cpu) (data : UInt8) (irq : Irq) :
    abs (exec c data irq) = Spec.Step.exec (abs c) data.toNat irq.pending.toNat :=
  exec_with_abs _ c data irq _ (fun _ => halt_abs c data irq)

theorem fetch_done_abs (c : Cpu) (data : UInt8) (irq : Irq) :
    abs (fetch_done c data irq) =
      Spec.Step.fetch_done (abs c) data.toNat irq.pending.toNat := by
  unfold fetch_done fetch_with
  dsimp only [Spec.Step.fetch_done]
  rw [ints]
  cases Spec.Step.interrupts (abs c) irq.pending.toNat with
  | true => exact int_begin_abs c
  | false =>
    show abs (exec (start_instr c data) data irq) = _
    rw [← start_instr_abs]
    exact exec_abs _ data irq

theorem halted_done_abs (c : Cpu) (irq : Irq) :
    abs (halted_done c irq) = Spec.Step.halted_done (abs c) irq.pending.toNat := by
  have p : (irq.pending &&& 0x1F != 0) = !Nat.beq (Nat.land irq.pending.toNat 31) 0 := by
    rw [ne8, and_nat]; rfl
  unfold halted_done
  dsimp only [Spec.Step.halted_done]
  rw [p]
  cases Nat.beq (Nat.land irq.pending.toNat 31) 0 with
  | true => rfl
  | false => exact finish_abs c

/-- **The model's M-cycle step is the specification's**, which `crates/cpu` proves its
`Cpu::clock` to compute. -/
theorem clock_eq (c : Cpu) (data : UInt8) (irq : Irq) :
    abs (clock c data irq) = Spec.Step.clock (abs c) data.toNat irq.pending.toNat := by
  unfold clock
  dsimp only [Spec.Step.clock]
  have hp : (abs c).phase = absPhase c.phase := rfl
  rw [hp]
  cases h : c.phase with
  | fetch => exact fetch_done_abs c data irq
  | exec => exact exec_abs c data irq
  | interrupt => exact int_step_abs c irq
  | halted => exact halted_done_abs c irq
  | stopped => rfl
  | locked => rfl


/-! ## The methods the console calls (`crates/cpu/src/lib.rt`) -/

theorem pins_link (c : Cpu) : absAccess (pins c) = (abs c).next := rfl

theorem ack_link (c : Cpu) :
    (ack c).1.map UInt8.toNat = (abs c).irq_ack ∧ abs (ack c).2 = Spec.Step.acked (abs c) :=
  ⟨rfl, rfl⟩

theorem at_fetch_link (c : Cpu) : at_fetch c = Spec.Step.is_fetch (abs c).phase := by
  show (c.phase == .fetch) = Spec.Step.is_fetch (absPhase c.phase)
  cases c.phase <;> rfl

theorem halted_link (c : Cpu) : (c.phase == .halted) = Spec.Step.is_halted (abs c).phase := by
  show _ = Spec.Step.is_halted (absPhase c.phase)
  cases c.phase <;> rfl

theorem stopped_link (c : Cpu) : (c.phase == .stopped) = Spec.Step.is_stopped (abs c).phase := by
  show _ = Spec.Step.is_stopped (absPhase c.phase)
  cases c.phase <;> rfl

theorem idu_addr_link (c : Cpu) : c.idu_addr.map UInt16.toNat = (abs c).idu_addr := rfl

theorem leave_stop_link (c : Cpu) : abs (leave_stop c) = Spec.Step.leave_stop (abs c) := by
  unfold leave_stop Spec.Step.leave_stop
  have h : Spec.Step.is_stopped (abs c).phase = (c.phase == .stopped) := (stopped_link c).symm
  dsimp only
  rw [h]
  cases c.phase == .stopped
  · rfl
  · exact finish_abs c

end Ratboy.Cpu
