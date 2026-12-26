/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.LinkLemmas
import RatboyModel.Quick.LinkBlockLow
/-! The formal link of the block executor's $C0-$FF and CB opcodes (`block.rt` `high` and below,
`apply`, `prefixed`) and of `exec`. -/

namespace Ratboy.Quick.LinkBlock

open Ratboy.Cpu Ratboy.Quick
open RatboyModel RatboyModel.Spec

theorem beq_op (op : UInt8) (k : Nat) (h : k < 256) :
    Nat.beq op.toNat k = (op == UInt8.ofNat k) := by
  rw [← Ratboy.nbeq8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem hi8_q (v : UInt16) : (v >>> 8).toUInt8.toNat = Spec.Regs.hi8 v.toNat := Ratboy.Cpu.hi8_eq v
theorem lo8_q (v : UInt16) : v.toUInt8.toNat = Spec.Regs.lo8 v.toNat := Ratboy.Cpu.lo8_eq v

/- The literal is first: `v + 65534` would make `whnf` recurse 65534 deep. -/
theorem sp2_q (v : UInt16) : (v - 2).toNat = (65534 + v.toNat) % 65536 := by
  have := v.toNat_lt
  rw [UInt16.toNat_sub]
  show (2 ^ 16 - 2 + v.toNat) % 2 ^ 16 = _
  omega

theorem ff_q (x : UInt8) : (0xFF00 ||| x.toUInt16 : UInt16).toNat = Nat.lor 65280 x.toNat := by
  rw [UInt16.toNat_or, UInt8.toNat_toUInt16]; rfl

/-! ## CB (`apply`, `prefixed`) -/

theorem bit_of_eq (cb : UInt8) : QuickBlockCb.bit_of cb.toNat = ((cb >>> 3) &&& 7).toNat :=
  reg_of_eq cb

theorem apply_q (c : Cpu) (cb v : UInt8) :
    abs (Block.apply c cb v).1 = QuickBlockCb.apply_st (abs c) cb.toNat v.toNat ∧
    (Block.apply c cb v).2.toNat = QuickBlockCb.apply_res (abs c) cb.toNat v.toNat := by
  have hn : ((cb >>> 3) &&& 7).toNat < 8 := by
    rw [Ratboy.and8]; exact Nat.lt_succ_of_le Nat.and_le_right
  have hop : cb.toNat / 64 = (cb >>> 6).toNat := by
    rw [UInt8.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
  have h64 : (cb >>> 6).toNat < 4 := by rw [← hop]; have := cb.toNat_lt; omega
  have hp : 2 ^ ((cb >>> 3) &&& 7).toNat < 256 :=
    Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ hn)) (by decide)
  have hs : ((1 : UInt8) <<< ((cb >>> 3) &&& 7)).toNat = 2 ^ ((cb >>> 3) &&& 7).toNat := by
    rw [UInt8.toNat_shiftLeft, Nat.mod_eq_of_lt hn, UInt8.toNat_one, Nat.shiftLeft_eq,
      Nat.one_mul, Nat.mod_eq_of_lt hp]
  have res : (v &&& ~~~((1 : UInt8) <<< ((cb >>> 3) &&& 7))).toNat =
      Nat.land v.toNat (255 - 2 ^ ((cb >>> 3) &&& 7).toNat) := by
    rw [Ratboy.and8, Ratboy.not8, hs]
  have set : (v ||| ((1 : UInt8) <<< ((cb >>> 3) &&& 7))).toNat =
      Nat.lor v.toNat (2 ^ ((cb >>> 3) &&& 7).toNat) := by
    rw [UInt8.toNat_or, hs]; rfl
  have sh := shift_q c ((cb >>> 3) &&& 7) v
  have bt : abs { c with f := (Block.flags ((v &&& ((1 : UInt8) <<< ((cb >>> 3) &&& 7))) == 0) false true ((c.f &&& Block.FC) != 0)) } =
      Spec.Step.bit_st (abs c) ((cb >>> 3) &&& 7).toNat v.toNat := by
    have m : ((cb >>> 3) &&& (7 : UInt8)) &&& (7 : UInt8) = (cb >>> 3) &&& (7 : UInt8) := by
      rw [UInt8.and_assoc, UInt8.and_self]
    have e : Ratboy.Cpu.bit c ((cb >>> 3) &&& 7) v =
        { c with f := (Block.flags ((v &&& ((1 : UInt8) <<< ((cb >>> 3) &&& 7))) == 0) false true ((c.f &&& Block.FC) != 0)) } := by
      unfold Ratboy.Cpu.bit; rw [m]; rfl
    rw [← e]
    exact Ratboy.Cpu.bit_abs c _ v
  unfold Block.apply
  dsimp only [QuickBlockCb.apply_st, QuickBlockCb.apply_res]
  rw [bit_of_eq, hop]
  generalize (cb >>> 6).toNat = k at h64 ⊢
  match k, h64 with
  | 0, _ => exact sh
  | 1, _ => exact ⟨bt, rfl⟩
  | 2, _ => exact ⟨rfl, res⟩
  | 3, _ => exact ⟨rfl, set⟩

theorem prefixed_eq {m rd} (hr : Reads m rd) (c : Cpu) (p : Block.Plan) (h : p.writes = []) :
    absR (Block.prefixed m c p) = QuickBlockCb.prefixed rd (abs c) (absP p) := by
  unfold Block.prefixed
  dsimp only [QuickBlockCb.prefixed]
  refine imm_eq hr c p _ _ fun c1 cb => ?_
  have src : Nat.land cb.toNat 7 = (cb &&& 7).toNat := low3 cb
  have e6 : Nat.beq (cb &&& 7).toNat 6 = (cb &&& 7 == 6) := Ratboy.nbeq8 _ 6
  have hop : cb.toNat / 64 = (cb >>> 6).toNat := by
    rw [UInt8.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
  have e1 : Nat.beq (cb >>> 6).toNat 1 = (cb >>> 6 == 1) := Ratboy.nbeq8 _ 1
  have abs_cb : { abs c1 with cb_opcode := cb.toNat } = abs { c1 with cb_opcode := cb } := rfl
  dsimp only [QuickBlockCb.cb_second]
  rw [abs_cb, src, e6]
  cases h6 : (cb &&& 7 == 6)
  · rw [show (cb &&& 7 != 6) = true by simp only [bne, h6, Bool.not_false]]
    simp only [Bool.not_false, if_true]
    dsimp only [QuickBlockCb.cb_reg]
    have q := apply_q { c1 with cb_opcode := cb } cb (Block.get_r { c1 with cb_opcode := cb } (cb &&& 7))
    rw [← get_r_q, ← q.1, ← q.2, ← set_r_q]
    rfl
  · rw [show (cb &&& 7 != 6) = false by simp only [bne, h6, Bool.not_true]]
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    have hl : (Block.pair c1.h c1.l).toNat = Spec.Alu.pair (abs c1).h (abs c1).l := pair_q _ _
    dsimp only [QuickBlockCb.cb_mem]
    rw [← hl]
    refine with_rd_eq hr _ _ _ _ _ (fail_eq _ _) fun v => ?_
    dsimp only [QuickBlockCb.cb_done]
    rw [hop, e1, ← writable_eq]
    have q := apply_q { c1 with cb_opcode := cb } cb v
    cases h1 : (cb >>> 6 == 1)
    · rw [show (cb >>> 6 != 1) = true by simp only [bne, h1, Bool.not_false]]
      cases hw : Block.writable p (Block.pair c1.h c1.l)
      · rfl
      · simp only [Bool.not_true, Bool.not_false, Bool.and_false, Bool.false_eq_true, if_false]
        show _ = QuickBlock.took _ (QuickBlock.add_write (absP p) _ _) 4
        rw [← q.1, ← q.2, ← add_one p h]
        rfl
    · rw [show (cb >>> 6 != 1) = false by simp only [bne, h1, Bool.not_true]]
      simp only [Bool.false_and, Bool.false_eq_true, if_false, if_true, Bool.not_true]
      show _ = QuickBlock.took _ (absP p) 3
      rw [← q.1]
      rfl

/-! ## $C0-$FF -/

theorem push_at_eq (c : Cpu) (p : Block.Plan) (h : p.writes = []) (a1 a2 : UInt16)
    (v1 v2 : UInt8) (n : Nat)
    (k : Cpu → Block.Plan → Block.R) (k' : Spec.State.Core → QuickBlock.BPlan → QuickBlock.BRes)
    (hk : ∀ c p, absR (k c p) = k' (abs c) (absP p)) :
    absR (if !Block.writable p a1 || !Block.writable p a2 then (c, p, false)
      else k { c with sp := a2 }
        { Block.add_write (Block.add_write p a1 v1) a2 v2 with n := n }) =
      QuickBlock.on_ok (QuickBlockHigh.push_at (abs c) (absP p) a1.toNat a2.toNat v1.toNat
        v2.toNat n) k' := by
  dsimp only [QuickBlockHigh.push_at]
  rw [← writable_eq, ← writable_eq]
  cases hg : (!Block.writable p a1 || !Block.writable p a2)
  · simp only [Bool.false_eq_true, if_false]
    rw [hk, ← add_two p h]
    rfl
  · rfl

/-- `push2`, with what follows it. -/
theorem push2_eq (c : Cpu) (p : Block.Plan) (h : p.writes = []) (v : UInt16) (n : Nat)
    (k : Cpu → Block.Plan → Block.R) (k' : Spec.State.Core → QuickBlock.BPlan → QuickBlock.BRes)
    (hk : ∀ c p, absR (k c p) = k' (abs c) (absP p)) :
    absR (Block.push2 c p v n k) =
      QuickBlock.on_ok (QuickBlockHigh.push2 (abs c) (absP p) v.toNat n) k' := by
  have a1 : (c.sp - 1).toNat = Spec.Regs.dec16 (abs c).sp := dec16_q c.sp
  have a2 : (c.sp - 2).toNat = (65534 + (abs c).sp) % 65536 := sp2_q c.sp
  dsimp only [QuickBlockHigh.push2]
  rw [← a1, ← a2, ← hi8_q, ← lo8_q]
  exact push_at_eq c p h _ _ _ _ n k k' hk

/-- With abstract addresses, so that nothing is computed. -/
theorem push_at_done (c : Spec.State.Core) (p : QuickBlock.BPlan) (a1 a2 hi lo n : Nat) :
    QuickBlock.on_ok (QuickBlockHigh.push_at c p a1 a2 hi lo n)
        (fun c p => QuickBlock.res c p true) =
      QuickBlockHigh.push_at c p a1 a2 hi lo n := by
  dsimp only [QuickBlockHigh.push_at]
  cases (Bool.not (QuickBlock.writable p a1) || Bool.not (QuickBlock.writable p a2)) <;> rfl

/-- `push2` alone (PUSH): the continuation changes nothing. -/
theorem push2_done (c : Cpu) (p : Block.Plan) (h : p.writes = []) (v : UInt16) (n : Nat) :
    absR (Block.push2 c p v n fun c p => (c, p, true)) =
      QuickBlockHigh.push2 (abs c) (absP p) v.toNat n := by
  rw [push2_eq c p h v n _ (fun c p => QuickBlock.res c p true) (fun _ _ => rfl)]
  dsimp only [QuickBlockHigh.push2]
  exact push_at_done _ _ _ _ _ _ _

theorem pop2_eq {m rd} (hr : Reads m rd) (c : Cpu) (p : Block.Plan) (k : Cpu → Block.R)
    (k' : Spec.State.Core → QuickBlock.BPlan → QuickBlock.BRes)
    (hk : ∀ c, absR (k c) = k' (abs c) (absP p)) :
    absR (Block.pop2 m c p k) =
      QuickBlock.on_ok (QuickBlockHigh.pop2 rd (abs c) (absP p)) k' := by
  have s1 : (c.sp + 1).toNat = Spec.Regs.inc16 (abs c).sp := inc16_q c.sp
  have s2 : (c.sp + 2).toNat = ((abs c).sp + 2) % 65536 := by
    show (c.sp + 2).toNat = (c.sp.toNat + 2) % 65536
    rw [UInt16.toNat_add]; rfl
  have sp : (abs c).sp = c.sp.toNat := rfl
  unfold Block.pop2 Block.with_rd
  dsimp only [QuickBlockHigh.pop2]
  rw [← s1, sp, hr c.sp, hr (c.sp + 1)]
  cases m.rd c.sp with
  | none => rfl
  | some lo =>
    cases m.rd (c.sp + 1) with
    | none => rfl
    | some hi =>
      dsimp only [Option.map, QuickBlockHigh.pop_cpu, QuickBlockHigh.pop_ok, QuickBlock.on_ok,
        QuickBlock.res]
      rw [hk, ← s2]
      rfl

theorem call_eq {m rd} (hr : Reads m rd) (c : Cpu) (p : Block.Plan) (h : p.writes = [])
    (taken : Bool) :
    absR (Block.call m c p taken) = QuickBlockHigh.call rd (abs c) (absP p) taken := by
  unfold Block.call
  dsimp only [QuickBlockHigh.call]
  refine imm2_eq hr c p _ _ fun c2 lo hi => ?_
  cases taken
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, if_false, Bool.not]
    dsimp only [QuickBlockHigh.call_taken]
    refine push2_eq _ p h _ _ _ _ fun c3 p3 => ?_
    rw [← pair_q]
    rfl

theorem ldh_at_eq {m rd} (hr : Reads m rd) (c : Cpu) (p : Block.Plan) (h : p.writes = [])
    (load : Bool) (a : UInt16) (n : Nat) :
    absR (if load then Block.with_rd m a (c, p, false) fun v => ({ c with a := v }, { p with n := n }, true)
      else if !Block.writable p a then (c, p, false)
      else (c, { Block.add_write p a c.a with n := n }, true)) =
    QuickBlockHigh.ldh_at rd (abs c) (absP p) load a.toNat n := by
  dsimp only [QuickBlockHigh.ldh_at]
  cases load
  · simp only [Bool.false_eq_true, if_false]
    rw [← writable_eq]
    cases hw : Block.writable p a
    · rfl
    · simp only [Bool.not_true, Bool.not, Bool.false_eq_true, if_false]
      show _ = QuickBlock.took _ (QuickBlock.add_write (absP p) _ (c.a.toNat)) n
      rw [← add_one p h]
      rfl
  · simp only [if_true]
    exact with_rd_eq hr _ _ _ _ _ (fail_eq _ _) fun v => rfl

theorem sp_offset_q (c : Cpu) (e : UInt8) :
    (Block.sp_offset c e).1 = { c with f := (Block.sp_offset c e).1.f } ∧
    (Block.sp_offset c e).1.f.toNat = Spec.Alu.sp_offset_f c.sp.toNat e.toNat ∧
    (Block.sp_offset c e).2.toNat = Spec.Alu.sp_offset_value c.sp.toNat e.toNat := by
  refine ⟨rfl, (Ratboy.Cpu.sp_offset_eq c e).2, (Ratboy.Cpu.sp_offset_eq c e).1⟩

theorem high0_eq {m rd} (hr : Reads m rd) (c : Cpu) (p : Block.Plan) (h : p.writes = [])
    (op : UInt8) :
    absR (Block.high0 m c p op) = QuickBlockHigh.high0 rd (abs c) (absP p) op.toNat := by
  have ldh : absR (Block.imm m c p fun c n =>
        let a := 0xFF00 ||| n.toUInt16
        if op == 0xF0 then
          Block.with_rd m a (c, p, false) fun v => ({ c with a := v }, { p with n := 3 }, true)
        else if !Block.writable p a then (c, p, false)
        else (c, { Block.add_write p a c.a with n := 3 }, true)) =
      QuickBlockHigh.ldh rd (abs c) (absP p) op.toNat := by
    dsimp only [QuickBlockHigh.ldh]
    refine imm_eq hr c p _ _ fun c1 n => ?_
    rw [beq_op op 240 (by decide), show UInt8.ofNat 240 = 0xF0 from rfl, ← ff_q]
    exact ldh_at_eq hr c1 p h _ _ _
  have e8 : absR (Block.imm m c p fun c e =>
        let c := { c with z := e }
        let r := Block.sp_offset c e
        ({ r.1 with sp := r.2 }, { p with n := 4 }, true)) =
      QuickBlock.imm rd (abs c) (absP p) (fun c1 e =>
        QuickBlock.took (QuickBlockHigh.add_sp { c1 with z := e } e) (absP p) 4) := by
    refine imm_eq hr c p _ _ fun c1 e => ?_
    have q := sp_offset_q { c1 with z := e } e
    refine congrArg (fun x => QuickBlock.took x (absP p) 4) ?_
    dsimp only [QuickBlockHigh.add_sp]
    rw [q.1]
    simp only [abs, q.2.1, q.2.2]
  have f8 : absR (Block.imm m c p fun c e =>
        let r := Block.sp_offset c e
        (Block.set_rr r.1 2 r.2, { p with n := 3 }, true)) =
      QuickBlock.imm rd (abs c) (absP p) (fun c1 e =>
        QuickBlock.took (QuickBlockHigh.hl_sp c1 e) (absP p) 3) := by
    refine imm_eq hr c p _ _ fun c1 e => ?_
    have q := sp_offset_q c1 e
    refine congrArg (fun x => QuickBlock.took x (absP p) 3) ?_
    dsimp only [QuickBlockHigh.hl_sp]
    have s : abs (Block.sp_offset c1 e).1 =
        { abs c1 with f := Spec.Alu.sp_offset_f (abs c1).sp e.toNat } := by
      rw [q.1]; simp only [abs, q.2.1]
    rw [set_rr_q, q.2.2, s]
    rfl
  have ret : absR (if !Block.cond c (op >>> 3) then (c, { p with n := 2 }, true)
        else Block.pop2 m c p fun c => ({ c with pc := Block.pair c.w c.z }, { p with n := 5 }, true)) =
      (match !(Spec.Regs.condition (abs c) (op.toNat / 8)) with
       | true => QuickBlock.took (abs c) (absP p) 2
       | false => QuickBlockHigh.ret_to (QuickBlockHigh.pop2 rd (abs c) (absP p)) 5) := by
    rw [div8, ← cond_q]
    cases Block.cond c (op >>> 3)
    · rfl
    · simp only [Bool.not_true, Bool.false_eq_true, if_false]
      dsimp only [QuickBlockHigh.ret_to]
      refine pop2_eq hr c p _ _ fun c1 => ?_
      refine congrArg (fun x => QuickBlock.took x (absP p) 5) ?_
      have pc : (Block.pair c1.w c1.z).toNat = Spec.Alu.pair (abs c1).w (abs c1).z := pair_q _ _
      rw [← pc]
      rfl
  unfold Block.high0
  dsimp only [QuickBlockHigh.high0]
  rw [beq_op op 224 (by decide), beq_op op 240 (by decide), beq_op op 232 (by decide),
    beq_op op 248 (by decide), ← ldh, ← e8, ← f8]
  split
  · next e => rw [UInt8.toNat_inj (b := 224).mp e]; rfl
  · next e => rw [UInt8.toNat_inj (b := 240).mp e]; rfl
  · next e => rw [UInt8.toNat_inj (b := 232).mp e]; rfl
  · next e => rw [UInt8.toNat_inj (b := 248).mp e]; rfl
  · next h1 h2 h3 h4 =>
    have n1 : (op == 224) = false := beq_false_of_ne fun e => h1 (by rw [e]; rfl)
    have n2 : (op == 240) = false := beq_false_of_ne fun e => h2 (by rw [e]; rfl)
    have n3 : (op == 232) = false := beq_false_of_ne fun e => h3 (by rw [e]; rfl)
    have n4 : (op == 248) = false := beq_false_of_ne fun e => h4 (by rw [e]; rfl)
    simp only [show (UInt8.ofNat 224) = 224 from rfl, show (UInt8.ofNat 240) = 240 from rfl,
      show (UInt8.ofNat 232) = 232 from rfl, show (UInt8.ofNat 248) = 248 from rfl, n1, n2, n3, n4,
      Bool.or_false]
    exact ret

theorem high1_eq {m rd} (hr : Reads m rd) (c : Cpu) (p : Block.Plan) (op : UInt8) :
    absR (Block.high1 m c p op) = QuickBlockHigh.high1 rd (abs c) (absP p) op.toNat := by
  have r : absR (Block.pop2 m c p fun c =>
        let c := { c with pc := Block.pair c.w c.z }
        let c := if op == 0xD9 then { c with ime := true, ime_scheduled := false } else c
        (c, { p with n := 4 }, true)) =
      QuickBlock.on_ok (QuickBlockHigh.pop2 rd (abs c) (absP p))
        (fun c1 p1 => QuickBlock.took (QuickBlockHigh.returned c1 op.toNat) p1 4) := by
    refine pop2_eq hr c p _ _ fun c1 => ?_
    refine congrArg (fun x => QuickBlock.took x (absP p) 4) ?_
    dsimp only [QuickBlockHigh.returned]
    rw [beq_op op 217 (by decide), show UInt8.ofNat 217 = 0xD9 from rfl]
    have pc : (Block.pair c1.w c1.z).toNat = Spec.Alu.pair (abs c1).w (abs c1).z := pair_q _ _
    rw [← pc]
    cases (op == 0xD9) <;> rfl
  have pop : absR (Block.pop2 m c p fun c =>
        let n := (op >>> 4) &&& 3
        let c := if n == 3 then { c with a := c.w, f := c.z &&& 0xF0 }
                 else Block.set_rr c n (Block.pair c.w c.z)
        (c, { p with n := 3 }, true)) =
      QuickBlock.on_ok (QuickBlockHigh.pop2 rd (abs c) (absP p))
        (fun c1 p1 => QuickBlock.took
          (QuickBlockHigh.popped c1 (Nat.land (op.toNat / 16) 3)) p1 3) := by
    refine pop2_eq hr c p _ _ fun c1 => ?_
    refine congrArg (fun x => QuickBlock.took x (absP p) 3) ?_
    have hn : Nat.land (op.toNat / 16) 3 = ((op >>> 4) &&& 3).toNat := pair_of_eq op
    have e3 : Nat.beq ((op >>> 4) &&& 3).toNat 3 = ((op >>> 4) &&& 3 == 3) := Ratboy.nbeq8 _ 3
    dsimp only [QuickBlockHigh.popped]
    rw [hn, e3]
    cases ((op >>> 4) &&& 3 == 3)
    · simp only [Bool.false_eq_true, if_false]
      have pr : (Block.pair c1.w c1.z).toNat = Spec.Alu.pair (abs c1).w (abs c1).z := pair_q _ _
      rw [← pr]
      exact set_rr_q _ _ _
    · have f : (c1.z &&& 0xF0).toNat = Nat.land c1.z.toNat 240 := by rw [Ratboy.and8]; rfl
      simp only [if_true, abs, f]
  unfold Block.high1
  dsimp only [QuickBlockHigh.high1]
  rw [beq_op op 201 (by decide), beq_op op 217 (by decide), beq_op op 233 (by decide),
    beq_op op 249 (by decide), ← r, ← pop]
  split
  · next e => rw [UInt8.toNat_inj (b := 201).mp e]; rfl
  · next e => rw [UInt8.toNat_inj (b := 217).mp e]; rfl
  · next e =>
    rw [UInt8.toNat_inj (b := 233).mp e]
    refine congrArg (fun x => QuickBlock.took x (absP p) 1) ?_
    have hl : (Block.pair c.h c.l).toNat = Spec.Alu.pair (abs c).h (abs c).l := pair_q _ _
    rw [← hl]; rfl
  · next e =>
    rw [UInt8.toNat_inj (b := 249).mp e]
    refine congrArg (fun x => QuickBlock.took x (absP p) 2) ?_
    have hl : (Block.pair c.h c.l).toNat = Spec.Alu.pair (abs c).h (abs c).l := pair_q _ _
    rw [← hl]; rfl
  · next h1 h2 h3 h4 =>
    have n1 : (op == 201) = false := beq_false_of_ne fun e => h1 (by rw [e]; rfl)
    have n2 : (op == 217) = false := beq_false_of_ne fun e => h2 (by rw [e]; rfl)
    have n3 : (op == 233) = false := beq_false_of_ne fun e => h3 (by rw [e]; rfl)
    have n4 : (op == 249) = false := beq_false_of_ne fun e => h4 (by rw [e]; rfl)
    simp only [show (UInt8.ofNat 201) = 201 from rfl, show (UInt8.ofNat 217) = 217 from rfl,
      show (UInt8.ofNat 233) = 233 from rfl, show (UInt8.ofNat 249) = 249 from rfl, n1, n2, n3, n4,
      Bool.or_false]

theorem jump_eq {m rd} (hr : Reads m rd) (c : Cpu) (p : Block.Plan) (taken : Bool) :
    absR (Block.jump m c p taken) = QuickBlockHigh.jump rd (abs c) (absP p) taken := by
  unfold Block.jump
  dsimp only [QuickBlockHigh.jump]
  refine imm2_eq hr c p _ _ fun c2 lo hi => ?_
  cases taken
  · rfl
  · dsimp only [QuickBlockHigh.jumped]
    rw [← pair_q]
    rfl

theorem high2_eq {m rd} (hr : Reads m rd) (c : Cpu) (p : Block.Plan) (h : p.writes = [])
    (op : UInt8) :
    absR (Block.high2 m c p op) = QuickBlockHigh.high2 rd (abs c) (absP p) op.toNat := by
  have e2 : absR (let a := 0xFF00 ||| c.c.toUInt16
        if op == 0xF2 then
          Block.with_rd m a (c, p, false) fun v => ({ c with a := v }, { p with n := 2 }, true)
        else if !Block.writable p a then (c, p, false)
        else (c, { Block.add_write p a c.a with n := 2 }, true)) =
      QuickBlockHigh.ldh_at rd (abs c) (absP p) (Nat.beq op.toNat 242) (Nat.lor 65280 (abs c).c) 2 := by
    have cc : (abs c).c = c.c.toNat := rfl
    rw [beq_op op 242 (by decide), show UInt8.ofNat 242 = 0xF2 from rfl, cc, ← ff_q]
    exact ldh_at_eq hr c p h _ _ _
  have ea : absR (Block.imm2 m c p fun c lo hi =>
        let c := { c with z := lo, w := hi }
        let a := Block.pair hi lo
        if op == 0xFA then
          Block.with_rd m a (c, p, false) fun v => ({ c with a := v }, { p with n := 4 }, true)
        else if !Block.writable p a then (c, p, false)
        else (c, { Block.add_write p a c.a with n := 4 }, true)) =
      QuickBlockHigh.absolute rd (abs c) (absP p) op.toNat := by
    dsimp only [QuickBlockHigh.absolute]
    refine imm2_eq hr c p _ _ fun c2 lo hi => ?_
    rw [beq_op op 250 (by decide), show UInt8.ofNat 250 = 0xFA from rfl, ← pair_q]
    exact ldh_at_eq hr _ p h _ _ _
  unfold Block.high2
  dsimp only [QuickBlockHigh.high2]
  rw [beq_op op 226 (by decide), beq_op op 242 (by decide), beq_op op 234 (by decide),
    beq_op op 250 (by decide)]
  rw [beq_op op 242 (by decide)] at e2
  rw [← e2, ← ea]
  split
  · next e => rw [UInt8.toNat_inj (b := 226).mp e]; rfl
  · next e => rw [UInt8.toNat_inj (b := 242).mp e]; rfl
  · next e => rw [UInt8.toNat_inj (b := 234).mp e]; rfl
  · next e => rw [UInt8.toNat_inj (b := 250).mp e]; rfl
  · next h1 h2 h3 h4 =>
    have n1 : (op == 226) = false := beq_false_of_ne fun e => h1 (by rw [e]; rfl)
    have n2 : (op == 242) = false := beq_false_of_ne fun e => h2 (by rw [e]; rfl)
    have n3 : (op == 234) = false := beq_false_of_ne fun e => h3 (by rw [e]; rfl)
    have n4 : (op == 250) = false := beq_false_of_ne fun e => h4 (by rw [e]; rfl)
    simp only [show (UInt8.ofNat 226) = 226 from rfl, show (UInt8.ofNat 242) = 242 from rfl,
      show (UInt8.ofNat 234) = 234 from rfl, show (UInt8.ofNat 250) = 250 from rfl, n1, n2, n3, n4,
      Bool.or_false]
    rw [div8, ← cond_q]
    exact jump_eq hr c p _

theorem high3_eq {m rd} (hr : Reads m rd) (c : Cpu) (p : Block.Plan) (h : p.writes = [])
    (op : UInt8) :
    absR (Block.high3 m c p op) = QuickBlockHigh.high3 rd (abs c) (absP p) op.toNat := by
  unfold Block.high3
  dsimp only [QuickBlockHigh.high3]
  rw [beq_op op 195 (by decide), beq_op op 203 (by decide), beq_op op 243 (by decide),
    beq_op op 251 (by decide), ← jump_eq hr c p true, ← prefixed_eq hr c p h]
  split
  · next e => rw [UInt8.toNat_inj (b := 195).mp e]; rfl
  · next e => rw [UInt8.toNat_inj (b := 203).mp e]; rfl
  · next e => rw [UInt8.toNat_inj (b := 243).mp e]; rfl
  · next e =>
    rw [UInt8.toNat_inj (b := 251).mp e]
    refine congrArg (fun x => QuickBlock.took x (absP p) 1) ?_
    have i : (abs c).ime = c.ime := rfl
    dsimp only [QuickBlockHigh.ei]
    rw [i]
    cases c.ime <;> rfl
  · next h1 h2 h3 h4 =>
    have n1 : (op == 195) = false := beq_false_of_ne fun e => h1 (by rw [e]; rfl)
    have n2 : (op == 203) = false := beq_false_of_ne fun e => h2 (by rw [e]; rfl)
    have n3 : (op == 243) = false := beq_false_of_ne fun e => h3 (by rw [e]; rfl)
    have n4 : (op == 251) = false := beq_false_of_ne fun e => h4 (by rw [e]; rfl)
    simp only [show (UInt8.ofNat 195) = 195 from rfl, show (UInt8.ofNat 203) = 203 from rfl,
      show (UInt8.ofNat 243) = 243 from rfl, show (UInt8.ofNat 251) = 251 from rfl, n1, n2, n3, n4]
    rfl

theorem high_eq {m rd} (hr : Reads m rd) (c : Cpu) (p : Block.Plan) (h : p.writes = [])
    (op : UInt8) :
    absR (Block.high m c p op) = QuickBlockHigh.high rd (abs c) (absP p) op.toNat := by
  have src : Nat.land op.toNat 7 = (op &&& 7).toNat := low3 op
  have hk : (op &&& 7).toNat < 8 := by
    rw [Ratboy.and8]; exact Nat.lt_succ_of_le Nat.and_le_right
  have c4 : absR (if op ≥ 0xE0 then (c, p, false) else Block.call m c p (Block.cond c (op >>> 3))) =
      QuickBlockHigh.call_cc rd (abs c) (absP p) op.toNat := by
    dsimp only [QuickBlockHigh.call_cc]
    have le : Nat.ble 224 op.toNat = decide (op ≥ 0xE0) := by
      rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_eq]; exact (UInt8.le_iff_toNat_le (a := 0xE0) (b := op)).symm
    rw [le, div8, ← cond_q]
    by_cases g : op ≥ 0xE0
    · rw [if_pos g, decide_eq_true g]; rfl
    · rw [if_neg g, decide_eq_false g]; exact call_eq hr c p h _
  have c5 : absR (if op &&& 0x08 == 0 then
        let n := (op >>> 4) &&& 3
        let v := if n == 3 then Block.pair c.a c.f else Block.get_rr c n
        Block.push2 c p v 4 fun c p => (c, p, true)
      else if op == 0xCD then Block.call m c p true
      else (c, p, false)) = QuickBlockHigh.row5 rd (abs c) (absP p) op.toNat := by
    have e8 : Nat.beq (Nat.land op.toNat 8) 0 = (op &&& 0x08 == 0) := by
      rw [low8]; exact Ratboy.nbeq8 _ 0
    have hn : Nat.land (op.toNat / 16) 3 = ((op >>> 4) &&& 3).toNat := pair_of_eq op
    have e3 : Nat.beq ((op >>> 4) &&& 3).toNat 3 = ((op >>> 4) &&& 3 == 3) := Ratboy.nbeq8 _ 3
    dsimp only [QuickBlockHigh.row5, QuickBlockHigh.push_value]
    rw [e8, hn, e3, beq_op op 205 (by decide), show UInt8.ofNat 205 = 0xCD from rfl]
    cases (op &&& 0x08 == 0)
    · simp only [Bool.false_eq_true, if_false]
      cases (op == 0xCD)
      · rfl
      · simp only [if_true]; exact call_eq hr c p h _
    · simp only [if_true]
      rw [push2_done c p h]
      congr 1
      cases ((op >>> 4) &&& 3 == 3)
      · exact get_rr_q _ _
      · exact pair_q _ _
  have c6 : absR (Block.imm m c p fun c v => (Block.arith c (op >>> 3) v, { p with n := 2 }, true)) =
      QuickBlockHigh.alu_imm rd (abs c) (absP p) op.toNat := by
    dsimp only [QuickBlockHigh.alu_imm]
    refine imm_eq hr c p _ _ fun c1 v => ?_
    rw [div8, ← arith_q]
    rfl
  have c7 : absR (Block.push2 c p c.pc 4 fun c p => ({ c with pc := (op &&& 0x38).toUInt16 }, p, true)) =
      QuickBlockHigh.rst (abs c) (absP p) op.toNat := by
    dsimp only [QuickBlockHigh.rst]
    refine push2_eq c p h _ _ _ _ fun c1 p1 => ?_
    have t : ((op &&& 0x38).toUInt16).toNat = Nat.land op.toNat 56 := by
      rw [UInt8.toNat_toUInt16, Ratboy.and8]; rfl
    rw [← t]
    rfl
  unfold Block.high
  dsimp only [QuickBlockHigh.high]
  rw [src]
  generalize (op &&& 7).toNat = k at hk ⊢
  match k, hk with
  | 0, _ => exact high0_eq hr c p h op
  | 1, _ => exact high1_eq hr c p op
  | 2, _ => exact high2_eq hr c p h op
  | 3, _ => exact high3_eq hr c p h op
  | 4, _ => exact c4
  | 5, _ => exact c5
  | 6, _ => exact c6
  | 7, _ => exact c7

/-! ## `exec` -/

theorem sized_q (r : Block.R) :
    absR (r.1, r.2.1, r.2.2 && decide (r.2.1.n > 0)) = QuickBlockExec.sized (absR r) := by
  have gt : decide (r.2.1.n > 0) = Nat.blt 0 r.2.1.n := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.blt_eq]
  rw [gt]
  rfl

theorem fetched_q (c : Cpu) (op : UInt8) :
    abs (Block.fetched c op) = QuickBlockExec.fetched (abs c) op.toNat := by
  have i : (abs c).ime_scheduled = c.ime_scheduled := rfl
  have pc : (c.pc + 1).toNat = Spec.Regs.inc16 (abs c).pc := inc16_q c.pc
  unfold Block.fetched
  dsimp only [QuickBlockExec.fetched, QuickBlockExec.enabled]
  rw [i, ← pc]
  cases c.ime_scheduled <;> rfl

/-- **The model's `exec` is the specification's**, for every state, opcode and plain memory. -/
theorem exec_link {m rd} (hr : Reads m rd) (c : Cpu) (p : Block.Plan) (h : p.writes = [])
    (op : UInt8) :
    absR (Block.exec m c p op) = QuickBlockExec.exec rd (abs c) (absP p) op.toNat := by
  have hop : op.toNat / 64 = (op >>> 6).toNat := by
    rw [UInt8.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
  have h64 : (op >>> 6).toNat < 4 := by rw [← hop]; have := op.toNat_lt; omega
  have d : absR (match (op >>> 6).toNat with
        | 0 => Block.low m (Block.fetched c op) p op
        | 1 => Block.load m (Block.fetched c op) p op
        | 2 => Block.alu_r m (Block.fetched c op) p op
        | _ => Block.high m (Block.fetched c op) p op) =
      QuickBlockExec.dispatch rd (abs (Block.fetched c op)) (absP p) op.toNat := by
    dsimp only [QuickBlockExec.dispatch]
    rw [hop]
    generalize (op >>> 6).toNat = k at h64 ⊢
    match k, h64 with
    | 0, _ => exact low_eq hr _ p h op
    | 1, _ => exact load_eq hr _ p h op
    | 2, _ => exact alu_r_eq hr _ p op
    | 3, _ => exact high_eq hr _ p h op
  show _ = QuickBlockExec.sized (QuickBlockExec.dispatch rd
    (QuickBlockExec.fetched (abs c) op.toNat) (absP p) op.toNat)
  rw [← fetched_q, ← d]
  exact sized_q _

end Ratboy.Quick.LinkBlock
