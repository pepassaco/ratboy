/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.LinkLemmas
import RatboyModel.Quick.LinkBlock
/-! The formal link of the block executor's $00-$BF (`block.rt` `low`, `load`, `alu_r`). -/

namespace Ratboy.Quick.LinkBlock

open Ratboy.Cpu Ratboy.Quick
open RatboyModel RatboyModel.Spec

private theorem u8n (x : UInt8) (k : Nat) (h : k < 256) :
    Nat.beq x.toNat k = (x == UInt8.ofNat k) := by
  rw [← Ratboy.nbeq8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem and_toNat (x y : UInt8) : Nat.land x.toNat y.toNat = (x &&& y).toNat :=
  (Ratboy.and8 x y).symm

theorem low3 (op : UInt8) : Nat.land op.toNat 7 = (op &&& 7).toNat := and_toNat op 7
theorem low8 (op : UInt8) : Nat.land op.toNat 8 = (op &&& 8).toNat := and_toNat op 8

theorem reg_of_eq (op : UInt8) : QuickBlockLow.reg_of op.toNat = ((op >>> 3) &&& 7).toNat := by
  simp only [QuickBlockLow.reg_of]
  rw [Ratboy.and8, UInt8.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  rfl

theorem pair_of_eq (op : UInt8) : QuickBlockLow.pair_of op.toNat = ((op >>> 4) &&& 3).toNat := by
  simp only [QuickBlockLow.pair_of]
  rw [Ratboy.and8, UInt8.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  rfl

theorem div8 (op : UInt8) : op.toNat / 8 = (op >>> 3).toNat := by
  rw [UInt8.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl

theorem div16 (op : UInt8) : op.toNat / 16 = (op >>> 4).toNat := by
  rw [UInt8.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl

theorem pair_q (hi lo : UInt8) : (Block.pair hi lo).toNat = Spec.Alu.pair hi.toNat lo.toNat :=
  Ratboy.Cpu.pair_eq hi lo

theorem cond_q (c : Cpu) (n : UInt8) :
    Block.cond c n = Spec.Regs.condition (abs c) n.toNat := Ratboy.Cpu.condition_eq c n

theorem get_rr_q (c : Cpu) (n : UInt8) :
    (Block.get_rr c n).toNat = Spec.Regs.get_rr (abs c) n.toNat := Ratboy.Cpu.get_rr_eq c n

theorem set_rr_q (c : Cpu) (n : UInt8) (v : UInt16) :
    abs (Block.set_rr c n v) = Spec.Regs.set_rr (abs c) n.toNat v.toNat :=
  Ratboy.Cpu.set_rr_abs c n v

theorem get_r_q (c : Cpu) (n : UInt8) :
    (Block.get_r c n).toNat = Spec.Regs.get_r (abs c) n.toNat := Ratboy.Cpu.get_r_eq c n

theorem set_r_q (c : Cpu) (n v : UInt8) :
    abs (Block.set_r c n v) = Spec.Regs.set_r (abs c) n.toNat v.toNat :=
  Ratboy.Cpu.set_r_abs c n v

theorem inc16_q (v : UInt16) : (v + 1).toNat = Spec.Regs.inc16 v.toNat := Ratboy.Cpu.inc16_eq v
theorem dec16_q (v : UInt16) : (v - 1).toNat = Spec.Regs.dec16 v.toNat := Ratboy.Cpu.dec16_eq v

theorem signed_q (e : UInt8) : (Block.signed e).toNat = Spec.Alu.signed e.toNat := by
  have := Ratboy.Cpu.signed_eq e.toNat e.toNat_lt
  rwa [UInt8.ofNat_toNat] at this

theorem inc_dec_q (c : Cpu) (v : UInt8) (down : Bool) :
    abs (Block.inc_dec c v down).1 = Spec.Step.step_st (abs c) v.toNat down ∧
    (Block.inc_dec c v down).2.toNat = Spec.Step.step_res v.toNat down := by
  rw [Ratboy.Quick.Block.inc_dec_eq]
  exact Ratboy.Cpu.step_value_abs c v down

theorem arith_q (c : Cpu) (op v : UInt8) :
    abs (Block.arith c op v) = Spec.Step.arith (abs c) op.toNat v.toNat := by
  rw [Ratboy.Quick.Block.arith_eq]
  exact Ratboy.Cpu.arith_abs c op v

theorem daa_q (c : Cpu) : abs (Block.daa c) = Spec.Step.daa (abs c) := by
  rw [Ratboy.Quick.Block.daa_eq]
  exact Ratboy.Cpu.daa_abs c

theorem add_hl_q (c : Cpu) (v : UInt16) :
    abs (Block.add_hl c v) = Spec.Step.add_hl (abs c) v.toNat := Ratboy.Cpu.add_hl_abs c v

theorem shift_q (c : Cpu) (op v : UInt8) :
    abs (Block.shift c op v).1 = Spec.Step.shift_st (abs c) op.toNat v.toNat ∧
    (Block.shift c op v).2.toNat = Spec.Step.shift_res (abs c) op.toNat v.toNat := by
  rw [Ratboy.Quick.Block.shift_eq]
  exact Ratboy.Cpu.shift_abs c op v

/-! ## $00-$3F -/

theorem store_sp_eq (c : Cpu) (p : Block.Plan) (h : p.writes = []) (a : UInt16) :
    absR (let a1 := a + 1
      if !Block.writable p a || !Block.writable p a1 then (c, p, false)
      else
        let p := Block.add_write p a c.sp.toUInt8
        let p := Block.add_write p a1 (c.sp >>> 8).toUInt8
        (c, { p with n := 5 }, true)) =
    QuickBlockLow.store_sp (abs c) (absP p) a.toNat := by
  have lo : c.sp.toUInt8.toNat = Spec.Regs.lo8 (abs c).sp := Ratboy.Cpu.lo8_eq c.sp
  have hi : (c.sp >>> 8).toUInt8.toNat = Spec.Regs.hi8 (abs c).sp := Ratboy.Cpu.hi8_eq c.sp
  simp only [QuickBlockLow.store_sp, ← inc16_q, ← writable_eq]
  cases hg : (!Block.writable p a || !Block.writable p (a + 1))
  · simp only [Bool.false_eq_true, if_false]
    rw [← lo, ← hi, ← add_two p h]
    rfl
  · rfl

theorem jr_eq (c : Cpu) (p : Block.Plan) (op e : UInt8) :
    absR (if op == 0x18 || Block.cond c (op >>> 3) then
        ({ c with pc := c.pc + Block.signed e }, { p with n := 3 }, true)
      else (c, { p with n := 2 }, true)) =
    QuickBlockLow.jr (abs c) (absP p) op.toNat e.toNat := by
  have h24 : Nat.beq op.toNat 24 = (op == 0x18) := u8n op 24 (by decide)
  have pc : (abs { c with pc := c.pc + Block.signed e }) =
      { abs c with pc := ((abs c).pc + Spec.Alu.signed e.toNat) % 65536 } := by
    rw [← signed_q]
    simp [abs, UInt16.toNat_add]
  dsimp only [QuickBlockLow.jr]
  rw [h24, div8, ← cond_q, ← pc]
  cases (op == 0x18 || Block.cond c (op >>> 3)) <;> rfl

theorem row0_eq {m rd} (hr : Reads m rd) (c : Cpu) (p : Block.Plan) (h : p.writes = []) (op : UInt8) :
    absR (Block.row0 m c p op) = QuickBlockLow.row0 rd (abs c) (absP p) op.toNat := by
  have i8 : absR (Block.imm2 m c p fun c lo hi =>
        let c := { c with z := lo, w := hi }
        let a := Block.pair hi lo
        let a1 := a + 1
        if !Block.writable p a || !Block.writable p a1 then (c, p, false)
        else
          let p := Block.add_write p a c.sp.toUInt8
          let p := Block.add_write p a1 (c.sp >>> 8).toUInt8
          (c, { p with n := 5 }, true)) =
      QuickBlock.imm2 rd (abs c) (absP p) (fun c2 lo hi =>
        QuickBlockLow.store_sp { c2 with z := lo, w := hi } (absP p) (Spec.Alu.pair hi lo)) := by
    refine imm2_eq hr c p _ _ fun c2 lo hi => ?_
    rw [← pair_q]
    exact store_sp_eq _ p h _
  have ij : absR (Block.imm m c p fun c e =>
        if op == 0x18 || Block.cond c (op >>> 3) then
          ({ c with pc := c.pc + Block.signed e }, { p with n := 3 }, true)
        else (c, { p with n := 2 }, true)) =
      QuickBlock.imm rd (abs c) (absP p) (fun c1 e => QuickBlockLow.jr c1 (absP p) op.toNat e) :=
    imm_eq hr c p _ _ fun c1 e => jr_eq c1 p op e
  unfold Block.row0
  dsimp only [QuickBlockLow.row0]
  rw [u8n op 0 (by decide), u8n op 16 (by decide), u8n op 8 (by decide), ← i8, ← ij]
  split
  · next e => rw [UInt8.toNat_inj (b := 0).mp e]; rfl
  · next e => rw [UInt8.toNat_inj (b := 16).mp e]; rfl
  · next e => rw [UInt8.toNat_inj (b := 8).mp e]; rfl
  · next h0 h16 h8 =>
    have n0 : (op == 0) = false := beq_false_of_ne fun e => h0 (by rw [e]; rfl)
    have n16 : (op == 16) = false := beq_false_of_ne fun e => h16 (by rw [e]; rfl)
    have n8 : (op == 8) = false := beq_false_of_ne fun e => h8 (by rw [e]; rfl)
    simp only [show (UInt8.ofNat 0) = 0 from rfl, show (UInt8.ofNat 16) = 16 from rfl,
      show (UInt8.ofNat 8) = 8 from rfl, n0, n16, n8]

theorem indirect_eq {m rd} (hr : Reads m rd) (c : Cpu) (p : Block.Plan) (h : p.writes = [])
    (op : UInt8) :
    absR (Block.indirect m c p op) = QuickBlockLow.indirect rd (abs c) (absP p) op.toNat := by
  have hn : QuickBlockLow.pair_of op.toNat = ((op >>> 4) &&& 3).toNat := pair_of_eq op
  have haddr : (if (op >>> 4) &&& 3 < 2 then Block.get_rr c ((op >>> 4) &&& 3)
        else Block.pair c.h c.l).toNat = QuickBlockLow.indirect_addr (abs c) op.toNat := by
    dsimp only [QuickBlockLow.indirect_addr]
    rw [hn]
    have le : Nat.ble 2 ((op >>> 4) &&& 3).toNat = !decide ((op >>> 4) &&& 3 < 2) := by
      rw [Bool.eq_iff_iff, Nat.ble_eq, Bool.not_eq_true', decide_eq_false_iff_not,
        UInt8.lt_iff_toNat_lt, Nat.not_lt]
      rfl
    rw [le]
    by_cases hlt : (op >>> 4) &&& 3 < 2
    · rw [if_pos hlt, decide_eq_true hlt]; exact get_rr_q _ _
    · rw [if_neg hlt, decide_eq_false hlt]; exact pair_q _ _
  have bump : ∀ (c : Cpu) (addr : UInt16),
      abs (let c' := if (op >>> 4) &&& 3 == 2 then Block.set_rr c 2 (addr + 1) else c
           if (op >>> 4) &&& 3 == 3 then Block.set_rr c' 2 (addr - 1) else c') =
        QuickBlockLow.bumped (abs c) op.toNat addr.toNat := by
    intro c addr
    dsimp only [QuickBlockLow.bumped]
    rw [hn, ← inc16_q, ← dec16_q]
    have e2 : Nat.beq ((op >>> 4) &&& 3).toNat 2 = ((op >>> 4) &&& 3 == 2) := Ratboy.nbeq8 _ 2
    have e3 : Nat.beq ((op >>> 4) &&& 3).toNat 3 = ((op >>> 4) &&& 3 == 3) := Ratboy.nbeq8 _ 3
    rw [e2, e3]
    cases h2 : ((op >>> 4) &&& 3 == 2)
    · cases h3 : ((op >>> 4) &&& 3 == 3)
      · rfl
      · simp only [Bool.false_eq_true, if_false, if_true]; exact set_rr_q _ _ _
    · have h3 : ((op >>> 4) &&& 3 == 3) = false := by
        rw [beq_iff_eq] at h2; rw [h2]; rfl
      rw [h3]
      simp only [Bool.false_eq_true, if_false, if_true]; exact set_rr_q _ _ _
  have e8 : Nat.beq (Nat.land op.toNat 8) 0 = (op &&& 0x08 == 0) := by
    rw [low8]; exact Ratboy.nbeq8 _ 0
  unfold Block.indirect
  dsimp only [QuickBlockLow.indirect, QuickBlockLow.indirect_load, QuickBlockLow.indirect_store]
  rw [e8, ← haddr]
  generalize (if (op >>> 4) &&& 3 < 2 then Block.get_rr c ((op >>> 4) &&& 3)
        else Block.pair c.h c.l) = addr
  cases hb : (op &&& 0x08 == 0)
  · rw [show (op &&& 0x08 != 0) = true by simp only [bne, hb, Bool.not_false]]
    refine with_rd_eq hr addr _ _ _ _ (fail_eq _ _) fun v => ?_
    have b := bump { c with a := v } addr
    exact congrArg (fun x => QuickBlock.took x (absP p) 2) b
  · rw [show (op &&& 0x08 != 0) = false by simp only [bne, hb, Bool.not_true]]
    simp only [Bool.false_eq_true, if_false, ← writable_eq]
    cases hw : Block.writable p addr
    · rfl
    · simp only [Bool.not_true, Bool.false_eq_true, if_false]
      have b := bump c addr
      have w := add_one p h addr c.a
      show _ = QuickBlock.took _ (QuickBlock.add_write (absP p) addr.toNat c.a.toNat) 2
      rw [← b, ← w]
      rfl

theorem inc_dec_op_eq {m rd} (hr : Reads m rd) (c : Cpu) (p : Block.Plan) (h : p.writes = [])
    (op : UInt8) :
    absR (Block.inc_dec_op m c p op) = QuickBlockLow.inc_dec_op rd (abs c) (absP p) op.toNat := by
  have e6 : Nat.beq ((op >>> 3) &&& 7).toNat 6 = ((op >>> 3) &&& 7 == 6) := Ratboy.nbeq8 _ 6
  have e5 : Nat.beq (Nat.land op.toNat 7) 5 = (op &&& 7 == 5) := by
    rw [low3]; exact Ratboy.nbeq8 _ 5
  have hl : (Block.pair c.h c.l).toNat = Spec.Alu.pair (abs c).h (abs c).l := pair_q _ _
  unfold Block.inc_dec_op
  dsimp only [QuickBlockLow.inc_dec_op, QuickBlockLow.inc_dec_reg, QuickBlockLow.inc_dec_mem]
  rw [reg_of_eq, e6, e5, ← hl]
  cases h6 : ((op >>> 3) &&& 7 == 6)
  · rw [show ((op >>> 3) &&& 7 != 6) = true by simp only [bne, h6, Bool.not_false]]
    have q := inc_dec_q c (Block.get_r c ((op >>> 3) &&& 7)) (op &&& 7 == 5)
    simp only [Bool.not_false, if_true]
    show _ = QuickBlock.took _ (absP p) 1
    rw [← get_r_q, ← q.1, ← q.2, ← set_r_q]
    rfl
  · rw [show ((op >>> 3) &&& 7 != 6) = false by simp only [bne, h6, Bool.not_true]]
    simp only [Bool.not_true, Bool.false_eq_true, if_false, ← writable_eq]
    cases hw : Block.writable p (Block.pair c.h c.l)
    · rfl
    · simp only [Bool.not_true, Bool.false_eq_true, if_false]
      refine with_rd_eq hr _ _ _ _ _ (fail_eq _ _) fun v => ?_
      have q := inc_dec_q c v (op &&& 7 == 5)
      rw [← q.1, ← q.2, ← add_one p h]
      rfl

theorem nz_of (c : Cpu) :
    abs { c with a := ~~~c.a, f := c.f ||| Block.FN ||| Block.FH } =
      { abs c with a := 255 - (abs c).a, f := Nat.lor (Nat.lor (abs c).f 64) 32 } ∧
    abs { c with f := (c.f &&& Block.FZ) ||| Block.FC } =
      { abs c with f := Nat.lor (Nat.land (abs c).f 128) 16 } ∧
    abs { c with f := (c.f &&& (Block.FZ ||| Block.FC)) ^^^ Block.FC } =
      { abs c with f := Nat.xor (Nat.land (abs c).f 144) 16 } := by
  have no : (~~~c.a).toNat = 255 - c.a.toNat := Ratboy.not8 c.a
  refine ⟨?_, ?_, ?_⟩
  · have f : (c.f ||| Block.FN ||| Block.FH).toNat = Nat.lor (Nat.lor c.f.toNat 64) 32 := by
      rw [UInt8.toNat_or, UInt8.toNat_or]; rfl
    simp only [abs, no, f]
  · have f : ((c.f &&& Block.FZ) ||| Block.FC).toNat = Nat.lor (Nat.land c.f.toNat 128) 16 := by
      rw [UInt8.toNat_or, UInt8.toNat_and]; rfl
    simp only [abs, f]
  · have f : ((c.f &&& (Block.FZ ||| Block.FC)) ^^^ Block.FC).toNat =
        Nat.xor (Nat.land c.f.toNat 144) 16 := by
      rw [UInt8.toNat_xor, UInt8.toNat_and]; rfl
    simp only [abs, f]

theorem accumulator_q (c : Cpu) (op : UInt8) :
    abs (Block.accumulator c op) = QuickBlockLow.accumulator (abs c) op.toNat := by
  have hk : ((op >>> 3) &&& 7).toNat < 8 := by
    rw [Ratboy.and8]; exact Nat.lt_succ_of_le Nat.and_le_right
  have sh := shift_q c ((op >>> 3) &&& 7) c.a
  unfold Block.accumulator
  dsimp only [QuickBlockLow.accumulator]
  rw [reg_of_eq]
  generalize (op >>> 3) &&& 7 = n at hk sh ⊢
  have rot : abs { (Block.shift c n c.a).1 with
        a := (Block.shift c n c.a).2, f := (Block.shift c n c.a).1.f &&& ~~~Block.FZ } =
      QuickBlockLow.rotate_a (abs c) n.toNat := by
    have nz : ∀ f : UInt8, (f &&& ~~~Block.FZ).toNat = Nat.land f.toNat 127 := by
      intro f; rw [Ratboy.and8]; rfl
    dsimp only [QuickBlockLow.rotate_a]
    have a : (abs c).a = c.a.toNat := rfl
    rw [a, ← sh.1, ← sh.2]
    simp only [abs, nz]
  have f := nz_of c
  obtain ⟨k, hk'⟩ : ∃ k, n.toNat = k := ⟨_, rfl⟩
  dsimp only [QuickBlockLow.accumulator_at]
  rw [hk']
  match k, (hk' ▸ hk : k < 8) with
  | 0, _ => rw [hk'] at rot; exact rot
  | 1, _ => rw [hk'] at rot; exact rot
  | 2, _ => rw [hk'] at rot; exact rot
  | 3, _ => rw [hk'] at rot; exact rot
  | 4, _ => exact daa_q c
  | 5, _ => exact f.1
  | 6, _ => exact f.2.1
  | 7, _ => exact f.2.2

theorem low_eq {m rd} (hr : Reads m rd) (c : Cpu) (p : Block.Plan) (h : p.writes = []) (op : UInt8) :
    absR (Block.low m c p op) = QuickBlockLow.low rd (abs c) (absP p) op.toNat := by
  have e0 : ∀ k : UInt8, Nat.beq (Nat.land op.toNat 7) k.toNat =
      Nat.beq (op &&& 7).toNat k.toNat := by intro k; rw [low3]
  have e8 : Nat.beq (Nat.land op.toNat 8) 0 = (op &&& 0x08 == 0) := by
    rw [low8]; exact Ratboy.nbeq8 _ 0
  have hk : (op &&& 7).toNat < 8 := by
    rw [Ratboy.and8]; exact Nat.lt_succ_of_le Nat.and_le_right
  have c1 : absR (if op &&& 0x08 == 0 then
        Block.imm2 m c p fun c lo hi =>
          let c := { c with z := lo, w := hi }
          (Block.set_rr c (op >>> 4) (Block.pair hi lo), { p with n := 3 }, true)
      else (Block.add_hl c (Block.get_rr c (op >>> 4)), { p with n := 2 }, true)) =
      (match (op &&& 0x08 == 0) with
       | true => QuickBlockLow.load_rr_imm rd (abs c) (absP p) op.toNat
       | false => QuickBlock.took (Spec.Step.add_hl (abs c)
            (Spec.Regs.get_rr (abs c) (op.toNat / 16))) (absP p) 2) := by
    cases hb : (op &&& 0x08 == 0)
    · simp only [Bool.false_eq_true, if_false]
      rw [div16, ← get_rr_q, ← add_hl_q]
      rfl
    · simp only [if_true]
      dsimp only [QuickBlockLow.load_rr_imm]
      refine imm2_eq hr c p _ _ fun c2 lo hi => ?_
      rw [div16, ← pair_q]
      refine congrArg (fun x => QuickBlock.took x (absP p) 3) ?_
      exact set_rr_q _ _ _
  have c3 : absR (let n := (op >>> 4) &&& 3
      let v := Block.get_rr c n
      (Block.set_rr c n (if op &&& 0x08 == 0 then v + 1 else v - 1), { p with n := 2 }, true)) =
      QuickBlockLow.inc_rr (abs c) (absP p) op.toNat := by
    dsimp only [QuickBlockLow.inc_rr, QuickBlockLow.inc_rr_value]
    rw [pair_of_eq, e8, ← get_rr_q, ← inc16_q, ← dec16_q]
    refine congrArg (fun x => QuickBlock.took x (absP p) 2) ?_
    cases (op &&& 0x08 == 0) <;> exact set_rr_q _ _ _
  have c6 : absR (Block.imm m c p fun c v =>
        let n := (op >>> 3) &&& 7
        if n == 6 then
          let hl := Block.pair c.h c.l
          if !Block.writable p hl then (c, p, false)
          else (c, { Block.add_write p hl v with n := 3 }, true)
        else (Block.set_r c n v, { p with n := 2 }, true)) =
      QuickBlockLow.load_imm rd (abs c) (absP p) op.toNat := by
    dsimp only [QuickBlockLow.load_imm]
    refine imm_eq hr c p _ _ fun c1 v => ?_
    have e6 : Nat.beq ((op >>> 3) &&& 7).toNat 6 = ((op >>> 3) &&& 7 == 6) := Ratboy.nbeq8 _ 6
    rw [reg_of_eq, e6]
    cases h6 : ((op >>> 3) &&& 7 == 6)
    · simp only [Bool.false_eq_true, if_false]
      rw [← set_r_q]
      rfl
    · simp only [if_true]
      dsimp only [QuickBlockLow.imm_store]
      have hl : (Block.pair c1.h c1.l).toNat = Spec.Alu.pair (abs c1).h (abs c1).l := pair_q _ _
      rw [← hl, ← writable_eq]
      cases hw : Block.writable p (Block.pair c1.h c1.l)
      · rfl
      · simp only [Bool.not_true, Bool.false_eq_true, if_false]
        show _ = QuickBlock.took _ _ 3
        rw [← add_one p h]
        rfl
  unfold Block.low
  dsimp only [QuickBlockLow.low]
  rw [show Nat.beq (Nat.land op.toNat 7) 0 = Nat.beq (op &&& 7).toNat 0 from e0 0,
    show Nat.beq (Nat.land op.toNat 7) 1 = Nat.beq (op &&& 7).toNat 1 from e0 1,
    show Nat.beq (Nat.land op.toNat 7) 2 = Nat.beq (op &&& 7).toNat 2 from e0 2,
    show Nat.beq (Nat.land op.toNat 7) 3 = Nat.beq (op &&& 7).toNat 3 from e0 3,
    show Nat.beq (Nat.land op.toNat 7) 4 = Nat.beq (op &&& 7).toNat 4 from e0 4,
    show Nat.beq (Nat.land op.toNat 7) 5 = Nat.beq (op &&& 7).toNat 5 from e0 5,
    show Nat.beq (Nat.land op.toNat 7) 6 = Nat.beq (op &&& 7).toNat 6 from e0 6, e8]
  generalize (op &&& 7).toNat = k at hk ⊢
  match k, hk with
  | 0, _ => exact row0_eq hr c p h op
  | 1, _ => exact c1
  | 2, _ => exact indirect_eq hr c p h op
  | 3, _ => exact c3
  | 4, _ => exact inc_dec_op_eq hr c p h op
  | 5, _ => exact inc_dec_op_eq hr c p h op
  | 6, _ => exact c6
  | 7, _ =>
    show _ = QuickBlock.took (QuickBlockLow.accumulator (abs c) op.toNat) (absP p) 1
    rw [← accumulator_q]
    rfl

/-! ## $40-$BF -/

theorem load_eq {m rd} (hr : Reads m rd) (c : Cpu) (p : Block.Plan) (h : p.writes = []) (op : UInt8) :
    absR (Block.load m c p op) = QuickBlockLoad.load rd (abs c) (absP p) op.toNat := by
  have e76 : Nat.beq op.toNat 118 = (op == 0x76) := Ratboy.nbeq8 op 0x76
  have src : Nat.land op.toNat 7 = (op &&& 7).toNat := low3 op
  have dst : Nat.land (op.toNat / 8) 7 = ((op >>> 3) &&& 7).toNat := reg_of_eq op
  have es : Nat.beq (op &&& 7).toNat 6 = (op &&& 7 == 6) := Ratboy.nbeq8 _ 6
  have ed : Nat.beq ((op >>> 3) &&& 7).toNat 6 = ((op >>> 3) &&& 7 == 6) := Ratboy.nbeq8 _ 6
  have hl : (Block.pair c.h c.l).toNat = Spec.Alu.pair (abs c).h (abs c).l := pair_q _ _
  unfold Block.load
  dsimp only [QuickBlockLoad.load, QuickBlockLoad.load_from, QuickBlockLoad.load_to]
  rw [e76, src, dst, es, ed, ← hl]
  cases h76 : (op == 0x76)
  case true => rfl
  simp only [Bool.false_eq_true, if_false]
  cases hs : (op &&& 7 == 6)
  case true =>
    simp only [if_true]
    refine with_rd_eq hr _ _ _ _ _ (fail_eq _ _) fun v => ?_
    rw [← set_r_q]
    rfl
  simp only [Bool.false_eq_true, if_false]
  cases hd : ((op >>> 3) &&& 7 == 6)
  case true =>
    simp only [if_true, ← writable_eq]
    cases hw : Block.writable p (Block.pair c.h c.l)
    · rfl
    · simp only [Bool.not_true, Bool.false_eq_true, if_false]
      show _ = QuickBlock.took _ (QuickBlock.add_write (absP p) _ _) 2
      rw [← get_r_q, ← add_one p h]
      rfl
  simp only [Bool.false_eq_true, if_false]
  rw [← get_r_q, ← set_r_q]
  rfl

theorem alu_r_eq {m rd} (hr : Reads m rd) (c : Cpu) (p : Block.Plan) (op : UInt8) :
    absR (Block.alu_r m c p op) = QuickBlockLoad.alu_r rd (abs c) (absP p) op.toNat := by
  have src : Nat.land op.toNat 7 = (op &&& 7).toNat := low3 op
  have es : Nat.beq (op &&& 7).toNat 6 = (op &&& 7 == 6) := Ratboy.nbeq8 _ 6
  have hl : (Block.pair c.h c.l).toNat = Spec.Alu.pair (abs c).h (abs c).l := pair_q _ _
  unfold Block.alu_r
  dsimp only [QuickBlockLoad.alu_r]
  rw [src, es, div8, ← hl]
  cases hs : (op &&& 7 == 6)
  · simp only [Bool.false_eq_true, if_false]
    rw [← get_r_q, ← arith_q]
    rfl
  · simp only [if_true]
    refine with_rd_eq hr _ _ _ _ _ (fail_eq _ _) fun v => ?_
    rw [← arith_q]
    rfl

end Ratboy.Quick.LinkBlock
