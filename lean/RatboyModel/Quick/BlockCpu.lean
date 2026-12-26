/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.CaseRunBlk
import RatboyModel.Quick.BlockCpu0
import RatboyModel.Quick.BlockCpu1
import RatboyModel.Quick.BlockCpu2
import RatboyModel.Quick.BlockCpu3
import RatboyModel.Quick.BlockCpuCb0
import RatboyModel.Quick.BlockCpuCb1
import RatboyModel.Quick.BlockCpuCb2
import RatboyModel.Quick.BlockCpuCb3
/-! **The CPU at every M-cycle of a block**: at a fetch, or inside an instruction that is neither
HALT nor STOP; and on the DMG no address on the increment/decrement unit is in OAM's page. -/

namespace Ratboy.Quick.Block

open Ratboy.Cpu

opcode_table cbin_table "cbin" : GoalInCb

opcode_table opin_table "opin" : GoalIn except 0xCB

/-- `GoalIn` for every opcode, the CB prefix included. -/
theorem goal_in (op : UInt8) : GoalIn op := by
  by_cases hcb : op = 0xCB
  · subst hcb
    intro M B v irqs s x a d c' p hex
    cases hr : B.rd s x.pc with
    | none =>
      have : (dispatch ⟨B.rd s⟩ { x with opcode := 0xCB } { vram := v } 0xCB).2.2 = false := by
        simp (config := {decide := true}) only [dispatch, u8Shr, UInt8.reduceToNat, high, u8And,
          high3, prefixed, imm, with_rd, hr]
      rw [hex] at this
      exact Bool.noConfusion this
    | some cb =>
      have h := cbin_table cb.toNat cb.toNat_lt
      rw [UInt8.ofNat_toNat] at h
      exact h M B v irqs s x a d c' p hr hex
  · have h := opin_table op.toNat op.toNat_lt
      (fun e => hcb (by rw [← UInt8.ofNat_toNat (x := op), e]; rfl))
    rwa [UInt8.ofNat_toNat] at h

variable {M : Type}

theorem trace_at (Q : Cpu → Prop) (B : Bus M) (v : Bool) :
    ∀ (i n : Nat) (irqs : Nat → Irq) (x y : Cpu × M), Trace Q B v irqs n x → 0 < i → i < n →
      busRun B v irqs i x = some y → Q y.1 := by
  intro i
  induction i with
  | zero => intro n irqs x y _ h; exact absurd h (Nat.lt_irrefl 0)
  | succ i ih =>
    intro n irqs x y t _ hi h
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    unfold busRun at h
    unfold Trace at t
    cases hs : busStep B v (irqs 0) x with
    | none => rw [hs] at h; cases h
    | some z =>
      rw [hs] at h t
      dsimp only at h t
      split at h
      case isFalse => cases h
      case isTrue =>
        rcases t with t | ⟨q, t⟩
        · exact absurd t (show m ≠ 0 by omega)
        cases i with
        | zero =>
          unfold busRun at h
          injection h with h
          subst h; exact q
        | succ i => exact ih m _ z y t (Nat.succ_pos _) (by omega) h

theorem busRun_prefix (B : Bus M) (v : Bool) :
    ∀ (i n : Nat) (irqs : Nat → Irq) (x z : Cpu × M), busRun B v irqs n x = some z → i ≤ n →
      ∃ y, busRun B v irqs i x = some y := by
  intro i
  induction i with
  | zero => intro n irqs x z _ _; exact ⟨x, rfl⟩
  | succ i ih =>
    intro n irqs x z h hi
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    unfold busRun at h
    cases hs : busStep B v (irqs 0) x with
    | none => rw [hs] at h; cases h
    | some w =>
      rw [hs] at h
      dsimp only at h
      split at h
      case isFalse => cases h
      case isTrue c =>
        obtain ⟨y, hy⟩ := ih m _ w z h (by omega)
        refine ⟨y, ?_⟩
        unfold busRun
        rw [hs]
        dsimp only
        rw [if_pos]
        · exact hy
        rw [Bool.or_eq_true] at c ⊢
        rcases c with c | c
        · have := of_decide_eq_true c
          exact Or.inl (decide_eq_true (by omega))
        · exact Or.inr c

/-- HALT and STOP are not accepted. -/
theorem exec_no_halt (m : Mem) (c c' : Cpu) (v : Bool) (p : Plan) (op : UInt8)
    (hex : exec m c { vram := v } op = (c', p, true)) : op ≠ 0x76 ∧ op ≠ 0x10 := by
  have h := congrArg (fun r => r.2.2) hex
  refine ⟨?_, ?_⟩ <;> intro e <;> subst e <;>
    simp (config := {decide := true}) [exec, load, low, row0] at h

/-- The instruction `block_eq` runs, at its M-cycle `i`. -/
theorem instr_at (B : Bus M) (v : Bool) (irqs : Nat → Irq) (s : M) (c c' : Cpu) (p : Plan)
    (op : UInt8) (hhb : c.halt_bug = false)
    (hirq : ¬(c.ime = true ∧ ((irqs 0).pending &&& 0x1F != 0) = true))
    (hop : B.rd s c.pc = some op) (hex : exec ⟨B.rd s⟩ c { vram := v } op = (c', p, true))
    (i : Nat) (hi0 : 0 < i) (hi : i < p.n) (y : Cpu × M)
    (hy : busRun B v irqs i (finalize c, s) = some y) :
    Good (FarRegs (fetched c op)) op y.1 := by
  have hd : dispatch ⟨B.rd s⟩ { fetched c op with opcode := op } { vram := v } op = (c', p, true) := by
    have e : ({ fetched c op with opcode := op } : Cpu) = fetched c op := rfl
    rw [e]
    have h : ∀ r : R, (r.1, r.2.1, r.2.2 && decide (r.2.1.n > 0)) = (c', p, true) →
        r = (c', p, true) := by
      intro r h
      obtain ⟨x, y, z⟩ := r
      simp only [Prod.mk.injEq, Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, _⟩ := h
      subst h1 h2 h3
      rfl
    exact h (dispatch ⟨B.rd s⟩ (fetched c op) { vram := v } op) hex
  have g := goal_in op M B v irqs s (fetched c op) c.pc op c' p hd
  have first : Cpu.clock (finalize c) op (irqs 0) =
      exec_with (fun x => fetch_inner x op (irqs 0)) (started (fetched c op) c.pc op) op (irqs 0) := by
    have nodisp : ¬((finalize c).ime && (irqs 0).pending &&& 0x1F != 0) = true := by
      rw [Bool.and_eq_true]; exact hirq
    have st : start_instr (finalize c) op = started (fetched c op) c.pc op := by
      unfold start_instr started fetched finalize
      cases h : c.ime_scheduled <;> simp [hhb, h]
    show fetch_done (finalize c) op (irqs 0) = _
    unfold fetch_done fetch_with
    rw [if_neg nodisp, st]
  have t : Trace (Good (FarRegs (fetched c op)) op) B v irqs p.n (finalize c, s) := by
    obtain ⟨m, hm⟩ : ∃ m, p.n = m + 1 := ⟨p.n - 1, by omega⟩
    have step : busStep B v (irqs 0) (finalize c, s) = some (Cpu.clock (finalize c) op (irqs 0), s) := by
      unfold busStep
      show (match B.rd s c.pc with
        | some d => some (Cpu.clock (finalize c) d (irqs 0), s)
        | none => none) = _
      rw [hop]
    rw [hm]
    unfold Trace
    rw [step, first]
    unfold Inside at g
    rw [hm, Nat.add_sub_cancel] at g
    exact g
  exact trace_at _ B v i p.n irqs _ y t hi0 hi hy

theorem far_of_near {v : UInt16} (h : near_oam v = false) : Far v := by
  unfold near_oam at h
  have h := of_decide_eq_false h
  rw [UInt16.lt_iff_toNat_lt, UInt16.toNat_sub] at h
  change ¬ (65536 - 65021 + v.toNat) % 65536 < 261 at h
  have hv : v.toNat < 65536 := v.toBitVec.isLt
  unfold Far
  omega

end Ratboy.Quick.Block

namespace Ratboy.Quick.BlockCpu

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Cpu Ratboy.Quick.Behind Ratboy.Quick.Lib Ratboy.Quick.Loop
open Ratboy.Quick.Assembly Ratboy.Quick.CaseCart Ratboy.Quick.AssemblyW Ratboy.Quick.CaseIo
  Ratboy.Quick.CaseBlock Ratboy.Quick.CaseBlockW Ratboy.Quick.CaseRunBlk
open Ratboy.Quick.Block (finalize busStep busRun)

variable {P A : Type} [LibPpu P] [QuickApu A]

/-- The CPU half of `PlainCond` at an M-cycle inside a block. -/
def InnerOk (gb : Gb P A) (c : Cpu.Cpu) : Prop :=
  (c.phase = .fetch ∨ (c.phase = .exec ∧ c.opcode ≠ 0x76 ∧ c.opcode ≠ 0x10)) ∧
  (gb.config.model = .Dmg → ∀ x, c.idu_addr = some x → x.toNat < 0xFE00 ∨ 0xFEFF < x.toNat)

/-- **Every M-cycle of a block is at such a CPU.** -/
theorem blk_inner (q : Loop.Quick) (gb : Gb P A) (limit room : UInt64) (single : Bool)
    (hfin : Block.finalize gb.cpu = gb.cpu) (k : Nat) (gb' : Gb P A)
    (hb : blk q gb (m_ticks gb) limit room (gb.ie &&& gb.iflag &&& 0x1F) single = (k, gb')) :
    ∀ j, j < k → InnerOk gb (msteps q (vram_base gb) j gb).cpu := by
  refine (blk_ind q gb limit room single hfin k gb' hb
    (fun n => ∀ j, j < n → InnerOk gb (msteps q (vram_base gb) j gb).cpu)
    (fun j hj => absurd hj (Nat.not_lt_zero j)) ?_).1
  intro s total count c' p I _ r a hn _ j hj
  by_cases hlt : j < total
  · exact r j hlt
  obtain ⟨i, rfl⟩ : ∃ i, j = total + i := ⟨j - total, by omega⟩
  have hi : i < p.n := by omega
  obtain ⟨v, op, hop, hex⟩ := a.exec
  have regs : gb.config.model = .Dmg → Block.FarRegs (Block.fetched s.c op) ∧ Block.Far s.c.pc := by
    intro hm
    have hd : (env q gb (m_ticks gb) limit room (gb.ie &&& gb.iflag &&& 0x1F) single).dmg = true := by
      show (!(gb.config.model == .Cgb)) = true
      rw [hm]; rfl
    have o := a.oam
    rw [hd, Bool.true_and] at o
    have o := Bool.eq_false_iff.mpr o
    unfold Block.may_hit_oam at o
    simp only [Bool.or_eq_false_iff] at o
    obtain ⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩ := o
    have f := Block.far_of_near o1
    have e : (Block.fetched s.c op).pc - 1 = s.c.pc ∧ (Block.fetched s.c op).sp = s.c.sp ∧
        (Block.fetched s.c op).b = s.c.b ∧ (Block.fetched s.c op).c = s.c.c ∧
        (Block.fetched s.c op).d = s.c.d ∧ (Block.fetched s.c op).e = s.c.e ∧
        (Block.fetched s.c op).h = s.c.h ∧ (Block.fetched s.c op).l = s.c.l := by
      unfold Block.fetched
      cases s.c.ime_scheduled <;>
        exact ⟨UInt16.add_sub_cancel _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := e
    refine ⟨?_, f⟩
    unfold Block.FarRegs
    rw [e1, e2, e3, e4, e5, e6, e7, e8]
    exact ⟨f, Block.far_of_near o2, Block.far_of_near o3, Block.far_of_near o4,
      Block.far_of_near o5⟩
  rw [msteps_add]
  cases i with
  | zero =>
    show InnerOk gb (msteps q (vram_base gb) total gb).cpu
    rw [I.cpu]
    refine ⟨Or.inl rfl, fun hm x hx => ?_⟩
    have e : s.c.pc = x := Option.some.inj hx
    exact e ▸ Block.out0 (regs hm).2
  | succ i =>
    have hirq : ¬(s.c.ime = true ∧ (((irq_of gb).pending &&& 0x1F) != 0) = true) := by
      intro ⟨x, y⟩
      apply a.ime
      have z : (irq_of gb).pending &&& 0x1F = gb.ie &&& gb.iflag &&& 0x1F := and_idem31 _
      rw [z] at y
      show (s.c.ime && (gb.ie &&& gb.iflag &&& 0x1F) != 0) = true
      rw [x, y]; rfl
    have hrun := (Block.block_eq (bus q (vram_base gb)) v (fun _ => irq_of gb) s.g s.c c' p op
      I.halt_bug hirq hop hex).2
    obtain ⟨y, hy⟩ := Block.busRun_prefix _ _ (i + 1) _ _ _ _ hrun (by omega)
    have g := Block.instr_at (bus q (vram_base gb)) v (fun _ => irq_of gb) s.g s.c c' p op
      I.halt_bug hirq hop hex (i + 1) (Nat.succ_pos _) hi y hy
    have hirqg : irq_of (msteps q (vram_base gb) total gb) = irq_of gb := by
      unfold irq_of; rw [I.ie, I.iflag]
    rw [← I.cpu] at hy hrun
    obtain ⟨cf, mf⟩ := y
    have hc := (msteps_run q (vram_base gb) v (irq_of gb) (i + 1) _ s.g cf mf (Nat.succ_pos _)
      I.mem hirqg hy).2.1
    have hph := run_exec q (vram_base gb) v (irq_of gb) p.n _ s.g _ _ I.mem hirqg hrun (i + 1)
      (Nat.succ_pos _) hi
    have nh := Block.exec_no_halt _ _ _ _ _ _ hex
    refine ⟨Or.inr ⟨hph, ?_, ?_⟩, fun hm => ?_⟩
    · rw [hc, g.1]; exact nh.1
    · rw [hc, g.1]; exact nh.2
    · rw [hc]; exact g.2 (regs hm).1

end Ratboy.Quick.BlockCpu
