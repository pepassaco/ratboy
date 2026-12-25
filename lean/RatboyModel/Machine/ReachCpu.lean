/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Cpu.Core
/-! A CPU that halts has idle pins and no pending IDU address: every path of `Cpu.clock` into the
halted phase ends in an internal cycle. -/

namespace Ratboy.Cpu

/-- Halted means idle pins and no IDU address. -/
def HaltOk (c : Cpu) : Prop := c.phase = .halted → c.next = .idle ∧ c.idu_addr = none

theorem ok_of_phase {c : Cpu} (h : c.phase ≠ .halted) : HaltOk c := fun k => absurd k h

theorem ok_idle (c : Cpu) : HaltOk (idle c) := fun _ => ⟨rfl, rfl⟩
theorem ok_finish (c : Cpu) : HaltOk (finish c) := fun k => Phase.noConfusion k
theorem ok_wait (c : Cpu) (p : Phase) : HaltOk (wait c p) := fun _ => ⟨rfl, rfl⟩
theorem ok_lock (c : Cpu) : HaltOk (lock c) := fun _ => ⟨rfl, rfl⟩

@[local simp] theorem idle_phase (c : Cpu) : (idle c).phase = c.phase := rfl
@[local simp] theorem read_phase (c : Cpu) (a : UInt16) : (read c a).phase = c.phase := rfl
@[local simp] theorem write_phase (c : Cpu) (a : UInt16) (v : UInt8) : (write c a v).phase = c.phase := rfl
@[local simp] theorem read_imm_phase (c : Cpu) : (read_imm c).phase = c.phase := rfl
@[local simp] theorem pop_phase (c : Cpu) : (pop c).phase = c.phase := rfl
@[local simp] theorem push_phase (c : Cpu) (v : UInt8) : (push c v).phase = c.phase := rfl

macro "phase_keeps " f:ident : tactic =>
  `(tactic| (unfold $f:ident; (try dsimp only); all_goals ((repeat' split) <;> (first | rfl | (simp [*]; done)))))

@[local simp] theorem set_rr_phase (c : Cpu) (n : UInt8) (v : UInt16) : (set_rr c n v).phase = c.phase := by
  phase_keeps set_rr
@[local simp] theorem set_r_phase (c : Cpu) (n v : UInt8) : (set_r c n v).phase = c.phase := by
  phase_keeps set_r
@[local simp] theorem add_phase (c : Cpu) (v k : UInt8) : (add c v k).phase = c.phase := by phase_keeps add
@[local simp] theorem sub_phase (c : Cpu) (v k : UInt8) : (sub c v k).1.phase = c.phase := by phase_keeps sub
@[local simp] theorem set_a_phase (r : Cpu × UInt8) : (set_a r).phase = r.1.phase := by phase_keeps set_a
@[local simp] theorem logic_phase (c : Cpu) (v : UInt8) (h : Bool) : (logic c v h).phase = c.phase := by
  phase_keeps logic
@[local simp] theorem arith_phase (c : Cpu) (o v : UInt8) : (arith c o v).phase = c.phase := by
  phase_keeps arith
@[local simp] theorem inc_phase (c : Cpu) (v : UInt8) : (inc c v).1.phase = c.phase := by phase_keeps inc
@[local simp] theorem dec_phase (c : Cpu) (v : UInt8) : (dec c v).1.phase = c.phase := by phase_keeps dec
@[local simp] theorem add_hl_alu_phase (c : Cpu) (v : UInt16) : (add_hl_alu c v).phase = c.phase := by
  phase_keeps add_hl_alu
@[local simp] theorem sp_offset_phase (c : Cpu) (e : UInt8) : (sp_offset c e).1.phase = c.phase := by
  phase_keeps sp_offset
@[local simp] theorem daa_phase (c : Cpu) : (daa c).phase = c.phase := by phase_keeps daa
@[local simp] theorem shift_phase (c : Cpu) (o v : UInt8) : (shift c o v).1.phase = c.phase := by
  phase_keeps shift
@[local simp] theorem bit_phase (c : Cpu) (n v : UInt8) : (bit c n v).phase = c.phase := by phase_keeps bit
@[local simp] theorem apply_cb_phase (c : Cpu) (v : UInt8) : (apply_cb c v).1.phase = c.phase := by
  phase_keeps apply_cb
@[local simp] theorem step_value_phase (c : Cpu) (v : UInt8) (d : Bool) :
    (step_value c v d).1.phase = c.phase := by phase_keeps step_value

/-- Every branch of an instruction: an internal cycle, a fetch, a wait, a lock, another
instruction already shown, or a phase that stays the one it was. -/
macro "halt_ok " f:ident "[" ls:term,* "]" : tactic =>
  `(tactic| (unfold $f:ident; (try dsimp only); all_goals ((repeat' split) <;>
      (first
        | exact ok_idle _
        | exact ok_finish _
        | exact ok_wait _ _
        | exact ok_lock _
        $[| (refine $ls ?_ <;> (simp [*]; done))]*
        $[| exact $ls]*
        | (refine ok_of_phase ?_; (simp [*]; done))))))

theorem alu_imm_ok (c : Cpu) (d : UInt8) (h : c.phase ≠ .halted) : HaltOk (alu_imm c d) := by
  halt_ok alu_imm []
theorem rst_ok (c : Cpu) (h : c.phase ≠ .halted) : HaltOk (rst c) := by halt_ok rst []
theorem push_rr_ok (c : Cpu) (h : c.phase ≠ .halted) : HaltOk (push_rr c) := by halt_ok push_rr []
theorem call_ok (c : Cpu) (d : UInt8) (t : Bool) (h : c.phase ≠ .halted) : HaltOk (call c d t) := by
  halt_ok call []
theorem call_cond_ok (c : Cpu) (d : UInt8) (h : c.phase ≠ .halted) : HaltOk (call_cond c d) := by
  halt_ok call_cond [call_ok _ _ _]
theorem ret_cond_ok (c : Cpu) (d : UInt8) (h : c.phase ≠ .halted) : HaltOk (ret_cond c d) := by
  halt_ok ret_cond []
theorem high_imm_ok (c : Cpu) (d : UInt8) (l : Bool) (h : c.phase ≠ .halted) :
    HaltOk (high_imm c d l) := by halt_ok high_imm []
theorem add_sp_ok (c : Cpu) (d : UInt8) (h : c.phase ≠ .halted) : HaltOk (add_sp c d) := by
  halt_ok add_sp []
theorem load_hl_sp_ok (c : Cpu) (d : UInt8) (h : c.phase ≠ .halted) : HaltOk (load_hl_sp c d) := by
  halt_ok load_hl_sp []
theorem ret_ok (c : Cpu) (d : UInt8) (e : Bool) (h : c.phase ≠ .halted) : HaltOk (ret c d e) := by
  halt_ok ret []
theorem pop_rr_ok (c : Cpu) (d : UInt8) (h : c.phase ≠ .halted) : HaltOk (pop_rr c d) := by
  halt_ok pop_rr []
theorem high_c_ok (c : Cpu) (d : UInt8) (l : Bool) (h : c.phase ≠ .halted) :
    HaltOk (high_c c d l) := by halt_ok high_c []
theorem absolute_ok (c : Cpu) (d : UInt8) (l : Bool) (h : c.phase ≠ .halted) :
    HaltOk (absolute c d l) := by halt_ok absolute []
theorem jump_ok (c : Cpu) (d : UInt8) (t : Bool) (h : c.phase ≠ .halted) : HaltOk (jump c d t) := by
  halt_ok jump []
theorem exec_cb_ok (c : Cpu) (d : UInt8) (h : c.phase ≠ .halted) : HaltOk (exec_cb c d) := by
  halt_ok exec_cb []
theorem row0_ok (c : Cpu) (d : UInt8) (h : c.phase ≠ .halted) : HaltOk (row0 c d) := by
  halt_ok row0 [ret_cond_ok _ _, high_imm_ok _ _ _, add_sp_ok _ _, load_hl_sp_ok _ _]
theorem row1_ok (c : Cpu) (d : UInt8) (h : c.phase ≠ .halted) : HaltOk (row1 c d) := by
  halt_ok row1 [ret_ok _ _ _, pop_rr_ok _ _]
theorem row2_ok (c : Cpu) (d : UInt8) (h : c.phase ≠ .halted) : HaltOk (row2 c d) := by
  halt_ok row2 [high_c_ok _ _ _, absolute_ok _ _ _, jump_ok _ _ _]
theorem row3_ok (c : Cpu) (d : UInt8) (h : c.phase ≠ .halted) : HaltOk (row3 c d) := by
  halt_ok row3 [exec_cb_ok _ _, jump_ok _ _ _]
theorem row5_ok (c : Cpu) (d : UInt8) (h : c.phase ≠ .halted) : HaltOk (row5 c d) := by
  halt_ok row5 [push_rr_ok _, call_ok _ _ _]
theorem exec_ctl_ok (c : Cpu) (d : UInt8) (h : c.phase ≠ .halted) : HaltOk (exec_ctl c d) := by
  halt_ok exec_ctl [row0_ok _ _, row1_ok _ _, row2_ok _ _, row3_ok _ _, call_cond_ok _ _,
    row5_ok _ _, alu_imm_ok _ _, rst_ok _]
theorem exec_arith_ok (c : Cpu) (d : UInt8) (h : c.phase ≠ .halted) : HaltOk (exec_arith c d) := by
  halt_ok exec_arith []

theorem store_sp_ok (c : Cpu) (d : UInt8) (h : c.phase ≠ .halted) : HaltOk (store_sp c d) := by
  halt_ok store_sp []
theorem jr_ok (c : Cpu) (d : UInt8) (h : c.phase ≠ .halted) : HaltOk (jr c d) := by halt_ok jr []
theorem stop_ok (c : Cpu) (i : Irq) (h : c.phase ≠ .halted) : HaltOk (stop c i) := by halt_ok stop []
theorem row0_low_ok (c : Cpu) (d : UInt8) (i : Irq) (h : c.phase ≠ .halted) :
    HaltOk (row0_low c d i) := by halt_ok row0_low [store_sp_ok _ _, stop_ok _ _, jr_ok _ _]
theorem load_rr_ok (c : Cpu) (d : UInt8) (h : c.phase ≠ .halted) : HaltOk (load_rr c d) := by
  halt_ok load_rr []
theorem add_hl_ok (c : Cpu) (h : c.phase ≠ .halted) : HaltOk (add_hl c) := by halt_ok add_hl []
theorem load_indirect_ok (c : Cpu) (d : UInt8) (h : c.phase ≠ .halted) :
    HaltOk (load_indirect c d) := by halt_ok load_indirect []
theorem inc_rr_ok (c : Cpu) (h : c.phase ≠ .halted) : HaltOk (inc_rr c) := by halt_ok inc_rr []
theorem inc_dec_ok (c : Cpu) (d : UInt8) (w : Bool) (h : c.phase ≠ .halted) :
    HaltOk (inc_dec c d w) := by halt_ok inc_dec []
theorem load_imm_ok (c : Cpu) (d : UInt8) (h : c.phase ≠ .halted) : HaltOk (load_imm c d) := by
  halt_ok load_imm []
theorem accumulator_ok (c : Cpu) (h : c.phase ≠ .halted) : HaltOk (accumulator c) := by
  halt_ok accumulator []
theorem exec_low_ok (c : Cpu) (d : UInt8) (i : Irq) (h : c.phase ≠ .halted) :
    HaltOk (exec_low c d i) := by
  halt_ok exec_low [row0_low_ok _ _ _, load_rr_ok _ _, add_hl_ok _, load_indirect_ok _ _,
    inc_rr_ok _, inc_dec_ok _ _ _, load_imm_ok _ _, accumulator_ok _]

theorem int_begin_ok (c : Cpu) (h : c.phase ≠ .halted) : HaltOk (int_begin c) := by
  halt_ok int_begin []
theorem halt_hw_ok (c : Cpu) (i : Irq) (h : c.phase ≠ .halted) : HaltOk (halt_hw c i) := by
  halt_ok halt_hw []
theorem halt_ok' (again : Cpu → Cpu) (ha : ∀ x : Cpu, x.phase ≠ .halted → HaltOk (again x))
    (c : Cpu) (i : Irq) (h : c.phase ≠ .halted) : HaltOk (halt again c i) := by
  halt_ok halt [halt_hw_ok _ _, int_begin_ok _, ha _]
theorem exec_load_ok (again : Cpu → Cpu) (ha : ∀ x : Cpu, x.phase ≠ .halted → HaltOk (again x))
    (c : Cpu) (d : UInt8) (i : Irq) (h : c.phase ≠ .halted) : HaltOk (exec_load again c d i) := by
  halt_ok exec_load [halt_ok' again ha _ _]
theorem exec_with_ok (again : Cpu → Cpu) (ha : ∀ x : Cpu, x.phase ≠ .halted → HaltOk (again x))
    (c : Cpu) (d : UInt8) (i : Irq) (h : c.phase ≠ .halted) : HaltOk (exec_with again c d i) := by
  halt_ok exec_with [exec_low_ok _ _ _, exec_load_ok again ha _ _ _, exec_arith_ok _ _, exec_ctl_ok _ _]

theorem start_instr_phase (c : Cpu) (d : UInt8) : (start_instr c d).phase = .exec := rfl

theorem fetch_with_ok (again : Cpu → Cpu) (ha : ∀ x : Cpu, x.phase ≠ .halted → HaltOk (again x))
    (c : Cpu) (d : UInt8) (i : Irq) (h : c.phase ≠ .halted) : HaltOk (fetch_with again c d i) := by
  unfold fetch_with
  split
  · exact int_begin_ok c h
  · refine exec_with_ok again ha _ _ _ ?_
    rw [start_instr_phase]; decide
theorem fetch_inner_ok (c : Cpu) (d : UInt8) (i : Irq) (h : c.phase ≠ .halted) :
    HaltOk (fetch_inner c d i) :=
  fetch_with_ok (fun x => x) (fun _ hx => ok_of_phase hx) c d i h
theorem int_step_ok (c : Cpu) (i : Irq) (h : c.phase ≠ .halted) : HaltOk (int_step c i) := by
  halt_ok int_step []

/-- **`Cpu.clock` keeps a halted CPU's pins idle.** -/
theorem clock_ok (c : Cpu) (d : UInt8) (i : Irq) (h : HaltOk c) : HaltOk (clock c d i) := by
  unfold clock
  split
  · rename_i e
    have n : c.phase ≠ .halted := by rw [e]; decide
    exact fetch_with_ok _ (fun x hx => fetch_inner_ok x d i hx) c d i n
  · rename_i e
    have n : c.phase ≠ .halted := by rw [e]; decide
    exact exec_with_ok _ (fun x hx => fetch_inner_ok x d i hx) c d i n
  · rename_i e
    exact int_step_ok c i (by rw [e]; decide)
  · unfold halted_done
    split
    · exact ok_finish c
    · exact h
  · exact h
  · exact h

end Ratboy.Cpu
