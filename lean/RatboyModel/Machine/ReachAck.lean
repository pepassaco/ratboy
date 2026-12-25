/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Cpu.Core
/-! The CPU's `irq_ack` (the IF bit handed to the console) changes only in `acknowledge`, which
runs only in the interrupt phase. So a `Cpu.clock` outside that phase leaves `irq_ack` alone. -/

namespace Ratboy.Cpu

local macro "ack_keeps " f:ident : tactic =>
  `(tactic| (unfold $f:ident; (try dsimp only); all_goals ((repeat' split) <;> (first | rfl | (simp [*]; done)))))

@[local simp] theorem idle_ack (c : Cpu) : (idle c).irq_ack = c.irq_ack := by ack_keeps idle
@[local simp] theorem read_ack (c : Cpu) (a : UInt16) : (read c a).irq_ack = c.irq_ack := by ack_keeps read
@[local simp] theorem write_ack (c : Cpu) (a : UInt16) (v : UInt8) : (write c a v).irq_ack = c.irq_ack := by
  ack_keeps write
@[local simp] theorem read_imm_ack (c : Cpu) : (read_imm c).irq_ack = c.irq_ack := by ack_keeps read_imm
@[local simp] theorem pop_ack (c : Cpu) : (pop c).irq_ack = c.irq_ack := by ack_keeps pop
@[local simp] theorem push_ack (c : Cpu) (v : UInt8) : (push c v).irq_ack = c.irq_ack := by ack_keeps push
@[local simp] theorem finish_ack (c : Cpu) : (finish c).irq_ack = c.irq_ack := by ack_keeps finish
@[local simp] theorem wait_ack (c : Cpu) (p : Phase) : (wait c p).irq_ack = c.irq_ack := by ack_keeps wait
@[local simp] theorem lock_ack (c : Cpu) : (lock c).irq_ack = c.irq_ack := by ack_keeps lock
@[local simp] theorem set_rr_ack (c : Cpu) (n : UInt8) (v : UInt16) : (set_rr c n v).irq_ack = c.irq_ack := by
  ack_keeps set_rr
@[local simp] theorem set_r_ack (c : Cpu) (n v : UInt8) : (set_r c n v).irq_ack = c.irq_ack := by
  ack_keeps set_r
@[local simp] theorem add_ack (c : Cpu) (v k : UInt8) : (add c v k).irq_ack = c.irq_ack := by ack_keeps add
@[local simp] theorem sub_ack (c : Cpu) (v k : UInt8) : (sub c v k).1.irq_ack = c.irq_ack := by ack_keeps sub
@[local simp] theorem set_a_ack (r : Cpu × UInt8) : (set_a r).irq_ack = r.1.irq_ack := by ack_keeps set_a
@[local simp] theorem logic_ack (c : Cpu) (v : UInt8) (h : Bool) : (logic c v h).irq_ack = c.irq_ack := by
  ack_keeps logic
@[local simp] theorem arith_ack (c : Cpu) (o v : UInt8) : (arith c o v).irq_ack = c.irq_ack := by
  ack_keeps arith
@[local simp] theorem inc_ack (c : Cpu) (v : UInt8) : (inc c v).1.irq_ack = c.irq_ack := by ack_keeps inc
@[local simp] theorem dec_ack (c : Cpu) (v : UInt8) : (dec c v).1.irq_ack = c.irq_ack := by ack_keeps dec
@[local simp] theorem add_hl_alu_ack (c : Cpu) (v : UInt16) : (add_hl_alu c v).irq_ack = c.irq_ack := by
  ack_keeps add_hl_alu
@[local simp] theorem sp_offset_ack (c : Cpu) (e : UInt8) : (sp_offset c e).1.irq_ack = c.irq_ack := by
  ack_keeps sp_offset
@[local simp] theorem daa_ack (c : Cpu) : (daa c).irq_ack = c.irq_ack := by ack_keeps daa
@[local simp] theorem shift_ack (c : Cpu) (o v : UInt8) : (shift c o v).1.irq_ack = c.irq_ack := by
  ack_keeps shift
@[local simp] theorem bit_ack (c : Cpu) (n v : UInt8) : (bit c n v).irq_ack = c.irq_ack := by ack_keeps bit
@[local simp] theorem apply_cb_ack (c : Cpu) (v : UInt8) : (apply_cb c v).1.irq_ack = c.irq_ack := by
  ack_keeps apply_cb
@[local simp] theorem step_value_ack (c : Cpu) (v : UInt8) (d : Bool) :
    (step_value c v d).1.irq_ack = c.irq_ack := by ack_keeps step_value

@[local simp] theorem int_begin_ack (c : Cpu) : (int_begin c).irq_ack = c.irq_ack := by ack_keeps int_begin
@[local simp] theorem halt_hw_ack (c : Cpu) (i : Irq) : (halt_hw c i).irq_ack = c.irq_ack := by
  ack_keeps halt_hw
@[local simp] theorem start_instr_ack (c : Cpu) (d : UInt8) : (start_instr c d).irq_ack = c.irq_ack := by
  ack_keeps start_instr

@[local simp] theorem alu_imm_ack (c : Cpu) (d : UInt8) : (alu_imm c d).irq_ack = c.irq_ack := by ack_keeps alu_imm
@[local simp] theorem rst_ack (c : Cpu) : (rst c).irq_ack = c.irq_ack := by ack_keeps rst
@[local simp] theorem push_rr_ack (c : Cpu) : (push_rr c).irq_ack = c.irq_ack := by ack_keeps push_rr
@[local simp] theorem call_ack (c : Cpu) (d : UInt8) (t : Bool) : (call c d t).irq_ack = c.irq_ack := by
  ack_keeps call
@[local simp] theorem call_cond_ack (c : Cpu) (d : UInt8) : (call_cond c d).irq_ack = c.irq_ack := by
  ack_keeps call_cond
@[local simp] theorem ret_cond_ack (c : Cpu) (d : UInt8) : (ret_cond c d).irq_ack = c.irq_ack := by
  ack_keeps ret_cond
@[local simp] theorem high_imm_ack (c : Cpu) (d : UInt8) (l : Bool) : (high_imm c d l).irq_ack = c.irq_ack := by
  ack_keeps high_imm
@[local simp] theorem add_sp_ack (c : Cpu) (d : UInt8) : (add_sp c d).irq_ack = c.irq_ack := by ack_keeps add_sp
@[local simp] theorem load_hl_sp_ack (c : Cpu) (d : UInt8) : (load_hl_sp c d).irq_ack = c.irq_ack := by
  ack_keeps load_hl_sp
@[local simp] theorem ret_ack (c : Cpu) (d : UInt8) (e : Bool) : (ret c d e).irq_ack = c.irq_ack := by
  ack_keeps ret
@[local simp] theorem pop_rr_ack (c : Cpu) (d : UInt8) : (pop_rr c d).irq_ack = c.irq_ack := by ack_keeps pop_rr
@[local simp] theorem high_c_ack (c : Cpu) (d : UInt8) (l : Bool) : (high_c c d l).irq_ack = c.irq_ack := by
  ack_keeps high_c
@[local simp] theorem absolute_ack (c : Cpu) (d : UInt8) (l : Bool) : (absolute c d l).irq_ack = c.irq_ack := by
  ack_keeps absolute
@[local simp] theorem jump_ack (c : Cpu) (d : UInt8) (t : Bool) : (jump c d t).irq_ack = c.irq_ack := by
  ack_keeps jump
@[local simp] theorem exec_cb_ack (c : Cpu) (d : UInt8) : (exec_cb c d).irq_ack = c.irq_ack := by
  ack_keeps exec_cb
@[local simp] theorem row0_ack (c : Cpu) (d : UInt8) : (row0 c d).irq_ack = c.irq_ack := by ack_keeps row0
@[local simp] theorem row1_ack (c : Cpu) (d : UInt8) : (row1 c d).irq_ack = c.irq_ack := by ack_keeps row1
@[local simp] theorem row2_ack (c : Cpu) (d : UInt8) : (row2 c d).irq_ack = c.irq_ack := by ack_keeps row2
@[local simp] theorem row3_ack (c : Cpu) (d : UInt8) : (row3 c d).irq_ack = c.irq_ack := by ack_keeps row3
@[local simp] theorem row5_ack (c : Cpu) (d : UInt8) : (row5 c d).irq_ack = c.irq_ack := by ack_keeps row5
@[local simp] theorem exec_ctl_ack (c : Cpu) (d : UInt8) : (exec_ctl c d).irq_ack = c.irq_ack := by
  ack_keeps exec_ctl
@[local simp] theorem exec_arith_ack (c : Cpu) (d : UInt8) : (exec_arith c d).irq_ack = c.irq_ack := by
  ack_keeps exec_arith
@[local simp] theorem store_sp_ack (c : Cpu) (d : UInt8) : (store_sp c d).irq_ack = c.irq_ack := by
  ack_keeps store_sp
@[local simp] theorem jr_ack (c : Cpu) (d : UInt8) : (jr c d).irq_ack = c.irq_ack := by ack_keeps jr
@[local simp] theorem stop_ack (c : Cpu) (i : Irq) : (stop c i).irq_ack = c.irq_ack := by ack_keeps stop
@[local simp] theorem row0_low_ack (c : Cpu) (d : UInt8) (i : Irq) : (row0_low c d i).irq_ack = c.irq_ack := by
  ack_keeps row0_low
@[local simp] theorem load_rr_ack (c : Cpu) (d : UInt8) : (load_rr c d).irq_ack = c.irq_ack := by
  ack_keeps load_rr
@[local simp] theorem add_hl_ack (c : Cpu) : (add_hl c).irq_ack = c.irq_ack := by ack_keeps add_hl
@[local simp] theorem load_indirect_ack (c : Cpu) (d : UInt8) : (load_indirect c d).irq_ack = c.irq_ack := by
  ack_keeps load_indirect
@[local simp] theorem inc_rr_ack (c : Cpu) : (inc_rr c).irq_ack = c.irq_ack := by ack_keeps inc_rr
@[local simp] theorem inc_dec_ack (c : Cpu) (d : UInt8) (w : Bool) : (inc_dec c d w).irq_ack = c.irq_ack := by
  ack_keeps inc_dec
@[local simp] theorem load_imm_ack (c : Cpu) (d : UInt8) : (load_imm c d).irq_ack = c.irq_ack := by
  ack_keeps load_imm
@[local simp] theorem accumulator_ack (c : Cpu) : (accumulator c).irq_ack = c.irq_ack := by ack_keeps accumulator
@[local simp] theorem exec_low_ack (c : Cpu) (d : UInt8) (i : Irq) : (exec_low c d i).irq_ack = c.irq_ack := by
  ack_keeps exec_low

/-- HALT: the `again` argument is the only place an opcode fetch can enter, so it is assumed. -/
theorem halt_ack (again : Cpu → Cpu) (ha : ∀ x : Cpu, (again x).irq_ack = x.irq_ack) (c : Cpu) (i : Irq) :
    (halt again c i).irq_ack = c.irq_ack := by
  unfold halt; (try dsimp only); all_goals ((repeat' split) <;> (first | rfl | (simp [*]; done)))

theorem exec_load_ack (again : Cpu → Cpu) (ha : ∀ x : Cpu, (again x).irq_ack = x.irq_ack) (c : Cpu)
    (d : UInt8) (i : Irq) : (exec_load again c d i).irq_ack = c.irq_ack := by
  unfold exec_load; (try dsimp only); all_goals ((repeat' split) <;> (first | rfl | (simp [*, halt_ack again ha]; done)))

theorem exec_with_ack (again : Cpu → Cpu) (ha : ∀ x : Cpu, (again x).irq_ack = x.irq_ack) (c : Cpu)
    (d : UInt8) (i : Irq) : (exec_with again c d i).irq_ack = c.irq_ack := by
  unfold exec_with; (try dsimp only); all_goals ((repeat' split) <;> (first | rfl | (simp [*, exec_load_ack again ha]; done)))

theorem fetch_with_ack (again : Cpu → Cpu) (ha : ∀ x : Cpu, (again x).irq_ack = x.irq_ack) (c : Cpu)
    (d : UInt8) (i : Irq) : (fetch_with again c d i).irq_ack = c.irq_ack := by
  unfold fetch_with; (try dsimp only); all_goals ((repeat' split) <;> (first | rfl | (simp [*, exec_with_ack again ha]; done)))

theorem fetch_inner_ack (c : Cpu) (d : UInt8) (i : Irq) : (fetch_inner c d i).irq_ack = c.irq_ack :=
  fetch_with_ack (fun x => x) (fun _ => rfl) c d i

theorem exec_ack (c : Cpu) (d : UInt8) (i : Irq) : (exec c d i).irq_ack = c.irq_ack :=
  exec_with_ack (fun x => fetch_inner x d i) (fun x => fetch_inner_ack x d i) c d i

theorem fetch_done_ack (c : Cpu) (d : UInt8) (i : Irq) : (fetch_done c d i).irq_ack = c.irq_ack :=
  fetch_with_ack (fun x => fetch_inner x d i) (fun x => fetch_inner_ack x d i) c d i

theorem halted_done_ack (c : Cpu) (i : Irq) : (halted_done c i).irq_ack = c.irq_ack := by
  unfold halted_done
  split
  · exact finish_ack c
  · rfl

/-- **`Cpu.clock` leaves `irq_ack` unchanged outside the interrupt phase.** -/
theorem clock_ack (c : Cpu) (d : UInt8) (i : Irq) (h : c.phase ≠ .interrupt) :
    (clock c d i).irq_ack = c.irq_ack := by
  unfold clock
  split
  · exact fetch_done_ack c d i
  · exact exec_ack c d i
  · rename_i e
    exact absurd e h
  · exact halted_done_ack c i
  · rfl
  · rfl

end Ratboy.Cpu
