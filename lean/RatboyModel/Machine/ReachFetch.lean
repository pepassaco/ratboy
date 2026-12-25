/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.ReachCpu
/-! At an instruction fetch the pins read PC, the step is 0 and the IDU address is PC (none before
the first fetch of a console that starts at 0): every path of `Cpu.clock` into the fetch phase is
`finish`. The walk of `ReachCpu`. -/

namespace Ratboy.Cpu

/-- The facts of the fetch phase; `s`: the IDU address is there, as after any fetch. -/
def FetchOkS (s : Bool) (c : Cpu) : Prop :=
  c.phase = .fetch → c.next = .read c.pc ∧ c.step = 0 ∧
    (c.idu_addr = some c.pc ∨ s = false ∧ c.idu_addr = none ∧ c.pc = 0)

/-- The facts of the fetch phase, a console before its first fetch included. -/
abbrev FetchOk (c : Cpu) : Prop := FetchOkS false c

variable {s : Bool}

theorem fok_of_phase {c : Cpu} (h : c.phase ≠ .fetch) : FetchOkS s c := fun k => absurd k h
theorem fok_finish (c : Cpu) : FetchOkS s (finish c) := fun _ => ⟨rfl, rfl, .inl rfl⟩

@[local simp] theorem wait_phase' (c : Cpu) (p : Phase) : (wait c p).phase = p := rfl
@[local simp] theorem lock_phase' (c : Cpu) : (lock c).phase = .locked := rfl

@[local simp] theorem idle_phaseF (c : Cpu) : (idle c).phase = c.phase := rfl
@[local simp] theorem read_phaseF (c : Cpu) (a : UInt16) : (read c a).phase = c.phase := rfl
@[local simp] theorem write_phaseF (c : Cpu) (a : UInt16) (v : UInt8) : (write c a v).phase = c.phase := rfl
@[local simp] theorem read_imm_phaseF (c : Cpu) : (read_imm c).phase = c.phase := rfl
@[local simp] theorem pop_phaseF (c : Cpu) : (pop c).phase = c.phase := rfl
@[local simp] theorem push_phaseF (c : Cpu) (v : UInt8) : (push c v).phase = c.phase := rfl

macro "phase_keepsF " f:ident : tactic =>
  `(tactic| (unfold $f:ident; (try dsimp only); all_goals ((repeat' split) <;> (first | rfl | (simp [*]; done)))))

@[local simp] theorem set_rr_phaseF (c : Cpu) (n : UInt8) (v : UInt16) : (set_rr c n v).phase = c.phase := by
  phase_keepsF set_rr
@[local simp] theorem set_r_phaseF (c : Cpu) (n v : UInt8) : (set_r c n v).phase = c.phase := by
  phase_keepsF set_r
@[local simp] theorem add_phaseF (c : Cpu) (v k : UInt8) : (add c v k).phase = c.phase := by phase_keepsF add
@[local simp] theorem sub_phaseF (c : Cpu) (v k : UInt8) : (sub c v k).1.phase = c.phase := by phase_keepsF sub
@[local simp] theorem set_a_phaseF (r : Cpu × UInt8) : (set_a r).phase = r.1.phase := by phase_keepsF set_a
@[local simp] theorem logic_phaseF (c : Cpu) (v : UInt8) (h : Bool) : (logic c v h).phase = c.phase := by
  phase_keepsF logic
@[local simp] theorem arith_phaseF (c : Cpu) (o v : UInt8) : (arith c o v).phase = c.phase := by
  phase_keepsF arith
@[local simp] theorem inc_phaseF (c : Cpu) (v : UInt8) : (inc c v).1.phase = c.phase := by phase_keepsF inc
@[local simp] theorem dec_phaseF (c : Cpu) (v : UInt8) : (dec c v).1.phase = c.phase := by phase_keepsF dec
@[local simp] theorem add_hl_alu_phaseF (c : Cpu) (v : UInt16) : (add_hl_alu c v).phase = c.phase := by
  phase_keepsF add_hl_alu
@[local simp] theorem sp_offset_phaseF (c : Cpu) (e : UInt8) : (sp_offset c e).1.phase = c.phase := by
  phase_keepsF sp_offset
@[local simp] theorem daa_phaseF (c : Cpu) : (daa c).phase = c.phase := by phase_keepsF daa
@[local simp] theorem shift_phaseF (c : Cpu) (o v : UInt8) : (shift c o v).1.phase = c.phase := by
  phase_keepsF shift
@[local simp] theorem bit_phaseF (c : Cpu) (n v : UInt8) : (bit c n v).phase = c.phase := by phase_keepsF bit
@[local simp] theorem apply_cb_phaseF (c : Cpu) (v : UInt8) : (apply_cb c v).1.phase = c.phase := by
  phase_keepsF apply_cb
@[local simp] theorem step_value_phaseF (c : Cpu) (v : UInt8) (d : Bool) :
    (step_value c v d).1.phase = c.phase := by phase_keepsF step_value

macro "fetch_ok " f:ident "[" ls:term,* "]" : tactic =>
  `(tactic| (unfold $f:ident; (try dsimp only); all_goals ((repeat' split) <;>
      (first
        | exact fok_finish _
        $[| (refine $ls ?_ <;> (simp [*]; done))]*
        $[| exact $ls]*
        | (refine fok_of_phase ?_; (simp [*]; done))))))

theorem alu_imm_fok (c : Cpu) (d : UInt8) (h : c.phase ≠ .fetch) : FetchOkS s (alu_imm c d) := by
  fetch_ok alu_imm []
theorem rst_fok (c : Cpu) (h : c.phase ≠ .fetch) : FetchOkS s (rst c) := by fetch_ok rst []
theorem push_rr_fok (c : Cpu) (h : c.phase ≠ .fetch) : FetchOkS s (push_rr c) := by fetch_ok push_rr []
theorem call_fok (c : Cpu) (d : UInt8) (t : Bool) (h : c.phase ≠ .fetch) : FetchOkS s (call c d t) := by
  fetch_ok call []
theorem call_cond_fok (c : Cpu) (d : UInt8) (h : c.phase ≠ .fetch) : FetchOkS s (call_cond c d) := by
  fetch_ok call_cond [call_fok _ _ _]
theorem ret_cond_fok (c : Cpu) (d : UInt8) (h : c.phase ≠ .fetch) : FetchOkS s (ret_cond c d) := by
  fetch_ok ret_cond []
theorem high_imm_fok (c : Cpu) (d : UInt8) (l : Bool) (h : c.phase ≠ .fetch) :
    FetchOkS s (high_imm c d l) := by fetch_ok high_imm []
theorem add_sp_fok (c : Cpu) (d : UInt8) (h : c.phase ≠ .fetch) : FetchOkS s (add_sp c d) := by
  fetch_ok add_sp []
theorem load_hl_sp_fok (c : Cpu) (d : UInt8) (h : c.phase ≠ .fetch) : FetchOkS s (load_hl_sp c d) := by
  fetch_ok load_hl_sp []
theorem ret_fok (c : Cpu) (d : UInt8) (e : Bool) (h : c.phase ≠ .fetch) : FetchOkS s (ret c d e) := by
  fetch_ok ret []
theorem pop_rr_fok (c : Cpu) (d : UInt8) (h : c.phase ≠ .fetch) : FetchOkS s (pop_rr c d) := by
  fetch_ok pop_rr []
theorem high_c_fok (c : Cpu) (d : UInt8) (l : Bool) (h : c.phase ≠ .fetch) :
    FetchOkS s (high_c c d l) := by fetch_ok high_c []
theorem absolute_fok (c : Cpu) (d : UInt8) (l : Bool) (h : c.phase ≠ .fetch) :
    FetchOkS s (absolute c d l) := by fetch_ok absolute []
theorem jump_fok (c : Cpu) (d : UInt8) (t : Bool) (h : c.phase ≠ .fetch) : FetchOkS s (jump c d t) := by
  fetch_ok jump []
theorem exec_cb_fok (c : Cpu) (d : UInt8) (h : c.phase ≠ .fetch) : FetchOkS s (exec_cb c d) := by
  fetch_ok exec_cb []
theorem row0_fok (c : Cpu) (d : UInt8) (h : c.phase ≠ .fetch) : FetchOkS s (row0 c d) := by
  fetch_ok row0 [ret_cond_fok _ _, high_imm_fok _ _ _, add_sp_fok _ _, load_hl_sp_fok _ _]
theorem row1_fok (c : Cpu) (d : UInt8) (h : c.phase ≠ .fetch) : FetchOkS s (row1 c d) := by
  fetch_ok row1 [ret_fok _ _ _, pop_rr_fok _ _]
theorem row2_fok (c : Cpu) (d : UInt8) (h : c.phase ≠ .fetch) : FetchOkS s (row2 c d) := by
  fetch_ok row2 [high_c_fok _ _ _, absolute_fok _ _ _, jump_fok _ _ _]
theorem row3_fok (c : Cpu) (d : UInt8) (h : c.phase ≠ .fetch) : FetchOkS s (row3 c d) := by
  fetch_ok row3 [exec_cb_fok _ _, jump_fok _ _ _]
theorem row5_fok (c : Cpu) (d : UInt8) (h : c.phase ≠ .fetch) : FetchOkS s (row5 c d) := by
  fetch_ok row5 [push_rr_fok _, call_fok _ _ _]
theorem exec_ctl_fok (c : Cpu) (d : UInt8) (h : c.phase ≠ .fetch) : FetchOkS s (exec_ctl c d) := by
  fetch_ok exec_ctl [row0_fok _ _, row1_fok _ _, row2_fok _ _, row3_fok _ _, call_cond_fok _ _,
    row5_fok _ _, alu_imm_fok _ _, rst_fok _]
theorem exec_arith_fok (c : Cpu) (d : UInt8) (h : c.phase ≠ .fetch) : FetchOkS s (exec_arith c d) := by
  fetch_ok exec_arith []

theorem store_sp_fok (c : Cpu) (d : UInt8) (h : c.phase ≠ .fetch) : FetchOkS s (store_sp c d) := by
  fetch_ok store_sp []
theorem jr_fok (c : Cpu) (d : UInt8) (h : c.phase ≠ .fetch) : FetchOkS s (jr c d) := by fetch_ok jr []
theorem stop_fok (c : Cpu) (i : Irq) (h : c.phase ≠ .fetch) : FetchOkS s (stop c i) := by fetch_ok stop []
theorem row0_low_fok (c : Cpu) (d : UInt8) (i : Irq) (h : c.phase ≠ .fetch) :
    FetchOkS s (row0_low c d i) := by fetch_ok row0_low [store_sp_fok _ _, stop_fok _ _, jr_fok _ _]
theorem load_rr_fok (c : Cpu) (d : UInt8) (h : c.phase ≠ .fetch) : FetchOkS s (load_rr c d) := by
  fetch_ok load_rr []
theorem add_hl_fok (c : Cpu) (h : c.phase ≠ .fetch) : FetchOkS s (add_hl c) := by fetch_ok add_hl []
theorem load_indirect_fok (c : Cpu) (d : UInt8) (h : c.phase ≠ .fetch) :
    FetchOkS s (load_indirect c d) := by fetch_ok load_indirect []
theorem inc_rr_fok (c : Cpu) (h : c.phase ≠ .fetch) : FetchOkS s (inc_rr c) := by fetch_ok inc_rr []
theorem inc_dec_fok (c : Cpu) (d : UInt8) (w : Bool) (h : c.phase ≠ .fetch) :
    FetchOkS s (inc_dec c d w) := by fetch_ok inc_dec []
theorem load_imm_fok (c : Cpu) (d : UInt8) (h : c.phase ≠ .fetch) : FetchOkS s (load_imm c d) := by
  fetch_ok load_imm []
theorem accumulator_fok (c : Cpu) (h : c.phase ≠ .fetch) : FetchOkS s (accumulator c) := by
  fetch_ok accumulator []
theorem exec_low_fok (c : Cpu) (d : UInt8) (i : Irq) (h : c.phase ≠ .fetch) :
    FetchOkS s (exec_low c d i) := by
  fetch_ok exec_low [row0_low_fok _ _ _, load_rr_fok _ _, add_hl_fok _, load_indirect_fok _ _,
    inc_rr_fok _, inc_dec_fok _ _ _, load_imm_fok _ _, accumulator_fok _]

theorem int_begin_fok (c : Cpu) (h : c.phase ≠ .fetch) : FetchOkS s (int_begin c) := by
  fetch_ok int_begin []
theorem halt_hw_fok (c : Cpu) (i : Irq) (h : c.phase ≠ .fetch) : FetchOkS s (halt_hw c i) := by
  fetch_ok halt_hw []
theorem halt_fok' (again : Cpu → Cpu) (ha : ∀ x : Cpu, x.phase ≠ .fetch → FetchOkS s (again x))
    (c : Cpu) (i : Irq) (h : c.phase ≠ .fetch) : FetchOkS s (halt again c i) := by
  fetch_ok halt [halt_hw_fok _ _, int_begin_fok _, ha _]
theorem exec_load_fok (again : Cpu → Cpu) (ha : ∀ x : Cpu, x.phase ≠ .fetch → FetchOkS s (again x))
    (c : Cpu) (d : UInt8) (i : Irq) (h : c.phase ≠ .fetch) : FetchOkS s (exec_load again c d i) := by
  fetch_ok exec_load [halt_fok' again ha _ _]
theorem exec_with_fok (again : Cpu → Cpu) (ha : ∀ x : Cpu, x.phase ≠ .fetch → FetchOkS s (again x))
    (c : Cpu) (d : UInt8) (i : Irq) (h : c.phase ≠ .fetch) : FetchOkS s (exec_with again c d i) := by
  fetch_ok exec_with [exec_low_fok _ _ _, exec_load_fok again ha _ _ _, exec_arith_fok _ _, exec_ctl_fok _ _]

theorem int_begin_fetch (c : Cpu) : FetchOkS s (int_begin c) := by
  refine fok_of_phase ?_
  have s : (int_begin c).phase = .interrupt := by unfold int_begin; dsimp only; split <;> rfl
  rw [s]; decide
theorem fetch_with_fok (again : Cpu → Cpu) (ha : ∀ x : Cpu, x.phase ≠ .fetch → FetchOkS s (again x))
    (c : Cpu) (d : UInt8) (i : Irq) : FetchOkS s (fetch_with again c d i) := by
  unfold fetch_with
  split
  · exact int_begin_fetch c
  · refine exec_with_fok again ha _ _ _ ?_
    have s : (start_instr c d).phase = .exec := rfl
    rw [s]; decide
theorem fetch_inner_fok (c : Cpu) (d : UInt8) (i : Irq) : FetchOkS s (fetch_inner c d i) :=
  fetch_with_fok (fun x => x) (fun _ hx => fok_of_phase hx) c d i
theorem int_step_fok (c : Cpu) (i : Irq) (h : c.phase ≠ .fetch) : FetchOkS s (int_step c i) := by
  fetch_ok int_step []

/-- **`Cpu.clock` leaves a CPU at a fetch with all the facts**, from any state: it enters the fetch
phase only through `finish`. -/
theorem clock_fetch (c : Cpu) (d : UInt8) (i : Irq) : FetchOkS s (clock c d i) := by
  unfold clock
  split
  · exact fetch_with_fok _ (fun x _ => fetch_inner_fok x d i) c d i
  · rename_i e
    have n : c.phase ≠ .fetch := by rw [e]; decide
    exact exec_with_fok _ (fun x _ => fetch_inner_fok x d i) c d i n
  · rename_i e
    exact int_step_fok c i (by rw [e]; decide)
  · rename_i e
    unfold halted_done
    split
    · exact fok_finish c
    · exact fok_of_phase (by rw [e]; decide)
  · rename_i e
    exact fok_of_phase (by rw [e]; decide)
  · rename_i e
    exact fok_of_phase (by rw [e]; decide)

/-- `Cpu.clock` keeps the facts of the fetch phase. -/
theorem clock_fok (c : Cpu) (d : UInt8) (i : Irq) (_h : FetchOk c) : FetchOk (clock c d i) :=
  clock_fetch c d i

#print axioms clock_fok

end Ratboy.Cpu
