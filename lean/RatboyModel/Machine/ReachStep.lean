/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.ReachCpu
/-! Three facts of every CPU state between M-cycles (`StepOk`): in an interrupt dispatch the step is
1 to 4, HALT's check cycle (execute, $76) never shows a write, and neither does STOP (executing $10,
or stopped). `enters_stop`: only STOP's execution reaches the stopped phase. The walk of `ReachCpu`. -/

namespace Ratboy.Cpu

/-- The three facts. -/
structure StepOk (c : Cpu) : Prop where
  int : c.phase = .interrupt → 1 ≤ c.step.toNat ∧ c.step.toNat ≤ 4
  wr : c.phase = .exec → c.opcode = 0x76 → ∀ a v, c.next ≠ .write a v
  st : (c.phase = .stopped ∨ c.phase = .exec ∧ c.opcode = 0x10) → ∀ a v, c.next ≠ .write a v

/-- Inside an instruction that is neither HALT nor STOP: no dispatch, not stopped, and the facts
hold. -/
def Go (c : Cpu) : Prop :=
  (c.phase ≠ .interrupt ∧ c.phase ≠ .stopped) ∧ c.opcode ≠ 0x76 ∧ c.opcode ≠ 0x10

theorem Go.ok {c : Cpu} (h : Go c) : StepOk c :=
  { int := fun k => absurd k h.1.1, wr := fun _ k => absurd k h.2.1,
    st := fun k => k.elim (fun k => absurd k h.1.2) (fun k => absurd k.2 h.2.2) }

theorem go_of {c r : Cpu} (h : Go c)
    (p : r.phase = c.phase ∨ (r.phase ≠ .interrupt ∧ r.phase ≠ .stopped))
    (o : r.opcode = c.opcode) : Go r :=
  ⟨p.elim (fun p => p ▸ h.1) id, o ▸ h.2⟩

macro "opcode_keeps " f:ident : tactic =>
  `(tactic| (unfold $f:ident; (try dsimp only); all_goals ((repeat' split) <;> (first | rfl | (simp [*]; done)))))
attribute [local simp] idle_phase read_phase write_phase read_imm_phase pop_phase push_phase set_rr_phase set_r_phase add_phase sub_phase set_a_phase logic_phase arith_phase inc_phase dec_phase add_hl_alu_phase sp_offset_phase daa_phase shift_phase bit_phase apply_cb_phase step_value_phase

@[local simp] theorem idle_opcode (c : Cpu) : (idle c).opcode = c.opcode := rfl
@[local simp] theorem read_opcode (c : Cpu) (a : UInt16) : (read c a).opcode = c.opcode := rfl
@[local simp] theorem write_opcode (c : Cpu) (a : UInt16) (v : UInt8) : (write c a v).opcode = c.opcode := rfl
@[local simp] theorem read_imm_opcode (c : Cpu) : (read_imm c).opcode = c.opcode := rfl
@[local simp] theorem pop_opcode (c : Cpu) : (pop c).opcode = c.opcode := rfl
@[local simp] theorem push_opcode (c : Cpu) (v : UInt8) : (push c v).opcode = c.opcode := rfl

macro "opcode_keeps " f:ident : tactic =>
  `(tactic| (unfold $f:ident; (try dsimp only); all_goals ((repeat' split) <;> (first | rfl | (simp [*]; done)))))

@[local simp] theorem set_rr_opcode (c : Cpu) (n : UInt8) (v : UInt16) : (set_rr c n v).opcode = c.opcode := by
  opcode_keeps set_rr
@[local simp] theorem set_r_opcode (c : Cpu) (n v : UInt8) : (set_r c n v).opcode = c.opcode := by
  opcode_keeps set_r
@[local simp] theorem add_opcode (c : Cpu) (v k : UInt8) : (add c v k).opcode = c.opcode := by opcode_keeps add
@[local simp] theorem sub_opcode (c : Cpu) (v k : UInt8) : (sub c v k).1.opcode = c.opcode := by opcode_keeps sub
@[local simp] theorem set_a_opcode (r : Cpu × UInt8) : (set_a r).opcode = r.1.opcode := by opcode_keeps set_a
@[local simp] theorem logic_opcode (c : Cpu) (v : UInt8) (h : Bool) : (logic c v h).opcode = c.opcode := by
  opcode_keeps logic
@[local simp] theorem arith_opcode (c : Cpu) (o v : UInt8) : (arith c o v).opcode = c.opcode := by
  opcode_keeps arith
@[local simp] theorem inc_opcode (c : Cpu) (v : UInt8) : (inc c v).1.opcode = c.opcode := by opcode_keeps inc
@[local simp] theorem dec_opcode (c : Cpu) (v : UInt8) : (dec c v).1.opcode = c.opcode := by opcode_keeps dec
@[local simp] theorem add_hl_alu_opcode (c : Cpu) (v : UInt16) : (add_hl_alu c v).opcode = c.opcode := by
  opcode_keeps add_hl_alu
@[local simp] theorem sp_offset_opcode (c : Cpu) (e : UInt8) : (sp_offset c e).1.opcode = c.opcode := by
  opcode_keeps sp_offset
@[local simp] theorem daa_opcode (c : Cpu) : (daa c).opcode = c.opcode := by opcode_keeps daa
@[local simp] theorem shift_opcode (c : Cpu) (o v : UInt8) : (shift c o v).1.opcode = c.opcode := by
  opcode_keeps shift
@[local simp] theorem bit_opcode (c : Cpu) (n v : UInt8) : (bit c n v).opcode = c.opcode := by opcode_keeps bit
@[local simp] theorem apply_cb_opcode (c : Cpu) (v : UInt8) : (apply_cb c v).1.opcode = c.opcode := by
  opcode_keeps apply_cb
@[local simp] theorem step_value_opcode (c : Cpu) (v : UInt8) (d : Bool) :
    (step_value c v d).1.opcode = c.opcode := by opcode_keeps step_value

@[local simp] theorem finish_opcode (c : Cpu) : (finish c).opcode = c.opcode := rfl
@[local simp] theorem finish_phase (c : Cpu) : (finish c).phase = .fetch := rfl
@[local simp] theorem wait_opcode (c : Cpu) (p : Phase) : (wait c p).opcode = c.opcode := rfl
@[local simp] theorem wait_phase (c : Cpu) (p : Phase) : (wait c p).phase = p := rfl

private theorem go_set {c r : Cpu} (h : Go c) (p : Phase) (q : r.phase = p)
    (i : p ≠ .interrupt) (t : p ≠ .stopped) (o : r.opcode = c.opcode) : Go r :=
  go_of h (.inr (q ▸ ⟨i, t⟩)) o

theorem go_finish {c : Cpu} (h : Go c) : Go (finish c) := go_set h .fetch rfl (by decide) (by decide) rfl
theorem go_idle {c : Cpu} (h : Go c) : Go (idle c) := ⟨h.1, h.2⟩
theorem go_lock {c : Cpu} (h : Go c) : Go (lock c) := go_set h .locked rfl (by decide) (by decide) rfl
theorem go_wait_halted {c : Cpu} (h : Go c) : Go (wait c .halted) :=
  go_set h .halted rfl (by decide) (by decide) rfl

/-- Every branch of an instruction keeps the opcode and starts no dispatch. -/
macro "go_go " f:ident "[" ls:term,* "]" : tactic =>
  `(tactic| (unfold $f:ident; (try dsimp only); all_goals ((repeat' split) <;>
      (first
        | exact go_finish (by assumption)
        | exact go_lock (by assumption)
        | exact go_wait_halted (by assumption)
        $[| (refine $ls ?_ <;> (refine go_of (by assumption) ?_ ?_ <;> (simp [*]; done)))]*
        $[| exact $ls]*
        | (refine go_of (by assumption) ?_ ?_ <;> (simp [*]; done))
        | exact ⟨⟨fun k => Phase.noConfusion k, fun k => Phase.noConfusion k⟩,
            (by assumption : Go _).2⟩))))

theorem alu_imm_go (c : Cpu) (d : UInt8) (h : Go c) : Go (alu_imm c d) := by
  go_go alu_imm []
theorem rst_go (c : Cpu) (h : Go c) : Go (rst c) := by go_go rst []
theorem push_rr_go (c : Cpu) (h : Go c) : Go (push_rr c) := by go_go push_rr []
theorem call_go (c : Cpu) (d : UInt8) (t : Bool) (h : Go c) : Go (call c d t) := by
  go_go call []
theorem call_cond_go (c : Cpu) (d : UInt8) (h : Go c) : Go (call_cond c d) := by
  go_go call_cond [call_go _ _ _]
theorem ret_cond_go (c : Cpu) (d : UInt8) (h : Go c) : Go (ret_cond c d) := by
  go_go ret_cond []
theorem high_imm_go (c : Cpu) (d : UInt8) (l : Bool) (h : Go c) :
    Go (high_imm c d l) := by go_go high_imm []
theorem add_sp_go (c : Cpu) (d : UInt8) (h : Go c) : Go (add_sp c d) := by
  go_go add_sp []
theorem load_hl_sp_go (c : Cpu) (d : UInt8) (h : Go c) : Go (load_hl_sp c d) := by
  go_go load_hl_sp []
theorem ret_go (c : Cpu) (d : UInt8) (e : Bool) (h : Go c) : Go (ret c d e) := by
  go_go ret []
theorem pop_rr_go (c : Cpu) (d : UInt8) (h : Go c) : Go (pop_rr c d) := by
  go_go pop_rr []
theorem high_c_go (c : Cpu) (d : UInt8) (l : Bool) (h : Go c) :
    Go (high_c c d l) := by go_go high_c []
theorem absolute_go (c : Cpu) (d : UInt8) (l : Bool) (h : Go c) :
    Go (absolute c d l) := by go_go absolute []
theorem jump_go (c : Cpu) (d : UInt8) (t : Bool) (h : Go c) : Go (jump c d t) := by
  go_go jump []
theorem exec_cb_go (c : Cpu) (d : UInt8) (h : Go c) : Go (exec_cb c d) := by
  go_go exec_cb []
theorem row0_go (c : Cpu) (d : UInt8) (h : Go c) : Go (row0 c d) := by
  go_go row0 [ret_cond_go _ _, high_imm_go _ _ _, add_sp_go _ _, load_hl_sp_go _ _]
theorem row1_go (c : Cpu) (d : UInt8) (h : Go c) : Go (row1 c d) := by
  go_go row1 [ret_go _ _ _, pop_rr_go _ _]
theorem row2_go (c : Cpu) (d : UInt8) (h : Go c) : Go (row2 c d) := by
  go_go row2 [high_c_go _ _ _, absolute_go _ _ _, jump_go _ _ _]
theorem row3_go (c : Cpu) (d : UInt8) (h : Go c) : Go (row3 c d) := by
  go_go row3 [exec_cb_go _ _, jump_go _ _ _]
theorem row5_go (c : Cpu) (d : UInt8) (h : Go c) : Go (row5 c d) := by
  go_go row5 [push_rr_go _, call_go _ _ _]
theorem exec_ctl_go (c : Cpu) (d : UInt8) (h : Go c) : Go (exec_ctl c d) := by
  go_go exec_ctl [row0_go _ _, row1_go _ _, row2_go _ _, row3_go _ _, call_cond_go _ _,
    row5_go _ _, alu_imm_go _ _, rst_go _]
theorem exec_arith_go (c : Cpu) (d : UInt8) (h : Go c) : Go (exec_arith c d) := by
  go_go exec_arith []

theorem store_sp_go (c : Cpu) (d : UInt8) (h : Go c) : Go (store_sp c d) := by
  go_go store_sp []
theorem jr_go (c : Cpu) (d : UInt8) (h : Go c) : Go (jr c d) := by go_go jr []
theorem row0_low_go (c : Cpu) (d : UInt8) (i : Irq) (h : Go c) :
    Go (row0_low c d i) := by
  unfold row0_low
  split
  · exact go_finish h
  · exact store_sp_go c d h
  · rename_i e
    have t : c.opcode = 0x10 := by apply UInt8.toNat_inj.mp; rw [e]; rfl
    exact absurd t h.2.2
  · exact jr_go c d h
theorem load_rr_go (c : Cpu) (d : UInt8) (h : Go c) : Go (load_rr c d) := by
  go_go load_rr []
theorem add_hl_go (c : Cpu) (h : Go c) : Go (add_hl c) := by go_go add_hl []
theorem load_indirect_go (c : Cpu) (d : UInt8) (h : Go c) :
    Go (load_indirect c d) := by go_go load_indirect []
theorem inc_rr_go (c : Cpu) (h : Go c) : Go (inc_rr c) := by go_go inc_rr []
theorem inc_dec_go (c : Cpu) (d : UInt8) (w : Bool) (h : Go c) :
    Go (inc_dec c d w) := by go_go inc_dec []
theorem load_imm_go (c : Cpu) (d : UInt8) (h : Go c) : Go (load_imm c d) := by
  go_go load_imm []
theorem accumulator_go (c : Cpu) (h : Go c) : Go (accumulator c) := by
  go_go accumulator []
theorem exec_low_go (c : Cpu) (d : UInt8) (i : Irq) (h : Go c) :
    Go (exec_low c d i) := by
  go_go exec_low [row0_low_go _ _ _, load_rr_go _ _, add_hl_go _, load_indirect_go _ _,
    inc_rr_go _, inc_dec_go _ _ _, load_imm_go _ _, accumulator_go _]


theorem exec_load_go (again : Cpu → Cpu) (c : Cpu) (d : UInt8) (i : Irq) (h : Go c) :
    Go (exec_load again c d i) := by
  have n : ¬ (c.opcode == 0x76) = true := by simp [h.2.1]
  unfold exec_load
  dsimp only
  rw [if_neg n]
  all_goals ((repeat' split) <;>
    (first
      | exact go_finish (by assumption)
      | (refine go_of (by assumption) ?_ ?_ <;> (simp [*]; done))))

theorem exec_with_go (again : Cpu → Cpu) (c : Cpu) (d : UInt8) (i : Irq) (h : Go c) :
    Go (exec_with again c d i) := by
  go_go exec_with [exec_low_go _ _ _, exec_load_go again _ _ _, exec_arith_go _ _, exec_ctl_go _ _]

theorem int_begin_step (c : Cpu) : StepOk (int_begin c) := by
  have s : (int_begin c).step = 1 ∧ (int_begin c).phase = .interrupt := by
    unfold int_begin; dsimp only; split <;> exact ⟨rfl, rfl⟩
  refine { int := fun _ => ?_, wr := fun k => ?_, st := fun k => ?_ }
  · rw [s.1]; decide
  · rw [s.2] at k; cases k
  · rw [s.2] at k; rcases k with k | k
    · cases k
    · cases k.1

theorem read_step (c : Cpu) (a : UInt16) (h : c.phase ≠ .interrupt) : StepOk (read c a) :=
  { int := fun k => absurd k h, wr := fun _ _ _ _ e => Access.noConfusion e,
    st := fun _ _ _ e => Access.noConfusion e }

/-- A state showing no write, outside a dispatch. -/
private theorem quiet {c : Cpu} (i : c.phase ≠ .interrupt) (n : ∀ a v, c.next ≠ .write a v) :
    StepOk c := { int := fun k => absurd k i, wr := fun _ _ => n, st := fun _ => n }

/-- STOP shows no write. -/
theorem stop_next (c : Cpu) (i : Irq) : ∀ a v, (stop c i).next ≠ .write a v := by
  intro a v e
  unfold stop at e
  dsimp only at e
  repeat' split at e
  all_goals exact Access.noConfusion e

theorem stop_step (c : Cpu) (i : Irq) (h : c.phase = .exec) : StepOk (stop c i) := by
  refine quiet ?_ (stop_next c i)
  unfold stop
  dsimp only
  repeat' split
  all_goals first
    | (show c.phase ≠ .interrupt; rw [h]; decide)
    | exact fun k => Phase.noConfusion k

theorem exec_with_10 (again : Cpu → Cpu) (c : Cpu) (d : UInt8) (i : Irq) (h : c.opcode = 0x10) :
    exec_with again c d i = stop c i := by
  have q : (c.opcode >>> 6).toNat = 0 := by rw [h]; rfl
  have r : c.opcode.toNat = 16 := by rw [h]; rfl
  have w : (c.opcode &&& 7).toNat = 0 := by rw [h]; rfl
  unfold exec_with
  rw [q]
  show exec_low c d i = stop c i
  unfold exec_low
  dsimp only
  rw [w]
  show row0_low c d i = stop c i
  unfold row0_low
  rw [r]

/-- HALT shows only reads and internal cycles. -/
theorem halt_step (again : Cpu → Cpu) (c : Cpu) (i : Irq) (h : c.phase = .exec)
    (ha : ∀ x : Cpu, x.phase = c.phase → StepOk (again x)) : StepOk (halt again c i) := by
  have n : c.phase ≠ .interrupt := by rw [h]; decide
  have idl : StepOk (idle c) := quiet n (fun _ _ e => Access.noConfusion e)
  have fin : ∀ x : Cpu, StepOk (finish x) := fun x =>
    quiet (fun k => Phase.noConfusion k) (fun _ _ e => Access.noConfusion e)
  have hal : StepOk { idle c with phase := .halted } :=
    quiet (fun k => Phase.noConfusion k) (fun _ _ e => Access.noConfusion e)
  unfold halt
  split
  · unfold halt_hw
    (repeat' split) <;> first | exact idl | exact hal | exact fin _ | exact read_step c _ n
  split
  · exact read_step c _ n
  split
  · exact hal
  split
  · exact int_begin_step _
  · exact ha _ rfl

theorem exec_with_76 (again : Cpu → Cpu) (c : Cpu) (d : UInt8) (i : Irq) (h : c.opcode = 0x76) :
    exec_with again c d i = halt again c i := by
  have q : (c.opcode >>> 6).toNat = 1 := by rw [h]; rfl
  have e : (c.opcode == 0x76) = true := by rw [h]; rfl
  unfold exec_with
  rw [q]
  show exec_load again c d i = halt again c i
  unfold exec_load
  dsimp only
  rw [if_pos e]

theorem exec_with_step (again : Cpu → Cpu) (c : Cpu) (d : UInt8) (i : Irq) (h : c.phase = .exec)
    (ha : ∀ x : Cpu, x.phase = c.phase → StepOk (again x)) : StepOk (exec_with again c d i) := by
  by_cases o : c.opcode = 0x76
  · rw [exec_with_76 again c d i o]; exact halt_step again c i h ha
  by_cases t : c.opcode = 0x10
  · rw [exec_with_10 again c d i t]; exact stop_step c i h
  exact (exec_with_go again c d i ⟨⟨by rw [h]; decide, by rw [h]; decide⟩, o, t⟩).ok

theorem fetch_with_step (again : Cpu → Cpu) (c : Cpu) (d : UInt8) (i : Irq)
    (ha : ∀ x : Cpu, x.phase = .exec → StepOk (again x)) : StepOk (fetch_with again c d i) := by
  unfold fetch_with
  split
  · exact int_begin_step c
  · exact exec_with_step again _ _ _ (start_instr_phase _ _) (fun x hx => ha x hx)

theorem fetch_inner_step (c : Cpu) (d : UInt8) (i : Irq) : StepOk (fetch_inner c d i) := by
  unfold fetch_inner fetch_with
  split
  · exact int_begin_step c
  · by_cases o : (start_instr c d).opcode = 0x76
    · rw [exec_with_76 _ _ d i o]
      have z : (start_instr c d).step = 0 := rfl
      have e : halt (fun c => c) (start_instr c d) i = read (start_instr c d) (start_instr c d).pc ∨
          StepOk (halt (fun c => c) (start_instr c d) i) := by
        unfold halt
        split
        · right
          have n : (start_instr c d).phase ≠ .interrupt := by rw [start_instr_phase]; decide
          unfold halt_hw
          (repeat' split) <;> first
            | exact read_step _ _ n
            | exact quiet n (fun _ _ e => Access.noConfusion e)
            | exact quiet (fun k => Phase.noConfusion k) (fun _ _ e => Access.noConfusion e)
        · left; rw [if_pos (by rw [z]; rfl)]
      rcases e with e | e
      · rw [e]; exact read_step _ _ (by rw [start_instr_phase]; decide)
      · exact e
    by_cases t : (start_instr c d).opcode = 0x10
    · rw [exec_with_10 _ _ d i t]; exact stop_step _ _ (start_instr_phase _ _)
    exact (exec_with_go _ _ d i ⟨⟨by rw [start_instr_phase]; decide,
      by rw [start_instr_phase]; decide⟩, o, t⟩).ok

/-- **`Cpu.clock` keeps `StepOk`.** -/
theorem clock_step (c : Cpu) (d : UInt8) (i : Irq) (h : StepOk c) : StepOk (clock c d i) := by
  unfold clock
  split
  · exact fetch_with_step _ c d i (fun x _ => fetch_inner_step x d i)
  · rename_i e
    exact exec_with_step _ c d i e (fun x _ => fetch_inner_step x d i)
  · rename_i e
    have k := h.int e
    have inc : (c.step + 1).toNat = c.step.toNat + 1 := by
      rw [UInt8.toNat_add]
      have one : (1 : UInt8).toNat = 1 := rfl
      omega
    have keep : ∀ r : Cpu, r.phase = .interrupt → r.step = c.step + 1 → c.step.toNat ≤ 3 → StepOk r :=
      fun r p s le => by
        refine ⟨fun _ => ?_, fun q => ?_, fun q => ?_⟩
        · rw [s, inc]; exact ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_succ le⟩
        · rw [p] at q; cases q
        · rw [p] at q; rcases q with q | q
          · cases q
          · cases q.1
    unfold int_step
    split
    · rename_i n
      exact keep _ e rfl (by omega)
    · rename_i n
      exact keep _ e rfl (by omega)
    · rename_i n
      exact keep _ e rfl (by omega)
    · exact quiet (fun k => Phase.noConfusion k) (fun _ _ e => Access.noConfusion e)
  · rename_i e
    unfold halted_done
    split
    · exact quiet (fun k => Phase.noConfusion k) (fun _ _ e => Access.noConfusion e)
    · exact h
  · exact h
  · exact h

/-! ## Only STOP's execution reaches the stopped phase -/

private theorem int_begin_ns (c : Cpu) : (int_begin c).phase ≠ .stopped := by
  have s : (int_begin c).phase = .interrupt := by unfold int_begin; dsimp only; split <;> rfl
  rw [s]; decide

private theorem stop_first (c : Cpu) (i : Irq) (h : c.step = 0) : stop c i = idle c := by
  unfold stop
  rw [if_pos (by rw [h]; rfl)]

private theorem halt_ns (again : Cpu → Cpu) (c : Cpu) (i : Irq) (h : c.phase = .exec)
    (ha : ∀ x : Cpu, x.phase = c.phase → (again x).phase ≠ .stopped) :
    (halt again c i).phase ≠ .stopped := by
  have n : c.phase ≠ .stopped := by rw [h]; decide
  unfold halt
  split
  · unfold halt_hw
    repeat' split
    all_goals first
      | exact n
      | exact fun k => Phase.noConfusion k
  split
  · exact n
  split
  · exact fun k => Phase.noConfusion k
  split
  · exact int_begin_ns _
  · exact ha _ rfl

private theorem exec_with_ns (again : Cpu → Cpu) (c : Cpu) (d : UInt8) (i : Irq)
    (h : c.phase = .exec) (t : c.opcode ≠ 0x10)
    (ha : ∀ x : Cpu, x.phase = c.phase → (again x).phase ≠ .stopped) :
    (exec_with again c d i).phase ≠ .stopped := by
  by_cases o : c.opcode = 0x76
  · rw [exec_with_76 again c d i o]; exact halt_ns again c i h ha
  exact (exec_with_go again c d i ⟨⟨by rw [h]; decide, by rw [h]; decide⟩, o, t⟩).1.2

/-- An instruction started by a fetch is at step 0, which never stops. -/
private theorem start_ns (again : Cpu → Cpu) (c : Cpu) (d : UInt8) (i : Irq)
    (ha : ∀ x : Cpu, x.phase = .exec → (again x).phase ≠ .stopped) :
    (exec_with again (start_instr c d) d i).phase ≠ .stopped := by
  have p := start_instr_phase c d
  by_cases t : (start_instr c d).opcode = 0x10
  · rw [exec_with_10 _ _ d i t, stop_first _ _ (rfl : (start_instr c d).step = 0)]
    show (start_instr c d).phase ≠ .stopped
    rw [p]; decide
  exact exec_with_ns _ _ d i p t (fun x hx => ha x (hx.trans p))

private theorem fetch_inner_ns (c : Cpu) (d : UInt8) (i : Irq) :
    (fetch_inner c d i).phase ≠ .stopped := by
  unfold fetch_inner fetch_with
  split
  · exact int_begin_ns c
  · have p := start_instr_phase c d
    by_cases o : (start_instr c d).opcode = 0x76
    · rw [exec_with_76 _ _ d i o]
      have n : (start_instr c d).phase ≠ .stopped := by rw [p]; decide
      have z : (start_instr c d).step = 0 := rfl
      unfold halt
      split
      · unfold halt_hw
        rw [if_pos (by rw [z]; rfl)]
        exact n
      rw [if_pos (by rw [z]; rfl)]
      exact n
    by_cases t : (start_instr c d).opcode = 0x10
    · rw [exec_with_10 _ _ d i t, stop_first _ _ (rfl : (start_instr c d).step = 0)]
      show (start_instr c d).phase ≠ .stopped
      rw [p]; decide
    exact (exec_with_go _ _ d i ⟨⟨by rw [p]; decide, by rw [p]; decide⟩, o, t⟩).1.2

/-- **Only STOP's execution enters STOP.** -/
theorem enters_stop (c : Cpu) (d : UInt8) (i : Irq) (h : (clock c d i).phase = .stopped) :
    c.phase = .stopped ∨ c.phase = .exec ∧ c.opcode = 0x10 := by
  unfold clock at h
  split at h
  · refine absurd h ?_
    unfold fetch_done fetch_with
    split
    · exact int_begin_ns c
    · exact start_ns _ c d i (fun x _ => fetch_inner_ns x d i)
  · rename_i e
    by_cases t : c.opcode = 0x10
    · exact .inr ⟨e, t⟩
    exact absurd h (exec_with_ns _ c d i e t (fun x _ => fetch_inner_ns x d i))
  · rename_i e
    refine absurd h ?_
    have n : c.phase ≠ .stopped := by rw [e]; decide
    unfold int_step
    split
    all_goals first
      | exact n
      | exact fun k => Phase.noConfusion k
  · rename_i e
    refine absurd h ?_
    unfold halted_done
    split
    · exact fun k => Phase.noConfusion k
    · rw [e]; decide
  · rename_i e; exact .inl e
  · rename_i e
    rw [e] at h; cases h

#print axioms clock_step
#print axioms enters_stop

end Ratboy.Cpu
