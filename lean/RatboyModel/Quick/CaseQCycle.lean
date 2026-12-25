/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.CaseBlockW
import RatboyModel.Quick.CaseIoW
import RatboyModel.Quick.CompleteEq
import RatboyModel.Quick.CaseCart
import RatboyModel.Quick.Final
/-! # quick = cycle: one `quick_cycle` M-cycle

`Loop.quick_cycle` is one reference M-cycle of the real state, for every access it takes (ROM and
boot ROM, WRAM, HRAM, IE, cartridge RAM, IF, LY, idle; writes to WRAM, HRAM, VRAM and the
cartridge), including HALT's check M-cycle. -/

namespace Ratboy.Quick.CaseQCycle

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Quick.Behind Ratboy.Quick.Frame Ratboy.Quick.Lib
open Ratboy.Quick.Assembly Ratboy.Quick.Loop Ratboy.Quick.CaseCart Ratboy.Quick.AssemblyW
open Ratboy.Quick.CaseIo Ratboy.Quick.CaseIoW Ratboy.Quick.CaseBlock

variable {P A : Type} [LibPpu P] [QuickApu A]

/-! ## The CPU: only STOP stops it, only a dispatch's end acknowledges -/

section Stops
open Ratboy.Cpu (Cpu Irq)

/-- Not STOP mode. -/
local notation "NS " c => Cpu.phase c ≠ Ratboy.Cpu.Phase.stopped

theorem ns_set_rr (c : Cpu) (n : UInt8) (v : UInt16) : (Ratboy.Cpu.set_rr c n v).phase = c.phase := by
  unfold Ratboy.Cpu.set_rr; split <;> rfl
theorem ns_set_r (c : Cpu) (n v : UInt8) : (Ratboy.Cpu.set_r c n v).phase = c.phase := by
  unfold Ratboy.Cpu.set_r; split <;> rfl
theorem ns_arith (c : Cpu) (o v : UInt8) : (Ratboy.Cpu.arith c o v).phase = c.phase := by
  unfold Ratboy.Cpu.arith; split <;> rfl
theorem ns_shift (c : Cpu) (o v : UInt8) : (Ratboy.Cpu.shift c o v).1.phase = c.phase := rfl
theorem ns_step_value (c : Cpu) (v : UInt8) (d : Bool) : (Ratboy.Cpu.step_value c v d).1.phase = c.phase := by
  unfold Ratboy.Cpu.step_value; split <;> rfl
theorem ns_apply_cb (c : Cpu) (v : UInt8) : (Ratboy.Cpu.apply_cb c v).1.phase = c.phase := by
  unfold Ratboy.Cpu.apply_cb; dsimp only; split <;> rfl

local macro "ns" h:ident : tactic =>
  `(tactic| (repeat' (first | split | dsimp only))
    <;> (try simp only [Ratboy.Cpu.finish, Ratboy.Cpu.idle, Ratboy.Cpu.read, Ratboy.Cpu.write,
          Ratboy.Cpu.read_imm, Ratboy.Cpu.pop, Ratboy.Cpu.push, Ratboy.Cpu.lock, ns_set_r, ns_set_rr,
          ns_arith, ns_shift, ns_step_value, ns_apply_cb])
    <;> first | exact $h | (intro e; cases e; done) | skip)

theorem ns_cb (c : Cpu) (d : UInt8) (h : NS c) : NS (Ratboy.Cpu.exec_cb c d) := by
  unfold Ratboy.Cpu.exec_cb; ns h
theorem ns_load_rr (c : Cpu) (d : UInt8) (h : NS c) : NS (Ratboy.Cpu.load_rr c d) := by
  unfold Ratboy.Cpu.load_rr; ns h
theorem ns_add_hl (c : Cpu) (h : NS c) : NS (Ratboy.Cpu.add_hl c) := by
  unfold Ratboy.Cpu.add_hl Ratboy.Cpu.add_hl_alu; ns h
theorem ns_load_indirect (c : Cpu) (d : UInt8) (h : NS c) : NS (Ratboy.Cpu.load_indirect c d) := by
  unfold Ratboy.Cpu.load_indirect; ns h
theorem ns_inc_rr (c : Cpu) (h : NS c) : NS (Ratboy.Cpu.inc_rr c) := by
  unfold Ratboy.Cpu.inc_rr; ns h
theorem ns_inc_dec (c : Cpu) (d : UInt8) (b : Bool) (h : NS c) : NS (Ratboy.Cpu.inc_dec c d b) := by
  unfold Ratboy.Cpu.inc_dec; ns h
theorem ns_load_imm (c : Cpu) (d : UInt8) (h : NS c) : NS (Ratboy.Cpu.load_imm c d) := by
  unfold Ratboy.Cpu.load_imm; ns h
theorem ns_accumulator (c : Cpu) (h : NS c) : NS (Ratboy.Cpu.accumulator c) := by
  unfold Ratboy.Cpu.accumulator Ratboy.Cpu.daa; ns h
theorem ns_store_sp (c : Cpu) (d : UInt8) (h : NS c) : NS (Ratboy.Cpu.store_sp c d) := by
  unfold Ratboy.Cpu.store_sp; ns h
theorem ns_jr (c : Cpu) (d : UInt8) (h : NS c) : NS (Ratboy.Cpu.jr c d) := by
  unfold Ratboy.Cpu.jr; ns h

theorem ns_low (c : Cpu) (d : UInt8) (irq : Irq) (hop : c.opcode ≠ 0x10) (h : NS c) :
    NS (Ratboy.Cpu.exec_low c d irq) := by
  have hop' : c.opcode.toNat ≠ 0x10 := fun e => hop (UInt8.toNat_inj.mp e)
  unfold Ratboy.Cpu.exec_low
  dsimp only
  split
  · unfold Ratboy.Cpu.row0_low
    split
    · intro e; cases e
    · exact ns_store_sp c d h
    · rename_i e; exact absurd e hop'
    · exact ns_jr c d h
  · split
    · exact ns_load_rr c d h
    · exact ns_add_hl c h
  · exact ns_load_indirect c d h
  · exact ns_inc_rr c h
  · exact ns_inc_dec c d _ h
  · exact ns_inc_dec c d _ h
  · exact ns_load_imm c d h
  · exact ns_accumulator c h

theorem ns_ctl (c : Cpu) (d : UInt8) (h : NS c) : NS (Ratboy.Cpu.exec_ctl c d) := by
  have ret_cond : NS (Ratboy.Cpu.ret_cond c d) := by unfold Ratboy.Cpu.ret_cond; ns h
  have high_imm : ∀ b, NS (Ratboy.Cpu.high_imm c d b) := by
    intro b; unfold Ratboy.Cpu.high_imm; ns h
  have add_sp : NS (Ratboy.Cpu.add_sp c d) := by
    unfold Ratboy.Cpu.add_sp Ratboy.Cpu.sp_offset; ns h
  have load_hl_sp : NS (Ratboy.Cpu.load_hl_sp c d) := by
    unfold Ratboy.Cpu.load_hl_sp Ratboy.Cpu.sp_offset; ns h
  have ret : ∀ b, NS (Ratboy.Cpu.ret c d b) := by
    intro b; unfold Ratboy.Cpu.ret; ns h
  have pop_rr : NS (Ratboy.Cpu.pop_rr c d) := by unfold Ratboy.Cpu.pop_rr; ns h
  have high_c : ∀ b, NS (Ratboy.Cpu.high_c c d b) := by
    intro b; unfold Ratboy.Cpu.high_c; ns h
  have absolute : ∀ b, NS (Ratboy.Cpu.absolute c d b) := by
    intro b; unfold Ratboy.Cpu.absolute; ns h
  have jump : ∀ b, NS (Ratboy.Cpu.jump c d b) := by
    intro b; unfold Ratboy.Cpu.jump; ns h
  have lock : NS (Ratboy.Cpu.lock c) := by intro e; cases e
  have call : ∀ b, NS (Ratboy.Cpu.call c d b) := by
    intro b; unfold Ratboy.Cpu.call; ns h
  have push_rr : NS (Ratboy.Cpu.push_rr c) := by unfold Ratboy.Cpu.push_rr; ns h
  have alu_imm : NS (Ratboy.Cpu.alu_imm c d) := by unfold Ratboy.Cpu.alu_imm; ns h
  have rst : NS (Ratboy.Cpu.rst c) := by unfold Ratboy.Cpu.rst; ns h
  unfold Ratboy.Cpu.exec_ctl
  split
  · unfold Ratboy.Cpu.row0; split
    · exact high_imm _
    · exact high_imm _
    · exact add_sp
    · exact load_hl_sp
    · exact ret_cond
  · unfold Ratboy.Cpu.row1; split
    · exact ret _
    · exact ret _
    · intro e; cases e
    · split
      · exact h
      · intro e; cases e
    · exact pop_rr
  · unfold Ratboy.Cpu.row2; split
    · exact high_c _
    · exact high_c _
    · exact absolute _
    · exact absolute _
    · exact jump _
  · unfold Ratboy.Cpu.row3; split
    · exact jump _
    · exact ns_cb c d h
    · intro e; cases e
    · intro e; cases e
    · exact lock
  · unfold Ratboy.Cpu.call_cond; split
    · exact lock
    · exact call _
  · unfold Ratboy.Cpu.row5; split
    · exact push_rr
    · split
      · exact call _
      · exact lock
  · exact alu_imm
  · exact rst

theorem ns_int_begin (c : Cpu) : NS (Ratboy.Cpu.int_begin c) := by intro e; cases e

theorem ns_exec (again : Cpu → Cpu) (c : Cpu) (d : UInt8) (irq : Irq) (hop : c.opcode ≠ 0x10) (h : NS c)
    (hagain : ∀ x : Cpu, (NS x) → NS (again x)) : NS (Ratboy.Cpu.exec_with again c d irq) := by
  unfold Ratboy.Cpu.exec_with
  split
  · exact ns_low c d irq hop h
  · unfold Ratboy.Cpu.exec_load
    dsimp only
    split
    · unfold Ratboy.Cpu.halt Ratboy.Cpu.halt_hw
      split
      · ns h
      split
      · exact h
      split
      · intro e; cases e
      split
      · exact ns_int_begin _
      · exact hagain _ h
    · ns h
  · unfold Ratboy.Cpu.exec_arith; ns h
  · exact ns_ctl c d h

/-- A fetch starts an instruction at step 0, where nothing stops the CPU. -/
theorem ns_start (again : Cpu → Cpu) (c : Cpu) (d : UInt8) (irq : Irq) (h0 : c.step = 0) (h : NS c)
    (hagain : ∀ x : Cpu, (NS x) → NS (again x)) : NS (Ratboy.Cpu.exec_with again c d irq) := by
  by_cases hop : c.opcode = 0x10
  · unfold Ratboy.Cpu.exec_with Ratboy.Cpu.exec_low Ratboy.Cpu.row0_low Ratboy.Cpu.stop
    rw [hop]
    show NS (if (c.step == 0) = true then Ratboy.Cpu.idle c else _)
    rw [if_pos (by rw [h0]; rfl)]
    exact h
  · exact ns_exec again c d irq hop h hagain

theorem ns_fetch (again : Cpu → Cpu) (c : Cpu) (d : UInt8) (irq : Irq)
    (hagain : ∀ x : Cpu, (NS x) → NS (again x)) : NS (Ratboy.Cpu.fetch_with again c d irq) := by
  unfold Ratboy.Cpu.fetch_with
  split
  · exact ns_int_begin _
  · exact ns_start again _ d irq rfl (by intro e; cases e) hagain

/-- Every CPU step but STOP keeps the CPU out of STOP mode; in a fetch whatever the old opcode. -/
theorem clock_ns (c : Cpu) (d : UInt8) (irq : Irq) (hop : c.phase ≠ .fetch → c.phase ≠ .interrupt → c.opcode ≠ 0x10)
    (h : NS c) : NS (Ratboy.Cpu.clock c d irq) := by
  have inner : ∀ x : Cpu, (NS x) → NS (Ratboy.Cpu.fetch_inner x d irq) :=
    fun x _ => ns_fetch _ x d irq (fun _ hx => hx)
  unfold Ratboy.Cpu.clock
  split
  · exact ns_fetch _ c d irq inner
  · rename_i e
    exact ns_exec _ c d irq (hop (by rw [e]; intro x; cases x) (by rw [e]; intro x; cases x)) h inner
  · unfold Ratboy.Cpu.int_step Ratboy.Cpu.acknowledge; ns h
  · unfold Ratboy.Cpu.halted_done; ns h
  · exact h
  · exact h

end Stops

section Acks
open Ratboy.Cpu (Cpu Irq)

theorem ak_set_rr (c : Cpu) (n : UInt8) (v : UInt16) : (Ratboy.Cpu.set_rr c n v).irq_ack = c.irq_ack := by
  unfold Ratboy.Cpu.set_rr; split <;> rfl
theorem ak_set_r (c : Cpu) (n v : UInt8) : (Ratboy.Cpu.set_r c n v).irq_ack = c.irq_ack := by
  unfold Ratboy.Cpu.set_r; split <;> rfl
theorem ak_arith (c : Cpu) (o v : UInt8) : (Ratboy.Cpu.arith c o v).irq_ack = c.irq_ack := by
  unfold Ratboy.Cpu.arith; split <;> rfl
theorem ak_shift (c : Cpu) (o v : UInt8) : (Ratboy.Cpu.shift c o v).1.irq_ack = c.irq_ack := rfl
theorem ak_step_value (c : Cpu) (v : UInt8) (d : Bool) : (Ratboy.Cpu.step_value c v d).1.irq_ack = c.irq_ack := by
  unfold Ratboy.Cpu.step_value; split <;> rfl
theorem ak_apply_cb (c : Cpu) (v : UInt8) : (Ratboy.Cpu.apply_cb c v).1.irq_ack = c.irq_ack := by
  unfold Ratboy.Cpu.apply_cb; dsimp only; split <;> rfl

local macro "ak" : tactic =>
  `(tactic| (repeat' (first | split | dsimp only))
    <;> (try simp only [Ratboy.Cpu.finish, Ratboy.Cpu.idle, Ratboy.Cpu.read, Ratboy.Cpu.write,
          Ratboy.Cpu.read_imm, Ratboy.Cpu.pop, Ratboy.Cpu.push, Ratboy.Cpu.lock, ak_set_r, ak_set_rr,
          ak_arith, ak_shift, ak_step_value, ak_apply_cb])
    <;> first | rfl | skip)

theorem ak_cb (c : Cpu) (d : UInt8) : (Ratboy.Cpu.exec_cb c d).irq_ack = c.irq_ack := by
  unfold Ratboy.Cpu.exec_cb; ak
theorem ak_load_rr (c : Cpu) (d : UInt8) : (Ratboy.Cpu.load_rr c d).irq_ack = c.irq_ack := by
  unfold Ratboy.Cpu.load_rr; ak
theorem ak_add_hl (c : Cpu) : (Ratboy.Cpu.add_hl c).irq_ack = c.irq_ack := by
  unfold Ratboy.Cpu.add_hl Ratboy.Cpu.add_hl_alu; ak
theorem ak_load_indirect (c : Cpu) (d : UInt8) : (Ratboy.Cpu.load_indirect c d).irq_ack = c.irq_ack := by
  unfold Ratboy.Cpu.load_indirect; ak
theorem ak_inc_rr (c : Cpu) : (Ratboy.Cpu.inc_rr c).irq_ack = c.irq_ack := by
  unfold Ratboy.Cpu.inc_rr; ak
theorem ak_inc_dec (c : Cpu) (d : UInt8) (b : Bool) : (Ratboy.Cpu.inc_dec c d b).irq_ack = c.irq_ack := by
  unfold Ratboy.Cpu.inc_dec; ak
theorem ak_load_imm (c : Cpu) (d : UInt8) : (Ratboy.Cpu.load_imm c d).irq_ack = c.irq_ack := by
  unfold Ratboy.Cpu.load_imm; ak
theorem ak_accumulator (c : Cpu) : (Ratboy.Cpu.accumulator c).irq_ack = c.irq_ack := by
  unfold Ratboy.Cpu.accumulator Ratboy.Cpu.daa; ak
theorem ak_store_sp (c : Cpu) (d : UInt8) : (Ratboy.Cpu.store_sp c d).irq_ack = c.irq_ack := by
  unfold Ratboy.Cpu.store_sp; ak
theorem ak_jr (c : Cpu) (d : UInt8) : (Ratboy.Cpu.jr c d).irq_ack = c.irq_ack := by
  unfold Ratboy.Cpu.jr; ak
theorem ak_stop (c : Cpu) (irq : Irq) : (Ratboy.Cpu.stop c irq).irq_ack = c.irq_ack := by
  unfold Ratboy.Cpu.stop Ratboy.Cpu.wait; ak

theorem ak_low (c : Cpu) (d : UInt8) (irq : Irq) : (Ratboy.Cpu.exec_low c d irq).irq_ack = c.irq_ack := by
  unfold Ratboy.Cpu.exec_low
  dsimp only
  split
  · unfold Ratboy.Cpu.row0_low
    split
    · rfl
    · exact ak_store_sp c d
    · exact ak_stop c irq
    · exact ak_jr c d
  · split
    · exact ak_load_rr c d
    · exact ak_add_hl c
  · exact ak_load_indirect c d
  · exact ak_inc_rr c
  · exact ak_inc_dec c d _
  · exact ak_inc_dec c d _
  · exact ak_load_imm c d
  · exact ak_accumulator c

theorem ak_ctl (c : Cpu) (d : UInt8) : (Ratboy.Cpu.exec_ctl c d).irq_ack = c.irq_ack := by
  have ret_cond : (Ratboy.Cpu.ret_cond c d).irq_ack = c.irq_ack := by unfold Ratboy.Cpu.ret_cond; ak
  have high_imm : ∀ b, (Ratboy.Cpu.high_imm c d b).irq_ack = c.irq_ack := by
    intro b; unfold Ratboy.Cpu.high_imm; ak
  have add_sp : (Ratboy.Cpu.add_sp c d).irq_ack = c.irq_ack := by
    unfold Ratboy.Cpu.add_sp Ratboy.Cpu.sp_offset; ak
  have load_hl_sp : (Ratboy.Cpu.load_hl_sp c d).irq_ack = c.irq_ack := by
    unfold Ratboy.Cpu.load_hl_sp Ratboy.Cpu.sp_offset; ak
  have ret : ∀ b, (Ratboy.Cpu.ret c d b).irq_ack = c.irq_ack := by
    intro b; unfold Ratboy.Cpu.ret; ak
  have pop_rr : (Ratboy.Cpu.pop_rr c d).irq_ack = c.irq_ack := by unfold Ratboy.Cpu.pop_rr; ak
  have high_c : ∀ b, (Ratboy.Cpu.high_c c d b).irq_ack = c.irq_ack := by
    intro b; unfold Ratboy.Cpu.high_c; ak
  have absolute : ∀ b, (Ratboy.Cpu.absolute c d b).irq_ack = c.irq_ack := by
    intro b; unfold Ratboy.Cpu.absolute; ak
  have jump : ∀ b, (Ratboy.Cpu.jump c d b).irq_ack = c.irq_ack := by
    intro b; unfold Ratboy.Cpu.jump; ak
  have lock : (Ratboy.Cpu.lock c).irq_ack = c.irq_ack := rfl
  have call : ∀ b, (Ratboy.Cpu.call c d b).irq_ack = c.irq_ack := by
    intro b; unfold Ratboy.Cpu.call; ak
  have push_rr : (Ratboy.Cpu.push_rr c).irq_ack = c.irq_ack := by unfold Ratboy.Cpu.push_rr; ak
  have alu_imm : (Ratboy.Cpu.alu_imm c d).irq_ack = c.irq_ack := by unfold Ratboy.Cpu.alu_imm; ak
  have rst : (Ratboy.Cpu.rst c).irq_ack = c.irq_ack := by unfold Ratboy.Cpu.rst; ak
  unfold Ratboy.Cpu.exec_ctl
  split
  · unfold Ratboy.Cpu.row0; split
    · exact high_imm _
    · exact high_imm _
    · exact add_sp
    · exact load_hl_sp
    · exact ret_cond
  · unfold Ratboy.Cpu.row1; split
    · exact ret _
    · exact ret _
    · rfl
    · split <;> rfl
    · exact pop_rr
  · unfold Ratboy.Cpu.row2; split
    · exact high_c _
    · exact high_c _
    · exact absolute _
    · exact absolute _
    · exact jump _
  · unfold Ratboy.Cpu.row3; split
    · exact jump _
    · exact ak_cb c d
    · rfl
    · rfl
    · exact lock
  · unfold Ratboy.Cpu.call_cond; split
    · exact lock
    · exact call _
  · unfold Ratboy.Cpu.row5; split
    · exact push_rr
    · split
      · exact call _
      · exact lock
  · exact alu_imm
  · exact rst

theorem ak_int_begin (c : Cpu) : (Ratboy.Cpu.int_begin c).irq_ack = c.irq_ack := by
  unfold Ratboy.Cpu.int_begin; dsimp only; split <;> rfl

theorem ak_exec (again : Cpu → Cpu) (c : Cpu) (d : UInt8) (irq : Irq)
    (hagain : ∀ x : Cpu, (again x).irq_ack = x.irq_ack) :
    (Ratboy.Cpu.exec_with again c d irq).irq_ack = c.irq_ack := by
  unfold Ratboy.Cpu.exec_with
  split
  · exact ak_low c d irq
  · unfold Ratboy.Cpu.exec_load
    dsimp only
    split
    · unfold Ratboy.Cpu.halt Ratboy.Cpu.halt_hw
      split
      · ak
      split
      · rfl
      split
      · rfl
      split
      · exact ak_int_begin _
      · exact hagain _
    · ak
  · unfold Ratboy.Cpu.exec_arith; ak
  · exact ak_ctl c d

theorem ak_start_instr (c : Cpu) (d : UInt8) : (Ratboy.Cpu.start_instr c d).irq_ack = c.irq_ack := by
  unfold Ratboy.Cpu.start_instr; ak

theorem ak_fetch (again : Cpu → Cpu) (c : Cpu) (d : UInt8) (irq : Irq)
    (hagain : ∀ x : Cpu, (again x).irq_ack = x.irq_ack) :
    (Ratboy.Cpu.fetch_with again c d irq).irq_ack = c.irq_ack := by
  unfold Ratboy.Cpu.fetch_with
  split
  · exact ak_int_begin _
  · rw [ak_exec again _ d irq hagain, ak_start_instr]

/-- **Only the end of an interrupt dispatch acknowledges.** -/
theorem clock_ak (c : Cpu) (d : UInt8) (irq : Irq)
    (hint : c.phase = .interrupt → c.step.toNat ≠ 0 ∧ c.step.toNat < 4) :
    (Ratboy.Cpu.clock c d irq).irq_ack = c.irq_ack := by
  have inner : ∀ x : Cpu, (Ratboy.Cpu.fetch_inner x d irq).irq_ack = x.irq_ack :=
    fun x => ak_fetch _ x d irq (fun _ => rfl)
  unfold Ratboy.Cpu.clock
  split
  · exact ak_fetch _ c d irq inner
  · exact ak_exec _ c d irq inner
  · rename_i e
    obtain ⟨h0, h4⟩ := hint e
    unfold Ratboy.Cpu.int_step
    cases hs : c.step.toNat with
    | zero => exact absurd hs h0
    | succ k =>
      cases k with
      | zero => rfl
      | succ k =>
        cases k with
        | zero => rfl
        | succ k =>
          cases k with
          | zero => rfl
          | succ k => exfalso; omega
  · unfold Ratboy.Cpu.halted_done; split <;> rfl
  · rfl
  · rfl

end Acks

/-! ## What the state must satisfy before the M-cycle -/

/-- Before a `quick_cycle`: everything about the state that `quick_cycle` does not check itself. -/
structure At (chunk : Bool) (Good Idle : Gb P A → Prop) (q : Loop.Quick) (gb : Gb P A) (n : Nat) : Prop where
  lag : LagW Good q.lag gb n
  map : Map q gb
  /- `plain` -/
  lines : gb.joypad.lines_now = gb.joypad.lines
  jheld : gb.cpu.joypad_held = (gb.joypad.lines != 0x0F)
  stop : gb.stop_mode = false
  copy : gb.hdma.copying = false
  req : gb.hdma.request = .None
  pre : gb.hdma.prefetched = false
  noirq : gb.hdma.no_irq = false
  pause : gb.switch_pause = 0
  dma : gb.dma.running = false
  off : DmaPpu.hdma_enabled gb.ppu = false
  /- `runnable` and the running loop -/
  phase : gb.cpu.phase ≠ .halted
  phase2 : gb.cpu.phase ≠ .stopped
  was : gb.hdma.was_halted = false
  stall : gb.stall = 0
  halt : gb.halt_cycles = 0
  before : gb.dma.halted_before = false
  /- CPU invariants -/
  ack0 : gb.cpu.irq_ack = none
  istep : gb.cpu.phase = .interrupt → gb.cpu.step.toNat ≠ 0
  wrchk : ∀ a v, gb.cpu.next = .write a v → halt_checking gb.cpu = false
  /- bounds -/
  far : gb.counters.ticks.toNat + 48 < 2 ^ 59 - 2 ^ 18
  owed : q.lag.apu_owed.toNat + hits gb.tick_phase.toNat ((n + 4) * ticks_per_t gb) 2 < 2 ^ 64
  clk : (DmaPpu.cc gb.ppu).toNat + ds_step gb * lag_dots gb n < 2 ^ 64
  lyt : LytOk gb.ppu
  /- what the catch-up would show -/
  pend : gb.ie &&& (flushed chunk q.lag gb).iflag &&& 0x1F = gb.ie &&& gb.iflag &&& 0x1F
  en : DmaPpu.hdma_enabled (flushed chunk q.lag gb).ppu = false
  rq : DmaPpu.take_hdma_request (real chunk q.lag gb).ppu = ((real chunk q.lag gb).ppu, false)
  idle : ∀ c0, Idle (base q.lag gb c0)
  /- at HALT's check only: no held PPU request and HBlank DMA off once caught up -/
  chkq : halt_checking gb.cpu = true →
    (real chunk q.lag gb).ppu_irq_hold &&& gb.ie = 0 ∧ DmaPpu.hdma_enabled (real chunk q.lag gb).ppu = false
  ifx : gb.cpu.next = .read 0xFF0F → (if_exact q gb).1 = true →
    (flushed chunk q.lag gb).iflag &&& 0x1F = gb.iflag &&& 0x1F

/-! ## `complete` with HBlank DMA off -/

/-- The HDMA registers after `complete`: HALT's check notes no HBlank period. -/
def chk (g : Gb P A) : Ratboy.Gb.Hdma :=
  if halt_checking g.cpu then { g.hdma with halt_snapshot := 0 } else g.hdma

theorem complete_form (g : Gb P A) (d : UInt8) (hreq : g.hdma.request = .None)
    (hen : DmaPpu.hdma_enabled g.ppu = false) :
    complete g d = { g with cpu := Cpu.clock g.cpu d { pending := g.ie &&& g.iflag &&& 0x1F },
                            hdma := chk g } := by
  unfold chk
  cases hk : halt_checking g.cpu
  · have hk' : (g.cpu.phase == .exec && g.cpu.opcode == 0x76 && g.cpu.step == 1) = false := hk
    rw [complete_nocheck g d hk']
    rfl
  · have hk' : (g.cpu.phase == .exec && g.cpu.opcode == 0x76 && g.cpu.step == 1) = true := hk
    have hc : Hdma.halt_check g = { g with hdma := { g.hdma with halt_snapshot := 0 } } := by
      have r : (g.hdma.request == .Hblank) = false := by rw [hreq]; rfl
      unfold Hdma.halt_check Hdma.enabled_in_period
      rw [r, hen]
      rfl
    unfold complete
    dsimp only
    rw [hk', if_pos rfl, hc]
    dsimp only
    have z : ((0 : UInt8) == 2) = false := by decide
    rw [z, Bool.and_false, if_neg Bool.false_ne_true]
    rfl

/-! ## The CPU's access on the real console -/

/-- A read access that changes nothing: `cpu_access` is `complete_cpu` with the byte. -/
theorem acc_read (g : Gb P A) (out : Output) (a : UInt16) (d : UInt8)
    (hpins : g.cpu.next = .read a) (hdma : g.dma.running = false) (hbefore : g.dma.halted_before = false)
    (hheld : held g = false) (hpre : g.hdma.prefetched = false)
    (ha : (decide (a ≥ 0xFE00) && decide (a ≤ 0xFEFF)) = false)
    (hoam : g.config.model = .Dmg → ∀ x, g.cpu.idu_addr = some x → (x.toNat < 0xFE00 ∨ 0xFEFF < x.toNat))
    (hread : cpu_read Hdma.hooks (count_fetch g) a = (count_fetch g, d)) :
    cpu_access g out = (complete_cpu (count_fetch g) d, out) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := Steps.count_fetch_fields g
  have hb : Dma.begin (count_fetch g) = count_fetch g :=
    Steps.begin_idle _ (by rw [c2]; exact hdma) (by rw [c2]; exact hbefore)
      (by rw [Steps.held_count_fetch]; exact hheld)
  have ho : (count_fetch g).config.model = .Dmg →
      oam_bug (count_fetch g) (Cpu.Access.read a) = count_fetch g := by
    intro hm
    apply Steps.oam_bug_plain _ _ _ _ hm
    · rw [c1]; intro hm x hx; exact hoam (by rw [← c7]; exact hm) x hx
    · exact ha
  have hpre' : (count_fetch g).hdma.prefetched = false := by rw [c3]; exact hpre
  simp only [cpu_access, Cpu.pins, hpins, hb, hpre', Bool.false_and, Bool.false_eq_true, if_false,
    access, hread]
  split
  · rename_i hm; rw [ho (by simpa using hm)]
  · rfl

theorem acc_idle (g : Gb P A) (out : Output)
    (hpins : g.cpu.next = .idle) (hdma : g.dma.running = false) (hbefore : g.dma.halted_before = false)
    (hheld : held g = false) (hpre : g.hdma.prefetched = false)
    (hoam : g.config.model = .Dmg → ∀ x, g.cpu.idu_addr = some x → (x.toNat < 0xFE00 ∨ 0xFEFF < x.toNat)) :
    cpu_access g out = (complete_cpu (count_fetch g) 0xFF, out) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := Steps.count_fetch_fields g
  have hb : Dma.begin (count_fetch g) = count_fetch g :=
    Steps.begin_idle _ (by rw [c2]; exact hdma) (by rw [c2]; exact hbefore)
      (by rw [Steps.held_count_fetch]; exact hheld)
  have ho : (count_fetch g).config.model = .Dmg →
      oam_bug (count_fetch g) Cpu.Access.idle = count_fetch g := by
    intro hm
    apply Steps.oam_bug_plain _ _ _ trivial hm
    rw [c1]; intro hm' x hx; exact hoam (by rw [← c7]; exact hm) x hx
  have hpre' : (count_fetch g).hdma.prefetched = false := by rw [c3]; exact hpre
  simp only [cpu_access, Cpu.pins, hpins, hb, hpre', Bool.false_and, Bool.false_eq_true, if_false,
    access]
  split
  · rename_i hm; rw [ho (by simpa using hm)]
  · rfl

/-! ## A read or idle M-cycle, HALT's check included -/

/-- quick's M-cycle that changes no memory: the CPU clocks with `d`. -/
def after (gb : Gb P A) (d : UInt8) : Gb P A :=
  Commute.Wr gb.halt_cycles (chk gb) gb.dma gb.ie gb.joypad
    (Gc (Cpu.clock gb.cpu d { pending := gb.ie &&& gb.iflag &&& 0x1F }) gb.wram gb.hram
      (gb.counters.cycles + 1) (ins_next gb) gb)

def ticked (gb : Gb P A) : Gb P A :=
  { gb with counters := { gb.counters with
      ticks := gb.counters.ticks + UInt64.ofNat (4 * ticks_per_t gb) } }

theorem read_core (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag}
    {gb : Gb P A} {n : Nat} (h : LagW Good q gb n) (out : Output) (d : UInt8)
    (lines : gb.joypad.lines_now = gb.joypad.lines) (jheld : gb.cpu.joypad_held = (gb.joypad.lines != 0x0F))
    (stop : gb.stop_mode = false) (phase : gb.cpu.phase ≠ .halted) (phase2 : gb.cpu.phase ≠ .stopped)
    (was : gb.hdma.was_halted = false) (copy : gb.hdma.copying = false) (stall : gb.stall = 0)
    (halt : gb.halt_cycles = 0) (req : gb.hdma.request = .None) (noirq : gb.hdma.no_irq = false)
    (pause : gb.switch_pause = 0)
    (ack : (Cpu.clock gb.cpu d { pending := gb.ie &&& gb.iflag &&& 0x1F }).irq_ack = none)
    (cstop : (Cpu.clock gb.cpu d { pending := gb.ie &&& gb.iflag &&& 0x1F }).phase ≠ .stopped)
    (hroom : gb.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18)
    (howed : q.apu_owed.toNat + hits gb.tick_phase.toNat ((n + 4) * ticks_per_t gb) 2 < 2 ^ 64)
    (hpend : gb.ie &&& (flushed chunk q gb).iflag &&& 0x1F = gb.ie &&& gb.iflag &&& 0x1F)
    (hen : DmaPpu.hdma_enabled (flushed chunk q gb).ppu = false)
    (hrq : DmaPpu.take_hdma_request (real chunk q gb).ppu = ((real chunk q gb).ppu, false))
    (c0 : Cart.Cart) (hidle : Idle (base q gb c0))
    (hchk : halt_checking gb.cpu = true →
      (real chunk q gb).ppu_irq_hold &&& gb.ie = 0 ∧ DmaPpu.hdma_enabled (real chunk q gb).ppu = false)
    (hacc : ∀ g : Gb P A,
      g = { real chunk q gb with counters := { (real chunk q gb).counters with
              cycles := (real chunk q gb).counters.cycles + 1 } } →
      cpu_access g out = (complete_cpu (count_fetch g) d, out)) :
    m_cycle (real chunk q gb) out = (real chunk q (ticked (after gb d)), out) ∧
      LagW Good q (ticked (after gb d)) (n + 4) := by
  obtain ⟨rr, hp⟩ := real_view_w chunk law h hpend
  have hstop' : ((Cpu.clock gb.cpu d { pending := gb.ie &&& gb.iflag &&& 0x1F }).phase
      == .stopped) = (gb.cpu.phase == .stopped) := by
    have e2 : (gb.cpu.phase == .stopped) = false := by
      revert phase2; cases gb.cpu.phase <;> intro x <;> first | rfl | exact absurd rfl x
    rw [e2]
    revert cstop
    cases (Cpu.clock gb.cpu d { pending := gb.ie &&& gb.iflag &&& 0x1F }).phase <;>
      intro x <;> first | rfl | exact absurd rfl x
  have hW : LagW Good q (Commute.Wr gb.halt_cycles (chk gb) gb.dma gb.ie gb.joypad gb) n :=
    ⟨law.good_wr _ _ _ _ _ _ h.good, h.sync, h.cart, h.len, h.owed, h.clock, h.tick, h.apu⟩
  have w : LagW Good q (ticked (after gb d)) (n + 4) :=
    lagw_adv law hW (Cpu.clock gb.cpu d { pending := gb.ie &&& gb.iflag &&& 0x1F }) gb.wram gb.hram
      (gb.counters.cycles + 1) (ins_next gb) hroom howed
  refine ⟨?_, w⟩
  -- the reference body
  have hbody : m_cycle_body (real chunk q gb) out =
      (Commute.Wr gb.halt_cycles (chk gb) gb.dma gb.ie gb.joypad
        (Gc (Cpu.clock gb.cpu d { pending := gb.ie &&& gb.iflag &&& 0x1F }) gb.wram gb.hram
          (gb.counters.cycles + 1) (ins_next gb) (real chunk q gb)), out, true) := by
    have hq : Steps.Quiet (real chunk q gb) :=
      ⟨by rw [rr.joypad]; exact lines, by rw [rr.cpu, rr.joypad]; exact jheld,
        by rw [rr.stop_mode]; exact stop, hrq⟩
    rw [Steps.body_running _ out hq (by rw [rr.cpu]; exact phase) (by rw [rr.cpu]; exact phase2)
      (by rw [rr.hdma]; exact was) (by rw [rr.hdma]; exact copy) (by rw [rr.stall]; exact stall)
      (by rw [rr.halt_cycles]; exact halt) (by rw [rr.hdma]; exact req)]
    rw [hacc _ rfl]
    dsimp only
    generalize hG : count_fetch { real chunk q gb with counters := { (real chunk q gb).counters with
        cycles := (real chunk q gb).counters.cycles + 1 } } = G
    have G1 : G = { real chunk q gb with counters := { (real chunk q gb).counters with
        cycles := gb.counters.cycles + 1, instructions := ins_next gb } } := by
      rw [← hG]
      unfold count_fetch ins_next
      dsimp only
      rw [rr.cpu, rr.cycles, ← rr.instructions]
      split <;> rfl
    have gcpu : G.cpu = gb.cpu := by rw [G1]; exact rr.cpu
    have ghd : G.hdma = gb.hdma := by rw [G1]; exact rr.hdma
    have gie : G.ie = gb.ie := by rw [G1]; exact rr.ie
    have gif : G.ie &&& G.iflag &&& 0x1F = gb.ie &&& gb.iflag &&& 0x1F := by rw [G1]; exact hp
    have gnoirq : G.hdma.no_irq = false := by rw [ghd]; exact noirq
    have gpause : G.switch_pause = 0 := by rw [G1]; exact rr.switch_pause.trans pause
    have gack : (Cpu.clock G.cpu d { pending := G.ie &&& G.iflag &&& 0x1F }).irq_ack = none := by
      rw [gcpu, gif]; exact ack
    have gstop : (Cpu.clock G.cpu d { pending := G.ie &&& G.iflag &&& 0x1F }).phase ≠ .stopped := by
      rw [gcpu, gif]; exact cstop
    have done : complete_cpu G d =
        { G with cpu := Cpu.clock gb.cpu d { pending := gb.ie &&& gb.iflag &&& 0x1F }, hdma := chk gb } := by
      cases hk : halt_checking gb.cpu
      · rw [Steps.complete_plain G d gnoirq (by rw [gcpu]; exact hk) gack gstop gpause, gcpu, gif]
        unfold chk
        rw [hk, if_neg Bool.false_ne_true, ← ghd]
      · obtain ⟨ghold, gen⟩ := hchk hk
        have gform := complete_form G d (by rw [ghd]; exact req) (by rw [G1]; exact gen)
        have e : chk G = chk gb := by unfold chk; rw [gcpu, ghd]
        rw [gcpu, gif, e] at gform
        rw [CompleteEq.complete_eq G d gnoirq (by rw [gie, G1]; exact ghold) gpause
          (by rw [gform]; exact ack) (by rw [gform]; exact cstop), gform]
    rw [done, ← rr.halt_cycles, ← rr.dma, ← rr.ie, ← rr.joypad, ← rr.wram, ← rr.hram, G1]
    rfl
  exact step_generic_w chunk law h w
    (fun g => Commute.Wr gb.halt_cycles (chk gb) gb.dma gb.ie gb.joypad
      (Gc (Cpu.clock gb.cpu d { pending := gb.ie &&& gb.iflag &&& 0x1F }) gb.wram gb.hram
        (gb.counters.cycles + 1) (ins_next gb) g))
    c0 rfl rfl rfl (fun _ => rfl) (fun _ _ => rfl) rfl
    (fun k => by
      dsimp only
      rw [Commute.run_t_Wr, Behind.run_t_Gc k _ _ _ _ _ (base q gb c0) hstop'])
    (fun _ => rfl) (fun _ _ => rfl)
    (law.idle_wr _ _ _ _ _ _ (law.idle_gc _ _ _ _ _ _ (law.idle_run_t n _ hidle))) hen out out hbody

/-! ## `quick_cycle`, taken apart -/

/-- The access of `quick_cycle`. -/
def acc (q : Loop.Quick) (gb : Gb P A) : Option (UInt8 × Loop.Quick × Gb P A) :=
  match gb.cpu.next with
  | .read a => match quick_read q gb a with
    | some (d, q, g) => if (gb.cpu.phase == .fetch) && d == 0x10 then none else some (d, q, g)
    | none => none
  | .write a v => (quick_write q gb a v).map (fun r => (0xFF, r.1, r.2))
  | .idle => some (0xFF, q, gb)

/-- The counters and `complete` of `quick_cycle`, on the console after the access. -/
def done (gb g1 : Gb P A) (d : UInt8) (m : UInt64) : Gb P A :=
  let g := complete { g1 with counters := { g1.counters with
    cycles := g1.counters.cycles + 1,
    instructions := if gb.cpu.phase == .fetch then g1.counters.instructions + 1
      else g1.counters.instructions } } d
  { g with counters := { g.counters with ticks := g.counters.ticks + m } }

/-- What `quick_cycle`'s refusal tests. -/
def refuse (gb : Gb P A) : Bool :=
  (if gb.cpu.phase == .interrupt then decide (gb.cpu.step ≥ 4)
    else !(gb.cpu.phase == .fetch) && gb.cpu.opcode == 0x10) ||
  (match gb.cpu.idu_addr with
   | some a => !gb.config.is_cgb && decide (a ≥ 0xFE00) && decide (a ≤ 0xFEFF)
   | none => false)

theorem quick_cycle_eq (q : Loop.Quick) (gb : Gb P A) (m : UInt64) :
    quick_cycle_opt q gb m = if refuse gb = true then none
      else (acc q gb).map (fun r => (r.2.1, done gb r.2.2 r.1 m)) := by
  unfold quick_cycle_opt acc refuse done
  dsimp only
  refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
  cases gb.cpu.next with
  | read a =>
    dsimp only
    cases quick_read q gb a with
    | none => rfl
    | some r =>
      obtain ⟨d, q1, g1⟩ := r
      dsimp only
      cases (gb.cpu.phase == .fetch && d == 0x10) <;> rfl
  | write a v =>
    dsimp only
    cases quick_write q gb a v <;> rfl
  | idle => rfl

theorem quick_cycle_some {q q' : Loop.Quick} {gb g' : Gb P A} {m : UInt64}
    (h : quick_cycle_opt q gb m = some (q', g')) :
    refuse gb = false ∧ ∃ d g1, acc q gb = some (d, q', g1) ∧ g' = done gb g1 d m := by
  rw [quick_cycle_eq] at h
  cases hr : refuse gb
  rotate_left
  · rw [hr, if_pos rfl] at h; cases h
  rw [hr, if_neg Bool.false_ne_true] at h
  refine ⟨rfl, ?_⟩
  cases ha : acc q gb with
  | none => rw [ha] at h; cases h
  | some r =>
    obtain ⟨d, q1, g1⟩ := r
    rw [ha] at h
    injection h with h
    injection h with h1 h2
    subst h1
    exact ⟨d, g1, rfl, h2.symm⟩

/-- The CPU facts `plain` and `runnable` leave to `quick_cycle`'s refusal. -/
structure CpuOk (gb : Gb P A) : Prop where
  int : gb.cpu.phase = .interrupt → gb.cpu.step.toNat < 4
  stp : gb.cpu.phase ≠ .fetch → gb.cpu.phase ≠ .interrupt → gb.cpu.opcode ≠ 0x10
  oam : gb.config.model = .Dmg → ∀ x, gb.cpu.idu_addr = some x → (x.toNat < 0xFE00 ∨ 0xFEFF < x.toNat)

theorem cpu_ok {gb : Gb P A} (h : refuse gb = false) : CpuOk gb := by
  unfold refuse at h
  rw [Bool.or_eq_false_iff] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro e
    rw [e, if_pos (by rfl)] at h1
    have x := of_decide_eq_false h1
    rw [ge_iff_le, UInt8.le_iff_toNat_le, show (4 : UInt8).toNat = 4 from rfl] at x
    omega
  · intro e1 e2 e3
    have b2 : ¬ (gb.cpu.phase == .interrupt) = true := by
      intro c; revert c e2; cases gb.cpu.phase <;> intro e2 c <;> first | exact e2 rfl | cases c
    have b1 : (gb.cpu.phase == .fetch) = false := by
      revert e1; cases gb.cpu.phase <;> intro e1 <;> first | rfl | exact absurd rfl e1
    rw [if_neg b2, b1, e3] at h1
    cases h1
  · intro hm x hx
    rw [hx] at h2
    have c : gb.config.is_cgb = false := by unfold PowerOn.is_cgb; rw [hm]; rfl
    dsimp only at h2
    rw [c, Bool.not_false, Bool.true_and, Bool.and_eq_false_iff] at h2
    rcases h2 with h2 | h2
    · have y := of_decide_eq_false h2
      rw [ge_iff_le, UInt16.le_iff_toNat_le, show (0xFE00 : UInt16).toNat = 0xFE00 from rfl] at y
      omega
    · have y := of_decide_eq_false h2
      rw [UInt16.le_iff_toNat_le, show (0xFEFF : UInt16).toNat = 0xFEFF from rfl] at y
      omega

theorem cpu_clock_ok {chunk : Bool} {Good Idle : Gb P A → Prop} {q : Loop.Quick} {gb : Gb P A} {n : Nat}
    (h : At chunk Good Idle q gb n) (k : CpuOk gb) (d : UInt8) (irq : Cpu.Irq) :
    (Cpu.clock gb.cpu d irq).irq_ack = none ∧ (Cpu.clock gb.cpu d irq).phase ≠ .stopped :=
  ⟨by rw [clock_ak _ _ _ (fun e => ⟨h.istep e, k.int e⟩)]; exact h.ack0,
    clock_ns _ _ _ k.stp h.phase2⟩

/-! ## The M-cycles -/

theorem map_of {q : Loop.Quick} {g g' : Gb P A} (m : Map q g) (hb : g'.boot_mapped = g.boot_mapped)
    (hc : ∀ a, g'.cart.rom_offset a = g.cart.rom_offset a) (hg : g'.cgb_mode = g.cgb_mode)
    (hs : g'.svbk = g.svbk) (hw : g'.wram.size = g.wram.size) : Map q g' := by
  have w : wram_index g' 0xD000 = wram_index g 0xD000 := by unfold wram_index; rw [hg, hs, hw]
  exact ⟨m.boot.trans hb.symm, by rw [hc]; exact m.lo, by rw [hc]; exact m.hi, by rw [w]; exact m.wram⟩

/-- A read or idle M-cycle's `done` when the access changes at most the cartridge's clock. -/
theorem done_read {gb g1 : Gb P A} (d : UInt8) (k : Cart.Cart) (e : g1 = Sc k gb)
    (hreq : gb.hdma.request = .None) (hoff : DmaPpu.hdma_enabled gb.ppu = false) :
    done gb g1 d (Lib.m_ticks gb) = ticked (after g1 d) := by
  subst e
  unfold done
  rw [complete_form _ d (by exact hreq) (by exact hoff), m_ticks_eq]
  rfl

/-- And of a write M-cycle, which is not HALT's check. -/
theorem done_write {gb g1 : Gb P A} (d : UInt8) (hcpu : g1.cpu = gb.cpu) (hie : g1.ie = gb.ie)
    (hif : g1.iflag = gb.iflag) (hc : g1.counters = gb.counters) (hds : g1.double_speed = gb.double_speed)
    (hk : halt_checking gb.cpu = false) :
    done gb g1 d (Lib.m_ticks gb) =
      adv g1 (Cpu.clock gb.cpu d { pending := gb.ie &&& gb.iflag &&& 0x1F }) g1.wram g1.hram
        (gb.counters.cycles + 1) (ins_next gb) := by
  have t : ticks_per_t g1 = ticks_per_t gb := by unfold ticks_per_t; rw [hds]
  have x : ∀ g : Gb P A, g.cpu = gb.cpu → (g.cpu.phase == .exec && g.cpu.opcode == 0x76 && g.cpu.step == 1) = false := by
    intro g e; rw [e]; exact hk
  have y := fun (G : Gb P A) (e : G.cpu = gb.cpu) => complete_nocheck G d (x G e)
  dsimp only [done]
  rw [y, m_ticks_eq]
  rotate_left
  · exact hcpu
  unfold adv ins_next Gc Cpu.at_fetch
  rw [t, hc, hcpu, hie, hif]

/-- `cart_sync` moves only the cartridge's clock. -/
theorem cs_form (q : Lag) (gb : Gb P A) : ∃ k, cart_sync q gb = ({ q with cart_at := gb.counters.ticks }, Sc k gb) ∧
    CartRom.SameRom gb.cart k :=
  ⟨_, cart_sync_eq q gb, CartRom.iter_rom _ _⟩

set_option maxHeartbeats 1000000 in
/-- **One `quick_cycle` is one reference M-cycle of the real state.** -/
theorem qcycle_m (chunk : Bool) {Good Idle : Gb P A → Prop} {Caught : P → Prop} (law : Laws Good Idle)
    (io : IoLaws Good Idle Caught) {q q' : Loop.Quick} {gb g' : Gb P A} {n : Nat} (out : Output)
    (h : At chunk Good Idle q gb n) (hcR : Caught (real chunk q.lag gb).ppu)
    (hq : quick_cycle_opt q gb (Lib.m_ticks gb) = some (q', g')) :
    m_cycle (real chunk q.lag gb) out = (real chunk q'.lag g', out) ∧
      LagW Good q'.lag g' (n + 4) ∧ Map q' g' := by
  obtain ⟨hr, d, g1, ha, he⟩ := quick_cycle_some hq
  have ck := cpu_ok hr
  have facts := cpu_clock_ok h ck
  have hroom : gb.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18 := by have := h.far; omega
  have rr := rest_real_w chunk law h.lag
  -- reads and idle: the CPU's access on the real console, everything else is `read_core`
  have core : ∀ (l : Lag) (g : Gb P A) (d : UInt8) (k : Cart.Cart), g = Sc k gb → LagW Good l g n →
      l.apu_owed = q.lag.apu_owed → flushed chunk l g = flushed chunk q.lag gb →
      real chunk l g = real chunk q.lag gb → Idle (base l g gb.cart) →
      (∀ x : Gb P A, x = { real chunk l g with counters := { (real chunk l g).counters with
              cycles := (real chunk l g).counters.cycles + 1 } } →
        cpu_access x out = (complete_cpu (count_fetch x) d, out)) →
      m_cycle (real chunk q.lag gb) out = (real chunk l (ticked (after g d)), out) ∧
        LagW Good l (ticked (after g d)) (n + 4) := by
    intro l g d k e lg ow fl er idl hacc
    subst e
    rw [← er]
    exact read_core chunk law lg out d h.lines h.jheld h.stop h.phase h.phase2 h.was h.copy h.stall
      h.halt h.req h.noirq h.pause (facts d _).1 (facts d _).2 hroom
      (by rw [ow]; exact h.owed) (by rw [fl]; exact h.pend) (by rw [fl]; exact h.en)
      (by rw [er]; exact h.rq) gb.cart idl (by rw [er]; exact h.chkq) hacc
  -- what the access needs of the real console (with the M-cycle counted)
  have static : ∀ x : Gb P A, x = { real chunk q.lag gb with counters := { (real chunk q.lag gb).counters with
        cycles := (real chunk q.lag gb).counters.cycles + 1 } } →
      x.cpu = gb.cpu ∧ x.dma.running = false ∧ x.dma.halted_before = false ∧ held x = false ∧
      x.hdma.prefetched = false ∧
      (x.config.model = .Dmg → ∀ a, x.cpu.idu_addr = some a → (a.toNat < 0xFE00 ∨ 0xFEFF < a.toNat)) := by
    intro x e
    have xc : x.cpu = gb.cpu := by rw [e]; exact rr.cpu
    have xd : x.dma = gb.dma := by rw [e]; exact rr.dma
    have xh : x.hdma = gb.hdma := by rw [e]; exact rr.hdma
    have xf : x.config = gb.config := by rw [e]; exact rr.config
    refine ⟨xc, by rw [xd]; exact h.dma, by rw [xd]; exact h.before, ?_, by rw [xh]; exact h.pre, ?_⟩
    · have e1 : (gb.cpu.phase == .halted) = false := by
        have := h.phase; revert this; cases gb.cpu.phase <;> intro this <;> first | rfl | exact absurd rfl this
      have e2 : (gb.cpu.phase == .stopped) = false := by
        have := h.phase2; revert this; cases gb.cpu.phase <;> intro this <;> first | rfl | exact absurd rfl this
      unfold held; rw [xc, e1, e2]; rfl
    · rw [xf, xc]; exact ck.oam
  have keepg : ∀ d, g' = ticked (after gb d) → Map q g' := by
    intro d e
    rw [e]
    exact map_of h.map rfl (fun _ => rfl) rfl rfl rfl
  -- a read or idle that changes nothing
  have plainr : ∀ d, q' = q → g1 = gb → d = d →
      (∀ x : Gb P A, x = { real chunk q.lag gb with counters := { (real chunk q.lag gb).counters with
              cycles := (real chunk q.lag gb).counters.cycles + 1 } } →
        cpu_access x out = (complete_cpu (count_fetch x) d, out)) →
      g' = done gb g1 d (Lib.m_ticks gb) →
      m_cycle (real chunk q.lag gb) out = (real chunk q'.lag g', out) ∧
        LagW Good q'.lag g' (n + 4) ∧ Map q' g' := by
    intro d eq eg _ hacc he
    have eg' : g' = ticked (after gb d) := by
      rw [he, eg]; exact done_read d gb.cart rfl h.req h.off
    obtain ⟨a, b⟩ := core q.lag gb d gb.cart rfl h.lag rfl rfl rfl (h.idle _) hacc
    rw [eq, eg']
    exact ⟨a, b, eg' ▸ keepg d eg'⟩
  unfold acc at ha
  cases hn : gb.cpu.next with
  | idle =>
    rw [hn] at ha
    dsimp only at ha
    injection ha with ha
    injection ha with ha1 ha
    injection ha with ha2 ha3
    refine plainr d ha2.symm ha3.symm rfl ?_ he
    intro x ex
    obtain ⟨xc, x1, x2, x3, x4, x5⟩ := static x ex
    rw [← ha1]
    exact acc_idle x out (by rw [xc]; exact hn) x1 x2 x3 x4 x5
  | read a =>
    rw [hn] at ha
    dsimp only at ha
    cases hqr : quick_read q gb a with
    | none => rw [hqr] at ha; cases ha
    | some r =>
    obtain ⟨d', qr, gr⟩ := r
    rw [hqr] at ha
    dsimp only at ha
    split at ha
    · cases ha
    injection ha with ha
    injection ha with ha1 ha
    injection ha with ha2 ha3
    rw [ha1, ha2, ha3] at hqr
    clear ha1 ha2 ha3
    -- the access, given what `cpu_read` returns on the real console
    have viar : ∀ (x : Gb P A), x = { real chunk q.lag gb with counters := { (real chunk q.lag gb).counters with
            cycles := (real chunk q.lag gb).counters.cycles + 1 } } →
        (decide (a ≥ 0xFE00) && decide (a ≤ 0xFEFF)) = false →
        cpu_read Hdma.hooks (count_fetch x) a = (count_fetch x, d) →
        cpu_access x out = (complete_cpu (count_fetch x) d, out) := by
      intro x ex hx hread
      obtain ⟨xc, x1, x2, x3, x4, x5⟩ := static x ex
      exact acc_read x out a d (by rw [xc]; exact hn) x1 x2 x3 x4 hx x5 hread
    have nofe : (a.toNat < 0xFE00 ∨ 0xFEFF < a.toNat) →
        (decide (a ≥ 0xFE00) && decide (a ≤ 0xFEFF)) = false := by
      intro r
      rw [Bool.and_eq_false_iff]
      rcases r with r | r
      · exact Or.inl (decide_eq_false (by
          rw [ge_iff_le, UInt16.le_iff_toNat_le, show (0xFE00 : UInt16).toNat = 0xFE00 from rfl]; omega))
      · exact Or.inr (decide_eq_false (by
          rw [UInt16.le_iff_toNat_le, show (0xFEFF : UInt16).toNat = 0xFEFF from rfl]; omega))
    have cf : ∀ (x : Gb P A), (count_fetch x).dma.running = x.dma.running := by
      intro x; rw [(Steps.count_fetch_fields x).2.1]
    have busy : ∀ (x : Gb P A), x.dma.running = false → (count_fetch x).dma.busy = false := by
      intro x hx
      simp only [OamDma.busy, cf, hx, Bool.false_and]
    have plain : (a.toNat < 0x8000 ∨ (0xA000 ≤ a.toNat ∧ a.toNat < 0xFE00) ∨ 0xFF80 ≤ a.toNat) →
        (∀ x : Gb P A, x = { real chunk q.lag gb with counters := { (real chunk q.lag gb).counters with
            cycles := (real chunk q.lag gb).counters.cycles + 1 } } → read_other x a = d) →
        q' = q → g1 = gb → (a.toNat < 0xFE00 ∨ 0xFEFF < a.toNat) →
        m_cycle (real chunk q.lag gb) out = (real chunk q'.lag g', out) ∧
          LagW Good q'.lag g' (n + 4) ∧ Map q' g' := by
      intro rg hro eq eg nf
      refine plainr d eq eg rfl ?_ he
      intro x ex
      refine viar x ex (nofe nf) ?_
      obtain ⟨_, x1, _⟩ := static x ex
      rw [PlainBus.cpu_read_plain Hdma.hooks (count_fetch x) a (busy x x1) rg,
        show read_other (count_fetch x) a = read_other x a by unfold count_fetch; split <;> rfl, hro x ex]
    unfold quick_read at hqr
    by_cases c1 : a < 0x8000
    · rw [if_pos c1] at hqr
      have c1' : a.toNat < 0x8000 := by rw [UInt16.lt_iff_toNat_lt] at c1; exact c1
      have val : d = read_other gb a ∧ q' = q ∧ g1 = gb := by
        cases hb : q.boot
        · rw [hb, if_neg Bool.false_ne_true] at hqr
          dsimp only at hqr
          injection hqr with hqr
          injection hqr with e1 hqr
          injection hqr with e2 e3
          refine ⟨?_, e2.symm, e3.symm⟩
          have x := rd_rom h.map a c1'
          unfold rd at x
          rw [if_pos c1, if_neg (by rw [hb]; exact fun y => Bool.false_ne_true y.1)] at x
          dsimp only at x
          injection x with x
          rw [← e1, x]
        · rw [hb, if_pos rfl] at hqr
          injection hqr with hqr
          injection hqr with e1 hqr
          injection hqr with e2 e3
          exact ⟨e1.symm, e2.symm, e3.symm⟩
      refine plain (Or.inl c1') ?_ val.2.1 val.2.2 (Or.inl (by omega))
      intro x ex
      rw [show read_other x a = read_other (real chunk q.lag gb) a by rw [ex]; rfl, val.1]
      exact read_other_rom gb _ rr (rom_real_w chunk law h.lag) a c1'
    rw [if_neg c1] at hqr
    have c1' : ¬ a.toNat < 0x8000 := by rw [UInt16.lt_iff_toNat_lt] at c1; exact c1
    have rest : ((0xC000 ≤ a.toNat ∧ a.toNat < 0xFE00) ∨ (0xFF80 ≤ a.toNat ∧ a.toNat < 0xFFFF) ∨ a = 0xFFFF) →
        d = read_other gb a → q' = q → g1 = gb →
        m_cycle (real chunk q.lag gb) out = (real chunk q'.lag g', out) ∧
          LagW Good q'.lag g' (n + 4) ∧ Map q' g' := by
      intro rg val eq eg
      have ff : a = 0xFFFF → a.toNat = 0xFFFF := by intro e; rw [e]; rfl
      refine plain ?_ ?_ eq eg ?_
      · rcases rg with ⟨u, v⟩ | ⟨u, _⟩ | e
        · exact Or.inr (Or.inl ⟨by omega, v⟩)
        · exact Or.inr (Or.inr u)
        · have := ff e; exact Or.inr (Or.inr (by omega))
      · intro x ex
        rw [show read_other x a = read_other (real chunk q.lag gb) a by rw [ex]; rfl, val]
        exact read_other_rest gb _ rr a rg
      · rcases rg with ⟨_, v⟩ | ⟨u, _⟩ | e
        · exact Or.inl v
        · exact Or.inr (by omega)
        · have := ff e; exact Or.inr (by omega)
    split at hqr
    · rename_i c2
      simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt16.le_iff_toNat_le,
        UInt16.lt_iff_toNat_lt, UInt16.reduceToNat] at c2
      injection hqr with hqr
      injection hqr with e1 hqr
      injection hqr with e2 e3
      refine rest (Or.inl c2) ?_ e2.symm e3.symm
      rw [← e1, PlainBus.read_other_wram gb a c2.1 c2.2, wram_at_index h.map]
    split at hqr
    · rename_i c3
      simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt16.le_iff_toNat_le,
        UInt16.lt_iff_toNat_lt, UInt16.reduceToNat] at c3
      injection hqr with hqr
      injection hqr with e1 hqr
      injection hqr with e2 e3
      refine rest (Or.inr (Or.inl c3)) ?_ e2.symm e3.symm
      rw [← e1, PlainBus.read_other_hram gb a c3.1 c3.2]
    split at hqr
    · rename_i c4
      have c4' : a = 0xFFFF := beq_iff_eq.mp c4
      injection hqr with hqr
      injection hqr with e1 hqr
      injection hqr with e2 e3
      refine rest (Or.inr (Or.inr c4')) ?_ e2.symm e3.symm
      rw [← e1, c4', PlainBus.read_other_ie]
    split at hqr
    · -- cartridge RAM
      rename_i c5
      simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt16.le_iff_toNat_le,
        UInt16.lt_iff_toNat_lt, UInt16.reduceToNat] at c5
      obtain ⟨k, hcs, sk⟩ := cs_form q.lag gb
      have fl := flushed_cart_sync chunk q.lag gb h.lag.sync h.lag.cart
      rw [hcs] at hqr fl
      dsimp only at hqr fl
      injection hqr with hqr
      injection hqr with e1 hqr
      injection hqr with e2 e3
      obtain ⟨lg, hat, er⟩ := synced_facts chunk law h.lag hcs
      generalize hl : ({ q.lag with cart_at := gb.counters.ticks } : Lag) = l at e2 fl lg hat er
      have idl : Idle (base l (Sc k gb) gb.cart) := by rw [← hl]; exact h.idle gb.cart
      obtain ⟨hcart, _⟩ := real_synced chunk law lg hat
      have acc' : ∀ x : Gb P A, x = { real chunk l (Sc k gb) with
            counters := { (real chunk l (Sc k gb)).counters with
              cycles := (real chunk l (Sc k gb)).counters.cycles + 1 } } →
          cpu_access x out = (complete_cpu (count_fetch x) d, out) := by
        intro x ex
        rw [← er] at ex
        obtain ⟨_, x1, _⟩ := static x ex
        refine viar x ex (nofe (Or.inl (by omega))) ?_
        rw [PlainBus.cpu_read_plain Hdma.hooks (count_fetch x) a (busy x x1)
          (Or.inr (Or.inl ⟨c5.1, by omega⟩)),
          show read_other (count_fetch x) a = read_other x a by unfold count_fetch; split <;> rfl,
          show read_other x a = read_other (real chunk q.lag gb) a by rw [ex]; rfl, er,
          PlainBus.read_other_cart_ram _ _ c5.1 c5.2, hcart]
        exact congrArg _ e1
      obtain ⟨u, v⟩ := core l (Sc k gb) d k rfl lg (by rw [← hl]) fl er.symm idl acc'
      have eg' : g' = ticked (after (Sc k gb) d) := by
        rw [he, ← e3]
        exact done_read d k rfl h.req h.off
      have ql : q'.lag = l := by rw [← e2]
      rw [ql, eg']
      refine ⟨u, v, ?_⟩
      rw [← e2]
      exact map_of ⟨h.map.boot, h.map.lo, h.map.hi, h.map.wram⟩ rfl (fun b => sk.2 b) rfl rfl rfl
    split at hqr
    · -- IF
      rename_i c6
      have c6' : a = 0xFF0F := beq_iff_eq.mp c6
      cases hif : if_exact q gb with
      | mk ok qi =>
      rw [hif] at hqr
      dsimp only at hqr
      cases ok
      · rw [if_neg Bool.false_ne_true] at hqr; cases hqr
      rw [if_pos rfl] at hqr
      injection hqr with hqr
      injection hqr with e1 hqr
      injection hqr with e2 e3
      have hfl : (flushed chunk q.lag gb).iflag &&& 0x1F = gb.iflag &&& 0x1F :=
        h.ifx (by rw [hn, c6']) (by rw [hif])
      have ql : q'.lag = q.lag ∧ q'.boot = q.boot ∧ q'.rom_lo = q.rom_lo ∧ q'.rom_hi = q.rom_hi ∧
          q'.wram_hi = q.wram_hi := by
        have : qi = (if_exact q gb).2 := by rw [hif]
        rw [← e2, this]
        unfold if_exact
        dsimp only
        cases q.if_valid <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      have acc' : ∀ x : Gb P A, x = { real chunk q.lag gb with counters := { (real chunk q.lag gb).counters with
              cycles := (real chunk q.lag gb).counters.cycles + 1 } } →
          cpu_access x out = (complete_cpu (count_fetch x) d, out) := by
        intro x ex
        obtain ⟨_, x1, _⟩ := static x ex
        refine viar x ex (nofe (Or.inr (by rw [c6']; decide))) ?_
        have hifr : (count_fetch x).iflag &&& 0x1F = gb.iflag &&& 0x1F := by
          rw [(Steps.count_fetch_fields x).2.2.2.2.2.1, ex]; exact hfl
        have hb : (count_fetch x).dma.busy = false := busy x x1
        have hh : compat_hidden (count_fetch x) 0xFF0F = false := by
          unfold compat_hidden
          rw [show (((0xFF0F : UInt16) == 0xFF6B) || ((0xFF0F : UInt16) == 0xFF6C)) = false by decide,
            Bool.false_and, Bool.false_and, Bool.false_and]
        have hro : read_other (count_fetch x) 0xFF0F = 0xE0 ||| (count_fetch x).iflag := rfl
        rw [c6']
        unfold cpu_read
        rw [if_neg (by rw [hb]; exact Bool.false_ne_true), if_neg (by rw [hb]; exact Bool.false_ne_true)]
        unfold read_plain
        rw [if_neg (by rw [hh]; exact Bool.false_ne_true),
          if_neg (by rw [show ppu_owned 0xFF0F = false by decide]; exact Bool.false_ne_true),
          if_neg (by decide), hro, e0_eq hifr, e1]
      obtain ⟨u, v⟩ := core q.lag gb d gb.cart rfl h.lag rfl rfl rfl (h.idle _) acc'
      have eg' : g' = ticked (after gb d) := by
        rw [he, ← e3]; exact done_read d gb.cart rfl h.req h.off
      rw [ql.1, eg']
      refine ⟨u, v, ?_⟩
      have m' : Map q' gb := ⟨ql.2.1.trans h.map.boot, ql.2.2.1.trans h.map.lo,
        ql.2.2.2.1.trans h.map.hi, ql.2.2.2.2.trans h.map.wram⟩
      exact map_of m' rfl (fun _ => rfl) rfl rfl rfl
    split at hqr
    · -- LY
      rename_i c7
      have c7' : a = 0xFF44 := beq_iff_eq.mp c7
      cases hly : ly_now q gb with
      | none => rw [hly] at hqr; cases hqr
      | some v =>
      rw [hly] at hqr
      injection hqr with hqr
      injection hqr with e1 hqr
      injection hqr with e2 e3
      have hrd : PpuPort.read (real chunk q.lag gb).ppu 0xFF44 = ((real chunk q.lag gb).ppu, v) := by
        rw [real_ppu_w chunk law h.lag gb.cart]
        exact ly_real chunk law io (lagok_lagcart law h.lag gb.cart) v hly h.clk
          (real_ppu_w chunk law h.lag gb.cart ▸ hcR)
      have acc' : ∀ x : Gb P A, x = { real chunk q.lag gb with counters := { (real chunk q.lag gb).counters with
              cycles := (real chunk q.lag gb).counters.cycles + 1 } } →
          cpu_access x out = (complete_cpu (count_fetch x) d, out) := by
        intro x ex
        obtain ⟨_, x1, _⟩ := static x ex
        refine viar x ex (nofe (Or.inr (by rw [c7']; decide))) ?_
        have hp : (count_fetch x).ppu = (real chunk q.lag gb).ppu := by
          rw [ex]; unfold count_fetch; split <;> rfl
        have hb : (count_fetch x).dma.busy = false := busy x x1
        have hh : compat_hidden (count_fetch x) 0xFF44 = false := by
          unfold compat_hidden
          rw [show (((0xFF44 : UInt16) == 0xFF6B) || ((0xFF44 : UInt16) == 0xFF6C)) = false by decide,
            Bool.false_and, Bool.false_and, Bool.false_and]
        rw [c7']
        unfold cpu_read
        rw [if_neg (by rw [hb]; exact Bool.false_ne_true), if_neg (by rw [hb]; exact Bool.false_ne_true)]
        unfold read_plain
        rw [if_neg (by rw [hh]; exact Bool.false_ne_true),
          if_pos (show ppu_owned 0xFF44 = true by decide), hp, hrd]
        dsimp only
        rw [← hp, e1]
      obtain ⟨u, v'⟩ := core q.lag gb d gb.cart rfl h.lag rfl rfl rfl (h.idle _) acc'
      have eg' : g' = ticked (after gb d) := by
        rw [he, ← e3]; exact done_read d gb.cart rfl h.req h.off
      rw [← e2, eg']
      refine ⟨u, v', ?_⟩
      exact map_of h.map rfl (fun _ => rfl) rfl rfl rfl
    cases hqr
  | write a v =>
    rw [hn] at ha
    dsimp only at ha
    have hk : halt_checking gb.cpu = false := h.wrchk a v hn
    cases hqw : quick_write q gb a v with
    | none => rw [hqw] at ha; cases ha
    | some r =>
    obtain ⟨qw, gw⟩ := r
    rw [hqw] at ha
    injection ha with ha
    injection ha with ha1 ha
    injection ha with ha2 ha3
    subst ha1 ha2 ha3
    have cnd : PlainCond gb 0xFF :=
      ⟨h.lines, h.jheld, h.stop, h.phase, h.phase2, h.was, h.copy, h.stall, h.halt, h.req, h.dma,
        h.before, h.pre, h.noirq, hk, h.pause, ck.oam, (facts 0xFF _).1, (facts 0xFF _).2⟩
    unfold quick_write at hqw
    split at hqw
    · rename_i c2
      simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt16.le_iff_toNat_le,
        UInt16.lt_iff_toNat_lt, UInt16.reduceToNat] at c2
      injection hqw with hqw
      injection hqw with e1 e2
      have e := done_write (gb := gb) (g1 := gw) 0xFF (by rw [← e2]) (by rw [← e2]) (by rw [← e2])
        (by rw [← e2]) (by rw [← e2]) hk
      rw [e] at he
      rw [← e2] at he
      rw [wram_at_index h.map] at he
      obtain ⟨u, w⟩ := plain_wram_step_w chunk law h.lag out a v c2.1 c2.2 hn cnd hroom h.owed h.pend
        h.en h.rq gb.cart (h.idle _)
      rw [he, ← e1]
      refine ⟨u, w, ?_⟩
      exact map_of h.map rfl (fun _ => rfl) rfl rfl (size_set _ _ _)
    split at hqw
    · rename_i c3
      simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt16.le_iff_toNat_le,
        UInt16.lt_iff_toNat_lt, UInt16.reduceToNat] at c3
      injection hqw with hqw
      injection hqw with e1 e2
      have e := done_write (gb := gb) (g1 := gw) 0xFF (by rw [← e2]) (by rw [← e2]) (by rw [← e2])
        (by rw [← e2]) (by rw [← e2]) hk
      rw [e] at he
      rw [← e2] at he
      obtain ⟨u, w⟩ := plain_hram_step_w chunk law h.lag out a v c3.1 c3.2 hn cnd hroom h.owed h.pend
        h.en h.rq gb.cart (h.idle _)
      rw [he, ← e1]
      refine ⟨u, w, ?_⟩
      exact map_of h.map rfl (fun _ => rfl) rfl rfl rfl
    split at hqw
    · rename_i c4
      simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt16.le_iff_toNat_le,
        UInt16.lt_iff_toNat_lt, UInt16.reduceToNat] at c4
      dsimp only at hqw
      injection hqw with hqw
      injection hqw with e1 e2
      have e := done_write (gb := gb) (g1 := gw) 0xFF (by rw [← e2]) (by rw [← e2]) (by rw [← e2])
        (by rw [← e2]) (by rw [← e2]) hk
      rw [e] at he
      rw [← e2] at he
      obtain ⟨u, w⟩ := vram_write_step_w chunk law io (Q := q) h.lag out a v c4.1.1 c4.1.2 c4.2 h.lyt
        hn cnd hroom h.owed h.pend h.en h.rq gb.cart (h.idle _) hcR
      rw [he, ← e1]
      refine ⟨u, w, ?_⟩
      exact map_of h.map rfl (fun _ => rfl) rfl rfl rfl
    split at hqw
    · rename_i c5
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt16.le_iff_toNat_le,
        UInt16.lt_iff_toNat_lt, UInt16.reduceToNat] at c5
      obtain ⟨k, hcs, sk⟩ := cs_form q.lag gb
      have fl := flushed_cart_sync chunk q.lag gb h.lag.sync h.lag.cart
      rw [hcs] at hqw fl
      dsimp only at hqw fl
      injection hqw with hqw
      injection hqw with e1 e2
      obtain ⟨_, _, er⟩ := synced_facts chunk law h.lag hcs
      generalize hl : ({ q.lag with cart_at := gb.counters.ticks } : Lag) = l at e1 fl er hcs
      have cnd' : PlainCond (Sc k gb) 0xFF :=
        ⟨cnd.lines, cnd.jheld, cnd.stop, cnd.phase, cnd.phase2, cnd.was, cnd.copy, cnd.stall, cnd.halt,
          cnd.req, cnd.dma, cnd.before, cnd.pre, cnd.noirq, cnd.chk, cnd.pause, cnd.oam, cnd.ack, cnd.cstop⟩
      have key := plain_cart_write_step chunk law h.lag out a v c5 hcs hn cnd' hroom
        (by rw [← hl]; exact h.owed) (by rw [fl]; exact h.pend)
        (by rw [fl]; exact h.en) (by rw [← er]; exact h.rq) gb.cart
        (by rw [← hl]; exact h.idle gb.cart)
      have e := done_write (gb := gb) (g1 := gw) 0xFF (by rw [← e2]; rfl) (by rw [← e2]; rfl)
        (by rw [← e2]; rfl) (by rw [← e2]; rfl) (by rw [← e2]; rfl) hk
      rw [e] at he
      rw [← e2] at he
      have ql : qw.lag = l := by
        rw [← e1]; split <;> rfl
      rw [ql, he]
      refine ⟨key.1, key.2, ?_⟩
      by_cases lo : a < 0x8000
      · rw [if_pos lo] at e1
        rw [← e1]
        exact map_of (map_remap _ _) rfl (fun _ => rfl) rfl rfl rfl
      · rw [if_neg lo] at e1
        rw [← e1]
        have hi : 0xA000 ≤ a.toNat ∧ a.toNat < 0xC000 := by
          rcases c5 with x | x
          · exact absurd (by rw [UInt16.lt_iff_toNat_lt]; exact x) lo
          · exact x
        have s := sk.trans (ram_write_rom k a v hi.1 hi.2)
        exact map_of ⟨h.map.boot, h.map.lo, h.map.hi, h.map.wram⟩ rfl (fun b => s.2 b) rfl rfl rfl
    cases hqw

/-- **`quick_cycle` is one `Gb::cycle`** of the real state. -/
theorem qcycle_step (chunk : Bool) {Good Idle : Gb P A → Prop} {Caught : P → Prop} (law : Laws Good Idle)
    (io : IoLaws Good Idle Caught) {q q' : Loop.Quick} {gb g' : Gb P A} {n : Nat} (input : Input)
    (hi : input.power = true) (out : Output) (h : At chunk Good Idle q gb n)
    (hpw : gb.powered = true) (hbt : gb.joypad.buttons = input.buttons)
    (hcR : Caught (real chunk q.lag gb).ppu)
    (hq : quick_cycle_opt q gb (Lib.m_ticks gb) = some (q', g')) :
    (real chunk q'.lag g', out) = Final.ref input (real chunk q.lag gb, out) ∧
      LagW Good q'.lag g' (n + 4) ∧ Map q' g' := by
  obtain ⟨step, lg, mp⟩ := qcycle_m chunk law io out h hcR hq
  have rr := rest_real_w chunk law h.lag
  refine ⟨?_, lg, mp⟩
  show _ = Ratboy.Gb.cycle m_cycle (real chunk q.lag gb) input out
  rw [whole_m_cycle _ input out (by rw [rr.powered]; exact hpw) hi (by rw [rr.joypad]; exact hbt), step]

/-! ## What the caller needs to set up `At` again -/

/-- The console after a `quick_cycle`: one M-cycle and one `m_ticks` later, the CPU clocked with
the byte of its access; the OAM DMA, stall, halted time, IE, joypad and speed untouched, and of the
HDMA registers only HALT's snapshot. -/
structure Shape (gb g' : Gb P A) (d : UInt8) : Prop where
  cpu : g'.cpu = Cpu.clock gb.cpu d { pending := gb.ie &&& gb.iflag &&& 0x1F }
  cycles : g'.counters.cycles = gb.counters.cycles + 1
  ticks : g'.counters.ticks = gb.counters.ticks + Lib.m_ticks gb
  instructions : g'.counters.instructions = ins_next gb
  hdma : g'.hdma = chk gb
  dma : g'.dma = gb.dma
  stall : g'.stall = gb.stall
  halt : g'.halt_cycles = gb.halt_cycles
  ie : g'.ie = gb.ie
  iflag : g'.iflag = gb.iflag
  joypad : g'.joypad = gb.joypad
  config : g'.config = gb.config
  speed : g'.double_speed = gb.double_speed
  pause : g'.switch_pause = gb.switch_pause
  stop : g'.stop_mode = gb.stop_mode
  powered : g'.powered = gb.powered
  hold : g'.ppu_irq_hold = gb.ppu_irq_hold
  phase : g'.tick_phase = gb.tick_phase

/-- The fields of the console `quick_cycle`'s access leaves alone. -/
structure Kept (gb g1 : Gb P A) : Prop where
  cpu : g1.cpu = gb.cpu
  counters : g1.counters = gb.counters
  hdma : g1.hdma = gb.hdma
  dma : g1.dma = gb.dma
  stall : g1.stall = gb.stall
  halt : g1.halt_cycles = gb.halt_cycles
  ie : g1.ie = gb.ie
  iflag : g1.iflag = gb.iflag
  joypad : g1.joypad = gb.joypad
  config : g1.config = gb.config
  speed : g1.double_speed = gb.double_speed
  pause : g1.switch_pause = gb.switch_pause
  stop : g1.stop_mode = gb.stop_mode
  powered : g1.powered = gb.powered
  hold : g1.ppu_irq_hold = gb.ppu_irq_hold
  phase : g1.tick_phase = gb.tick_phase
  off : DmaPpu.hdma_enabled gb.ppu = false → (∀ (p : P) (i : Nat) (v : UInt8),
    DmaPpu.hdma_enabled (put p i v) = DmaPpu.hdma_enabled p) → DmaPpu.hdma_enabled g1.ppu = false

theorem kept_sync (q : Lag) (gb : Gb P A) : Kept gb (cart_sync q gb).2 := by
  obtain ⟨k, e, _⟩ := cs_form q gb
  rw [e]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h _ => h⟩

theorem acc_kept {q q' : Loop.Quick} {gb g1 : Gb P A} {d : UInt8} (h : acc q gb = some (d, q', g1)) :
    Kept gb g1 := by
  have same : Kept gb gb := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, fun h _ => h⟩
  unfold acc at h
  split at h
  · split at h
    · rename_i a _ d' qr gr hqr
      split at h
      · cases h
      injection h with h
      injection h with _ h
      injection h with _ h
      subst h
      unfold quick_read at hqr
      dsimp only at hqr
      repeat' split at hqr
      all_goals first
        | (cases hqr; done)
        | (injection hqr with hqr
           injection hqr with _ hqr
           injection hqr with _ hqr
           subst hqr
           first | exact same | exact kept_sync _ _)
    · cases h
  · rename_i a v _
    cases hqw : quick_write q gb a v with
    | none => rw [hqw] at h; cases h
    | some r =>
      obtain ⟨qw, gw⟩ := r
      rw [hqw] at h
      injection h with h
      injection h with _ h
      injection h with _ h
      have h : gw = g1 := h
      subst h
      unfold quick_write at hqw
      dsimp only at hqw
      repeat' split at hqw
      all_goals first
        | (cases hqw; done)
        | (injection hqw with hqw
           injection hqw with _ hqw
           subst hqw
           first
             | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                 fun h _ => h⟩
             | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                 fun h p => (p _ _ _).trans h⟩
             | (have k := kept_sync (P := P) (A := A) q.lag gb
                exact ⟨k.cpu, k.counters, k.hdma, k.dma, k.stall, k.halt, k.ie, k.iflag, k.joypad,
                  k.config, k.speed, k.pause, k.stop, k.powered, k.hold, k.phase, k.off⟩))
  · injection h with h
    injection h with _ h
    injection h with _ h
    subst h
    exact same

theorem qcycle_shape {Good Idle : Gb P A → Prop} {Caught : P → Prop} (io : IoLaws Good Idle Caught)
    {q q' : Loop.Quick} {gb g' : Gb P A} (hreq : gb.hdma.request = .None)
    (hoff : DmaPpu.hdma_enabled gb.ppu = false)
    (hq : quick_cycle_opt q gb (Lib.m_ticks gb) = some (q', g')) : ∃ d, Shape gb g' d := by
  obtain ⟨_, d, g1, ha, he⟩ := quick_cycle_some hq
  have k := acc_kept ha
  have off1 := k.off hoff io.hdma_put
  refine ⟨d, ?_⟩
  unfold done at he
  generalize hG : ({ g1 with counters := { g1.counters with
      cycles := g1.counters.cycles + 1,
      instructions := if gb.cpu.phase == .fetch then g1.counters.instructions + 1
        else g1.counters.instructions } } : Gb P A) = G at he
  have G1 : G.hdma.request = .None := by rw [← hG, ← hreq, ← k.hdma]
  have G2 : DmaPpu.hdma_enabled G.ppu = false := by rw [← hG]; exact off1
  rw [complete_form G d G1 G2] at he
  have c : chk G = chk gb := by
    unfold chk; rw [← hG]; dsimp only; rw [k.cpu, k.hdma]
  rw [c] at he
  subst he hG
  refine ⟨?_, ?_, ?_, ?_, rfl, k.dma, k.stall, k.halt, k.ie, k.iflag, k.joypad, k.config, k.speed,
    k.pause, k.stop, k.powered, k.hold, k.phase⟩
  · dsimp only; rw [k.cpu, k.ie, k.iflag]
  · dsimp only; rw [k.counters]
  · dsimp only; rw [k.counters]
  · dsimp only; unfold ins_next Cpu.at_fetch; rw [k.counters]

end Ratboy.Quick.CaseQCycle
