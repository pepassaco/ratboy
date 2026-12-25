/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.Lib
/-! # `complete()` = `complete_cpu`

lib.rt's `complete` restates clock.rt `complete_cpu` for quick's own M-cycles (`quick_cycle`,
`dma_cycle`, `halted_cycle`). Under the conditions `plain` checks (interrupts not held off for a
boundary, no held PPU request, no speed-switch pause) and away from an interrupt's acknowledgement,
the two are the same function of the console. -/

namespace Ratboy.Quick.CompleteEq

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Quick.Lib

variable {P A : Type} [DmaPpu P] [ClockApu A]

theorem halt_check_hold (gb : Gb P A) : (Hdma.halt_check gb).ppu_irq_hold = gb.ppu_irq_hold ∧
    (Hdma.halt_check gb).ie = gb.ie ∧ (Hdma.halt_check gb).iflag = gb.iflag ∧
    (Hdma.halt_check gb).cpu = gb.cpu ∧ (Hdma.halt_check gb).switch_pause = gb.switch_pause := by
  unfold Hdma.halt_check Hdma.enabled_in_period Hdma.hdma_period
  dsimp only
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A held request IE does not enable does not change what the CPU is shown. -/
theorem and_or_hold (a b c : UInt8) (h : c &&& a = 0) : a &&& (b ||| c) &&& 0x1F = a &&& b &&& 0x1F := by
  apply UInt8.toBitVec_inj.mp
  have h' := congrArg UInt8.toBitVec h
  simp only [UInt8.toBitVec_and, UInt8.toBitVec_or] at h' ⊢
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have := congrArg (fun x => x.getLsbD i) h'
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] at this ⊢
  simp at this
  revert this
  cases a.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> cases c.toBitVec.getLsbD i <;> simp

/-- **`complete` is `complete_cpu`**, with `hdma.no_irq` and `ppu_irq_hold` clear, no
acknowledgement in this M-cycle, the CPU not stopped by it, and no speed-switch pause. -/
theorem complete_eq (gb : Gb P A) (data : UInt8) (hnoirq : gb.hdma.no_irq = false)
    (hhold : gb.ppu_irq_hold &&& gb.ie = 0) (hpause : gb.switch_pause = 0)
    (hack : (complete gb data).cpu.irq_ack = none)
    (hstop : (complete gb data).cpu.phase ≠ .stopped) :
    complete_cpu gb data = complete gb data := by
  have e0 : ({ gb with hdma := { gb.hdma with no_irq := false } } : Gb P A) = gb := by
    rw [← hnoirq]
  have hst : ((complete gb data).cpu.phase == .stopped) = false := by
    cases h : (complete gb data).cpu.phase <;> simp_all
  have hpz : (complete gb data).switch_pause = 0 := by
    unfold complete; dsimp only
    have : (if (gb.cpu.phase == .exec && gb.cpu.opcode == 0x76 && gb.cpu.step == 1) = true then
        Hdma.halt_check gb else gb).switch_pause = 0 := by
      split
      · rw [(halt_check_hold gb).2.2.2.2]; exact hpause
      · exact hpause
    generalize (if (gb.cpu.phase == .exec && gb.cpu.opcode == 0x76 && gb.cpu.step == 1) = true then
        Hdma.halt_check gb else gb) = x at this
    split <;> exact this
  -- the CPU part
  have core : clock_cpu gb data = complete gb data := by
    unfold clock_cpu cpu_irq complete halt_checking halt_prefetched
    dsimp only
    rw [hnoirq, if_neg Bool.false_ne_true, e0]
    split
    · obtain ⟨h1, h2, h3, _, _⟩ := halt_check_hold gb
      simp only [h1, h2, h3]
      rw [and_or_hold _ _ _ hhold]
    · rfl
  unfold complete_cpu
  rw [core]
  unfold acknowledge Cpu.ack
  dsimp only
  rw [hack]
  have e1 : ({ complete gb data with cpu := { (complete gb data).cpu with irq_ack := none } } : Gb P A) =
      complete gb data := by
    rw [← hack]
  simp only [e1]
  unfold Speed.after_clock Speed.after_running
  rw [if_pos (by rw [hst]; rfl)]
  have z : decide ((complete gb data).switch_pause > 0) = false := by rw [hpz]; decide
  rw [z, Bool.false_and, if_neg Bool.false_ne_true]
  rw [← hpz]

end Ratboy.Quick.CompleteEq
