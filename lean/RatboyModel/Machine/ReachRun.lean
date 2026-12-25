/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.LinkPpuReal
import RatboyModel.Machine.ReachAck
import RatboyModel.Machine.ReachResume
import RatboyModel.Machine.ReachAll
import RatboyModel.Machine.ReachFrozen
/-! **The invariant a run from power-on keeps, giving `Link.Real.Ready` at every input.**

* `StopOk`: a stopped CPU is in a speed switch's pause, in STOP mode, or cannot switch;
* `CopyOk`: while a transfer holds the CPU, the CPU is not executing STOP;
* `Young`: before clock 2 the console is as power came up;
* `StopG`: a CPU executing STOP has the LY event near (`GoodLy.G 0`) and the clock past 2. -/

namespace Ratboy.Machine.ReachRun

open Ratboy.Gb Ratboy.Machine Ratboy.Machine.Link

variable {P A : Type} [MachinePpu P] [MachineApu A]

/-- A stopped CPU cannot switch the speed at its next clock. -/
def StopOk (g : Gb P A) : Prop :=
  g.cpu.phase = .stopped → 0 < g.switch_pause ∨ g.stop_mode = true ∨ ¬(g.cgb_mode = true ∧ g.speed_armed = true)

theorem leave_stop_phase (c : Cpu.Cpu) (h : c.phase = .stopped) : (Cpu.leave_stop c).phase ≠ .stopped := by
  unfold Cpu.leave_stop
  rw [if_pos (by rw [h]; rfl)]
  intro e; cases e

/-- `after_running` leaves the CPU. -/
theorem after_running_cpu (g : Gb P A) : (Speed.after_running g).cpu = g.cpu := by
  unfold Speed.after_running
  dsimp only
  repeat' split
  all_goals first | rfl | exact (Reach.reset_counter_same _ _).1

/-- **Every CPU clock ends in a state where a stopped CPU cannot switch** (`after_clock`). -/
theorem after_clock_stop (g : Gb P A) : StopOk (Speed.after_clock g) := by
  intro hs
  unfold Speed.after_clock at hs ⊢
  by_cases h1 : g.cpu.phase = .stopped
  · have e1 : (!(g.cpu.phase == .stopped)) = false := by rw [h1]; rfl
    rw [e1] at hs ⊢
    simp only [Bool.false_eq_true, if_false] at hs ⊢
    by_cases h2 : g.switch_pause > 0
    · rw [if_pos h2] at hs ⊢
      unfold Speed.after_paused at hs ⊢
      dsimp only at hs ⊢
      split
      · rename_i c
        exfalso
        rw [if_pos c] at hs
        exact leave_stop_phase _ h1 hs
      · rename_i c
        refine .inl ?_
        have hne : g.switch_pause - 1 ≠ 0 := fun e => by
          rw [e] at c
          revert c
          cases (g.ie &&& g.iflag &&& 31 != 0 && !g.switch_pause == Speed.SWITCH_PAUSE_M) <;> decide
        show 0 < g.switch_pause - 1
        exact UInt32.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero (fun e => hne (UInt32.toNat_inj.mp (by rw [e]; rfl))))
    · rw [if_neg h2] at hs ⊢
      split
      · rename_i sm; exact .inr (.inl sm)
      · split
        · exact .inl (show 0 < Speed.SWITCH_PAUSE_M by decide)
        · exact .inr (.inl rfl)
  · have e1 : (!(g.cpu.phase == .stopped)) = true := by
      cases hp : g.cpu.phase <;> first | rfl | exact absurd hp h1
    rw [e1] at hs
    simp only [if_true] at hs
    rw [after_running_cpu] at hs
    exact absurd hs h1

/-! ## The invariant -/

/-- While a transfer holds the CPU, the CPU is not executing STOP. -/
def CopyOk (g : Gb P A) : Prop := g.hdma.copying = true → ¬(g.cpu.phase = .exec ∧ g.cpu.opcode = 0x10)

/-- As power came up: at a fetch, nothing acknowledged, no stall, no transfer, not in STOP mode, and
no HBlank request waiting in the display unit (`ReachFin.Start`'s second case). -/
def Young (g : Gb P A) : Prop :=
  g.cpu.phase = .fetch ∧ g.cpu.irq_ack = none ∧ g.stall = 0 ∧
    g.hdma = { src := g.hdma.src, dst := g.hdma.dst } ∧ g.stop_mode = false ∧
    (DmaPpu.take_hdma_request g.ppu).2 = false

/-- A CPU executing STOP has the LY event near and the clock past 2 (what the speed switch needs). -/
def StopG (g : Gb Ppu.Unit A) : Prop :=
  g.cpu.phase = .exec ∧ g.cpu.opcode = 0x10 → Ratboy.Ppu.GoodLy.G 0 g.ppu ∧ 2 ≤ g.ppu.ppu.cc.toNat

structure RunInv (g : Gb Ppu.Unit A) : Prop where
  stp : StopOk g
  cpy : CopyOk g
  yng : g.ppu.ppu.cc.toNat < 2 → Young g
  hst : StopG g

end Ratboy.Machine.ReachRun
