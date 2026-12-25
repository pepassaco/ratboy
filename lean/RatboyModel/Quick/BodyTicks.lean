/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.CaseBehind
import RatboyModel.Gb.ConsoleCycle
/-! # The M-cycle body does not tick

`Clock.m_cycle_body` (the body of `m_cycle`, without the T-cycles that `m_cycle` runs after it)
leaves `counters.ticks` alone: only `Clock.tick` and the power-off cycle count ticks, and the body
calls neither. The per-function facts come from the `fixed` frame of `Gb/ConsoleCycle.lean`
(`fixed` contains `counters.ticks`) and from its `Count 0` of `cpu_access`. -/

namespace Ratboy.Quick.BodyTicks

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Quick.Behind Ratboy.Quick.Lib

variable {P A : Type} [LibPpu P] [QuickApu A]

/-- Equal `fixed` makes equal tick counts. -/
theorem ticks_of_fixed {a b : Gb P A} (h : fixed a = fixed b) : a.counters.ticks = b.counters.ticks := by
  simp only [fixed, Prod.mk.injEq] at h
  exact h.2.2.2.2.2.2.2

/-- The counters and the joypad, the STOP wake and HALT bookkeeping: `prologue` ticks not. -/
theorem prologue_ticks (g : Gb P A) : (prologue g).counters.ticks = g.counters.ticks :=
  ticks_of_fixed (Ratboy.Gb.Quiet.prologue g)

/-- The OAM DMA's step of an M-cycle (`stall` and the CPU's access both use it). -/
theorem begin_ticks (g : Gb P A) : (Dma.«begin» g).counters.ticks = g.counters.ticks :=
  ticks_of_fixed (Ratboy.Gb.Quiet.dma_begin g)

/-- The early wake of HALT: it resets or counts `halt_cycles` and may clock the CPU, not the ticks. -/
theorem dmg_early_wake_ticks (g : Gb P A) : (dmg_early_wake g).counters.ticks = g.counters.ticks :=
  ticks_of_fixed (Ratboy.Gb.Quiet.dmg_early_wake g)

/-- The CPU's bus access of an M-cycle: a read or a write through the bus hooks (the write's
frame lemma), or nothing. -/
theorem access_ticks (g : Gb P A) (acc : Cpu.Access) (pre : Bool) (out : Output) :
    (Clock.access g acc pre out).1.counters.ticks = g.counters.ticks := by
  cases acc with
  | idle => rfl
  | read a =>
    unfold Clock.access
    cases pre
    · exact ticks_of_fixed (Ratboy.Gb.cpu_read_fixed _ hooks_frame g a)
    · rfl
  | write a v => exact (cpu_write_wrote Hdma.hooks hooks_frame g a v out).ticks

/-- `cpu_access`: the OAM DMA step, the access, the OAM bug, the CPU completes. The access and
completion are counted by `cpu_access_count` (`Count 0`: no tick). -/
theorem cpu_access_ticks (g : Gb P A) (out : Output) :
    (Clock.cpu_access g out).1.counters.ticks = g.counters.ticks := by
  rw [(cpu_access_count g out).ticks]
  simp

/-- **The M-cycle body does not tick.** -/
theorem body_ticks (g : Gb P A) (out : Output) :
    (m_cycle_body g out).1.counters.ticks = g.counters.ticks := by
  have p := prologue_ticks g
  unfold m_cycle_body
  dsimp only
  generalize prologue g = x at p ⊢
  by_cases h1 : x.hdma.copying = true
  · rw [if_pos h1]
    exact p
  rw [if_neg h1]
  by_cases h2 : x.stall > 0
  · rw [if_pos h2]
    exact (begin_ticks x).trans p
  rw [if_neg h2]
  have d := dmg_early_wake_ticks x
  generalize dmg_early_wake x = y at d ⊢
  by_cases h3 : serves y = true
  · rw [if_pos h3]
    exact d.trans p
  rw [if_neg h3]
  have c := cpu_access_ticks y out
  generalize Clock.cpu_access y out = r at c ⊢
  obtain ⟨z, o⟩ := r
  exact c.trans (d.trans p)

end Ratboy.Quick.BodyTicks
