/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.Steps
/-! # `leave_halt` (lib.rt)

A CPU that has just left HALT still has the console's halt bookkeeping set (`hdma.was_halted`,
`halt_cycles`, `dma.halted_before`). The first M-cycle's prologue clears it (`track_halt`'s exit,
`dmg_early_wake`, `dma::begin`); `leave_halt` clears it beforehand, so that quick can run that
M-cycle by itself. These lemmas show that the reference's M-cycle body is the same on the console
before and after `leave_halt`. -/

namespace Ratboy.Quick.LeaveHalt

open Ratboy.Gb Ratboy.Gb.Clock

variable {P A : Type} [DmaPpu P] [ClockApu A]

/-- What `leave_halt` clears. -/
def cleared (gb : Gb P A) : Gb P A :=
  let gb := if gb.hdma.was_halted then
    { gb with hdma := { gb.hdma with halt_state := 0, was_halted := false } } else gb
  { gb with halt_cycles := 0, dma := { gb.dma with halted_before := false } }

theorem leave_halt_eq (gb : Gb P A) (g : Gb P A) (h : Lib.leave_halt gb = some g) : g = cleared gb := by
  unfold Lib.leave_halt at h
  split at h
  · cases h
  · split at h
    · cases h
    · injection h with h
      exact h.symm

theorem count_fetch_dma (g : Gb P A) (d : OamDma) :
    count_fetch { g with dma := d } = { count_fetch g with dma := d } := by
  unfold count_fetch; split <;> rfl

theorem count_fetch_running (g : Gb P A) : (count_fetch g).dma = g.dma := by
  unfold count_fetch; split <;> rfl

theorem count_fetch_cpu (g : Gb P A) : (count_fetch g).cpu = g.cpu := by
  unfold count_fetch; split <;> rfl

/-- `dma::begin` with OAM DMA off and the CPU not held only notes that. -/
theorem begin_off (g : Gb P A) (hrun : g.dma.running = false) (hh : held g = false) :
    Dma.begin g = { g with dma := { g.dma with halted_before := false } } := by
  unfold Dma.begin
  rw [if_pos (by show (!g.dma.running || g.dma.halted_before) = true; rw [hrun]; rfl), hh]

/-- `cpu_access` looks at the console only through `dma::begin` of it and the CPU. -/
theorem cpu_access_congr (g g' : Gb P A) (out : Output) (hc : g'.cpu = g.cpu)
    (hb : Dma.begin (count_fetch g') = Dma.begin (count_fetch g)) :
    cpu_access g' out = cpu_access g out := by
  unfold cpu_access
  rw [hb, hc]

/-- The prologue after HALT: the count, and HBlank DMA's halt bookkeeping cleared. -/
def pro_res (g : Gb P A) : Gb P A :=
  { g with counters := { g.counters with cycles := g.counters.cycles + 1 },
           hdma := { g.hdma with halt_state := if g.hdma.was_halted then 0 else g.hdma.halt_state,
                                 was_halted := false } }

/-- **The body of the first M-cycle after HALT is the body on the cleared console**: with the CPU
running and not held, OAM DMA and HBlank DMA off and no request kept from the HALT, the prologue
does exactly what `leave_halt` does. -/
theorem body_leave (gb : Gb P A) (out : Output) (hq : Steps.Quiet gb)
    (hph : gb.cpu.phase ≠ .halted) (hph2 : gb.cpu.phase ≠ .stopped)
    (hcopy : gb.hdma.copying = false) (hstall : gb.stall = 0) (hreq : gb.hdma.request = .None)
    (hen : DmaPpu.hdma_enabled gb.ppu = false) (hrun : gb.dma.running = false)
    (hst : gb.hdma.was_halted = true → gb.hdma.halt_state ≠ 2) :
    m_cycle_body gb out = m_cycle_body (cleared gb) out := by
  have e1 : (gb.cpu.phase == .halted) = false := by cases h : gb.cpu.phase <;> simp_all
  have e2 : (gb.cpu.phase == .stopped) = false := by cases h : gb.cpu.phase <;> simp_all
  have hheld : ∀ g : Gb P A, g.cpu = gb.cpu → held g = false := by
    intro g hc; unfold held; rw [hc, e1, e2]; rfl
  obtain ⟨hl, hh, hs, hr⟩ := hq
  have pro : ∀ g : Gb P A, Steps.Quiet g → g.cpu = gb.cpu → g.hdma.request = .None →
      DmaPpu.hdma_enabled g.ppu = false → (g.hdma.was_halted = true → g.hdma.halt_state ≠ 2) →
      prologue g = pro_res g := by
    intro g q hc hrq hne hs2
    unfold prologue
    dsimp only
    rw [Steps.joypad_quiet ({ g with counters := { g.counters with cycles := g.counters.cycles + 1 } })
      ⟨q.lines, q.held, q.stop, q.request⟩,
      Steps.stop_wake_quiet ({ g with counters := { g.counters with cycles := g.counters.cycles + 1 } }) q.stop]
    unfold Hdma.track_halt
    rw [Steps.poll_quiet ({ g with counters := { g.counters with cycles := g.counters.cycles + 1 } }) q.request]
    dsimp only
    rw [hheld ({ g with counters := { g.counters with cycles := g.counters.cycles + 1 } }) hc]
    unfold pro_res
    cases hw : g.hdma.was_halted
    · simp only [Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_eq_true, if_false]
    · have h2 := hs2 hw
      simp only [Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_eq_true, if_false, if_true]
      unfold Hdma.halt_exit
      dsimp only
      rw [hne]
      have : (g.hdma.halt_state == 2) = false := by
        rw [beq_eq_false_iff_ne]; exact h2
      simp only [Bool.false_and, Bool.false_eq_true, if_false, Bool.false_or, this]
  have q0 : Steps.Quiet gb := ⟨hl, hh, hs, hr⟩
  have qc : Steps.Quiet (cleared gb) := by
    unfold cleared; split <;> exact ⟨hl, hh, hs, hr⟩
  have hcc : (cleared gb).cpu = gb.cpu := by unfold cleared; split <;> rfl
  have hcr : (cleared gb).hdma.request = .None := by unfold cleared; split <;> exact hreq
  have hce : DmaPpu.hdma_enabled (cleared gb).ppu = false := by unfold cleared; split <;> exact hen
  have hcs : (cleared gb).hdma.was_halted = true → (cleared gb).hdma.halt_state ≠ 2 := by
    unfold cleared; split
    · intro h; cases h
    · exact hst
  have p1 := pro gb q0 rfl hreq hen hst
  have p2 := pro (cleared gb) qc hcc hcr hce hcs
  have hcopy2 : (cleared gb).hdma.copying = false := by unfold cleared; split <;> exact hcopy
  have hstall2 : (cleared gb).stall = 0 := by unfold cleared; split <;> exact hstall
  rw [Steps.body_unfold gb out (by rw [p1]; exact hcopy) (by rw [p1]; exact hstall),
    Steps.body_unfold (cleared gb) out (by rw [p2]; exact hcopy2) (by rw [p2]; exact hstall2), p1, p2]
  have dw : ∀ g : Gb P A, g.cpu = gb.cpu → dmg_early_wake g = { g with halt_cycles := 0 } := by
    intro g hc
    unfold dmg_early_wake
    rw [hc, e1]
    rfl
  rw [dw (pro_res gb) rfl, dw (pro_res (cleared gb)) (by unfold pro_res; exact hcc)]
  have sv : ∀ g : Gb P A, g.hdma.request = .None → serves g = false := by
    intro g h; unfold serves; rw [h]; rfl
  rw [sv _ (by unfold pro_res; exact hreq), sv _ (by unfold pro_res; exact hcr)]
  simp only [Bool.false_eq_true, if_false]
  have E : ({ pro_res (cleared gb) with halt_cycles := 0 } : Gb P A) =
      { ({ pro_res gb with halt_cycles := 0 } : Gb P A) with dma := { gb.dma with halted_before := false } } := by
    unfold pro_res cleared
    cases hw : gb.hdma.was_halted
    · simp only [hw, Bool.false_eq_true, if_false]
    · simp only [hw, if_true, Bool.false_eq_true, if_false, ite_self]
  have ca : cpu_access ({ pro_res (cleared gb) with halt_cycles := 0 } : Gb P A) out =
      cpu_access ({ pro_res gb with halt_cycles := 0 } : Gb P A) out := by
    rw [E]
    apply cpu_access_congr
    · rfl
    · rw [count_fetch_dma]
      have hd1 : (count_fetch ({ pro_res gb with halt_cycles := 0 } : Gb P A)).dma.running = false := by
        rw [count_fetch_running]; exact hrun
      have hh1 : held (count_fetch ({ pro_res gb with halt_cycles := 0 } : Gb P A)) = false :=
        hheld _ (by rw [count_fetch_cpu]; rfl)
      rw [begin_off _ hd1 hh1, begin_off _ (by exact hrun) (by exact hh1), count_fetch_running]
      rfl
  rw [ca]

/-- So the reference M-cycle is the M-cycle of the cleared console. -/
theorem m_cycle_leave (gb : Gb P A) (out : Output) (hq : Steps.Quiet gb)
    (hph : gb.cpu.phase ≠ .halted) (hph2 : gb.cpu.phase ≠ .stopped)
    (hcopy : gb.hdma.copying = false) (hstall : gb.stall = 0) (hreq : gb.hdma.request = .None)
    (hen : DmaPpu.hdma_enabled gb.ppu = false) (hrun : gb.dma.running = false)
    (hst : gb.hdma.was_halted = true → gb.hdma.halt_state ≠ 2) :
    m_cycle gb out = m_cycle (cleared gb) out := by
  unfold m_cycle
  rw [body_leave gb out hq hph hph2 hcopy hstall hreq hen hrun hst]

/-- `cleared` as an update of fields the T-cycles never read. -/
def clearedHdma (gb : Gb P A) : Ratboy.Gb.Hdma :=
  if gb.hdma.was_halted then { gb.hdma with halt_state := 0, was_halted := false } else gb.hdma

theorem cleared_wr (gb : Gb P A) :
    cleared gb = { gb with halt_cycles := 0, hdma := clearedHdma gb, dma := { gb.dma with halted_before := false } } := by
  unfold cleared clearedHdma; cases gb.hdma.was_halted <;> rfl

end Ratboy.Quick.LeaveHalt
