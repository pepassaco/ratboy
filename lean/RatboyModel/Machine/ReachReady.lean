/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.ReachYoung
import RatboyModel.Machine.ReachNear
/-! **`Link.Real.Ready` from the run invariant `ReachRun.RunInv`.** -/

namespace Ratboy.Machine.Link.Real
open RatboyModel.Spec RatboyModel.Spec.GbMachine RatboyModel.Spec.GbCycle
open RatboyModel.Spec.Step (is_stopped)
open Ratboy.Gb Ratboy.Machine Ratboy.Machine.ReachRun
open Ratboy.Apu (absApu)

private theorem begin_cpu' (g : Gb Ppu.Unit Ratboy.Apu.Apu) : (Dma.«begin» g).cpu = g.cpu := by
  unfold Dma.«begin» Dma.step Dma.advance Dma.finish_dma
  dsimp only
  repeat' split
  all_goals rfl

/-- **`Ready` from the run invariant**, with only the CPU/DMA facts and the serial bound. -/
theorem ready_of' (zm : Gb Ppu.Unit Ratboy.Apu.Apu) (inv : Reach.Inv zm) (ser : SerialBound zm.serial)
    (h : RunInv zm) : Ready zm := by
  refine { reach := inv, serial := ser, near := ?near, young := ?young, hdma := ?hdma,
           resume := ?resume }
  case near =>
    intro hne
    rw [body_ds_real] at hne
    exact near_model zm inv h hne
  case young => exact young_calm zm inv h
  case hdma => exact young_runs zm h
  case resume =>
    intro hc hr ns
    rw [body_after_real] at hc hr ns ⊢
    have hc' : (Clock.m_cycle_body zm {}).1.hdma.copying = true := hc
    obtain ⟨pc, bx⟩ := body_copying zm {} hc'
    generalize (Clock.m_cycle_body zm {}).1 = x at hc hr ns bx ⊢
    have zc : zm.hdma.copying = true := (prologue_copying zm).symm.trans pc
    have two : 2 ≤ zm.ppu.ppu.cc.toNat := by
      refine Nat.le_of_not_lt (fun l => ?_)
      have y := (h.yng l).2.2.2.1
      rw [y] at zc
      cases zc
    let x0 : Gb Ppu.Unit Ratboy.Apu.Apu :=
      { x with hdma := { x.hdma with resume := false, copying := false } }
    generalize hy : (if !x0.hdma.no_irq then Dma.«begin» x0 else x0) = y
    have ycpu : y.cpu = x.cpu := by
      rw [← hy]
      split
      · rw [begin_cpu']
      · rfl
    have rs : GbCycle.resume_step (portOf Ppu.Unit) (coreOf Ppu.Unit) (absG x) = absG y := by
      have e : GbCycle.resume_step (portOf Ppu.Unit) (coreOf Ppu.Unit) (absG x) =
          (match !x0.hdma.no_irq with
            | true => GbDmaMachine.dma_begin (portOf Ppu.Unit) (coreOf Ppu.Unit) (absG x0)
            | false => absG x0) := rfl
      rw [e, ← hy]
      cases !x0.hdma.no_irq
      · simp only [Bool.false_eq_true, if_false]
      · simp only [if_true]; rw [← dma_begin_link]
    have rsA : resume_step PA CA (absGA x) = absGA y := by
      show resume_step PA CA (Nat.mapC _root_.id absApu (absG x)) =
        Nat.mapC _root_.id absApu (absG y)
      rw [← rs]
      exact Nat.GbCycle_resume_step (f := _root_.id) (h := absApu) _
    rw [rsA] at ns ⊢
    have ns' : y.cpu.phase ≠ .stopped := by
      have q : Step.is_stopped (absG y).cpu.phase = false := ns
      rw [stopped_g] at q
      exact ne_of_beq_false q
    refine ⟨two, ?_, y.cpu, rfl, fun cap => ?_⟩
    · show y.hdma.fetched.toNat < 256
      exact UInt8.toNat_lt _
    · rw [ycpu, bx] at cap ns'
      obtain ⟨p1, p2, _⟩ := prologue_cap zm cap
      rcases cap with c1 | ⟨c1, c2⟩
      · exact ns' c1
      · exact h.cpy zc ⟨p1.symm.trans c1, p2.symm.trans c2⟩

/-- **`Ready` from the run invariant.** -/
theorem ready_of (zm : Gb Ppu.Unit Ratboy.Apu.Apu) (s : Reach.Sane zm) (h : RunInv zm) : Ready zm :=
  ready_of' zm s.inv s.serial h

#print axioms ready_of

end Ratboy.Machine.Link.Real
