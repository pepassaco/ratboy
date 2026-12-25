/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.LinkPpuReal
/-! A transfer that resumes the CPU's instruction, on the model: the display invariant holds after the
CPU is clocked, before the M-cycle's T-cycles. -/

namespace Ratboy.Machine.ReachResume

open RatboyModel.Spec RatboyModel.Spec.GbMachine
open Ratboy.Gb Ratboy.Ppu Ratboy.Ppu.GoodPpu Ratboy.Ppu.PortLink
open Ratboy.Quick.Behind (ROOM)
open Ratboy.Machine.Link Ratboy.Machine.Link.Real
open RatboyModel.Spec.GbCycle
open RatboyModel.Spec.Step (is_stopped)
open Ratboy.Apu (absApu)

variable {P A : Type} [MachinePpu P] [MachineApu A]

omit [MachineApu A] in
private theorem begin_cpu [ApuPort A] (g : Gb P A) :
    (Dma.«begin» g).cpu = g.cpu := by
  unfold Dma.«begin» Dma.step Dma.advance Dma.finish_dma
  dsimp only
  repeat' split
  all_goals rfl

theorem resume_G4 (L : Real.Laws) (c : Nat) (zm : Gb Ppu.Unit Ratboy.Apu.Apu)
    (h : @Real.Inv Real.g4 c zm.ppu) (hi : c + 24 < ROOM) (rd : Real.Ready zm)
    (ds : (body_after PA CA oA (absGA zm)).double_speed = zm.double_speed)
    (hc : (Clock.m_cycle_body zm {}).1.hdma.copying = true)
    (hr : (Clock.m_cycle_body zm {}).1.hdma.resume = true)
    (hs : (Clock.m_cycle_body zm {}).1.cpu.phase ≠ .stopped) :
    ∃ c', c' ≤ c + 16 ∧ @Real.Inv Real.g4 c'
      (Clock.complete_cpu
        (if !({ (Clock.m_cycle_body zm {}).1 with
              hdma := { (Clock.m_cycle_body zm {}).1.hdma with resume := false, copying := false } }).hdma.no_irq
          then Dma.«begin» { (Clock.m_cycle_body zm {}).1 with
              hdma := { (Clock.m_cycle_body zm {}).1.hdma with resume := false, copying := false } }
          else { (Clock.m_cycle_body zm {}).1 with
              hdma := { (Clock.m_cycle_body zm {}).1.hdma with resume := false, copying := false } })
        (if !({ (Clock.m_cycle_body zm {}).1 with
              hdma := { (Clock.m_cycle_body zm {}).1.hdma with resume := false, copying := false } }).hdma.no_irq
          then Dma.«begin» { (Clock.m_cycle_body zm {}).1 with
              hdma := { (Clock.m_cycle_body zm {}).1.hdma with resume := false, copying := false } }
          else { (Clock.m_cycle_body zm {}).1 with
              hdma := { (Clock.m_cycle_body zm {}).1.hdma with resume := false, copying := false } }).hdma.fetched).ppu := by
  have hx := body_G4 L c zm h (by omega) rd ds
  have eb := body_after_real zm
  have res := rd.resume
  rw [eb] at res
  generalize (Clock.m_cycle_body zm {}).1 = x at hx hc hr hs res ⊢
  let x0 : Gb Ppu.Unit Ratboy.Apu.Apu :=
    { x with hdma := { x.hdma with resume := false, copying := false } }
  show ∃ c', c' ≤ c + 16 ∧ @Real.Inv Real.g4 c'
    (Clock.complete_cpu (if !x0.hdma.no_irq then Dma.«begin» x0 else x0)
      (if !x0.hdma.no_irq then Dma.«begin» x0 else x0).hdma.fetched).ppu
  generalize hy : (if !x0.hdma.no_irq then Dma.«begin» x0 else x0) = y
  have ycpu : y.cpu = x.cpu := by
    rw [← hy]
    split
    · rw [begin_cpu]
    · rfl
  -- the specification's resume step is the model's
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
  have ns : is_stopped (resume_step PA CA (absGA x)).cpu.phase = false := by
    rw [rsA]
    show Step.is_stopped (absG y).cpu.phase = false
    rw [stopped_g, ycpu]
    exact beq_eq_false_iff_ne.mpr hs
  obtain ⟨two0, hv, cm, hcm, cap⟩ := res hc hr ns
  have two : 2 ≤ c := h.2.2.2 ▸ two0
  have hy' : @Real.Inv Real.g4 c (absGA y).ppu := by
    letI : Grade := g4
    obtain ⟨_, c1, l, u, h1⟩ := (sim_resume_step (γ := g4) L).at_ c (absGA x) hx (by omega)
    have cc : c1 = c := by omega
    rw [cc] at h1
    change @Real.Inv g4 c (resume_step PA CA (absGA x)).ppu at h1
    rw [rsA] at h1
    exact h1
  rw [rsA] at hv hcm
  obtain ⟨_, c2, l2, u2, h2⟩ :=
    at_complete L (γ := g4) (by decide) c (absGA y) hy' (by omega) two cm hcm cap _ hv
  have back : complete_cpu PA CA oA (absGA y) (absGA y).hdma.fetched =
      absGA (Clock.complete_cpu y y.hdma.fetched) := by
    have a := complete_cpu_link y y.hdma.fetched
    show complete_cpu PA CA oA (Nat.mapC _root_.id absApu (absG y)) y.hdma.fetched.toNat =
      Nat.mapC _root_.id absApu (absG (Clock.complete_cpu y y.hdma.fetched))
    rw [a]
    exact Nat.GbCycle_complete_cpu (f := _root_.id) (h := absApu) _ _
  refine ⟨c2, by omega, ?_⟩
  change @Real.Inv g4 c2 (complete_cpu PA CA oA (absGA y) (absGA y).hdma.fetched).ppu at h2
  rw [back] at h2
  exact h2

end Ratboy.Machine.ReachResume
