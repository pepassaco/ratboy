/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.ReachRun
/-! **The first M-cycle of a console as power came up.** The prologue leaves the CPU at its fetch and
no transfer, so before clock 2 the CPU neither writes nor acknowledges and no HDMA service takes the
M-cycle: the `young` and `hdma` parts of `Link.Real.Ready`. -/

namespace Ratboy.Machine.ReachRun

open Ratboy.Gb Ratboy.Machine Ratboy.Machine.Link Ratboy.Machine.Link.Real

variable {P A : Type} [MachinePpu P] [MachineApu A]

/-- The prologue of a console as power came up: the CPU is the same but for the joypad line, no
stall, no transfer and no request. -/
theorem prologue_young (g : Gb P A) (h1 : g.stall = 0) (h2 : g.hdma = { src := g.hdma.src, dst := g.hdma.dst }) (h3 : g.stop_mode = false)
    (h4 : g.cpu.phase = .fetch) (h5 : (DmaPpu.take_hdma_request g.ppu).2 = false) :
    (Clock.prologue g).stall = 0 ∧ (Clock.prologue g).hdma.copying = false ∧
      (Clock.prologue g).hdma.request = .None ∧
      ∃ j, (Clock.prologue g).cpu = { g.cpu with joypad_held := j } := by
  let x : Gb P A := { g with counters := { g.counters with cycles := g.counters.cycles + 1 } }
  have q : (joypad_update x).stall = 0 ∧ (joypad_update x).hdma = { src := g.hdma.src, dst := g.hdma.dst } ∧
      (joypad_update x).stop_mode = false ∧ (joypad_update x).ppu = g.ppu ∧
      ∃ j, (joypad_update x).cpu = { g.cpu with joypad_held := j } := by
    unfold joypad_update
    dsimp only
    repeat' split
    all_goals exact ⟨h1, h2, h3, rfl, _, rfl⟩
  have e : Clock.prologue g = Gb.Hdma.track_halt (joypad_update x) := by
    show Gb.Hdma.track_halt (Gb.Speed.stop_wake (joypad_update x)) = _
    unfold Gb.Speed.stop_wake
    rw [q.2.2.1]
    rfl
  rw [e]
  generalize joypad_update x = y at q ⊢
  obtain ⟨a, b, _, f, j, d⟩ := q
  have r : (DmaPpu.take_hdma_request y.ppu).2 = false := f ▸ h5
  have po : Gb.Hdma.poll y = { y with ppu := (DmaPpu.take_hdma_request y.ppu).1 } := by
    unfold Gb.Hdma.poll Gb.Hdma.take_request
    dsimp only
    rw [r]
    rfl
  have p : y.cpu.phase = .fetch := by rw [d]; exact h4
  have nh : held ({ y with ppu := (DmaPpu.take_hdma_request y.ppu).1 } : Gb P A) = false := by
    unfold held
    show (y.cpu.phase == .halted || (y.cpu.phase == .stopped && _)) = false
    rw [p]
    rfl
  have w : y.hdma.was_halted = false := by rw [b]
  unfold Gb.Hdma.track_halt
  dsimp only
  rw [po, nh]
  simp only [w, Bool.false_and, Bool.and_false, Bool.not_false, Bool.false_eq_true, if_false]
  refine ⟨a, ?_, ?_, j, d⟩
  · show y.hdma.copying = false
    rw [b]
  · show y.hdma.request = .None
    rw [b]

/-- A CPU not halted leaves the early wake's CPU and transfer alone. -/
theorem early_wake_keeps (g : Gb P A) (h : g.cpu.phase ≠ .halted) :
    (Clock.dmg_early_wake g).hdma = g.hdma ∧ (Clock.dmg_early_wake g).cpu = g.cpu := by
  unfold Clock.dmg_early_wake
  have n : (!(g.cpu.phase == .halted)) = true := by
    cases p : g.cpu.phase <;> first | rfl | exact absurd p h
  rw [if_pos n]
  exact ⟨rfl, rfl⟩

/-- The first M-cycle belongs to the CPU. -/
theorem body_young (g : Gb P A) (out : Gb.Output) (h1 : g.stall = 0) (h2 : g.hdma = { src := g.hdma.src, dst := g.hdma.dst })
    (h3 : g.stop_mode = false) (h4 : g.cpu.phase = .fetch)
    (h5 : (DmaPpu.take_hdma_request g.ppu).2 = false) : (Clock.m_cycle_body g out).2.2 = true := by
  obtain ⟨a, b, c, j, d⟩ := prologue_young g h1 h2 h3 h4 h5
  unfold Clock.m_cycle_body
  dsimp only
  generalize Clock.prologue g = h at a b c d ⊢
  have early := early_wake_keeps h (by rw [d]; show g.cpu.phase ≠ .halted; rw [h4]; decide)
  have ns : Clock.serves (Clock.dmg_early_wake h) = false := by
    unfold Clock.serves
    rw [early.1, c]
    rfl
  rw [b, a]
  simp only [Bool.false_eq_true, if_false, UInt32.lt_irrefl, gt_iff_lt, ns]

/-- **`Ready.young`**: the CPU of the first M-cycle neither writes nor acknowledges. -/
theorem young_calm (zm : Gb Ppu.Unit Ratboy.Apu.Apu) (inv : Reach.Inv zm) (h : RunInv zm)
    (lt : zm.ppu.ppu.cc.toNat < 2) : Flip.Calm (Clock.dmg_early_wake (Clock.prologue zm)).cpu := by
  obtain ⟨h4, ha, h1, h2, h3, h5⟩ := h.yng lt
  obtain ⟨_, _, _, j, d⟩ := prologue_young zm h1 h2 h3 h4 h5
  have early := early_wake_keeps (Clock.prologue zm)
    (by rw [d]; show zm.cpu.phase ≠ .halted; rw [h4]; decide)
  rw [early.2, d]
  refine ⟨fun a v e => ?_, fun j' x irq => ?_⟩
  · have r : zm.cpu.next = .read zm.cpu.pc := (inv.fetch h4).1
    have e' : zm.cpu.next = .write a v := e
    rw [r] at e'
    cases e'
  · refine (Ratboy.Cpu.clock_ack _ x irq ?_).trans ha
    show zm.cpu.phase ≠ .interrupt
    rw [h4]; decide

/-- **`Ready.hdma`**: an M-cycle the CPU does not run is not the first. -/
theorem young_runs (zm : Gb Ppu.Unit Ratboy.Apu.Apu) (h : RunInv zm)
    (hb : RatboyModel.Spec.GbCycle.body_runs PA CA (absGA zm) = false) : 2 ≤ zm.ppu.ppu.cc.toNat := by
  refine Nat.le_of_not_lt (fun c => ?_)
  obtain ⟨h4, _, h1, h2, h3, h5⟩ := h.yng c
  rw [body_runs_real, body_young zm {} h1 h2 h3 h4 h5] at hb
  cases hb

end Ratboy.Machine.ReachRun

#print axioms Ratboy.Machine.ReachRun.young_calm
#print axioms Ratboy.Machine.ReachRun.young_runs
