/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.ReachStp
/-! **Where the speed switches, the CPU executed STOP** (on the model's M-cycle body), and a
transfer that copies in the body was copying before. The `near` and `resume` parts of
`Link.Real.Ready`. -/

namespace Ratboy.Machine.ReachRun

open Ratboy.Gb Ratboy.Machine Ratboy.Machine.ReachFrozen
open Ratboy.Machine.Link (Flip.Capable)

variable {P A : Type} [MachinePpu P] [MachineApu A]

/-! ## Copying in the body -/

theorem prologue_copying (g : Gb P A) : (Clock.prologue g).hdma.copying = g.hdma.copying := by
  let x : Gb P A := { g with counters := { g.counters with cycles := g.counters.cycles + 1 } }
  have e : Clock.prologue g = Gb.Hdma.track_halt (Gb.Speed.stop_wake (joypad_update x)) := rfl
  have w : (Gb.Speed.stop_wake (joypad_update x)).hdma.copying = g.hdma.copying := by
    unfold Gb.Speed.stop_wake
    split <;> rfl
  have t := c_track_halt (Gb.Speed.stop_wake (joypad_update x))
  unfold CpB at t
  rw [e, t]
  exact w

/-- **The body's state copies only when the prologue's does, and is then the prologue.** -/
theorem body_copying (g : Gb P A) (out : Gb.Output)
    (h : (Clock.m_cycle_body g out).1.hdma.copying = true) :
    (Clock.prologue g).hdma.copying = true ∧ (Clock.m_cycle_body g out).1 = Clock.prologue g := by
  unfold Clock.m_cycle_body at h ⊢
  dsimp only at h ⊢
  generalize Clock.prologue g = x at h ⊢
  by_cases c : x.hdma.copying = true
  · rw [if_pos c] at h ⊢
    exact ⟨c, rfl⟩
  · exfalso
    rw [if_neg c] at h
    split at h
    · exact c ((c_begin x).symm.trans h)
    · have w : (Clock.dmg_early_wake x).hdma.copying = x.hdma.copying := by
        rw [Ratboy.Gb.dmg_wake_hdma]
      split at h
      · exact c (w.symm.trans h)
      · exact c (w.symm.trans ((c_cpu_access _ out).symm.trans h))

/-! ## The CPU through the prologue and the early wake -/

/-- The four fields of the speed switch's guard. -/
structure F4 (g g' : Gb P A) : Prop where
  pause : g'.switch_pause = g.switch_pause
  stop : g'.stop_mode = g.stop_mode
  cgb : g'.cgb_mode = g.cgb_mode
  armed : g'.speed_armed = g.speed_armed

theorem F4.trans {a b c : Gb P A} (x : F4 a b) (y : F4 b c) : F4 a c :=
  ⟨y.pause.trans x.pause, y.stop.trans x.stop, y.cgb.trans x.cgb, y.armed.trans x.armed⟩

theorem Fz.f4 {g g' : Gb P A} (x : Fz g g') : F4 g g' := ⟨x.pause, x.stop, x.cgb, x.armed⟩

/-- A prologue CPU that may enter or leave STOP is the CPU before it; a stopped one kept the guard. -/
theorem prologue_cap (g : Gb P A) (hc : Flip.Capable (Clock.prologue g).cpu) :
    (Clock.prologue g).cpu.phase = g.cpu.phase ∧ (Clock.prologue g).cpu.opcode = g.cpu.opcode ∧
      ((Clock.prologue g).cpu.phase = .stopped → F4 g (Clock.prologue g)) := by
  let x : Gb P A := { g with counters := { g.counters with cycles := g.counters.cycles + 1 } }
  have e : Clock.prologue g = Gb.Hdma.track_halt (Gb.Speed.stop_wake (joypad_update x)) := rfl
  obtain ⟨jc, jp, js, jg, ja⟩ := joypad_update_fz x
  rw [e] at hc ⊢
  have t := track_halt_fz (Gb.Speed.stop_wake (joypad_update x))
  rw [t.cpu] at hc ⊢
  generalize joypad_update x = y at jc jp js jg ja hc t ⊢
  have yp : y.cpu.phase = g.cpu.phase := by rw [jc]
  have yo : y.cpu.opcode = g.cpu.opcode := by rw [jc]
  have sw : ((Gb.Speed.stop_wake y).cpu.phase = y.cpu.phase ∧
      (Gb.Speed.stop_wake y).cpu.opcode = y.cpu.opcode ∧
      ((Gb.Speed.stop_wake y).cpu.phase = .stopped → F4 y (Gb.Speed.stop_wake y))) ∨
      (Gb.Speed.stop_wake y).cpu.phase = .fetch := by
    unfold Gb.Speed.stop_wake
    split
    · rcases leave_stop_cases y.cpu with ⟨k, n⟩ | k
      · refine .inl ⟨?_, ?_, fun q => ?_⟩
        · show (Cpu.leave_stop y.cpu).phase = y.cpu.phase
          rw [k]
        · show (Cpu.leave_stop y.cpu).opcode = y.cpu.opcode
          rw [k]
        · change (Cpu.leave_stop y.cpu).phase = .stopped at q
          rw [k] at q
          exact absurd q n
      · exact .inr k
    · exact .inl ⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  rcases sw with ⟨p1, p2, p3⟩ | f
  · refine ⟨p1.trans yp, p2.trans yo, fun q => ?_⟩
    exact (show F4 g y from ⟨jp, js, jg, ja⟩).trans ((p3 q).trans (Fz.f4 t))
  · exfalso
    rcases hc with q | ⟨q, _⟩ <;> rw [f] at q <;> cases q

/-! ## The speed and the guard through the CPU's M-cycle -/

/-- The CPU's phase, the guard and the speed. -/
structure Sp (g g' : Gb P A) : Prop where
  phase : g'.cpu.phase = g.cpu.phase
  f4 : F4 g g'
  ds : g'.double_speed = g.double_speed

theorem Sp.trans {a b c : Gb P A} (x : Sp a b) (y : Sp b c) : Sp a c :=
  ⟨y.phase.trans x.phase, x.f4.trans y.f4, y.ds.trans x.ds⟩

local macro "spr" : tactic => `(tactic| exact ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩)
local macro "spp" : tactic => `(tactic| (all_goals ((repeat' split) <;> spr)))

theorem sp_take_irqs (g : Gb P A) : Sp g (Clock.take_ppu_irqs g) := by
  unfold Clock.take_ppu_irqs; dsimp only; spp

theorem sp_ack_irq (g : Gb P A) (m : UInt8) : Sp g (Clock.ack_irq g m) := by
  have s : ∀ (h : Gb P A) (c : UInt32), Sp h (Clock.ack_serial h c) := fun h c => by
    unfold Clock.ack_serial; dsimp only; spp
  have t : ∀ (h : Gb P A) (c : UInt32), Sp h (Clock.ack_timer h c) := fun h c => by
    unfold Clock.ack_timer; dsimp only; spp
  have e : ∀ k : Gb P A, Sp k (if k.ppu_irq_hold != 0
      then { k with iflag := k.iflag ||| k.ppu_irq_hold, ppu_irq_hold := 0 } else k) := fun k => by
    split <;> spr
  have u : ∀ (h k : Gb P A), Sp h k →
      Sp h (Clock.take_ppu_irqs { k with ppu := PpuPort.sync_ahead k.ppu 2 }) := fun h k x =>
    x.trans (Sp.trans (b := { k with ppu := PpuPort.sync_ahead k.ppu 2 })
      ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩ (sp_take_irqs _))
  have v : ∀ h k : Gb P A, Sp h k → Sp h
      { (if k.ppu_irq_hold != 0 then { k with iflag := k.iflag ||| k.ppu_irq_hold, ppu_irq_hold := 0 }
          else k) with
        iflag := (if k.ppu_irq_hold != 0
          then { k with iflag := k.iflag ||| k.ppu_irq_hold, ppu_irq_hold := 0 } else k).iflag &&& ~~~m } :=
    fun h k x => (x.trans (e k)).trans ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  unfold Clock.ack_irq
  exact v _ _ (u _ _ ((s _ _).trans (t _ _)))

theorem ack_facts (g : Gb P A) : Sp g (Clock.acknowledge g) := by
  unfold Clock.acknowledge Ratboy.Cpu.ack
  dsimp only
  split
  · exact Sp.trans (b := { g with cpu := { g.cpu with irq_ack := none } })
      ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩ (sp_ack_irq _ _)
  · spr

theorem clock_facts (g : Gb P A) (d : UInt8) :
    (∃ i, (Clock.clock_cpu g d).cpu.phase = (Ratboy.Cpu.clock g.cpu d i).phase) ∧
      F4 g (Clock.clock_cpu g d) ∧ (Clock.clock_cpu g d).double_speed = g.double_speed := by
  have irq : (Clock.cpu_irq g).1.cpu = g.cpu ∧ F4 g (Clock.cpu_irq g).1 ∧
      (Clock.cpu_irq g).1.double_speed = g.double_speed := by
    unfold Clock.cpu_irq
    dsimp only
    split
    · unfold Gb.Hdma.halt_check Gb.Hdma.enabled_in_period Gb.Hdma.hdma_period
      dsimp only
      repeat' split
      all_goals exact ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
    · exact ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  unfold Clock.clock_cpu
  dsimp only
  generalize Clock.cpu_irq g = q at irq ⊢
  obtain ⟨h, l⟩ := q
  obtain ⟨i1, i2, i3⟩ := irq
  dsimp only at i1 i2 i3 ⊢
  unfold Clock.halt_prefetched
  split
  · exact ⟨⟨l, by rw [← i1]; try rfl⟩, ⟨i2.pause, i2.stop, i2.cgb, i2.armed⟩, i3⟩
  · exact ⟨⟨l, by rw [← i1]; try rfl⟩, ⟨i2.pause, i2.stop, i2.cgb, i2.armed⟩, i3⟩

/-- The speed changes in `after_clock` only by the switch: a stopped CPU, no pause, not in STOP
mode, a CGB with KEY1 armed. -/
theorem after_clock_flip (y : Gb P A) (h : (Gb.Speed.after_clock y).double_speed ≠ y.double_speed) :
    y.cpu.phase = .stopped ∧ ¬(y.switch_pause > 0) ∧ y.stop_mode = false ∧ y.cgb_mode = true ∧
      y.speed_armed = true := by
  have rc : ∀ (k : Gb P A) (s : Bool), (Gb.Speed.reset_counter k s).double_speed = k.double_speed :=
    fun k s => by
      unfold Gb.Speed.reset_counter; dsimp only
      repeat' split
      all_goals rfl
  unfold Gb.Speed.after_clock at h
  split at h
  · exfalso
    apply h
    unfold Gb.Speed.after_running
    split
    · dsimp only
      split
      · exact rc _ _
      · rfl
    · rfl
  rename_i st
  have ph : y.cpu.phase = .stopped := by
    cases e : y.cpu.phase <;> first | rfl | (rw [e] at st; exact absurd rfl st)
  split at h
  · exfalso
    apply h
    unfold Gb.Speed.after_paused
    dsimp only
    split <;> rfl
  rename_i hp
  split at h
  · exact absurd rfl h
  rename_i hs
  split at h
  · rename_i ca
    rw [Bool.and_eq_true] at ca
    refine ⟨ph, hp, ?_, ca.1, ca.2⟩
    revert hs
    cases y.stop_mode <;> decide
  · exfalso
    apply h
    unfold Gb.Speed.enter_stop_mode
    exact rc _ _

theorem early_facts (g : Gb P A) :
    ((Clock.dmg_early_wake g).cpu.phase = g.cpu.phase ∨ (Clock.dmg_early_wake g).cpu.phase = .fetch) ∧
      (Clock.dmg_early_wake g).cpu.opcode = g.cpu.opcode ∧ F4 g (Clock.dmg_early_wake g) ∧
      (Clock.dmg_early_wake g).double_speed = g.double_speed := by
  unfold Clock.dmg_early_wake
  split
  · exact ⟨.inl rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  rename_i hp
  have ph : g.cpu.phase = .halted := by
    cases h : g.cpu.phase <;> first | rfl | (rw [h] at hp; exact absurd rfl hp)
  have hc : ∀ (d : UInt8) (i : Ratboy.Cpu.Irq),
      ((Ratboy.Cpu.clock g.cpu d i).phase = g.cpu.phase ∨ (Ratboy.Cpu.clock g.cpu d i).phase = .fetch) ∧
        (Ratboy.Cpu.clock g.cpu d i).opcode = g.cpu.opcode := by
    intro d i
    unfold Ratboy.Cpu.clock
    split
    all_goals first
      | (rename_i e; rw [ph] at e; cases e)
      | skip
    unfold Ratboy.Cpu.halted_done
    split
    · exact ⟨.inr rfl, rfl⟩
    · exact ⟨.inl rfl, rfl⟩
  dsimp only
  repeat' split
  all_goals first
    | exact ⟨.inl rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
    | exact ⟨(hc _ _).1, (hc _ _).2, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩

theorem ds_track_halt (g : Gb P A) : (Gb.Hdma.track_halt g).double_speed = g.double_speed := by
  have x : ∀ h : Gb P A, (Gb.Hdma.halt_exit h).double_speed = h.double_speed := fun h => by
    unfold Gb.Hdma.halt_exit Gb.Hdma.hdma_period; dsimp only; (repeat' split) <;> rfl
  have p : (Gb.Hdma.poll g).double_speed = g.double_speed := by
    unfold Gb.Hdma.poll Gb.Hdma.take_request; dsimp only; (repeat' split) <;> rfl
  unfold Gb.Hdma.track_halt
  dsimp only
  generalize Gb.Hdma.poll g = q at p ⊢
  split
  · exact p
  split
  · exact (x q).trans p
  · exact p

theorem ds_prologue (g : Gb P A) : (Clock.prologue g).double_speed = g.double_speed := by
  let x : Gb P A := { g with counters := { g.counters with cycles := g.counters.cycles + 1 } }
  have e : Clock.prologue g = Gb.Hdma.track_halt (Gb.Speed.stop_wake (joypad_update x)) := rfl
  rw [e, ds_track_halt]
  unfold Gb.Speed.stop_wake
  split <;> rfl

/-- `cpu_access` is the CPU's completion after the access, which keeps the CPU and the speed, and
without a write also the guard. -/
theorem access_parts (g : Gb P A) (out : Gb.Output) :
    ∃ w d, (Clock.cpu_access g out).1 = Clock.complete_cpu w d ∧ FlipKeep.K g w ∧
      ((∀ a v, g.cpu.next ≠ .write a v) → Fz g w) := by
  let h := Dma.«begin» (Clock.count_fetch g)
  let pre := h.hdma.prefetched && Ratboy.Cpu.at_fetch h.cpu
  let h2 := if pre then Clock.take_prefetch h else h
  let r := Clock.access h2 (Ratboy.Cpu.pins g.cpu) pre out
  let w := if r.1.config.model == .Dmg then Clock.oam_bug r.1 (Ratboy.Cpu.pins g.cpu) else r.1
  refine ⟨w, r.2.1, rfl, FlipKeep.accessed_k g out, fun nw => ?_⟩
  have a : Fz g h2 := by
    have y : Fz g h := (count_fetch_fz g).trans (begin_fz _)
    show Fz g (if pre then Clock.take_prefetch h else h)
    split
    · exact y.trans (take_prefetch_fz _)
    · exact y
  have b : Fz h2 r.1 := by
    show Fz h2 (Clock.access h2 g.cpu.next pre out).1
    unfold Clock.access
    cases hn : g.cpu.next with
    | read x =>
      dsimp only
      split
      · exact Fz.refl _
      · exact cpu_read_fz _ _
    | write x v => exact absurd hn (nw x v)
    | idle => exact Fz.refl _
  have o : Fz r.1 w := by
    show Fz r.1 (if r.1.config.model == .Dmg then Clock.oam_bug r.1 (Ratboy.Cpu.pins g.cpu) else r.1)
    split
    · exact oam_bug_fz _ _
    · exact Fz.refl _
  exact a.trans (b.trans o)

/-- **Where the body switches the speed, the CPU was executing STOP.** -/
theorem near_model (zm : Gb Ppu.Unit A) (inv : Reach.Inv zm) (h : RunInv zm)
    (hne : (Clock.m_cycle_body zm {}).1.double_speed ≠ zm.double_speed) :
    Ratboy.Ppu.GoodLy.G 0 zm.ppu ∧ 2 ≤ zm.ppu.ppu.cc.toNat := by
  have pd := ds_prologue zm
  unfold Clock.m_cycle_body at hne
  dsimp only at hne
  split at hne
  · exact absurd pd hne
  split at hne
  · exact absurd ((FlipKeep.begin_k _).2.trans pd) hne
  obtain ⟨e1, e2, e3, e4⟩ := early_facts (Clock.prologue zm)
  split at hne
  · exact absurd (e4.trans pd) hne
  have iw : Reach.Inv (Clock.dmg_early_wake (Clock.prologue zm)) :=
    Reach.early_keeps _ (Reach.prologue_keeps _ inv)
  generalize Clock.dmg_early_wake (Clock.prologue zm) = w at e1 e2 e3 e4 hne iw
  obtain ⟨w', d, e, k, fz⟩ := access_parts w {}
  have hne' : (Clock.complete_cpu w' d).double_speed ≠ zm.double_speed := by
    rw [← e]; exact hne
  unfold Clock.complete_cpu at hne'
  have c1 := clock_facts w' d
  have a1 := ack_facts (Clock.clock_cpu w' d)
  have fl := after_clock_flip _
    (fun q => hne' (q.trans (a1.ds.trans (c1.2.2.trans (k.2.trans (e4.trans pd))))))
  obtain ⟨i, ph⟩ := c1.1
  have st : (Ratboy.Cpu.clock w'.cpu d i).phase = .stopped := ph.symm.trans (a1.phase.symm.trans fl.1)
  have cap := Ratboy.Cpu.enters_stop _ _ _ st
  rw [k.1] at cap
  have capw : Flip.Capable w.cpu := cap
  have capp : Flip.Capable (Clock.prologue zm).cpu := by
    rcases capw with c | ⟨c, o⟩
    · rcases e1 with q | q
      · exact .inl (q.symm.trans c)
      · rw [q] at c; cases c
    · rcases e1 with q | q
      · exact .inr ⟨q.symm.trans c, e2.symm.trans o⟩
      · rw [q] at c; cases c
  obtain ⟨p1, p2, p3⟩ := prologue_cap zm capp
  rcases capp with c | ⟨c, o⟩
  · exfalso
    have wst : w.cpu.phase = .stopped := by
      rcases e1 with q | q
      · exact q.trans c
      · rcases capw with c' | ⟨c', _⟩ <;> rw [q] at c' <;> cases c'
    have calm := Ratboy.Machine.Link.Flip.capable_calm w.cpu iw.step iw.ack (.inl wst)
    have tot : F4 zm (Clock.acknowledge (Clock.clock_cpu w' d)) :=
      (p3 c).trans (e3.trans ((Fz.f4 (fz calm.read)).trans (c1.2.1.trans a1.f4)))
    obtain ⟨_, f2, f3, f4, f5⟩ := fl
    rcases h.stp (p1.symm.trans c) with q | q | q
    · apply f2
      rw [tot.pause]
      exact q
    · rw [← tot.stop, f3] at q
      cases q
    · exact q ⟨tot.cgb ▸ f4, tot.armed ▸ f5⟩
  · exact h.hst ⟨p1.symm.trans c, p2.symm.trans o⟩

end Ratboy.Machine.ReachRun
