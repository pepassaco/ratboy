/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.ReachReady
/-! **The powered M-cycle keeps the run invariant's clock parts**: after `clock::m_cycle` the clock
is past 2, and a CPU executing STOP has the LY event near (`GoodLy.G 0`). -/

namespace Ratboy.Machine.ReachRun

open RatboyModel.Spec RatboyModel.Spec.GbMachine RatboyModel.Spec.GbCycle
open Ratboy.Gb Ratboy.Machine Ratboy.Machine.ReachFrozen Ratboy.Machine.Link Ratboy.Machine.Link.Real
open Ratboy.Quick.Behind (ROOM)
open Ratboy.Apu (absApu)

section Generic
variable {P A : Type} [MachinePpu P] [MachineApu A]

theorem phase_speed_switch (g : Gb P A) : (Gb.Hdma.speed_switch g).cpu.phase = g.cpu.phase := by
  have e : ∀ h : Gb P A, (Gb.Hdma.enabled_in_period h).1.cpu = h.cpu := fun h => by
    unfold Gb.Hdma.enabled_in_period Gb.Hdma.hdma_period
    split <;> rfl
  have p : (Gb.Hdma.enabled_in_period (Gb.Hdma.poll g)).1.cpu = g.cpu :=
    (e _).trans (Reach.poll_same g).1
  have kp : ∀ k : Gb P A, (Gb.Hdma.keep_prefetch k).cpu.phase = k.cpu.phase := fun k => by
    unfold Gb.Hdma.keep_prefetch
    dsimp only
    have r := (Reach.read_plain_same ({ k with cpu := { k.cpu with pc := k.cpu.pc - 1 } } : Gb P A)
      (k.cpu.pc - 1)).1
    generalize read_plain ({ k with cpu := { k.cpu with pc := k.cpu.pc - 1 } } : Gb P A)
      (k.cpu.pc - 1) = q at r ⊢
    obtain ⟨y, v⟩ := q
    dsimp only at r ⊢
    rw [r]
  have mid : ∀ (k : Gb P A) (b : Bool), k.cpu.phase = g.cpu.phase →
      (if b then Gb.Hdma.keep_prefetch k else k).cpu.phase = g.cpu.phase := fun k b h => by
    split
    · exact (kp k).trans h
    · exact h
  have fin : ∀ (k : Gb P A) (c : Bool) (x : Ratboy.Gb.Hdma), k.cpu.phase = g.cpu.phase →
      (if c then { k with hdma := x } else k).cpu.phase = g.cpu.phase := fun k c x h => by
    split
    · exact h
    · exact h
  unfold Gb.Hdma.speed_switch
  exact fin _ _ _ (mid _ _ (congrArg (·.phase) p))

/-- After a speed switch the CPU is still stopped. -/
theorem after_clock_flip_phase (y : Gb P A)
    (h : (Gb.Speed.after_clock y).double_speed ≠ y.double_speed) :
    (Gb.Speed.after_clock y).cpu.phase = .stopped := by
  obtain ⟨ph, hp, hs, hc, ha⟩ := after_clock_flip y h
  have n1 : (!(y.cpu.phase == .stopped)) = false := by rw [ph]; rfl
  have e : Gb.Speed.after_clock y = Gb.Speed.switch_speed y := by
    unfold Gb.Speed.after_clock
    rw [n1, if_neg Bool.false_ne_true, if_neg hp, hs, if_neg Bool.false_ne_true, hc, ha]
    rfl
  rw [e]
  show (Gb.Hdma.speed_switch (Gb.Speed.switch_counter y)).cpu.phase = _
  rw [phase_speed_switch]
  unfold Gb.Speed.switch_counter
  split
  · exact ph
  · rw [(Reach.reset_counter_same y true).1]; exact ph

/-- **A body that switches the speed leaves the CPU stopped.** -/
theorem flip_stopped (zm : Gb P A) (out : Gb.Output)
    (hne : (Clock.m_cycle_body zm out).1.double_speed ≠ zm.double_speed) :
    (Clock.m_cycle_body zm out).1.cpu.phase = .stopped := by
  have pd := ds_prologue zm
  unfold Clock.m_cycle_body at hne ⊢
  dsimp only at hne ⊢
  by_cases c1 : (Clock.prologue zm).hdma.copying = true
  · rw [if_pos c1] at hne; exact absurd pd hne
  rw [if_neg c1] at hne ⊢
  by_cases c2 : (Clock.prologue zm).stall > 0
  · rw [if_pos c2] at hne; exact absurd ((FlipKeep.begin_k _).2.trans pd) hne
  rw [if_neg c2] at hne ⊢
  obtain ⟨_, _, _, e4⟩ := early_facts (Clock.prologue zm)
  generalize Clock.dmg_early_wake (Clock.prologue zm) = w at e4 hne ⊢
  by_cases c3 : Clock.serves w = true
  · rw [if_pos c3] at hne; exact absurd (e4.trans pd) hne
  rw [if_neg c3] at hne ⊢
  obtain ⟨w', d, e, k, _⟩ := access_parts w out
  have hne' : (Clock.cpu_access w out).1.double_speed ≠ zm.double_speed := hne
  show (Clock.cpu_access w out).1.cpu.phase = .stopped
  rw [e] at hne' ⊢
  unfold Clock.complete_cpu at hne' ⊢
  have c1' := clock_facts w' d
  have a1 := ack_facts (Clock.clock_cpu w' d)
  exact after_clock_flip_phase _
    (fun q => hne' (q.trans (a1.ds.trans (c1'.2.2.trans (k.2.trans (e4.trans pd))))))

/-- **A transfer's M-cycle ends with a CPU executing STOP only by resuming it.** -/
theorem hdma_stop (zm : Gb P A) (out : Gb.Output) (h : CopyOk zm)
    (hr : (Clock.m_cycle_body zm out).2.2 = false)
    (hx : (Clock.m_cycle_hdma (Clock.m_cycle_body zm out).1).cpu.phase = .exec ∧
      (Clock.m_cycle_hdma (Clock.m_cycle_body zm out).1).cpu.opcode = 0x10) :
    (Clock.prologue zm).hdma.copying = true ∧ (Clock.prologue zm).hdma.resume = true ∧
      (Clock.m_cycle_body zm out).1 = Clock.prologue zm := by
  by_cases pc : (Clock.prologue zm).hdma.copying = true
  · have xe : (Clock.m_cycle_body zm out).1 = Clock.prologue zm := by
      unfold Clock.m_cycle_body; dsimp only; rw [if_pos pc]
    rw [xe] at hx
    refine ⟨pc, ?_, xe⟩
    by_cases rr : (Clock.prologue zm).hdma.resume = true
    · exact rr
    exfalso
    have zc : zm.hdma.copying = true := (prologue_copying zm).symm.trans pc
    have fc : (Clock.m_cycle_hdma (Clock.prologue zm)).cpu = (Clock.prologue zm).cpu := by
      generalize Clock.prologue zm = p at pc rr
      unfold Clock.m_cycle_hdma Clock.hdma_cycle
      rw [if_pos pc, if_neg rr]
      split
      · exact (finish_fz _).cpu.trans (run_t_fz _ _).cpu
      · exact (window_fz p).1
    rw [fc] at hx
    obtain ⟨p1, p2, _⟩ := prologue_cap zm (.inr hx)
    exact h zc ⟨p1.symm.trans hx.1, p2.symm.trans hx.2⟩
  · exfalso
    have hw : (Clock.m_cycle_body zm out).1 = Clock.dmg_early_wake (Clock.prologue zm) ∧
        Clock.serves (Clock.dmg_early_wake (Clock.prologue zm)) = true := by
      unfold Clock.m_cycle_body at hr ⊢
      dsimp only at hr ⊢
      rw [if_neg pc] at hr ⊢
      by_cases st : (Clock.prologue zm).stall > 0
      · rw [if_pos st] at hr; cases hr
      rw [if_neg st] at hr ⊢
      by_cases sv : Clock.serves (Clock.dmg_early_wake (Clock.prologue zm)) = true
      · rw [if_pos sv]; exact ⟨rfl, sv⟩
      · rw [if_neg sv] at hr
        revert hr
        cases Clock.cpu_access (Clock.dmg_early_wake (Clock.prologue zm)) out
        intro hr
        cases hr
    obtain ⟨xe, sv⟩ := hw
    rw [xe] at hx
    have wc : (Clock.dmg_early_wake (Clock.prologue zm)).hdma.copying = false := by
      rw [Ratboy.Gb.dmg_wake_hdma]
      cases e : (Clock.prologue zm).hdma.copying
      · rfl
      · exact absurd e pc
    generalize Clock.dmg_early_wake (Clock.prologue zm) = w at sv wc hx
    have fc : (Clock.m_cycle_hdma w).cpu = w.cpu := by
      unfold Clock.m_cycle_hdma
      rw [wc, if_neg Bool.false_ne_true]
      dsimp only
      have f : Fz w (Dma.«begin» (Clock.count_fetch w)) := (count_fetch_fz w).trans (begin_fz _)
      have f2 := f.trans (service_fetch_fz _)
      generalize Clock.service_fetch (Dma.«begin» (Clock.count_fetch w)) = r at f2 ⊢
      obtain ⟨y, d⟩ := r
      dsimp only at f2 ⊢
      exact (window_fz _).1.trans ((start_fz y d).cpu.trans f2.cpu)
    rw [fc] at hx
    exact serves_no_stop w sv hx

end Generic

/-- The state `resume_cycle` clocks the CPU in. -/
def resumeY (B : Gb Ppu.Unit Ratboy.Apu.Apu) : Gb Ppu.Unit Ratboy.Apu.Apu :=
  if !({ B with hdma := { B.hdma with resume := false, copying := false } } :
      Gb Ppu.Unit Ratboy.Apu.Apu).hdma.no_irq
  then Dma.«begin» ({ B with hdma := { B.hdma with resume := false, copying := false } } :
      Gb Ppu.Unit Ratboy.Apu.Apu)
  else ({ B with hdma := { B.hdma with resume := false, copying := false } } :
      Gb Ppu.Unit Ratboy.Apu.Apu)

theorem resume_cases (B : Gb Ppu.Unit Ratboy.Apu.Apu) :
    ((Clock.resume_cycle B).cpu = B.cpu ∧ B.cpu.phase = .stopped) ∨
      (B.cpu.phase ≠ .stopped ∧
        Clock.resume_cycle B =
          Clock.run_t Clock.M_T (Clock.complete_cpu (resumeY B) (resumeY B).hdma.fetched)) := by
  have yc : (resumeY B).cpu = B.cpu := by
    unfold resumeY
    split
    · exact (begin_fz _).cpu
    · rfl
  have e : Clock.resume_cycle B = if (resumeY B).cpu.phase == .stopped then resumeY B
      else Clock.run_t Clock.M_T (Clock.complete_cpu (resumeY B) (resumeY B).hdma.fetched) := rfl
  by_cases hs : B.cpu.phase = .stopped
  · have t : ((resumeY B).cpu.phase == .stopped) = true := by rw [yc, hs]; rfl
    rw [e, t, if_pos rfl]
    exact .inl ⟨yc, hs⟩
  · have t : ((resumeY B).cpu.phase == .stopped) = false := by
      rw [yc]
      cases hp : B.cpu.phase <;> first | rfl | exact absurd hp hs
    rw [e, t, if_neg Bool.false_ne_true]
    exact .inr ⟨hs, rfl⟩

/-- **After a powered M-cycle the clock is past 2 and a CPU executing STOP has the LY event near.** -/
theorem m_cycle_run_inv (L : Laws) (c : Nat) (zm : Gb Ppu.Unit Ratboy.Apu.Apu) (inv : Reach.Inv zm)
    (ser : SerialBound zm.serial) (h : RunInv zm) (hi : @Inv g4 c zm.ppu) (room : c + 24 < ROOM) :
    2 ≤ (Clock.m_cycle zm {}).1.ppu.ppu.cc.toNat ∧ StopG (Clock.m_cycle zm {}).1 := by
  letI : Grade := g4
  have rd := ready_of' zm inv ser h
  have cc : zm.ppu.ppu.cc.toNat = c := hi.2.2.2
  have mt : Clock.M_T = 4 := rfl
  have em : (Clock.m_cycle zm {}).1 = Clock.m_cycle_tail
      (if (Clock.m_cycle_body zm {}).2.2 then Clock.run_t Clock.M_T (Clock.m_cycle_body zm {}).1
        else Clock.m_cycle_hdma (Clock.m_cycle_body zm {}).1) := rfl
  have tailG : ∀ (y : Gb Ppu.Unit Ratboy.Apu.Apu) (k : Nat), Ratboy.Ppu.GoodLy.G k y.ppu →
      Ratboy.Ppu.GoodLy.G k (Clock.m_cycle_tail y).ppu := fun y k g =>
    Ratboy.Ppu.GoodLy.G_set_halted _ _ g
  have tailC : ∀ y : Gb Ppu.Unit Ratboy.Apu.Apu,
      (Clock.m_cycle_tail y).ppu.ppu.cc.toNat = y.ppu.ppu.cc.toNat := fun y =>
    congrArg UInt64.toNat (Reach.unit_cc.set_halted y.ppu _)
  rw [em]
  cases hr : (Clock.m_cycle_body zm {}).2.2
  · -- a transfer's M-cycle
    rw [if_neg Bool.false_ne_true]
    have hb : body_runs PA CA (absGA zm) = false := by rw [body_runs_real]; exact hr
    have two : 2 ≤ c := cc ▸ rd.hdma hb
    have nf : (body_after PA CA oA (absGA zm)).double_speed = zm.double_speed :=
      body_after_ds (absGA zm) hb
    have g4x : @Inv g4 c (Clock.m_cycle_body zm {}).1.ppu := body_G4 L c zm hi (by omega) rd nf
    have bx : SerialBound (Clock.m_cycle_body zm {}).1.serial := body_bounded zm {} ser
    have mh : m_cycle_hdma PA CA oA (absGA (Clock.m_cycle_body zm {}).1) =
        absGA (Clock.m_cycle_hdma (Clock.m_cycle_body zm {}).1) := by
      show m_cycle_hdma PA CA oA (Nat.mapC _root_.id absApu (absG (Clock.m_cycle_body zm {}).1)) =
        Nat.mapC _root_.id absApu (absG (Clock.m_cycle_hdma (Clock.m_cycle_body zm {}).1))
      rw [m_cycle_hdma_link _ bx]
      exact Nat.GbCycle_m_cycle_hdma (f := _root_.id) (h := absApu) _
    have res : Resumes c (absGA (Clock.m_cycle_body zm {}).1) := by
      have q := rd.resume
      rw [body_after_real, cc] at q
      exact q
    obtain ⟨_, c2, l2, _, i2⟩ :=
      at_m_cycle_hdma L (γ := g4) (by decide) c (absGA (Clock.m_cycle_body zm {}).1) g4x
        (by omega) two res
    rw [mh] at i2
    have cc2 : (Clock.m_cycle_hdma (Clock.m_cycle_body zm {}).1).ppu.ppu.cc.toNat = c2 := i2.2.2.2
    have two' : 2 ≤ (Clock.m_cycle_tail
        (Clock.m_cycle_hdma (Clock.m_cycle_body zm {}).1)).ppu.ppu.cc.toNat := by
      rw [tailC]
      omega
    refine ⟨two', fun hx => ⟨?_, two'⟩⟩
    obtain ⟨pc, rr, xe⟩ := hdma_stop zm {} h.cpy hr hx
    have hc : (Clock.m_cycle_body zm {}).1.hdma.copying = true := by rw [xe]; exact pc
    have hr' : (Clock.m_cycle_body zm {}).1.hdma.resume = true := by rw [xe]; exact rr
    have rg := ReachResume.resume_G4 L c zm hi room rd nf hc hr'
    have e1 : Clock.m_cycle_hdma (Clock.m_cycle_body zm {}).1 =
        Clock.resume_cycle (Clock.m_cycle_body zm {}).1 := by
      unfold Clock.m_cycle_hdma Clock.hdma_cycle
      rw [if_pos hc, if_pos hr']
    rw [e1] at hx ⊢
    rcases resume_cases (Clock.m_cycle_body zm {}).1 with ⟨yc, st⟩ | ⟨ns, er⟩
    · exfalso
      have q : (Clock.resume_cycle (Clock.m_cycle_body zm {}).1).cpu.phase = .exec := hx.1
      rw [yc, st] at q
      cases q
    · obtain ⟨c', l', iv⟩ := rg ns
      have iv' : @Inv g4 c' (Clock.complete_cpu (resumeY (Clock.m_cycle_body zm {}).1)
          (resumeY (Clock.m_cycle_body zm {}).1).hdma.fetched).ppu := iv
      have low := ReachG.run_low _ iv'.1 (by have := iv'.2.2.2; omega)
      rw [er, mt]
      exact tailG _ 0 (low.2.1 4 iv'.2.1)
  · -- the CPU's M-cycle
    rw [if_pos rfl, mt]
    obtain ⟨γ', _, b⟩ := at_body L c zm hi (by omega) rd
    obtain ⟨_, c0, l0, u0, inv0⟩ := b
    rw [body_after_real] at inv0
    have ix : @Inv γ' c0 (Clock.m_cycle_body zm {}).1.ppu := inv0
    have low := ReachG.run_low (Clock.m_cycle_body zm {}).1 ix.1 (by have := ix.2.2.2; omega)
    have two' : 2 ≤ (Clock.m_cycle_tail
        (Clock.run_t 4 (Clock.m_cycle_body zm {}).1)).ppu.ppu.cc.toNat := by
      rw [tailC]
      have := low.2.2.1
      have := ix.2.2.2
      omega
    refine ⟨two', fun hx => ⟨?_, two'⟩⟩
    by_cases fl : (Clock.m_cycle_body zm {}).1.double_speed = zm.double_speed
    · have g4x := body_G4 L c zm hi (by omega) rd (by rw [body_ds_real]; exact fl)
      have low4 := ReachG.run_low (Clock.m_cycle_body zm {}).1 g4x.1 (by have := g4x.2.2.2; omega)
      exact tailG _ 0 (low4.2.1 4 g4x.2.1)
    · exfalso
      have st := flip_stopped zm {} fl
      have q : (Clock.run_t 4 (Clock.m_cycle_body zm {}).1).cpu.phase = .exec := hx.1
      rw [(run_t_fz _ _).cpu, st] at q
      cases q

end Ratboy.Machine.ReachRun

namespace Ratboy.Machine.ReachRun

open Ratboy.Gb Ratboy.Machine Ratboy.Machine.Link Ratboy.Machine.Link.Real
open Ratboy.Quick.Behind (ROOM)

section Cycle
variable {A : Type} [MachineApu A]

theorem young_congr {a b : Gb Ppu.Unit A} (c : b.cpu = a.cpu) (p : b.ppu = a.ppu) (s : b.stall = a.stall)
    (d : b.hdma = a.hdma) (m : b.stop_mode = a.stop_mode) (h : Young a) : Young b := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨c ▸ h1, c ▸ h2, s ▸ h3, d ▸ h4, m ▸ h5, p ▸ h6⟩

theorem stopg_congr {a b : Gb Ppu.Unit A} (c : b.cpu = a.cpu) (p : b.ppu = a.ppu) (h : StopG a) :
    StopG b := fun x => by
  rw [c] at x
  rw [p]
  exact h x

/-- A powered-off M-cycle leaves the CPU, the display unit and the transfers. -/
theorem off_same (z : Gb Ppu.Unit A) :
    (Gb.off_cycle z).cpu = z.cpu ∧ (Gb.off_cycle z).ppu = z.ppu ∧ (Gb.off_cycle z).stall = z.stall ∧
      (Gb.off_cycle z).hdma = z.hdma ∧ (Gb.off_cycle z).stop_mode = z.stop_mode := by
  unfold Gb.off_cycle
  rw [Gb.off_ticks_others 8 z]
  dsimp only
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem off_run_inv (z : Gb Ppu.Unit A) (yng : z.ppu.ppu.cc.toNat < 2 → Young z) (hst : StopG z)
    (b : Both (Gb.off_cycle z)) : RunInv (Gb.off_cycle z) := by
  obtain ⟨c, p, s, d, m⟩ := off_same z
  exact { stp := b.1, cpy := b.2,
          yng := fun l => young_congr c p s d m (yng (by rw [p] at l; exact l)),
          hst := stopg_congr c p hst }

end Cycle

/-- **`Machine.cycle` keeps the run invariant** (the display unit drawing: `Real.Inv`). `up`: the
display invariant where power comes back. -/
theorem run_inv_cycle (L : Laws) (yp : ∀ g : Gb Ppu.Unit Ratboy.Apu.Apu, Young (power_up g))
    (g : Gb Ppu.Unit Ratboy.Apu.Apu) (i : Input) (c c0 : Nat)
    (inv : Reach.Inv g) (ser : SerialBound g.serial) (h : RunInv g)
    (hi : @Inv g4 c g.ppu) (room : c + 24 < ROOM)
    (up : g.powered = false → i.power = true →
      @Inv g4 c0 (power_up (pressed g i)).ppu ∧ c0 + 24 < ROOM) :
    RunInv (Machine.cycle g i).1 := by
  have b := cycle_both g i ⟨h.stp, h.cpy⟩
  have e : (Machine.cycle g i).1 =
      (if (settle (pressed g i) i.power).2 then Clock.m_cycle (settle (pressed g i) i.power).1 {}
        else (Gb.off_cycle (settle (pressed g i) i.power).1, {})).1 := by
    unfold Machine.cycle Ratboy.Gb.cycle
    rfl
  rw [e] at b ⊢
  have mk : ∀ z : Gb Ppu.Unit Ratboy.Apu.Apu, Both (Clock.m_cycle z {}).1 →
      2 ≤ (Clock.m_cycle z {}).1.ppu.ppu.cc.toNat ∧ StopG (Clock.m_cycle z {}).1 →
      RunInv (Clock.m_cycle z {}).1 := fun z bz k =>
    { stp := bz.1, cpy := bz.2, yng := fun l => absurd l (by omega), hst := k.2 }
  have hy : RunInv (pressed g i) := { stp := h.stp, cpy := h.cpy, yng := h.yng, hst := h.hst }
  unfold settle at b ⊢
  cases hp : (pressed g i).powered <;> cases hq : i.power
  · -- off and staying off
    simp only [hp, hq, Bool.false_eq_true, if_false, Bool.not_false, if_true] at b ⊢
    exact off_run_inv _ hy.yng hy.hst b
  · -- power comes back
    simp only [hp, hq, Bool.false_eq_true, if_false, Bool.not_true, if_true] at b ⊢
    have hp' : g.powered = false := hp
    obtain ⟨u, ur⟩ := up hp' hq
    have yz := yp (pressed g i)
    have hz : RunInv (power_up (pressed g i)) :=
      { stp := (both_of_phase yz.1).1, cpy := (both_of_phase yz.1).2, yng := fun _ => yz,
        hst := fun x => absurd (yz.1.symm.trans x.1) (by decide) }
    exact mk _ b (m_cycle_run_inv L c0 _ (Reach.power_up_inv _) (power_up_bounded _) hz u ur)
  · -- power cut
    simp only [hp, hq, Bool.false_eq_true, if_false, if_true] at b ⊢
    exact off_run_inv _ hy.yng hy.hst b
  · -- running
    simp only [hp, hq, if_true] at b ⊢
    have iy : Reach.Inv (pressed g i) :=
      { halted := inv.halted, ack := inv.ack, rom := inv.rom, step := inv.step, fetch := inv.fetch }
    exact mk _ b (m_cycle_run_inv L c _ iy ser hy hi room)

end Ratboy.Machine.ReachRun
