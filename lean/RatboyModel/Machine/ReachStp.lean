/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.ReachRun
import RatboyModel.Machine.ReachFin
import RatboyModel.Gb.ConsoleLink
/-! `StopOk` and `CopyOk` are kept by every `Machine.cycle`, and hold at power-on. -/

namespace Ratboy.Machine.ReachRun

open Ratboy.Gb Ratboy.Machine Ratboy.Machine.Link Ratboy.Machine.ReachFrozen

variable {P A : Type} [MachinePpu P] [MachineApu A]

/-! ## `hdma.copying` is left alone by everything a CPU's M-cycle does -/

/-- The same `hdma.copying`. -/
def CpB (g g' : Gb P A) : Prop := g'.hdma.copying = g.hdma.copying

theorem CpB.refl (g : Gb P A) : CpB g g := rfl
theorem CpB.trans {a b c : Gb P A} (x : CpB a b) (y : CpB b c) : CpB a c := Eq.trans y x

local macro "cstill" : tactic =>
  `(tactic| (all_goals ((repeat' split) <;> exact rfl)))

theorem _root_.Ratboy.Machine.ReachFrozen.Fz.cp {g g' : Gb P A} (x : Fz g g') : CpB g g' := x.copying

theorem c_take (g : Gb P A) : CpB g (Clock.take_ppu_irqs g) := (take_ppu_irqs_fz g).cp

theorem c_run (n : Nat) (g : Gb P A) : CpB g (Clock.run_t n g) := (run_t_fz n g).cp

theorem c_read_plain (g : Gb P A) (a : UInt16) : CpB g (read_plain g a).1 := (read_plain_fz g a).cp

theorem c_cpu_read (g : Gb P A) (a : UInt16) : CpB g (cpu_read (Gb.Hdma.hooks) g a).1 :=
  (cpu_read_fz g a).cp

theorem c_poll (g : Gb P A) : CpB g (Gb.Hdma.poll g) := (poll_fz g).cp

theorem c_enabled (g : Gb P A) : CpB g (Gb.Hdma.enabled_in_period g).1 := by
  unfold Gb.Hdma.enabled_in_period Gb.Hdma.hdma_period; cstill

/-- A speed switch leaves the CPU's phase and `hdma.copying`. -/
theorem speed_switch_keeps (g : Gb P A) :
    (Gb.Hdma.speed_switch g).cpu.phase = g.cpu.phase ∧ CpB g (Gb.Hdma.speed_switch g) := by
  let Q : Gb P A → Prop := fun k => k.cpu.phase = g.cpu.phase ∧ CpB g k
  have p : Q (Gb.Hdma.enabled_in_period (Gb.Hdma.poll g)).1 := by
    have e : (Gb.Hdma.enabled_in_period (Gb.Hdma.poll g)).1.cpu = (Gb.Hdma.poll g).cpu := by
      unfold Gb.Hdma.enabled_in_period Gb.Hdma.hdma_period; split <;> rfl
    exact ⟨congrArg (·.phase) (e.trans (poll_fz g).cpu), (c_poll g).trans (c_enabled _)⟩
  have kp : ∀ k : Gb P A, Q k → Q (Gb.Hdma.keep_prefetch k) := fun k h => by
    unfold Gb.Hdma.keep_prefetch
    dsimp only
    have r := read_plain_fz ({ k with cpu := { k.cpu with pc := k.cpu.pc - 1 } } : Gb P A)
      (k.cpu.pc - 1)
    generalize read_plain ({ k with cpu := { k.cpu with pc := k.cpu.pc - 1 } } : Gb P A)
      (k.cpu.pc - 1) = q at r ⊢
    obtain ⟨y, v⟩ := q
    exact ⟨(congrArg (·.phase) r.cpu).trans h.1, h.2.trans r.cp⟩
  have mid : ∀ (k : Gb P A) (b : Bool), Q k → Q (if b then Gb.Hdma.keep_prefetch k else k) :=
    fun k b h => by
      split
      · exact kp k h
      · exact h
  have fin : ∀ (k : Gb P A) (c : Bool) (x : Ratboy.Gb.Hdma), Q k → x.copying = k.hdma.copying →
      Q (if c then { k with hdma := x } else k) := fun k c x h e => by
    split
    · exact ⟨h.1, h.2.trans e⟩
    · exact h
  unfold Gb.Hdma.speed_switch
  exact fin _ _ _ (mid _ _ p) rfl

theorem c_write_io (g : Gb P A) (a : UInt16) (v : UInt8) (out : Gb.Output) :
    CpB g (write_io (Gb.Hdma.hooks) g a v out).1 := by
  unfold write_io
  split
  · unfold write_io_low
    dsimp only
    split
    · exact rfl
    · exact rfl
    · exact rfl
    · exact rfl
    · exact rfl
    · exact rfl
    · exact rfl
    · exact (write_if_fz g v).cp
  · unfold write_io_high
    dsimp only
    split
    · exact rfl
    all_goals (repeat' split)
    all_goals first
      | exact rfl
      | exact (hdma_write_fz g _ v).cp
      | (unfold write_ff50; (repeat' split) <;> exact rfl)

theorem c_write_plain (g : Gb P A) (a : UInt16) (v : UInt8) (out : Gb.Output) :
    CpB g (write_plain (Gb.Hdma.hooks) g a v out).1 := by
  have u : CpB g (write_unusable g a v) := by
    unfold write_unusable
    dsimp only
    cstill
  have w : CpB g { g with ppu := PpuPort.write g.ppu a v } := rfl
  unfold write_plain
  dsimp only
  by_cases c1 : a < 0x8000
  · rw [if_pos c1]; exact rfl
  rw [if_neg c1]
  by_cases c2 : a < 0xA000
  · rw [if_pos c2]; exact w
  rw [if_neg c2]
  by_cases c3 : a < 0xC000
  · rw [if_pos c3]; exact rfl
  rw [if_neg c3]
  by_cases c4 : a < 0xFE00
  · rw [if_pos c4]; exact rfl
  rw [if_neg c4]
  by_cases c5 : a < 0xFEA0
  · rw [if_pos c5]; exact w
  rw [if_neg c5]
  by_cases c6 : a < 0xFF00
  · rw [if_pos c6]; exact u
  rw [if_neg c6]
  split
  · exact rfl
  split
  · exact rfl
  split
  · exact rfl
  split
  · show CpB g (if a == 0xFF40 then Gb.Hdma.lcd_turned_on { g with ppu := PpuPort.write g.ppu a v }
        else { g with ppu := PpuPort.write g.ppu a v })
    split
    · exact w.trans ((lcd_on_fz _).cp)
    · exact w
  · exact c_write_io g a v out

theorem c_cpu_write (g : Gb P A) (a : UInt16) (v : UInt8) (out : Gb.Output) :
    CpB g (cpu_write (Gb.Hdma.hooks) g a v out).1 := by
  have c : CpB g (Dma.conflict_write g a v) := by
    unfold Dma.conflict_write Dma.set_oam_at
    dsimp only
    cstill
  have u : cpu_write (Gb.Hdma.hooks) g a v out =
      (if (g.dma.busy && decide (a ≥ 0xFE00) && decide (a < 0xFF00)) then (g, out)
      else if (g.dma.busy && Dma.in_conflict_area g.dma.src g.config.is_cgb a) then
        (Dma.conflict_write g a v, out) else write_plain (Gb.Hdma.hooks) g a v out) := rfl
  rw [u]
  split
  · exact CpB.refl _
  split
  · exact c
  · exact c_write_plain g a v out

theorem c_begin (g : Gb P A) : CpB g (Dma.«begin» g) := (begin_fz g).cp

theorem c_after_clock (g : Gb P A) : CpB g (Gb.Speed.after_clock g) := by
  have sw : ∀ h : Gb P A, CpB h (Gb.Speed.switch_counter h) := fun h => by
    unfold Gb.Speed.switch_counter
    split
    · exact rfl
    · exact (reset_counter_fz h true).cp
  unfold Gb.Speed.after_clock
  split
  · unfold Gb.Speed.after_running
    split
    · dsimp only
      split
      · refine CpB.trans (b := { g with switch_pause := g.switch_pause - 1, counter_reset_due := false })
          rfl ?_
        exact (reset_counter_fz _ true).cp
      · exact rfl
    · exact rfl
  split
  · unfold Gb.Speed.after_paused
    dsimp only
    split <;> exact rfl
  split
  · exact CpB.refl _
  split
  · unfold Gb.Speed.switch_speed
    dsimp only
    refine (sw g).trans ((speed_switch_keeps _).2.trans ?_)
    exact rfl
  · unfold Gb.Speed.enter_stop_mode
    exact ((reset_counter_fz g false).cp).trans rfl

theorem c_complete (g : Gb P A) (data : UInt8) : CpB g (Clock.complete_cpu g data) := by
  have irq : CpB g (Clock.cpu_irq g).1 := by
    unfold Clock.cpu_irq
    dsimp only
    split
    · exact CpB.trans (b := { g with hdma := { g.hdma with no_irq := false } }) rfl (halt_check_fz _).cp
    · exact rfl
  have c : CpB g (Clock.clock_cpu g data) := by
    unfold Clock.clock_cpu
    dsimp only
    generalize Clock.cpu_irq g = q at irq ⊢
    obtain ⟨h, l⟩ := q
    dsimp only at irq ⊢
    unfold Clock.halt_prefetched
    split <;> exact irq.trans rfl
  have a : CpB g (Clock.acknowledge (Clock.clock_cpu g data)) := by
    unfold Clock.acknowledge Cpu.ack
    dsimp only
    generalize Clock.clock_cpu g data = h at c ⊢
    have base : CpB g { h with cpu := { h.cpu with irq_ack := none } } := c.trans rfl
    split
    · exact base.trans (ack_irq_fz _ _).cp
    · exact base
  exact a.trans (c_after_clock _)

theorem c_cpu_access (g : Gb P A) (out : Gb.Output) : CpB g (Clock.cpu_access g out).1 := by
  let h := Dma.«begin» (Clock.count_fetch g)
  let pre := h.hdma.prefetched && Cpu.at_fetch h.cpu
  let h2 := if pre then Clock.take_prefetch h else h
  have a : CpB g h2 := by
    have x : CpB g h := ((count_fetch_fz g).trans (begin_fz _)).cp
    show CpB g (if pre then Clock.take_prefetch h else h)
    split
    · exact x.trans rfl
    · exact x
  have y : CpB h2 (Clock.access h2 (Cpu.pins g.cpu) pre out).1 := by
    unfold Clock.access
    cases Cpu.pins g.cpu with
    | read x =>
      dsimp only
      split
      · exact CpB.refl _
      · exact c_cpu_read _ _
    | write x v => exact c_cpu_write _ _ _ _
    | idle => exact CpB.refl _
  have o : ∀ k : Gb P A, CpB k (if k.config.model == .Dmg then Clock.oam_bug k (Cpu.pins g.cpu) else k) := by
    intro k
    split
    · exact (oam_bug_fz _ _).cp
    · exact CpB.refl _
  exact a.trans (y.trans ((o _).trans (c_complete _ _)))

/-! ## The two facts -/

/-- `StopOk` and `CopyOk`. -/
def Both (g : Gb P A) : Prop := StopOk g ∧ CopyOk g

theorem stop_weak {g g' : Gb P A} (w : Weak g g') (h : StopOk g) : StopOk g' := by
  obtain ⟨c, p, s, m, a⟩ := w
  intro e
  rw [c] at e
  rcases h e with x | x | x
  · exact .inl (p x)
  · exact .inr (.inl (s.trans x))
  · exact .inr (.inr (by rw [m, a]; exact x))

theorem copy_of_cpu {g g' : Gb P A} (c : g'.cpu = g.cpu)
    (h : ¬(g.cpu.phase = .exec ∧ g.cpu.opcode = 0x10)) : CopyOk g' := fun _ => by rw [c]; exact h

theorem both_keep {g g' : Gb P A} (x : Fz g g') (h : Both g) : Both g' :=
  ⟨stop_weak x.weak h.1, fun e => by rw [x.cpu]; exact h.2 (x.copying.symm.trans e)⟩

theorem both_of_phase {g : Gb P A} (h : g.cpu.phase = .fetch) : Both g :=
  ⟨fun e => (nomatch h.symm.trans e), fun _ e => (nomatch h.symm.trans e.1)⟩

theorem leave_stop_cases (c : Cpu.Cpu) :
    Cpu.leave_stop c = c ∧ c.phase ≠ .stopped ∨ (Cpu.leave_stop c).phase = .fetch := by
  unfold Cpu.leave_stop
  split
  · exact .inr rfl
  · rename_i h
    exact .inl ⟨rfl, fun e => h (by rw [e]; rfl)⟩

theorem prologue_both (g : Gb P A) (h : Both g) : Both (Clock.prologue g) := by
  let x : Gb P A := { g with counters := { g.counters with cycles := g.counters.cycles + 1 } }
  have e : Clock.prologue g = Gb.Hdma.track_halt (Gb.Speed.stop_wake (joypad_update x)) := rfl
  have j : Both (joypad_update x) := by
    refine ⟨fun s => ?_, fun c => h.2 c⟩
    exact h.1 s
  have w : Both (Gb.Speed.stop_wake (joypad_update x)) := by
    generalize joypad_update x = y at j ⊢
    unfold Gb.Speed.stop_wake
    split
    · rcases leave_stop_cases y.cpu with ⟨k, n⟩ | k
      · refine ⟨fun s => ?_, fun c => ?_⟩
        · change (Cpu.leave_stop y.cpu).phase = .stopped at s
          rw [k] at s
          exact absurd s n
        · change ¬((Cpu.leave_stop y.cpu).phase = .exec ∧ (Cpu.leave_stop y.cpu).opcode = 0x10)
          rw [k]
          exact j.2 c
      · exact both_of_phase k
    · exact j
  rw [e]
  generalize Gb.Speed.stop_wake (joypad_update x) = y at w ⊢
  exact both_keep (track_halt_fz y) w

theorem window_both (g : Gb P A) (s : StopOk g)
    (c : ¬(g.cpu.phase = .exec ∧ g.cpu.opcode = 0x10)) : Both (Clock.window g) :=
  ⟨stop_weak (window_fz g) s, copy_of_cpu (window_fz g).1 c⟩

theorem tail_both (g : Gb P A) (h : Both g) : Both (Clock.m_cycle_tail g) :=
  both_keep (m_cycle_tail_fz g) h

/-- A clocked CPU followed by its T-cycles. -/
theorem complete_run_stop (g : Gb P A) (d : UInt8) (n : Nat) :
    StopOk (Clock.run_t n (Clock.complete_cpu g d)) :=
  stop_weak (run_t_fz _ _).weak (after_clock_stop _)

theorem hdma_cycle_both (g : Gb P A) (h : Both g) (hc : g.hdma.copying = true) :
    Both (Clock.hdma_cycle g) := by
  unfold Clock.hdma_cycle
  split
  · unfold Clock.resume_cycle
    let x : Gb P A := { g with hdma := { g.hdma with resume := false, copying := false } }
    let y := if !x.hdma.no_irq then Dma.«begin» x else x
    have fy : Fz { g with hdma := { g.hdma with copying := false } } y ∧ y.hdma.copying = false := by
      have f : Fz { g with hdma := { g.hdma with copying := false } } x := by constructor <;> rfl
      show Fz { g with hdma := { g.hdma with copying := false } } (if !x.hdma.no_irq then Dma.«begin» x else x) ∧
        (if !x.hdma.no_irq then Dma.«begin» x else x).hdma.copying = false
      split
      · exact ⟨f.trans (begin_fz x), c_begin x⟩
      · exact ⟨f, rfl⟩
    show Both (if y.cpu.phase == .stopped then y
      else Clock.run_t Clock.M_T (Clock.complete_cpu y y.hdma.fetched))
    split
    · have f := fy.1
      exact ⟨stop_weak (g := g) ⟨f.cpu, fun k => f.pause.symm ▸ k, f.stop, f.cgb, f.armed⟩ h.1,
        fun e => (nomatch fy.2.symm.trans e)⟩
    · refine ⟨complete_run_stop _ _ _, fun e => ?_⟩
      have k : CpB y (Clock.run_t Clock.M_T (Clock.complete_cpu y y.hdma.fetched)) :=
        (c_complete _ _).trans (c_run _ _)
      exact nomatch (Eq.trans k fy.2).symm.trans e
  split
  · have r := run_t_fz Clock.M_T g
    have f := finish_fz (Clock.run_t Clock.M_T g)
    have c := f.cpu.trans r.cpu
    refine ⟨stop_weak (g := g) ⟨c, fun k => ?_, f.stop.trans r.stop, f.cgb.trans r.cgb,
      f.armed.trans r.armed⟩ h.1, copy_of_cpu c (h.2 hc)⟩
    rw [f.pause.trans r.pause]
    exact k
  · exact window_both g h.1 (h.2 hc)

theorem service_both (g : Gb P A) (s : StopOk g)
    (c : ¬(g.cpu.phase = .exec ∧ g.cpu.opcode = 0x10)) (hc : g.hdma.copying = false) :
    Both (Clock.m_cycle_hdma g) := by
  unfold Clock.m_cycle_hdma
  rw [hc, if_neg Bool.false_ne_true]
  dsimp only
  have f : Fz g (Dma.«begin» (Clock.count_fetch g)) := (count_fetch_fz g).trans (begin_fz _)
  have f2 := f.trans (service_fetch_fz _)
  generalize Clock.service_fetch (Dma.«begin» (Clock.count_fetch g)) = r at f2 ⊢
  obtain ⟨y, d⟩ := r
  dsimp only at f2 ⊢
  have f3 : Weak g (Gb.Hdma.start y d) :=
    f2.weak.trans (show Weak y (Gb.Hdma.start y d) from (start_fz y d).weak)
  exact window_both _ (stop_weak f3 s) (by rw [f3.1]; exact c)

theorem serves_no_stop (g : Gb P A) (h : Clock.serves g = true) :
    ¬(g.cpu.phase = .exec ∧ g.cpu.opcode = 0x10) := by
  intro ⟨p, o⟩
  have a : Cpu.at_fetch g.cpu = false := by unfold Cpu.at_fetch; rw [p]; rfl
  have b : Clock.halt_prefetch g = false := by
    unfold Clock.halt_prefetch Clock.halt_checking
    rw [p, o]
    rfl
  have c : (g.cpu.phase == Cpu.Phase.stopped) = false := by rw [p]; rfl
  unfold Clock.serves at h
  rw [a, b, c] at h
  simp at h

/-- The DMG's early wake clocks a halted CPU only, which does not stop. -/
theorem early_stop (g : Gb P A) (s : StopOk g) : StopOk (Clock.dmg_early_wake g) := by
  have k : (Clock.dmg_early_wake g).switch_pause = g.switch_pause ∧
      (Clock.dmg_early_wake g).stop_mode = g.stop_mode ∧
      (Clock.dmg_early_wake g).cgb_mode = g.cgb_mode ∧
      (Clock.dmg_early_wake g).speed_armed = g.speed_armed ∧
      ((Clock.dmg_early_wake g).cpu = g.cpu ∨ (Clock.dmg_early_wake g).cpu.phase ≠ .stopped) := by
    unfold Clock.dmg_early_wake
    split
    · exact ⟨rfl, rfl, rfl, rfl, .inl rfl⟩
    rename_i hh
    have p : g.cpu.phase = .halted := by
      revert hh
      cases g.cpu.phase <;> first | exact fun _ => rfl | exact fun h => absurd rfl h
    have n : ∀ (d : UInt8) (i : Cpu.Irq), (Cpu.clock g.cpu d i).phase ≠ .stopped := fun d i e => by
      unfold Cpu.clock at e
      rw [p] at e
      change (Cpu.halted_done g.cpu i).phase = .stopped at e
      unfold Cpu.halted_done at e
      split at e
      · cases e
      · rw [p] at e; cases e
    dsimp only
    generalize (if (g.halt_cycles == 0xFFFFFFFF) = true then g.halt_cycles else g.halt_cycles + 1) = c
    by_cases a : (g.config.is_cgb || decide (c < 2) || g.ie &&& g.iflag &&& 0x1F == 0) = true
    · rw [if_pos a]; exact ⟨rfl, rfl, rfl, rfl, .inl rfl⟩
    rw [if_neg a]
    by_cases b : (decide (DmaPpu.cc g.ppu - g.irq_time ≥ 2) && decide (DmaPpu.cc g.ppu - g.irq_time < 4)) = true
    · rw [if_pos b]; exact ⟨rfl, rfl, rfl, rfl, .inr (n _ _)⟩
    · rw [if_neg b]; exact ⟨rfl, rfl, rfl, rfl, .inl rfl⟩
  obtain ⟨k1, k2, k3, k4, k5⟩ := k
  intro e
  rcases k5 with c | c
  · rw [c] at e
    rw [k1, k2, k3, k4]
    exact s e
  · exact absurd e c

theorem m_cycle_both (g : Gb P A) (out : Gb.Output) (h : Both g) : Both (Clock.m_cycle g out).1 := by
  have p := prologue_both g h
  unfold Clock.m_cycle Clock.m_cycle_body
  dsimp only
  generalize Clock.prologue g = x at p ⊢
  cases hc : x.hdma.copying
  case true =>
    rw [if_pos rfl]
    dsimp only
    rw [if_neg Bool.false_ne_true]
    apply tail_both
    unfold Clock.m_cycle_hdma
    rw [if_pos hc]
    exact hdma_cycle_both x p hc
  rw [if_neg Bool.false_ne_true]
  split
  · dsimp only
    rw [if_pos rfl]
    apply tail_both
    exact both_keep (run_t_fz _ _) (both_keep (stall_step_fz x) p)
  have wc : (Clock.dmg_early_wake x).hdma.copying = false := by
    have d : CpB x (Clock.dmg_early_wake x) := by unfold Clock.dmg_early_wake; dsimp only; cstill
    exact Eq.trans d hc
  have ws := early_stop x p.1
  generalize Clock.dmg_early_wake x = w at wc ws ⊢
  cases hs : Clock.serves w
  case true =>
    rw [if_pos rfl]
    dsimp only
    rw [if_neg Bool.false_ne_true]
    exact tail_both _ (service_both w ws (serves_no_stop w hs) wc)
  rw [if_neg Bool.false_ne_true]
  have st : StopOk (Clock.cpu_access w out).1 := after_clock_stop _
  have cp : (Clock.cpu_access w out).1.hdma.copying = false := Eq.trans (c_cpu_access w out) wc
  generalize Clock.cpu_access w out = q at st cp ⊢
  obtain ⟨y, o⟩ := q
  dsimp only at st cp ⊢
  rw [if_pos rfl]
  apply tail_both
  exact ⟨stop_weak (run_t_fz _ _).weak st, fun e => (nomatch (Eq.trans (c_run _ y) cp).symm.trans e)⟩

/-! ## Power and `Machine.cycle` -/

private theorem boot_phase (g : Gb P A) : (post_boot g).cpu.phase = .fetch := by
  have s : ∀ (x : Gb P A) (b : Bool) (c : BootChoice), (boot_start x b c).cpu.phase = .fetch :=
    fun x b c => by
      unfold boot_start cpu_with_regs post_boot_regs
      dsimp only
      repeat' split
      all_goals rfl
  have cl : ∀ x : Gb P A, (boot_clear x).cpu = x.cpu := fun x => by unfold boot_clear; rfl
  have m : ∀ (x : Gb P A) (b : Bool) (t : UInt8), (boot_memory x b t).cpu = x.cpu :=
    fun x b t => by unfold boot_memory; rfl
  have p : ∀ (x : Gb P A) (c : BootChoice) (d : Bool), (boot_ppu x c d).cpu = x.cpu :=
    fun x c d => by unfold boot_ppu; dsimp only; repeat' split
                    all_goals rfl
  have f : ∀ (x : Gb P A) (b : Bool) (c : BootChoice), (boot_finish x b c).cpu = x.cpu :=
    fun x b c => by unfold boot_finish; dsimp only; repeat' split
                    all_goals rfl
  unfold post_boot
  dsimp only
  rw [f, p, m]
  split
  · rw [cl]; exact s _ _ _
  · exact s _ _ _

theorem fresh_both (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn)
    (counters : Counters) : Both (fresh cart boot init config counters : Gb P A) := by
  apply both_of_phase
  unfold fresh
  dsimp only
  split
  · exact boot_phase _
  · rw [(Reach.apply_io_keeps _ _).2.2.2]; rfl

theorem off_both (g : Gb P A) (h : Both g) : Both (Gb.off_cycle g) := by
  have e : Fz g (Gb.off_cycle g) := by
    unfold Gb.off_cycle
    rw [Gb.off_ticks_others 8 g]
    dsimp only
    split <;> constructor <;> rfl
  exact both_keep e h

theorem cycle_both (g : Gb P A) (i : Input) (h : Both g) : Both (Machine.cycle g i).1 := by
  let y : Gb P A := { g with joypad := { g.joypad with buttons := i.buttons } }
  have hy : Both y := h
  have e : (Machine.cycle g i).1 =
      (if (settle y i.power).2 then Clock.m_cycle (settle y i.power).1 {}
        else (Gb.off_cycle (settle y i.power).1, {})).1 := by
    unfold Machine.cycle Ratboy.Gb.cycle
    rfl
  have s : Both (settle y i.power).1 := by
    unfold settle
    split
    · split
      · exact hy
      · exact both_keep (g := y) (by constructor <;> rfl) hy
    split
    · exact hy
    · show Both (power_up y)
      have f := fresh_both (P := P) (A := A) y.cart.power_cycle y.boot y.init y.config
        { y.counters with resets := y.counters.resets + 1 }
      unfold power_up
      dsimp only
      exact both_keep (by constructor <;> rfl) f
  rw [e]
  split
  · exact m_cycle_both _ _ s
  · exact off_both _ s

theorem stp_cycle (g : Gb P A) (i : Input) (s : StopOk g) (c : CopyOk g) :
    StopOk (Machine.cycle g i).1 := (cycle_both g i ⟨s, c⟩).1

theorem cpy_cycle (g : Gb P A) (i : Input) (s : StopOk g) (c : CopyOk g) :
    CopyOk (Machine.cycle g i).1 := (cycle_both g i ⟨s, c⟩).2

theorem stp_power_on (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn) :
    StopOk (Machine.power_on cart boot init config : Gb P A) :=
  (fresh_both cart (prepare_boot boot config) init config {}).1

theorem cpy_power_on (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn) :
    CopyOk (Machine.power_on cart boot init config : Gb P A) :=
  (fresh_both cart (prepare_boot boot config) init config {}).2

#print axioms cycle_both
#print axioms stp_power_on

end Ratboy.Machine.ReachRun
