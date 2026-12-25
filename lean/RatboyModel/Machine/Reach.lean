/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.ReachFetch
import RatboyModel.Machine.LinkPowerUp
import RatboyModel.Machine.ReachCpu
import RatboyModel.Machine.ReachStep
/-! Facts about reachable consoles that do not depend on the chips: true at power-on, kept by
`Machine.cycle`.

* a halted CPU has idle pins and no pending IDU address;
* no interrupt acknowledgement is left between M-cycles;
* an OAM DMA from the ROM area has a source page below $80;
* a running serial transfer has time left (`SerialBound`, `cycle_bounded`). -/

namespace Ratboy.Machine.Reach

open Ratboy.Gb Ratboy.Cpu Ratboy.Machine.Link

variable {P A : Type} [MachinePpu P] [MachineApu A]

/-- The invariant of the CPU and the OAM DMA registers. -/
structure Inv (g : Gb P A) : Prop where
  halted : HaltOk g.cpu
  ack : g.cpu.irq_ack = none
  rom : g.dma.src = .Rom → g.dma.reg < 0x80
  /-- A dispatch is at step 1 to 4; HALT's check cycle shows no write (`ReachStep`). -/
  step : StepOk g.cpu
  /-- At a fetch the pins read PC, the step is 0 and the IDU address is PC (`ReachFetch`). -/
  fetch : FetchOk g.cpu

private theorem fetch_step (c : Cpu.Cpu) (p : c.phase = .fetch) : StepOk c :=
  { int := fun k => (by rw [p] at k; cases k), wr := fun k => (by rw [p] at k; cases k),
    st := fun k => (by rw [p] at k; rcases k with k | k; cases k; cases k.1) }

/-- `g'` has the CPU and the DMA registers of `g`. -/
def Same (g g' : Gb P A) : Prop := g'.cpu = g.cpu ∧ g'.dma = g.dma

/-- The invariant goes from `g` to `g'`. -/
def Keeps (g g' : Gb P A) : Prop := Inv g → Inv g'

theorem Same.refl (g : Gb P A) : Same g g := ⟨rfl, rfl⟩
theorem Same.trans {a b c : Gb P A} (x : Same a b) (y : Same b c) : Same a c :=
  ⟨y.1.trans x.1, y.2.trans x.2⟩
theorem Same.keeps {a b : Gb P A} (x : Same a b) : Keeps a b := fun i =>
  ⟨x.1 ▸ i.halted, x.1 ▸ i.ack, x.2 ▸ i.rom, x.1 ▸ i.step, x.1 ▸ i.fetch⟩
theorem Keeps.refl (g : Gb P A) : Keeps g g := fun i => i
theorem Keeps.trans {a b c : Gb P A} (x : Keeps a b) (y : Keeps b c) : Keeps a c := fun i => y (x i)

/-- Every branch leaves the CPU and the DMA registers alone. -/
macro "same" : tactic =>
  `(tactic| (all_goals ((repeat' split) <;> exact ⟨rfl, rfl⟩)))

theorem take_irqs_same (g : Gb P A) : Same g (Clock.take_ppu_irqs g) := by
  unfold Clock.take_ppu_irqs; dsimp only; same

theorem tick_same (g : Gb P A) : Same g (Clock.tick g) := by
  have d : ∀ h : Gb P A, Same h (Clock.dot h) := fun h => by
    unfold Clock.dot
    dsimp only
    have t : Same h (Clock.take_ppu_irqs { h with ppu := DmaPpu.dot h.ppu }) :=
      Same.trans (b := { h with ppu := DmaPpu.dot h.ppu }) ⟨rfl, rfl⟩ (take_irqs_same _)
    have c : ∀ k : Gb P A, Same k (Clock.count_frame k) := fun k => by
      unfold Clock.count_frame Clock.blit Clock.paint_blank
      dsimp only
      same
    generalize Clock.take_ppu_irqs { h with ppu := DmaPpu.dot h.ppu } = k at t ⊢
    have u : Same h (if DmaPpu.vblank_started k.ppu then Clock.count_frame k else k) := by
      split
      · exact t.trans (c k)
      · exact t
    generalize (if DmaPpu.vblank_started k.ppu then Clock.count_frame k else k) = m at u ⊢
    split
    · exact u
    · exact u.trans ⟨rfl, rfl⟩
  let x : Gb P A := { g with tick_phase := g.tick_phase + 1,
                             counters := { g.counters with ticks := g.counters.ticks + 1 } }
  let y := if x.tick_phase &&& 1 == 0 then Clock.dot x else x
  have e : Clock.tick g = (if y.tick_phase == 0 then { y with cart := y.cart.tick } else y) := rfl
  have a : Same g x := ⟨rfl, rfl⟩
  have b : Same x y := by
    show Same x (if x.tick_phase &&& 1 == 0 then Clock.dot x else x)
    split
    · exact d _
    · exact Same.refl _
  rw [e]
  split
  · exact a.trans (b.trans ⟨rfl, rfl⟩)
  · exact a.trans b

theorem ticks_same (n : Nat) (g : Gb P A) : Same g (Clock.ticks_n n g) := by
  induction n generalizing g with
  | zero => exact Same.refl _
  | succ n ih => exact (tick_same g).trans (ih _)

theorem counter_same (g : Gb P A) : Same g (Clock.counter_t g) := by
  unfold Clock.counter_t Clock.apply_edges; dsimp only; same

theorem run_same (n : Nat) (g : Gb P A) : Same g (Clock.run_t n g) := by
  induction n generalizing g with
  | zero => exact Same.refl _
  | succ n ih =>
    have t : Same g (Clock.t_cycle g) := by
      unfold Clock.t_cycle
      dsimp only
      exact (counter_same g).trans (ticks_same _ _)
    exact t.trans (ih _)

theorem read_plain_same (g : Gb P A) (a : UInt16) : Same g (read_plain g a).1 := by
  unfold read_plain; dsimp only; same

theorem cpu_read_same (g : Gb P A) (a : UInt16) : Same g (cpu_read (Gb.Hdma.hooks) g a).1 := by
  have c : Same g (Dma.conflict_read g a).1 := by
    unfold Dma.conflict_read Dma.set_oam_at; dsimp only; same
  have u : cpu_read (Gb.Hdma.hooks) g a =
      (if (g.dma.busy && decide (a ≥ 0xFE00) && decide (a < 0xFF00)) then (g, 0xFF)
      else if (g.dma.busy && Dma.in_conflict_area g.dma.src g.config.is_cgb a) then
        Dma.conflict_read g a else read_plain g a) := rfl
  rw [u]
  split
  · exact Same.refl _
  split
  · exact c
  · exact read_plain_same g a

theorem poll_same (g : Gb P A) : Same g (Gb.Hdma.poll g) := by
  unfold Gb.Hdma.poll Gb.Hdma.take_request; dsimp only; same

theorem track_halt_same (g : Gb P A) : Same g (Gb.Hdma.track_halt g) := by
  have x : ∀ h : Gb P A, Same h (Gb.Hdma.halt_exit h) := fun h => by
    unfold Gb.Hdma.halt_exit Gb.Hdma.hdma_period; dsimp only; same
  have p := poll_same g
  unfold Gb.Hdma.track_halt
  dsimp only
  generalize Gb.Hdma.poll g = q at p ⊢
  split
  · exact p.trans ⟨rfl, rfl⟩
  · split
    · exact p.trans ((x q).trans ⟨rfl, rfl⟩)
    · exact p.trans ⟨rfl, rfl⟩

theorem halt_check_same (g : Gb P A) : Same g (Gb.Hdma.halt_check g) := by
  unfold Gb.Hdma.halt_check Gb.Hdma.enabled_in_period Gb.Hdma.hdma_period; dsimp only; same

theorem hdma_write_same (g : Gb P A) (a : UInt16) (v : UInt8) : Same g (Gb.Hdma.write g a v) := by
  unfold Gb.Hdma.write Gb.Hdma.write5 Gb.Hdma.write5_stop Gb.Hdma.write5_new
  dsimp only
  repeat' split
  all_goals first
    | exact ⟨rfl, rfl⟩
    | exact Same.trans (b := { g with hdma := _, ppu := _ }) ⟨rfl, rfl⟩ (poll_same _)

theorem lcd_on_same (g : Gb P A) : Same g (Gb.Hdma.lcd_turned_on g) := by
  unfold Gb.Hdma.lcd_turned_on
  dsimp only
  split
  · exact Same.trans (b := { g with hdma := { g.hdma with off_active := false }, ppu := DmaPpu.enable_hdma g.ppu })
      ⟨rfl, rfl⟩ (poll_same _)
  · exact Same.refl _

theorem finish_same (g : Gb P A) : Same g (Gb.Hdma.finish g) := by
  unfold Gb.Hdma.finish Gb.Hdma.switch_off Gb.Hdma.take_request; dsimp only; same

theorem write_if_same (g : Gb P A) (v : UInt8) : Same g (write_if (Gb.Hdma.hooks) g v) := by
  have s : ∀ (h : Gb P A) (x : UInt32), Same h (write_if_serial h x) := fun h x => by
    unfold write_if_serial; dsimp only; same
  have t : ∀ (h : Gb P A) (x : UInt32), Same h (write_if_timer h x) := fun h x => by
    unfold write_if_timer; dsimp only; same
  show Same g { Clock.take_ppu_irqs _ with ppu_irq_hold := 0, iflag := v &&& 0x1F }
  refine Same.trans (b := Clock.take_ppu_irqs _) ?_ ⟨rfl, rfl⟩
  refine Same.trans ?_ (take_irqs_same _)
  exact (s g _).trans ((t _ _).trans ⟨rfl, rfl⟩)

/-! ## The writes that touch the CPU or the DMA -/

theorem joypad_keeps (g : Gb P A) : Keeps g (joypad_update g) := fun i =>
  { halted := i.halted, fetch := i.fetch, step := { int := i.step.int, wr := i.step.wr, st := i.step.st }, ack := i.ack, rom := i.rom }

theorem joypad_write_keeps (g : Gb P A) (v : UInt8) : Keeps g (joypad_write g v) :=
  Keeps.trans (b := { g with joypad := { g.joypad with select := v &&& 0x30 } })
    (Same.keeps ⟨rfl, rfl⟩) (joypad_keeps _)

private theorem rom_source (v : UInt8) (cgb : Bool) (h : Dma.source_of v cgb = .Rom) : v < 0x80 := by
  unfold Dma.source_of at h
  split at h
  · split at h
    · assumption
    · exact DmaSrc.noConfusion h
  · split at h
    · split at h <;> exact DmaSrc.noConfusion h
    · exact DmaSrc.noConfusion h

theorem dma_write_keeps (g : Gb P A) (v : UInt8) : Keeps g (Dma.write g v) := fun i =>
  { halted := i.halted, fetch := i.fetch, step := { int := i.step.int, wr := i.step.wr, st := i.step.st }, ack := i.ack, rom := fun h => rom_source v _ h }

theorem write_io_keeps (g : Gb P A) (a : UInt16) (v : UInt8) (out : Gb.Output) :
    Keeps g (write_io (Gb.Hdma.hooks) g a v out).1 := by
  unfold write_io
  split
  · unfold write_io_low
    dsimp only
    split
    · exact joypad_write_keeps g v
    · exact Same.keeps ⟨rfl, rfl⟩
    · exact Same.keeps ⟨rfl, rfl⟩
    · exact Same.keeps ⟨rfl, rfl⟩
    · exact Same.keeps ⟨rfl, rfl⟩
    · exact Same.keeps ⟨rfl, rfl⟩
    · exact Same.keeps ⟨rfl, rfl⟩
    · exact (write_if_same g v).keeps
  · unfold write_io_high
    dsimp only
    split
    · exact dma_write_keeps g v
    all_goals (repeat' split)
    all_goals first
      | exact Same.keeps ⟨rfl, rfl⟩
      | exact (hdma_write_same g _ v).keeps
      | (unfold write_ff50; (repeat' split) <;> exact Same.keeps ⟨rfl, rfl⟩)

theorem write_plain_keeps (g : Gb P A) (a : UInt16) (v : UInt8) (out : Gb.Output) :
    Keeps g (write_plain (Gb.Hdma.hooks) g a v out).1 := by
  have u : Same g (write_unusable g a v) := by
    unfold write_unusable; dsimp only; same
  unfold write_plain
  dsimp only
  by_cases c1 : a < 0x8000
  · rw [if_pos c1]; exact Same.keeps ⟨rfl, rfl⟩
  rw [if_neg c1]
  by_cases c2 : a < 0xA000
  · rw [if_pos c2]; exact Same.keeps ⟨rfl, rfl⟩
  rw [if_neg c2]
  by_cases c3 : a < 0xC000
  · rw [if_pos c3]; exact Same.keeps ⟨rfl, rfl⟩
  rw [if_neg c3]
  by_cases c4 : a < 0xFE00
  · rw [if_pos c4]; exact Same.keeps ⟨rfl, rfl⟩
  rw [if_neg c4]
  by_cases c5 : a < 0xFEA0
  · rw [if_pos c5]; exact Same.keeps ⟨rfl, rfl⟩
  rw [if_neg c5]
  by_cases c6 : a < 0xFF00
  · rw [if_pos c6]; exact u.keeps
  rw [if_neg c6]
  split
  · exact Same.keeps ⟨rfl, rfl⟩
  split
  · exact Same.keeps ⟨rfl, rfl⟩
  split
  · exact Same.keeps ⟨rfl, rfl⟩
  split
  · show Keeps g (if a == 0xFF40 then Gb.Hdma.lcd_turned_on { g with ppu := PpuPort.write g.ppu a v }
      else { g with ppu := PpuPort.write g.ppu a v })
    split
    · refine Keeps.trans (b := { g with ppu := PpuPort.write g.ppu a v }) (Same.keeps ⟨rfl, rfl⟩) ?_
      exact (lcd_on_same _).keeps
    · exact Same.keeps ⟨rfl, rfl⟩
  · exact write_io_keeps g a v out

theorem cpu_write_keeps (g : Gb P A) (a : UInt16) (v : UInt8) (out : Gb.Output) :
    Keeps g (cpu_write (Gb.Hdma.hooks) g a v out).1 := by
  have c : Same g (Dma.conflict_write g a v) := by
    unfold Dma.conflict_write Dma.set_oam_at; dsimp only; same
  have u : cpu_write (Gb.Hdma.hooks) g a v out =
      (if (g.dma.busy && decide (a ≥ 0xFE00) && decide (a < 0xFF00)) then (g, out)
      else if (g.dma.busy && Dma.in_conflict_area g.dma.src g.config.is_cgb a) then
        (Dma.conflict_write g a v, out) else write_plain (Gb.Hdma.hooks) g a v out) := rfl
  rw [u]
  split
  · exact Keeps.refl _
  split
  · exact c.keeps
  · exact write_plain_keeps g a v out

/-! ## The OAM DMA's steps -/

theorem finish_dma_keeps (g : Gb P A) : Keeps g (Dma.finish_dma g) := fun i => by
  unfold Dma.finish_dma
  dsimp only
  split
  · exact { halted := i.halted, fetch := i.fetch, step := { int := i.step.int, wr := i.step.wr, st := i.step.st }, ack := i.ack, rom := fun h => DmaSrc.noConfusion h }
  · exact { halted := i.halted, fetch := i.fetch, step := { int := i.step.int, wr := i.step.wr, st := i.step.st }, ack := i.ack, rom := i.rom }

theorem advance_keeps (g : Gb P A) : Keeps g (Dma.advance g) := fun i => by
  unfold Dma.advance
  dsimp only
  split
  · exact { halted := i.halted, fetch := i.fetch, step := { int := i.step.int, wr := i.step.wr, st := i.step.st }, ack := i.ack, rom := i.rom }
  · exact { halted := i.halted, fetch := i.fetch, step := { int := i.step.int, wr := i.step.wr, st := i.step.st }, ack := i.ack, rom := i.rom }

theorem step_keeps (g : Gb P A) : Keeps g (Dma.step g) := by
  unfold Dma.step
  dsimp only
  refine Keeps.trans (advance_keeps g) ?_
  generalize Dma.advance g = h
  split
  · exact Same.keeps ⟨rfl, rfl⟩
  split
  · exact finish_dma_keeps h
  · exact Keeps.refl _

theorem begin_keeps (g : Gb P A) : Keeps g (Dma.«begin» g) := by
  have k : Keeps g { g with dma := { g.dma with halted_before := held g } } := fun i =>
    { halted := i.halted, fetch := i.fetch, step := { int := i.step.int, wr := i.step.wr, st := i.step.st }, ack := i.ack, rom := i.rom }
  unfold Dma.«begin»
  dsimp only
  split
  · exact k
  · exact k.trans (step_keeps _)

theorem during_hdma_keeps (g : Gb P A) (src : UInt16) (v : UInt8) :
    Keeps g (Dma.step_during_hdma g src v) := by
  have w : ∀ h : Gb P A, Same h (Dma.hdma_oam_write h src v) := fun h => by
    unfold Dma.hdma_oam_write; dsimp only; same
  unfold Dma.step_during_hdma
  dsimp only
  split
  · exact Keeps.refl _
  refine Keeps.trans (advance_keeps g) ?_
  generalize Dma.advance g = h
  split
  · exact (w h).keeps
  split
  · exact finish_dma_keeps h
  · exact Keeps.refl _

/-! ## HDMA's copy, the speed switch -/

theorem copy_byte_keeps (g : Gb P A) (b : Bool) : Keeps g (Gb.Hdma.copy_byte g b) := by
  let g1 : Gb P A := { g with hdma := { g.hdma with src := g.hdma.src + 1 } }
  have k : Keeps g (if b then Dma.step_during_hdma g1 g.hdma.src
      (Gb.Hdma.read_source g g.hdma.src) else g1) := by
    have k1 : Keeps g g1 := Same.keeps ⟨rfl, rfl⟩
    split
    · exact k1.trans (during_hdma_keeps _ _ _)
    · exact k1
  exact k.trans (Same.keeps ⟨rfl, rfl⟩)

theorem copy_keeps (g : Gb P A) : Keeps g (Gb.Hdma.copy_cycle g).1 := by
  have c : ∀ (h : Gb P A) (b : Bool), Keeps h (Gb.Hdma.copy_if h b) := fun h b => by
    unfold Gb.Hdma.copy_if
    split
    · exact copy_byte_keeps h b
    · exact Keeps.refl _
  show Keeps g (Gb.Hdma.copy_window g)
  unfold Gb.Hdma.copy_window
  split
  · exact (run_same _ g).keeps.trans (c _ _)
  · dsimp only
    exact (run_same _ g).keeps.trans ((c _ _).trans ((run_same _ _).keeps.trans (c _ _)))

theorem reset_counter_same (g : Gb P A) (s : Bool) : Same g (Gb.Speed.reset_counter g s) := by
  unfold Gb.Speed.reset_counter; dsimp only; same

/-- Moving PC and leaving STOP do not halt and leave no acknowledgement. -/
private theorem with_cpu (g : Gb P A) (c : Cpu.Cpu) (h : HaltOk g.cpu → HaltOk c)
    (a : c.irq_ack = g.cpu.irq_ack) (s : StepOk g.cpu → StepOk c)
    (f : FetchOk g.cpu → FetchOk c) : Keeps g { g with cpu := c } := fun i =>
  { halted := h i.halted, fetch := f i.fetch, step := s i.step, ack := a.trans i.ack, rom := i.rom }

private theorem leave_ok (c : Cpu.Cpu) (h : HaltOk c) : HaltOk (Cpu.leave_stop c) := by
  unfold Cpu.leave_stop
  split
  · exact ok_finish c
  · exact h

private theorem leave_step (c : Cpu.Cpu) (h : StepOk c) : StepOk (Cpu.leave_stop c) := by
  unfold Cpu.leave_stop
  split
  · exact { int := fun k => Phase.noConfusion k, wr := fun k => Phase.noConfusion k,
            st := fun _ _ _ e => Cpu.Access.noConfusion e }
  · exact h

private theorem leave_fetch (c : Cpu.Cpu) (h : FetchOk c) : FetchOk (Cpu.leave_stop c) := by
  unfold Cpu.leave_stop
  split
  · exact fok_finish c
  · exact h

private theorem leave_ack (c : Cpu.Cpu) : (Cpu.leave_stop c).irq_ack = c.irq_ack := by
  unfold Cpu.leave_stop; split <;> rfl

theorem keep_prefetch_keeps (g : Gb P A) (np : g.cpu.phase ≠ .fetch) :
    Keeps g (Gb.Hdma.keep_prefetch g) := by
  unfold Gb.Hdma.keep_prefetch
  dsimp only
  refine Keeps.trans (b := { g with cpu := { g.cpu with pc := g.cpu.pc - 1 } })
    (with_cpu g _ (fun h => h) rfl (fun h => { int := h.int, wr := h.wr, st := h.st })
      (fun _ => fok_of_phase np)) ?_
  exact Keeps.trans (read_plain_same _ _).keeps (Same.keeps ⟨rfl, rfl⟩)

theorem speed_switch_keeps (g : Gb P A) (np : g.cpu.phase ≠ .fetch) :
    Keeps g (Gb.Hdma.speed_switch g) := by
  have e : ∀ h : Gb P A, Same h (Gb.Hdma.enabled_in_period h).1 := fun h => by
    unfold Gb.Hdma.enabled_in_period Gb.Hdma.hdma_period; same
  have p : Same g (Gb.Hdma.enabled_in_period (Gb.Hdma.poll g)).1 :=
    (poll_same g).trans (e _)
  have mid : ∀ (k : Gb P A) (b : Bool), Same g k →
      Keeps g (if b then Gb.Hdma.keep_prefetch k else k) := fun k b h => by
    split
    · exact h.keeps.trans (keep_prefetch_keeps k (h.1 ▸ np))
    · exact h.keeps
  have fin : ∀ (k : Gb P A) (c : Bool) (x : Ratboy.Gb.Hdma), Keeps g k →
      Keeps g (if c then { k with hdma := x } else k) := fun k c x h => by
    split
    · exact h.trans (Same.keeps ⟨rfl, rfl⟩)
    · exact h
  unfold Gb.Hdma.speed_switch
  exact fin _ _ _ (mid _ _ (p.trans ⟨rfl, rfl⟩))

theorem after_clock_keeps (g : Gb P A) : Keeps g (Gb.Speed.after_clock g) := by
  have sw : ∀ h : Gb P A, Same h (Gb.Speed.switch_counter h) := fun h => by
    unfold Gb.Speed.switch_counter
    split
    · exact ⟨rfl, rfl⟩
    · exact reset_counter_same h true
  unfold Gb.Speed.after_clock
  split
  case isFalse st =>
    have np : (Gb.Speed.switch_counter g).cpu.phase ≠ .fetch := by
      intro k
      rw [(sw g).1] at k
      rw [k] at st
      exact st rfl
    split
    · unfold Gb.Speed.after_paused
      dsimp only
      split
      · exact fun i => { halted := leave_ok _ i.halted, fetch := leave_fetch _ i.fetch, step := leave_step _ i.step, ack := (leave_ack _).trans i.ack, rom := i.rom }
      · exact Same.keeps ⟨rfl, rfl⟩
    split
    · exact Keeps.refl _
    split
    · unfold Gb.Speed.switch_speed
      dsimp only
      exact (sw g).keeps.trans ((speed_switch_keeps _ np).trans (Same.keeps ⟨rfl, rfl⟩))
    · unfold Gb.Speed.enter_stop_mode
      exact (reset_counter_same g false).keeps.trans (Same.keeps ⟨rfl, rfl⟩)
  · unfold Gb.Speed.after_running
    split
    · dsimp only
      split
      · refine Keeps.trans (b := { g with switch_pause := g.switch_pause - 1, counter_reset_due := false })
          (Same.keeps ⟨rfl, rfl⟩) ?_
        exact (reset_counter_same _ true).keeps
      · exact Same.keeps ⟨rfl, rfl⟩
    · exact Same.keeps ⟨rfl, rfl⟩

/-! ## The CPU's completion and the M-cycle -/

theorem ack_irq_same (g : Gb P A) (m : UInt8) : Same g (Clock.ack_irq g m) := by
  have s : ∀ (h : Gb P A) (c : UInt32), Same h (Clock.ack_serial h c) := fun h c => by
    unfold Clock.ack_serial; dsimp only; same
  have t : ∀ (h : Gb P A) (c : UInt32), Same h (Clock.ack_timer h c) := fun h c => by
    unfold Clock.ack_timer; dsimp only; same
  have e : ∀ k : Gb P A, Same k (if k.ppu_irq_hold != 0
      then { k with iflag := k.iflag ||| k.ppu_irq_hold, ppu_irq_hold := 0 } else k) := fun k => by
    split <;> exact ⟨rfl, rfl⟩
  have u : ∀ (h k : Gb P A) (p : P), Same h k →
      Same h (Clock.take_ppu_irqs { k with ppu := p }) := fun h k p x =>
    x.trans (Same.trans (b := { k with ppu := p }) ⟨rfl, rfl⟩ (take_irqs_same _))
  have v : ∀ h k : Gb P A, Same h k → Same h
      { (if k.ppu_irq_hold != 0 then { k with iflag := k.iflag ||| k.ppu_irq_hold, ppu_irq_hold := 0 }
          else k) with
        iflag := (if k.ppu_irq_hold != 0
          then { k with iflag := k.iflag ||| k.ppu_irq_hold, ppu_irq_hold := 0 } else k).iflag &&& ~~~m } :=
    fun h k x => (x.trans (e k)).trans ⟨rfl, rfl⟩
  unfold Clock.ack_irq
  exact v _ _ (u _ _ _ ((s _ _).trans (t _ _)))

theorem complete_keeps (g : Gb P A) (data : UInt8) : Keeps g (Clock.complete_cpu g data) := by
  intro i
  -- the clock keeps a halted CPU's pins idle; the acknowledgement it may leave is taken at once
  have irq : (Clock.cpu_irq g).1.cpu = g.cpu ∧ (Clock.cpu_irq g).1.dma = g.dma := by
    unfold Clock.cpu_irq
    dsimp only
    split
    · have k := halt_check_same ({ g with hdma := { g.hdma with no_irq := false } } : Gb P A)
      exact ⟨k.1, k.2⟩
    · exact ⟨rfl, rfl⟩
  have c : HaltOk (Clock.clock_cpu g data).cpu ∧ (Clock.clock_cpu g data).dma = g.dma := by
    unfold Clock.clock_cpu
    dsimp only
    generalize hq : Clock.cpu_irq g = q at irq ⊢
    obtain ⟨h, l⟩ := q
    dsimp only at irq ⊢
    have ok : HaltOk (Cpu.clock h.cpu data l) := clock_ok _ _ _ (irq.1 ▸ i.halted)
    unfold Clock.halt_prefetched
    split
    · exact ⟨ok, irq.2⟩
    · exact ⟨ok, irq.2⟩
  have st : StepOk (Clock.clock_cpu g data).cpu := by
    unfold Clock.clock_cpu
    dsimp only
    have irq : (Clock.cpu_irq g).1.cpu = g.cpu := by
      unfold Clock.cpu_irq
      dsimp only
      split
      · exact (halt_check_same ({ g with hdma := { g.hdma with no_irq := false } } : Gb P A)).1
      · rfl
    generalize Clock.cpu_irq g = q at irq ⊢
    obtain ⟨h, l⟩ := q
    dsimp only at irq ⊢
    have ok : StepOk (Cpu.clock h.cpu data l) := clock_step _ _ _ (irq ▸ i.step)
    unfold Clock.halt_prefetched
    split
    · exact { int := ok.int, wr := ok.wr, st := ok.st }
    · exact ok
  have ft0 : FetchOk (Clock.clock_cpu g data).cpu := by
    unfold Clock.clock_cpu
    dsimp only
    have irq : (Clock.cpu_irq g).1.cpu = g.cpu := by
      unfold Clock.cpu_irq
      dsimp only
      split
      · exact (halt_check_same ({ g with hdma := { g.hdma with no_irq := false } } : Gb P A)).1
      · rfl
    generalize Clock.cpu_irq g = q at irq ⊢
    obtain ⟨h, l⟩ := q
    dsimp only at irq ⊢
    have ok : FetchOk (Cpu.clock h.cpu data l) := clock_fok _ _ _ (irq ▸ i.fetch)
    unfold Clock.halt_prefetched
    split
    · exact ok
    · exact ok
  have a : Inv (Clock.acknowledge (Clock.clock_cpu g data)) := by
    unfold Clock.acknowledge Cpu.ack
    dsimp only
    generalize Clock.clock_cpu g data = h at c st ft0 ⊢
    have ft : FetchOk { h.cpu with irq_ack := none } := ft0
    have base : Inv ({ h with cpu := { h.cpu with irq_ack := none } } : Gb P A) :=
      { halted := c.1, fetch := ft, step := { int := st.int, wr := st.wr, st := st.st }, ack := rfl, rom := c.2.symm ▸ i.rom }
    split
    · exact (ack_irq_same _ _).keeps base
    · exact base
  exact after_clock_keeps _ a

theorem cpu_access_keeps (g : Gb P A) (out : Gb.Output) : Keeps g (Clock.cpu_access g out).1 := by
  let h := Dma.«begin» (Clock.count_fetch g)
  let pre := h.hdma.prefetched && Cpu.at_fetch h.cpu
  let h2 := if pre then Clock.take_prefetch h else h
  have a : Keeps g h2 := by
    have x : Keeps g h := by
      have c : Same g (Clock.count_fetch g) := by unfold Clock.count_fetch; same
      exact c.keeps.trans (begin_keeps _)
    show Keeps g (if pre then Clock.take_prefetch h else h)
    split
    · exact x.trans (Same.keeps ⟨rfl, rfl⟩)
    · exact x
  have y : Keeps h2 (Clock.access h2 (Cpu.pins g.cpu) pre out).1 := by
    unfold Clock.access
    cases Cpu.pins g.cpu with
    | read x =>
      dsimp only
      split
      · exact Keeps.refl _
      · exact (cpu_read_same _ _).keeps
    | write x v => exact cpu_write_keeps _ _ _ _
    | idle => exact Keeps.refl _
  have o : ∀ k : Gb P A, Same k (if k.config.model == .Dmg then Clock.oam_bug k (Cpu.pins g.cpu) else k) := by
    intro k
    unfold Clock.oam_bug Clock.oam_bug_access
    dsimp only
    same
  exact a.trans (y.trans ((o _).keeps.trans (complete_keeps _ _)))

theorem early_keeps (g : Gb P A) : Keeps g (Clock.dmg_early_wake g) := by
  intro i
  unfold Clock.dmg_early_wake
  split
  · exact { halted := i.halted, fetch := i.fetch, step := { int := i.step.int, wr := i.step.wr, st := i.step.st }, ack := i.ack, rom := i.rom }
  rename_i hp
  have ph : g.cpu.phase = .halted := by
    cases h : g.cpu.phase <;> first | rfl | (rw [h] at hp; exact absurd rfl hp)
  dsimp only
  repeat' split
  all_goals first
    | exact { halted := i.halted, fetch := i.fetch, step := { int := i.step.int, wr := i.step.wr, st := i.step.st }, ack := i.ack, rom := i.rom }
    | (refine { halted := clock_ok _ _ _ i.halted, fetch := clock_fok _ _ _ i.fetch, step := clock_step _ _ _ i.step, ack := ?_, rom := i.rom }
       show (Cpu.clock g.cpu 0xFF _).irq_ack = none
       unfold Cpu.clock
       rw [ph]
       unfold Cpu.halted_done
       dsimp only
       split
       · exact i.ack
       · exact i.ack)

theorem stop_wake_keeps (g : Gb P A) : Keeps g (Gb.Speed.stop_wake g) := by
  unfold Gb.Speed.stop_wake
  split
  · exact fun i => { halted := leave_ok _ i.halted, fetch := leave_fetch _ i.fetch, step := leave_step _ i.step, ack := (leave_ack _).trans i.ack, rom := i.rom }
  · exact Keeps.refl _

theorem prologue_keeps (g : Gb P A) : Keeps g (Clock.prologue g) := by
  unfold Clock.prologue
  dsimp only
  refine Keeps.trans (b := { g with counters := { g.counters with cycles := g.counters.cycles + 1 } })
    (Same.keeps ⟨rfl, rfl⟩) ?_
  exact (joypad_keeps _).trans ((stop_wake_keeps _).trans (track_halt_same _).keeps)

private theorem body_keeps (g : Gb P A) (out : Gb.Output) : Keeps g (Clock.m_cycle_body g out).1 := by
  have p : Keeps g (Clock.prologue g) := prologue_keeps g
  rw [body_unfold]
  generalize Clock.prologue g = h at p ⊢
  split
  · exact p
  split
  · exact Keeps.trans (b := h) p ((begin_keeps h).trans (Same.keeps ⟨rfl, rfl⟩))
  have w : Keeps g (Clock.dmg_early_wake h) := Keeps.trans (b := h) p (early_keeps h)
  generalize Clock.dmg_early_wake h = k at w ⊢
  split
  · exact w
  have c := cpu_access_keeps k out
  generalize Clock.cpu_access k out = q at c ⊢
  exact Keeps.trans (b := k) w c

private theorem bytes_done_keeps (g : Gb P A) : Keeps g (Clock.bytes_done g) := by
  have s : Same g (Clock.shorten_pause g) := by unfold Clock.shorten_pause; same
  unfold Clock.bytes_done
  dsimp only
  split
  · exact s.keeps.trans ((finish_same _).keeps.trans (Same.keeps ⟨rfl, rfl⟩))
  · exact s.keeps.trans (Same.keeps ⟨rfl, rfl⟩)

private theorem window_keeps (g : Gb P A) : Keeps g (Clock.window g) := by
  have c := copy_keeps g
  unfold Clock.window
  generalize Gb.Hdma.copy_cycle g = q at c ⊢
  obtain ⟨h, done⟩ := q
  dsimp only at c ⊢
  split
  · exact c.trans (bytes_done_keeps h)
  · exact c

private theorem hdma_cycle_keeps (g : Gb P A) : Keeps g (Clock.hdma_cycle g) := by
  unfold Clock.hdma_cycle
  split
  · unfold Clock.resume_cycle
    let h : Gb P A := { g with hdma := { g.hdma with resume := false, copying := false } }
    let h2 := if !h.hdma.no_irq then Dma.«begin» h else h
    have a : Keeps g h2 := by
      have s : Keeps g h := Same.keeps ⟨rfl, rfl⟩
      show Keeps g (if !h.hdma.no_irq then Dma.«begin» h else h)
      split
      · exact s.trans (begin_keeps h)
      · exact s
    show Keeps g (if h2.cpu.phase == .stopped then h2
      else Clock.run_t Clock.M_T (Clock.complete_cpu h2 h2.hdma.fetched))
    split
    · exact a
    · exact a.trans ((complete_keeps h2 _).trans (run_same _ _).keeps)
  split
  · exact (run_same _ g).keeps.trans ((finish_same _).keeps.trans (Same.keeps ⟨rfl, rfl⟩))
  · exact window_keeps g

private theorem m_cycle_hdma_keeps (g : Gb P A) : Keeps g (Clock.m_cycle_hdma g) := by
  unfold Clock.m_cycle_hdma
  split
  · exact hdma_cycle_keeps g
  · let h := Dma.«begin» (Clock.count_fetch g)
    have a : Keeps g h := by
      have c : Same g (Clock.count_fetch g) := by unfold Clock.count_fetch; same
      exact c.keeps.trans (begin_keeps _)
    have s : Keeps h (Clock.service_fetch h).1 := by
      unfold Clock.service_fetch
      split
      · exact Same.keeps ⟨rfl, rfl⟩
      · split
        · exact (cpu_read_same _ _).keeps
        · exact Keeps.refl _
    show Keeps g (Clock.window (Gb.Hdma.start (Clock.service_fetch h).1 (Clock.service_fetch h).2))
    generalize Clock.service_fetch h = q at s ⊢
    obtain ⟨k, d⟩ := q
    dsimp only at s ⊢
    have t : Same k (Gb.Hdma.start k d) := ⟨rfl, rfl⟩
    exact a.trans (s.trans (t.keeps.trans (window_keeps _)))

theorem m_cycle_keeps (g : Gb P A) (out : Gb.Output) : Keeps g (Clock.m_cycle g out).1 := by
  have b := body_keeps g out
  unfold Clock.m_cycle
  generalize Clock.m_cycle_body g out = q at b ⊢
  obtain ⟨h, o, ran⟩ := q
  dsimp only at b ⊢
  have t : ∀ k : Gb P A, Same k (Clock.m_cycle_tail k) := fun _ => ⟨rfl, rfl⟩
  cases ran
  · exact b.trans ((m_cycle_hdma_keeps h).trans (t _).keeps)
  · exact b.trans ((run_same _ h).keeps.trans (t _).keeps)

/-! ## Power -/

/-- What holds of a console the boot state leaves. -/
private theorem boot_dma (g : Gb P A) : (post_boot g).dma = g.dma := by
  have s : ∀ (h : Gb P A) (b : Bool) (c : BootChoice), (boot_start h b c).dma = h.dma :=
    fun h b c => by unfold boot_start; dsimp only; repeat' split
                    all_goals rfl
  have cl : ∀ h : Gb P A, (boot_clear h).dma = h.dma := fun h => by unfold boot_clear; dsimp only
  have m : ∀ (h : Gb P A) (b : Bool) (t : UInt8), (boot_memory h b t).dma = h.dma :=
    fun h b t => by unfold boot_memory; dsimp only; repeat' split
                    all_goals rfl
  have v : ∀ (h : Gb P A) (c : BootChoice) (b : Bool), (boot_ppu h c b).dma = h.dma :=
    fun h c b => by unfold boot_ppu; dsimp only; repeat' split
                    all_goals rfl
  have f : ∀ (h : Gb P A) (b : Bool) (c : BootChoice), (boot_finish h b c).dma = h.dma :=
    fun h b c => by unfold boot_finish; dsimp only; repeat' split
                    all_goals rfl
  unfold post_boot
  dsimp only
  rw [f, v, m]
  split
  · rw [cl, s]
  · rw [s]

private theorem boot_cpu (g : Gb P A) (h : HaltOk g.cpu ∧ g.cpu.irq_ack = none) :
    HaltOk (post_boot g).cpu ∧ (post_boot g).cpu.irq_ack = none ∧ StepOk (post_boot g).cpu ∧
      FetchOk (post_boot g).cpu := by
  have s : ∀ (x : Gb P A) (b : Bool) (c : BootChoice),
      (boot_start x b c).cpu.phase = .fetch ∧ (boot_start x b c).cpu.irq_ack = none ∧
        FetchOk (boot_start x b c).cpu := by
    intro x b c
    unfold boot_start
    exact ⟨rfl, rfl, fun _ => ⟨rfl, rfl, .inl rfl⟩⟩
  have cl : ∀ x : Gb P A, (boot_clear x).cpu = x.cpu := fun x => by unfold boot_clear; dsimp only
  have m : ∀ (x : Gb P A) (b : Bool) (t : UInt8), (boot_memory x b t).cpu = x.cpu :=
    fun x b t => by unfold boot_memory; dsimp only; repeat' split
                    all_goals rfl
  have v : ∀ (x : Gb P A) (c : BootChoice) (b : Bool), (boot_ppu x c b).cpu = x.cpu :=
    fun x c b => by unfold boot_ppu; dsimp only; repeat' split
                    all_goals rfl
  have f : ∀ (x : Gb P A) (b : Bool) (c : BootChoice), (boot_finish x b c).cpu = x.cpu :=
    fun x b c => by unfold boot_finish; dsimp only; repeat' split
                    all_goals rfl
  unfold post_boot
  dsimp only
  rw [f, v, m]
  split
  · rw [cl]
    exact ⟨ok_of_phase (by rw [(s _ _ _).1]; decide), (s _ _ _).2.1, fetch_step _ (s _ _ _).1, (s _ _ _).2.2⟩
  · exact ⟨ok_of_phase (by rw [(s _ _ _).1]; decide), (s _ _ _).2.1, fetch_step _ (s _ _ _).1, (s _ _ _).2.2⟩

theorem fresh_inv (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn)
    (counters : Counters) : Inv (fresh cart boot init config counters : Gb P A) := by
  unfold fresh
  dsimp only
  have base : ∀ k : Gb P A, k.cpu.phase = .fetch → k.cpu.irq_ack = none → k.dma.src = .Off →
      FetchOk k.cpu → Inv k := fun k p a d f =>
    { halted := ok_of_phase (by rw [p]; decide), fetch := f, step := fetch_step _ p, ack := a,
      rom := fun h => by rw [d] at h; exact DmaSrc.noConfusion h }
  have io : ∀ (h : Gb P A), (apply_io h init).cpu = h.cpu ∧ (apply_io h init).dma.src = h.dma.src :=
    fun h => by unfold apply_io apply_io_ppu; exact ⟨rfl, rfl⟩
  split
  · have b := boot_dma (apply_io ({ config := config, init := init, boot := boot, counters := counters, cpu := { Cpu.power_on with gambatte_halt := true }, ppu := fresh_ppu config.is_cgb init, apu := ApuPort.power_on config (init.io.extract 0x30 0x40), cart := cart, wram := copy_into (zeros (if config.is_cgb then 0x8000 else 0x2000)) init.wram, hram := zeros 127, fea0 := copy_into (zeros 96) (init.fe00.extract 160 256), timer := Timer.Timer.power_on config.counter, joypad := Joypad.power_on, serial := Serial.idle, boot_mapped := decide (boot.size > 0), cgb_mode := config.is_cgb } : Gb P A) init)
    have c := boot_cpu (apply_io ({ config := config, init := init, boot := boot, counters := counters, cpu := { Cpu.power_on with gambatte_halt := true }, ppu := fresh_ppu config.is_cgb init, apu := ApuPort.power_on config (init.io.extract 0x30 0x40), cart := cart, wram := copy_into (zeros (if config.is_cgb then 0x8000 else 0x2000)) init.wram, hram := zeros 127, fea0 := copy_into (zeros 96) (init.fe00.extract 160 256), timer := Timer.Timer.power_on config.counter, joypad := Joypad.power_on, serial := Serial.idle, boot_mapped := decide (boot.size > 0), cgb_mode := config.is_cgb } : Gb P A) init)
      ⟨ok_of_phase (fun h => by rw [(io _).1] at h; exact Phase.noConfusion h), by rw [(io _).1]; rfl⟩
    refine { halted := c.1, fetch := c.2.2.2, step := c.2.2.1, ack := c.2.1, rom := fun h => ?_ }
    rw [b, (io _).2] at h
    exact DmaSrc.noConfusion h
  · refine base _ ?_ ?_ ?_ ?_
    · rw [(io _).1]; rfl
    · rw [(io _).1]; rfl
    · rw [(io _).2]
    · rw [(io _).1]; exact fun _ => ⟨rfl, rfl, .inr ⟨rfl, rfl, rfl⟩⟩

theorem power_up_inv (g : Gb P A) : Inv (power_up g) := by
  unfold power_up
  dsimp only
  have k := fresh_inv (P := P) (A := A) g.cart.power_cycle g.boot g.init g.config
    { g.counters with resets := g.counters.resets + 1 }
  exact { halted := k.halted, fetch := k.fetch, step := { int := k.step.int, wr := k.step.wr, st := k.step.st }, ack := k.ack, rom := k.rom }

theorem power_on_inv (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn) :
    Inv (Gb.power_on cart boot init config : Gb P A) := by
  unfold Gb.power_on
  exact fresh_inv _ _ _ _ _

/-- **`Gb::cycle` keeps the invariant**, whatever the output so far. -/
theorem cycle_inv_out (g : Gb P A) (i : Input) (out : Gb.Output) (h : Inv g) :
    Inv (Gb.cycle Clock.m_cycle g i out).1 := by
  let g0 : Gb P A := { g with joypad := { g.joypad with buttons := i.buttons } }
  have c : Gb.cycle Clock.m_cycle g i out =
      (if (settle g0 i.power).2 then Clock.m_cycle (settle g0 i.power).1 out
        else (Gb.off_cycle (settle g0 i.power).1, out)) := by
    unfold Gb.cycle
    rfl
  have i0 : Inv g0 := { halted := h.halted, fetch := h.fetch, step := { int := h.step.int, wr := h.step.wr, st := h.step.st }, ack := h.ack, rom := h.rom }
  have s : Inv (settle g0 i.power).1 := by
    unfold settle
    split
    · split
      · exact i0
      · exact { halted := i0.halted, fetch := i0.fetch, step := { int := i0.step.int, wr := i0.step.wr, st := i0.step.st }, ack := i0.ack, rom := i0.rom }
    split
    · exact i0
    · exact power_up_inv g0
  rw [c]
  split
  · exact m_cycle_keeps _ _ s
  · have o : Same (settle g0 i.power).1 (Gb.off_cycle (settle g0 i.power).1) := by
      unfold Gb.off_cycle
      rw [off_ticks_others 8 (settle g0 i.power).1]
      dsimp only
      same
    exact o.keeps s

/-- **`Machine.cycle` keeps the invariant.** -/
theorem cycle_inv (g : Gb P A) (i : Input) (h : Inv g) : Inv (Machine.cycle g i).1 :=
  cycle_inv_out g i {} h

/-- `Gb::cycle` keeps the serial port's bound, whatever the output so far. -/
theorem cycle_bounded_out (g : Gb P A) (i : Input) (out : Gb.Output) (b : SerialBound g.serial) :
    SerialBound (Gb.cycle Clock.m_cycle g i out).1.serial := by
  let g0 : Gb P A := { g with joypad := { g.joypad with buttons := i.buttons } }
  have c : Gb.cycle Clock.m_cycle g i out =
      (if (settle g0 i.power).2 then Clock.m_cycle (settle g0 i.power).1 out
        else (Gb.off_cycle (settle g0 i.power).1, out)) := by
    unfold Gb.cycle
    rfl
  have s : SerialBound (settle g0 i.power).1.serial := by
    unfold settle
    split
    · split
      · exact b
      · exact b
    split
    · exact b
    · exact power_up_bounded g0
  rw [c]
  split
  · exact m_cycle_bounded _ _ s
  · have o : (Gb.off_cycle (settle g0 i.power).1).serial = (settle g0 i.power).1.serial := by
      unfold Gb.off_cycle
      rw [off_ticks_others 8 (settle g0 i.power).1]
      dsimp only
      split <;> rfl
    show SerialBound (Gb.off_cycle _).serial
    rw [o]
    exact s

#print axioms cycle_inv
#print axioms power_on_inv

end Ratboy.Machine.Reach
