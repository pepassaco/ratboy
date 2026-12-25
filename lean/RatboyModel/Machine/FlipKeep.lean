/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.Reach
/-! The CPU's bus access of an M-cycle leaves the CPU and the speed alone (for `FlipLink`). -/

namespace Ratboy.Machine.FlipKeep

open Ratboy.Gb Ratboy.Machine Ratboy.Machine.Reach

variable {P A : Type} [MachinePpu P] [MachineApu A]

/-- `g'` has the speed of `g`, and its CPU but for the joypad line's latch. -/
def K (g g' : Gb P A) : Prop :=
  g'.cpu = { g.cpu with joypad_held := g'.cpu.joypad_held } ∧ g'.double_speed = g.double_speed

theorem K.refl (g : Gb P A) : K g g := ⟨rfl, rfl⟩
theorem K.trans {a b c : Gb P A} (x : K a b) (y : K b c) : K a c := by
  refine ⟨?_, y.2.trans x.2⟩
  have e := y.1
  rw [x.1] at e
  exact e

/-- Every branch leaves both alone. -/
macro "kk" : tactic => `(tactic| (all_goals ((repeat' split) <;> exact ⟨rfl, rfl⟩)))

theorem take_irqs_k (g : Gb P A) : K g (Clock.take_ppu_irqs g) := by
  unfold Clock.take_ppu_irqs; dsimp only; kk

theorem poll_k (g : Gb P A) : K g (Gb.Hdma.poll g) := by
  unfold Gb.Hdma.poll Gb.Hdma.take_request; dsimp only; kk

theorem hdma_write_k (g : Gb P A) (a : UInt16) (v : UInt8) : K g (Gb.Hdma.write g a v) := by
  unfold Gb.Hdma.write Gb.Hdma.write5 Gb.Hdma.write5_stop Gb.Hdma.write5_new
  dsimp only
  repeat' split
  all_goals first
    | exact ⟨rfl, rfl⟩
    | exact K.trans (b := { g with hdma := _, ppu := _ }) ⟨rfl, rfl⟩ (poll_k _)

theorem lcd_on_k (g : Gb P A) : K g (Gb.Hdma.lcd_turned_on g) := by
  unfold Gb.Hdma.lcd_turned_on
  dsimp only
  split
  · exact K.trans (b := { g with hdma := { g.hdma with off_active := false }, ppu := DmaPpu.enable_hdma g.ppu })
      ⟨rfl, rfl⟩ (poll_k _)
  · exact K.refl _

theorem write_if_k (g : Gb P A) (v : UInt8) : K g (write_if (Gb.Hdma.hooks) g v) := by
  have s : ∀ (h : Gb P A) (x : UInt32), K h (write_if_serial h x) := fun h x => by
    unfold write_if_serial; dsimp only; kk
  have t : ∀ (h : Gb P A) (x : UInt32), K h (write_if_timer h x) := fun h x => by
    unfold write_if_timer; dsimp only; kk
  show K g { Clock.take_ppu_irqs _ with ppu_irq_hold := 0, iflag := v &&& 0x1F }
  refine K.trans (b := Clock.take_ppu_irqs _) ?_ ⟨rfl, rfl⟩
  refine K.trans ?_ (take_irqs_k _)
  exact (s g _).trans ((t _ _).trans ⟨rfl, rfl⟩)

theorem joypad_k (g : Gb P A) : K g (joypad_update g) := by
  unfold joypad_update; dsimp only; kk

theorem joypad_write_k (g : Gb P A) (v : UInt8) : K g (joypad_write g v) :=
  K.trans (b := { g with joypad := { g.joypad with select := v &&& 0x30 } })
    ⟨rfl, rfl⟩ (joypad_k _)

theorem advance_k (g : Gb P A) : K g (Dma.advance g) := by
  unfold Dma.advance; dsimp only; kk

theorem finish_dma_k (g : Gb P A) : K g (Dma.finish_dma g) := by
  unfold Dma.finish_dma; dsimp only; kk

theorem step_k (g : Gb P A) : K g (Dma.step g) := by
  unfold Dma.step
  dsimp only
  refine K.trans (advance_k g) ?_
  generalize Dma.advance g = h
  split
  · exact ⟨rfl, rfl⟩
  split
  · exact finish_dma_k h
  · exact K.refl _

theorem begin_k (g : Gb P A) : K g (Dma.«begin» g) := by
  have k : K g { g with dma := { g.dma with halted_before := held g } } := ⟨rfl, rfl⟩
  unfold Dma.«begin»
  dsimp only
  split
  · exact k
  · exact k.trans (step_k _)

theorem write_io_k (g : Gb P A) (a : UInt16) (v : UInt8) (out : Gb.Output) :
    K g (write_io (Gb.Hdma.hooks) g a v out).1 := by
  unfold write_io
  split
  · unfold write_io_low
    dsimp only
    split
    · exact joypad_write_k g v
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact write_if_k g v
  · unfold write_io_high
    dsimp only
    split
    · exact ⟨rfl, rfl⟩
    all_goals (repeat' split)
    all_goals first
      | exact ⟨rfl, rfl⟩
      | exact hdma_write_k g _ v
      | (unfold write_ff50; (repeat' split) <;> exact ⟨rfl, rfl⟩)

theorem write_plain_k (g : Gb P A) (a : UInt16) (v : UInt8) (out : Gb.Output) :
    K g (write_plain (Gb.Hdma.hooks) g a v out).1 := by
  have u : K g (write_unusable g a v) := by
    unfold write_unusable; dsimp only; kk
  unfold write_plain
  dsimp only
  by_cases c1 : a < 0x8000
  · rw [if_pos c1]; exact ⟨rfl, rfl⟩
  rw [if_neg c1]
  by_cases c2 : a < 0xA000
  · rw [if_pos c2]; exact ⟨rfl, rfl⟩
  rw [if_neg c2]
  by_cases c3 : a < 0xC000
  · rw [if_pos c3]; exact ⟨rfl, rfl⟩
  rw [if_neg c3]
  by_cases c4 : a < 0xFE00
  · rw [if_pos c4]; exact ⟨rfl, rfl⟩
  rw [if_neg c4]
  by_cases c5 : a < 0xFEA0
  · rw [if_pos c5]; exact ⟨rfl, rfl⟩
  rw [if_neg c5]
  by_cases c6 : a < 0xFF00
  · rw [if_pos c6]; exact u
  rw [if_neg c6]
  split
  · exact ⟨rfl, rfl⟩
  split
  · exact ⟨rfl, rfl⟩
  split
  · exact ⟨rfl, rfl⟩
  split
  · show K g (if a == 0xFF40 then Gb.Hdma.lcd_turned_on { g with ppu := PpuPort.write g.ppu a v }
      else { g with ppu := PpuPort.write g.ppu a v })
    split
    · refine K.trans (b := { g with ppu := PpuPort.write g.ppu a v }) ⟨rfl, rfl⟩ ?_
      exact lcd_on_k _
    · exact ⟨rfl, rfl⟩
  · exact write_io_k g a v out

theorem cpu_write_k (g : Gb P A) (a : UInt16) (v : UInt8) (out : Gb.Output) :
    K g (cpu_write (Gb.Hdma.hooks) g a v out).1 := by
  have c : K g (Dma.conflict_write g a v) := by
    unfold Dma.conflict_write Dma.set_oam_at; dsimp only; kk
  have u : cpu_write (Gb.Hdma.hooks) g a v out =
      (if (g.dma.busy && decide (a ≥ 0xFE00) && decide (a < 0xFF00)) then (g, out)
      else if (g.dma.busy && Dma.in_conflict_area g.dma.src g.config.is_cgb a) then
        (Dma.conflict_write g a v, out) else write_plain (Gb.Hdma.hooks) g a v out) := rfl
  rw [u]
  split
  · exact K.refl _
  split
  · exact c
  · exact write_plain_k g a v out

theorem cpu_read_k (g : Gb P A) (a : UInt16) : K g (cpu_read (Gb.Hdma.hooks) g a).1 := by
  have c : K g (Dma.conflict_read g a).1 := by
    unfold Dma.conflict_read Dma.set_oam_at; dsimp only; kk
  have r : K g (read_plain g a).1 := by unfold read_plain; dsimp only; kk
  have u : cpu_read (Gb.Hdma.hooks) g a =
      (if (g.dma.busy && decide (a ≥ 0xFE00) && decide (a < 0xFF00)) then (g, 0xFF)
      else if (g.dma.busy && Dma.in_conflict_area g.dma.src g.config.is_cgb a) then
        Dma.conflict_read g a else read_plain g a) := rfl
  rw [u]
  split
  · exact K.refl _
  split
  · exact c
  · exact r

/-- The console's state between `cpu_access`'s bus access and the CPU's clock. -/
theorem accessed_k (g : Gb P A) (out : Gb.Output) :
    let h := Dma.«begin» (Clock.count_fetch g)
    let pre := h.hdma.prefetched && Cpu.at_fetch h.cpu
    let h2 := if pre then Clock.take_prefetch h else h
    let x := (Clock.access h2 (Cpu.pins g.cpu) pre out).1
    K g (if x.config.model == .Dmg then Clock.oam_bug x (Cpu.pins g.cpu) else x) := by
  intro h pre h2 x
  have a : K g h2 := by
    have y : K g h := by
      have c : K g (Clock.count_fetch g) := by unfold Clock.count_fetch; kk
      exact c.trans (begin_k _)
    show K g (if pre then Clock.take_prefetch h else h)
    split
    · exact y.trans ⟨rfl, rfl⟩
    · exact y
  have b : K h2 x := by
    show K h2 (Clock.access h2 (Cpu.pins g.cpu) pre out).1
    unfold Clock.access
    cases Cpu.pins g.cpu with
    | read a =>
      dsimp only
      split
      · exact K.refl _
      · exact cpu_read_k _ _
    | write a v => exact cpu_write_k _ _ _ _
    | idle => exact K.refl _
  have o : ∀ k : Gb P A, K k (if k.config.model == .Dmg then Clock.oam_bug k (Cpu.pins g.cpu) else k) := by
    intro k
    unfold Clock.oam_bug Clock.oam_bug_access
    dsimp only
    kk
  exact a.trans (b.trans (o _))

#print axioms accessed_k

end Ratboy.Machine.FlipKeep
