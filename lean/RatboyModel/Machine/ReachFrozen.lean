/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.Reach
/-! The CPU, the speed switch's pause, STOP mode, the CGB flag and KEY1's armed bit are left alone
by the parts of an M-cycle that only move time, the PPU, the OAM DMA and the HDMA. -/

namespace Ratboy.Machine.ReachFrozen

open Ratboy.Gb Ratboy.Machine

variable {P A : Type} [MachinePpu P] [MachineApu A]

/-- `g'` has the CPU and the speed and STOP state of `g`. -/
structure Fz (g g' : Gb P A) : Prop where
  cpu : g'.cpu = g.cpu
  pause : g'.switch_pause = g.switch_pause
  stop : g'.stop_mode = g.stop_mode
  cgb : g'.cgb_mode = g.cgb_mode
  armed : g'.speed_armed = g.speed_armed

theorem Fz.refl (g : Gb P A) : Fz g g := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem Fz.trans {a b c : Gb P A} (x : Fz a b) (y : Fz b c) : Fz a c :=
  ⟨y.cpu.trans x.cpu, y.pause.trans x.pause, y.stop.trans x.stop, y.cgb.trans x.cgb,
    y.armed.trans x.armed⟩

/-- Every branch leaves the five fields alone. -/
local macro "fz" : tactic =>
  `(tactic| (all_goals ((repeat' split) <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩)))

/-! ## The T-cycles -/

theorem take_ppu_irqs_fz (g : Gb P A) : Fz g (Clock.take_ppu_irqs g) := by
  unfold Clock.take_ppu_irqs; dsimp only; fz

theorem count_frame_fz (g : Gb P A) : Fz g (Clock.count_frame g) := by
  unfold Clock.count_frame Clock.blit Clock.paint_blank
  dsimp only
  fz

theorem dot_fz (g : Gb P A) : Fz g (Clock.dot g) := by
  unfold Clock.dot
  dsimp only
  have t : Fz g (Clock.take_ppu_irqs { g with ppu := DmaPpu.dot g.ppu }) :=
    Fz.trans (b := { g with ppu := DmaPpu.dot g.ppu }) ⟨rfl, rfl, rfl, rfl, rfl⟩ (take_ppu_irqs_fz _)
  generalize Clock.take_ppu_irqs { g with ppu := DmaPpu.dot g.ppu } = k at t ⊢
  have u : Fz g (if DmaPpu.vblank_started k.ppu then Clock.count_frame k else k) := by
    split
    · exact t.trans (count_frame_fz k)
    · exact t
  generalize (if DmaPpu.vblank_started k.ppu then Clock.count_frame k else k) = m at u ⊢
  split
  · exact u
  · exact u.trans ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem tick_fz (g : Gb P A) : Fz g (Clock.tick g) := by
  let x : Gb P A := { g with tick_phase := g.tick_phase + 1,
                             counters := { g.counters with ticks := g.counters.ticks + 1 } }
  let y := if x.tick_phase &&& 1 == 0 then Clock.dot x else x
  have e : Clock.tick g = (if y.tick_phase == 0 then { y with cart := y.cart.tick } else y) := rfl
  have a : Fz g x := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have b : Fz x y := by
    show Fz x (if x.tick_phase &&& 1 == 0 then Clock.dot x else x)
    split
    · exact dot_fz _
    · exact Fz.refl _
  rw [e]
  split
  · exact a.trans (b.trans ⟨rfl, rfl, rfl, rfl, rfl⟩)
  · exact a.trans b

theorem ticks_n_fz (n : Nat) (g : Gb P A) : Fz g (Clock.ticks_n n g) := by
  induction n generalizing g with
  | zero => exact Fz.refl _
  | succ n ih => exact (tick_fz g).trans (ih _)

theorem counter_t_fz (g : Gb P A) : Fz g (Clock.counter_t g) := by
  unfold Clock.counter_t Clock.apply_edges; dsimp only; fz

theorem t_cycle_fz (g : Gb P A) : Fz g (Clock.t_cycle g) := by
  unfold Clock.t_cycle
  dsimp only
  exact (counter_t_fz g).trans (ticks_n_fz _ _)

theorem run_t_fz (n : Nat) (g : Gb P A) : Fz g (Clock.run_t n g) := by
  induction n generalizing g with
  | zero => exact Fz.refl _
  | succ n ih => exact (t_cycle_fz g).trans (ih _)

/-! ## The OAM DMA -/

theorem finish_dma_fz (g : Gb P A) : Fz g (Dma.finish_dma g) := by
  unfold Dma.finish_dma; dsimp only; fz

theorem advance_fz (g : Gb P A) : Fz g (Dma.advance g) := by
  unfold Dma.advance; dsimp only; fz

theorem step_fz (g : Gb P A) : Fz g (Dma.step g) := by
  unfold Dma.step
  dsimp only
  refine Fz.trans (advance_fz g) ?_
  generalize Dma.advance g = h
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  split
  · exact finish_dma_fz h
  · exact Fz.refl _

theorem begin_fz (g : Gb P A) : Fz g (Dma.«begin» g) := by
  have k : Fz g { g with dma := { g.dma with halted_before := held g } } := ⟨rfl, rfl, rfl, rfl, rfl⟩
  unfold Dma.«begin»
  dsimp only
  split
  · exact k
  · exact k.trans (step_fz _)

theorem step_during_hdma_fz (g : Gb P A) (src : UInt16) (v : UInt8) :
    Fz g (Dma.step_during_hdma g src v) := by
  have w : ∀ h : Gb P A, Fz h (Dma.hdma_oam_write h src v) := fun h => by
    unfold Dma.hdma_oam_write; dsimp only; fz
  unfold Dma.step_during_hdma
  dsimp only
  split
  · exact Fz.refl _
  refine Fz.trans (advance_fz g) ?_
  generalize Dma.advance g = h
  split
  · exact w h
  split
  · exact finish_dma_fz h
  · exact Fz.refl _

/-- The stall step of `m_cycle_body`. -/
theorem stall_step_fz (g : Gb P A) :
    Fz g { Dma.«begin» g with stall := (Dma.«begin» g).stall - 1 } :=
  (begin_fz g).trans ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## The head of the M-cycle and the CPU's read -/

theorem count_fetch_fz (g : Gb P A) : Fz g (Clock.count_fetch g) := by
  unfold Clock.count_fetch; fz

theorem take_prefetch_fz (g : Gb P A) : Fz g (Clock.take_prefetch g) := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `joypad_update` writes the CPU's `joypad_held`, so it is not `Fz`. -/
theorem joypad_update_fz (g : Gb P A) :
    (joypad_update g).cpu = { g.cpu with joypad_held := g.joypad.lines_now != 0x0F } ∧
      (joypad_update g).switch_pause = g.switch_pause ∧
      (joypad_update g).stop_mode = g.stop_mode ∧
      (joypad_update g).cgb_mode = g.cgb_mode ∧
      (joypad_update g).speed_armed = g.speed_armed := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem poll_fz (g : Gb P A) : Fz g (Hdma.poll g) := by
  unfold Hdma.poll Hdma.take_request; dsimp only; fz

theorem halt_exit_fz (g : Gb P A) : Fz g (Hdma.halt_exit g) := by
  unfold Hdma.halt_exit Hdma.hdma_period; dsimp only; fz

theorem track_halt_fz (g : Gb P A) : Fz g (Hdma.track_halt g) := by
  have p := poll_fz g
  unfold Hdma.track_halt
  dsimp only
  generalize Hdma.poll g = q at p ⊢
  split
  · exact p.trans ⟨rfl, rfl, rfl, rfl, rfl⟩
  · split
    · exact p.trans ((halt_exit_fz q).trans ⟨rfl, rfl, rfl, rfl, rfl⟩)
    · exact p.trans ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem read_plain_fz (g : Gb P A) (a : UInt16) : Fz g (read_plain g a).1 := by
  unfold read_plain; dsimp only; fz

theorem cpu_read_fz (g : Gb P A) (a : UInt16) : Fz g (cpu_read Hdma.hooks g a).1 := by
  have c : Fz g (Dma.conflict_read g a).1 := by
    unfold Dma.conflict_read Dma.set_oam_at; dsimp only; fz
  have u : cpu_read Hdma.hooks g a =
      (if (g.dma.busy && decide (a ≥ 0xFE00) && decide (a < 0xFF00)) then (g, 0xFF)
      else if (g.dma.busy && Dma.in_conflict_area g.dma.src g.config.is_cgb a) then
        Dma.conflict_read g a else read_plain g a) := rfl
  rw [u]
  split
  · exact Fz.refl _
  split
  · exact c
  · exact read_plain_fz g a

theorem service_fetch_fz (g : Gb P A) : Fz g (Clock.service_fetch g).1 := by
  unfold Clock.service_fetch
  split
  · exact take_prefetch_fz g
  · split
    · exact cpu_read_fz _ _
    · exact Fz.refl _

/-! ## The HDMA -/

theorem start_fz (g : Gb P A) (op : UInt8) : Fz g (Hdma.start g op) := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem copy_byte_fz (g : Gb P A) (b : Bool) : Fz g (Hdma.copy_byte g b) := by
  let g1 : Gb P A := { g with hdma := { g.hdma with src := g.hdma.src + 1 } }
  have k : Fz g (if b then Dma.step_during_hdma g1 g.hdma.src (Hdma.read_source g g.hdma.src)
      else g1) := by
    have k1 : Fz g g1 := ⟨rfl, rfl, rfl, rfl, rfl⟩
    split
    · exact k1.trans (step_during_hdma_fz _ _ _)
    · exact k1
  exact k.trans ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem copy_if_fz (g : Gb P A) (b : Bool) : Fz g (Hdma.copy_if g b) := by
  unfold Hdma.copy_if
  split
  · exact copy_byte_fz g b
  · exact Fz.refl _

theorem copy_window_fz (g : Gb P A) : Fz g (Hdma.copy_window g) := by
  unfold Hdma.copy_window
  split
  · exact (run_t_fz _ g).trans (copy_if_fz _ _)
  · dsimp only
    exact (run_t_fz _ g).trans ((copy_if_fz _ _).trans ((run_t_fz _ _).trans (copy_if_fz _ _)))

theorem copy_cycle_fz (g : Gb P A) : Fz g (Hdma.copy_cycle g).1 := copy_window_fz g

theorem finish_fz (g : Gb P A) : Fz g (Hdma.finish g) := by
  unfold Hdma.finish Hdma.switch_off Hdma.take_request; dsimp only; fz

/-! ## The tail and the OAM bug -/

theorem m_cycle_tail_fz (g : Gb P A) : Fz g (Clock.m_cycle_tail g) := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem oam_bug_fz (g : Gb P A) (acc : Cpu.Access) : Fz g (Clock.oam_bug g acc) := by
  unfold Clock.oam_bug Clock.oam_bug_access
  dsimp only
  fz

/-! ## A transfer inside a speed switch's pause -/

/-- `Fz`, but the pause may get shorter; it does not end. -/
def Weak (g g' : Gb P A) : Prop :=
  g'.cpu = g.cpu ∧ (0 < g.switch_pause → 0 < g'.switch_pause) ∧ g'.stop_mode = g.stop_mode ∧
    g'.cgb_mode = g.cgb_mode ∧ g'.speed_armed = g.speed_armed

theorem Fz.weak {g g' : Gb P A} (x : Fz g g') : Weak g g' :=
  ⟨x.cpu, fun h => x.pause.symm ▸ h, x.stop, x.cgb, x.armed⟩
theorem Weak.trans {a b c : Gb P A} (x : Weak a b) (y : Weak b c) : Weak a c :=
  ⟨y.1.trans x.1, fun h => y.2.1 (x.2.1 h), y.2.2.1.trans x.2.2.1, y.2.2.2.1.trans x.2.2.2.1,
    y.2.2.2.2.trans x.2.2.2.2⟩

private theorem sub17_pos (p : UInt32) (h : 17 < p) : 0 < p - 17 := by
  have h' : (17 : UInt32).toNat < p.toNat := UInt32.lt_iff_toNat_lt.mp h
  apply UInt32.lt_iff_toNat_lt.mpr
  rw [UInt32.toNat_sub_of_le p 17 (UInt32.le_iff_toNat_le.mpr (Nat.le_of_lt h'))]
  exact Nat.sub_pos_of_lt h'

theorem shorten_pause_fz (g : Gb P A) : Weak g (Clock.shorten_pause g) := by
  unfold Clock.shorten_pause
  split
  · rename_i c
    rw [Bool.and_eq_true] at c
    have h : 17 < g.switch_pause := of_decide_eq_true c.2
    exact ⟨rfl, fun _ => sub17_pos _ h, rfl, rfl, rfl⟩
  · exact (Fz.refl g).weak

theorem bytes_done_fz (g : Gb P A) : Weak g (Clock.bytes_done g) := by
  unfold Clock.bytes_done
  dsimp only
  refine Weak.trans (shorten_pause_fz g) ?_
  generalize Clock.shorten_pause g = h
  split
  · exact ((finish_fz h).trans ⟨rfl, rfl, rfl, rfl, rfl⟩).weak
  · exact Fz.weak ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem window_fz (g : Gb P A) : Weak g (Clock.window g) := by
  have c := copy_cycle_fz g
  unfold Clock.window
  generalize Hdma.copy_cycle g = q at c ⊢
  obtain ⟨h, done⟩ := q
  dsimp only at c ⊢
  split
  · exact Weak.trans c.weak (bytes_done_fz h)
  · exact c.weak

end Ratboy.Machine.ReachFrozen
