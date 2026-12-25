/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.BehindEq
/-! # The T-cycles commute with the halted-time counter

`skip_halt` counts the halted time (`Gb::halt_cycles`) for M-cycles whose T-cycles stay behind.
No T-cycle reads that counter, so counting it before or after them is the same. -/

namespace Ratboy.Quick.Commute

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Quick.Behind

variable {P A : Type} [QuickPpu P] [QuickApu A]

/-- Set the halted-time counter. -/
def Hc (h : UInt32) (g : Gb P A) : Gb P A := { g with halt_cycles := h }

theorem take_Hc (h : UInt32) (g : Gb P A) : take_ppu_irqs (Hc h g) = Hc h (take_ppu_irqs g) := by
  unfold take_ppu_irqs Hc
  dsimp only
  repeat' split
  all_goals rfl

theorem paint_Hc (h : UInt32) (g : Gb P A) : paint_blank (Hc h g) = Hc h (paint_blank g) := by
  unfold paint_blank Hc
  dsimp only
  split <;> rfl

theorem blit_Hc (h : UInt32) (g : Gb P A) : blit (Hc h g) = Hc h (blit g) := by
  unfold blit
  rw [show (Hc h g).ppu = g.ppu from rfl, show (Hc h g).blank_lcd = g.blank_lcd from rfl]
  dsimp only
  split
  · rw [paint_Hc]; rfl
  · rfl

theorem count_frame_Hc (h : UInt32) (g : Gb P A) : count_frame (Hc h g) = Hc h (count_frame g) := by
  unfold count_frame
  rw [blit_Hc]
  dsimp only
  generalize blit g = x
  show (if DmaPpu.lcd_on x.ppu = true then _ else _) = Hc h (if DmaPpu.lcd_on x.ppu = true then _ else _)
  split <;> rfl

theorem ppu_dot_Hc (h : UInt32) (g : Gb P A) : ppu_dot (Hc h g) = Hc h (ppu_dot g) := by
  unfold ppu_dot after_dot
  rw [show ({ Hc h g with ppu := DmaPpu.dot (Hc h g).ppu } : Gb P A) =
    Hc h { g with ppu := DmaPpu.dot g.ppu } from rfl, take_Hc]
  dsimp only
  rw [show (Hc h (take_ppu_irqs { g with ppu := DmaPpu.dot g.ppu })).ppu =
    (take_ppu_irqs { g with ppu := DmaPpu.dot g.ppu }).ppu from rfl]
  split
  · rw [count_frame_Hc]
  · rfl

theorem tick_Hc (h : UInt32) (g : Gb P A) : tick (Hc h g) = Hc h (tick g) := by
  rw [tick_parts, tick_parts]
  dsimp only
  have h1 : Ht 1 (Hc h g) = Hc h (Ht 1 g) := rfl
  rw [h1, ppu_dot_Hc]
  have p : ∀ y : Gb P A, (Hc h y).tick_phase = y.tick_phase := fun _ => rfl
  have ap : ∀ y : Gb P A, Ap (Hc h y) = Hc h (Ap y) := by
    intro y; unfold Ap; rw [show (Hc h y).stop_mode = y.stop_mode from rfl]; split <;> rfl
  have kt : ∀ y : Gb P A, Kt (Hc h y) = Hc h (Kt y) := fun _ => rfl
  rw [p]
  split
  · rw [ap, p]; split
    · rw [kt]
    · rfl
  · rw [p]; split
    · rw [kt]
    · rfl

theorem C_Hc (h : UInt32) (g : Gb P A) : C (Hc h g) = Hc h (C g) := by
  unfold C
  rw [show (Hc h g).stop_mode = g.stop_mode from rfl]
  split <;> rfl

/-- **The T-cycles do not read the halted-time counter.** -/
theorem run_t_Hc (n : Nat) (h : UInt32) (g : Gb P A) : run_t n (Hc h g) = Hc h (run_t n g) := by
  rw [run_t_eq, run_t_eq]
  have ds : ticks_per_t (Hc h g) = ticks_per_t g := rfl
  rw [ds, iter_comm tick (Hc h) (fun x => tick_Hc h x), iter_comm C (Hc h) (fun x => C_Hc h x)]

/-! ## Any update of fields the T-cycles never read -/

/-- Set the halted-time counter, the HDMA and OAM DMA registers, IE and the joypad: none of them
is read by a T-cycle. -/
def Wr (h : UInt32) (hd : Ratboy.Gb.Hdma) (d : OamDma) (ie : UInt8) (jp : Joypad) (g : Gb P A) : Gb P A :=
  { g with halt_cycles := h, hdma := hd, dma := d, ie := ie, joypad := jp }

section
variable (h : UInt32) (hd : Ratboy.Gb.Hdma) (d : OamDma) (ie : UInt8) (jp : Joypad)

theorem take_Wr (g : Gb P A) : take_ppu_irqs (Wr h hd d ie jp g) = Wr h hd d ie jp (take_ppu_irqs g) := by
  unfold take_ppu_irqs Wr
  dsimp only
  repeat' split
  all_goals rfl

theorem paint_Wr (g : Gb P A) : paint_blank (Wr h hd d ie jp g) = Wr h hd d ie jp (paint_blank g) := by
  unfold paint_blank Wr
  dsimp only
  split <;> rfl

theorem blit_Wr (g : Gb P A) : blit (Wr h hd d ie jp g) = Wr h hd d ie jp (blit g) := by
  unfold blit
  rw [show (Wr h hd d ie jp g).ppu = g.ppu from rfl, show (Wr h hd d ie jp g).blank_lcd = g.blank_lcd from rfl]
  dsimp only
  split
  · rw [paint_Wr]; rfl
  · rfl

theorem count_frame_Wr (g : Gb P A) : count_frame (Wr h hd d ie jp g) = Wr h hd d ie jp (count_frame g) := by
  unfold count_frame
  rw [blit_Wr]
  dsimp only
  generalize blit g = x
  show (if DmaPpu.lcd_on x.ppu = true then _ else _) = Wr h hd d ie jp (if DmaPpu.lcd_on x.ppu = true then _ else _)
  split <;> rfl

theorem ppu_dot_Wr (g : Gb P A) : ppu_dot (Wr h hd d ie jp g) = Wr h hd d ie jp (ppu_dot g) := by
  unfold ppu_dot after_dot
  rw [show ({ Wr h hd d ie jp g with ppu := DmaPpu.dot (Wr h hd d ie jp g).ppu } : Gb P A) =
    Wr h hd d ie jp { g with ppu := DmaPpu.dot g.ppu } from rfl, take_Wr]
  dsimp only
  rw [show (Wr h hd d ie jp (take_ppu_irqs { g with ppu := DmaPpu.dot g.ppu })).ppu =
    (take_ppu_irqs { g with ppu := DmaPpu.dot g.ppu }).ppu from rfl]
  split
  · rw [count_frame_Wr]
  · rfl

theorem tick_Wr (g : Gb P A) : tick (Wr h hd d ie jp g) = Wr h hd d ie jp (tick g) := by
  rw [tick_parts, tick_parts]
  dsimp only
  have h1 : Ht 1 (Wr h hd d ie jp g) = Wr h hd d ie jp (Ht 1 g) := rfl
  rw [h1, ppu_dot_Wr]
  have p : ∀ y : Gb P A, (Wr h hd d ie jp y).tick_phase = y.tick_phase := fun _ => rfl
  have ap : ∀ y : Gb P A, Ap (Wr h hd d ie jp y) = Wr h hd d ie jp (Ap y) := by
    intro y; unfold Ap; rw [show (Wr h hd d ie jp y).stop_mode = y.stop_mode from rfl]; split <;> rfl
  have kt : ∀ y : Gb P A, Kt (Wr h hd d ie jp y) = Wr h hd d ie jp (Kt y) := fun _ => rfl
  rw [p]
  split
  · rw [ap, p]; split
    · rw [kt]
    · rfl
  · rw [p]; split
    · rw [kt]
    · rfl

theorem C_Wr (g : Gb P A) : C (Wr h hd d ie jp g) = Wr h hd d ie jp (C g) := by
  unfold C
  rw [show (Wr h hd d ie jp g).stop_mode = g.stop_mode from rfl]
  split <;> rfl

/-- **The T-cycles do not read these fields.** -/
theorem run_t_Wr (n : Nat) (g : Gb P A) : run_t n (Wr h hd d ie jp g) = Wr h hd d ie jp (run_t n g) := by
  rw [run_t_eq, run_t_eq]
  have ds : ticks_per_t (Wr h hd d ie jp g) = ticks_per_t g := rfl
  rw [ds, iter_comm tick (Wr h hd d ie jp) (fun x => tick_Wr h hd d ie jp x),
    iter_comm C (Wr h hd d ie jp) (fun x => C_Wr h hd d ie jp x)]

end

end Ratboy.Quick.Commute
