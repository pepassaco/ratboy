/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Gb.ClockTick
/-! # What the T-cycles leave alone

The parts quick leaves behind (`Clock.run_t`: the timer, serial port, PPU, APU, cartridge crystal,
IF and the PPU's held requests, the tick count and phase, the frame counters) never write the
CPU's side of the console. `SameRest g g'` lists that side; `run_t` keeps it. These are the facts
that let a statement about the lagging console (what quick looks at) be read off the real one
(what the reference looks at). -/

namespace Ratboy.Quick.Frame

open Ratboy.Gb Ratboy.Gb.Clock

variable {P A : Type} [DmaPpu P] [ClockApu A]

/-- Everything the T-cycles do not write. -/
structure SameRest (g g' : Gb P A) : Prop where
  config : g'.config = g.config
  boot : g'.boot = g.boot
  cpu : g'.cpu = g.cpu
  wram : g'.wram = g.wram
  hram : g'.hram = g.hram
  fea0 : g'.fea0 = g.fea0
  ie : g'.ie = g.ie
  dma : g'.dma = g.dma
  hdma : g'.hdma = g.hdma
  joypad : g'.joypad = g.joypad
  svbk : g'.svbk = g.svbk
  double_speed : g'.double_speed = g.double_speed
  switch_pause : g'.switch_pause = g.switch_pause
  stop_mode : g'.stop_mode = g.stop_mode
  stall : g'.stall = g.stall
  boot_mapped : g'.boot_mapped = g.boot_mapped
  cgb_mode : g'.cgb_mode = g.cgb_mode
  powered : g'.powered = g.powered
  halt_cycles : g'.halt_cycles = g.halt_cycles
  cycles : g'.counters.cycles = g.counters.cycles
  instructions : g'.counters.instructions = g.counters.instructions

theorem SameRest.refl (g : Gb P A) : SameRest g g :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl⟩

theorem SameRest.trans {g g' g'' : Gb P A} (a : SameRest g g') (b : SameRest g' g'') :
    SameRest g g'' :=
  ⟨b.1.trans a.1, b.2.trans a.2, b.3.trans a.3, b.4.trans a.4, b.5.trans a.5, b.6.trans a.6,
   b.7.trans a.7, b.8.trans a.8, b.9.trans a.9, b.10.trans a.10, b.11.trans a.11, b.12.trans a.12,
   b.13.trans a.13, b.14.trans a.14, b.15.trans a.15, b.16.trans a.16, b.17.trans a.17,
   b.18.trans a.18, b.19.trans a.19, b.20.trans a.20, b.21.trans a.21⟩

/-- Closes `SameRest g g'` when `g'` is `g` with only T-cycle fields updated (by computation). -/
macro "upd" : tactic => `(tactic| exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
  rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem take_rest (g : Gb P A) : SameRest g (take_ppu_irqs g) := by
  unfold take_ppu_irqs
  dsimp only
  repeat' split
  all_goals upd

theorem paint_rest (g : Gb P A) : SameRest g (paint_blank g) := by
  unfold paint_blank
  dsimp only
  split
  · upd
  · exact SameRest.refl g

theorem blit_rest (g : Gb P A) : SameRest g (blit g) := by
  unfold blit
  dsimp only
  split
  · exact (paint_rest g).trans (by upd)
  · upd

theorem count_frame_rest (g : Gb P A) : SameRest g (count_frame g) := by
  unfold count_frame
  dsimp only
  have b := blit_rest g
  generalize blit g = x at b
  split
  · exact b.trans (by upd)
  · exact b.trans (by upd)

theorem dot_rest (g : Gb P A) : SameRest g (dot g) := by
  unfold dot
  dsimp only
  have t : SameRest g (take_ppu_irqs { g with ppu := DmaPpu.dot g.ppu }) :=
    (show SameRest g { g with ppu := DmaPpu.dot g.ppu } by upd).trans (take_rest _)
  generalize take_ppu_irqs { g with ppu := DmaPpu.dot g.ppu } = x at t
  have u : SameRest g (if DmaPpu.vblank_started x.ppu = true then count_frame x else x) := by
    split
    · exact t.trans (count_frame_rest x)
    · exact t
  generalize (if DmaPpu.vblank_started x.ppu = true then count_frame x else x) = y at u
  split
  · exact u
  · exact u.trans (by upd)

/-- The three parts of `tick`. -/
def bump (g : Gb P A) : Gb P A :=
  { g with tick_phase := g.tick_phase + 1, counters := { g.counters with ticks := g.counters.ticks + 1 } }
def dot_step (g : Gb P A) : Gb P A := if g.tick_phase &&& 1 == 0 then dot g else g
def cart_step (g : Gb P A) : Gb P A := if g.tick_phase == 0 then { g with cart := g.cart.tick } else g

theorem tick_parts3 (g : Gb P A) : tick g = cart_step (dot_step (bump g)) := rfl

theorem tick_rest (g : Gb P A) : SameRest g (tick g) := by
  rw [tick_parts3]
  have a : SameRest g (bump g) := by upd
  have b : SameRest (bump g) (dot_step (bump g)) := by
    unfold dot_step; split
    · exact dot_rest _
    · exact SameRest.refl _
  have c : ∀ x : Gb P A, SameRest x (cart_step x) := by
    intro x; unfold cart_step; split
    · upd
    · exact SameRest.refl _
  exact (a.trans b).trans (c _)

theorem counter_t_rest (g : Gb P A) : SameRest g (counter_t g) := by
  unfold counter_t apply_edges
  dsimp only
  repeat' split
  all_goals first
    | exact SameRest.refl g
    | upd

theorem ticks_n_rest (n : Nat) (g : Gb P A) : SameRest g (ticks_n n g) := by
  induction n generalizing g with
  | zero => exact SameRest.refl g
  | succ n ih => exact (tick_rest g).trans (ih (tick g))

theorem t_cycle_rest (g : Gb P A) : SameRest g (t_cycle g) :=
  (counter_t_rest g).trans (ticks_n_rest _ _)

/-- **The T-cycles keep the CPU's side.** -/
theorem run_t_rest (n : Nat) (g : Gb P A) : SameRest g (run_t n g) := by
  induction n generalizing g with
  | zero => exact SameRest.refl g
  | succ n ih => exact (t_cycle_rest g).trans (ih (t_cycle g))

end Ratboy.Quick.Frame
