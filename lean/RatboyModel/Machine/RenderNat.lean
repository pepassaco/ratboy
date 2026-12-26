/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
-- Generated from ChipNat.lean by tools/lean/rendernat.py: `PortAgrees` without the render
-- switch's reading. Edit the generator, not this file.
import RatboyModel.Machine.ChipNat
/-! Every console specification that does not read the render switch (all but `rendered`,
`switched` and `cycle_video`) commutes with a change of the chips' states whose display operations
agree on everything but that reading. So such a function does not depend on how the switch is
read (`RenderIrr.lean`). -/

namespace Ratboy.Machine.Link.RNat

open RatboyModel.Spec RatboyModel.Spec.GbMachine

variable {P Q A B : Type} {f : P → Q} {h : A → B} {oA : GbApuOps A} {oB : GbApuOps B}
  {xA : GbPpuPort P} {xB : GbPpuPort Q} {cA : GbPpuCore P} {cB : GbPpuCore Q}

/-- The display operations `GbPpuPort` agree through `f`. -/
class PortAgrees (f : P → Q) (xA : outParam (GbPpuPort P)) (xB : GbPpuPort Q) : Prop where
  cc : ∀ (a0 : P), xB.cc (f a0) = xA.cc a0
  irq_cc : ∀ (a0 : P), xB.irq_cc (f a0) = xA.irq_cc a0
  irq_lines : ∀ (a0 : P), xB.irq_lines (f a0) = f (xA.irq_lines a0)
  irq_lines_result : ∀ (a0 : P), xB.irq_lines_result (f a0) = xA.irq_lines_result a0
  take_hdma : ∀ (a0 : P), xB.take_hdma (f a0) = f (xA.take_hdma a0)
  take_hdma_result : ∀ (a0 : P), xB.take_hdma_result (f a0) = xA.take_hdma_result a0
  vblank_started : ∀ (a0 : P), xB.vblank_started (f a0) = xA.vblank_started a0
  lcd_on : ∀ (a0 : P), xB.lcd_on (f a0) = xA.lcd_on a0
  hdma_enabled : ∀ (a0 : P), xB.hdma_enabled (f a0) = xA.hdma_enabled a0
  dma_write : ∀ (a0 : P) (a1 : Nat) (a2 : Nat), xB.dma_write (f a0) a1 a2 = f (xA.dma_write a0 a1 a2)
  set_compat : ∀ (a0 : P) (a1 : Bool), xB.set_compat (f a0) a1 = f (xA.set_compat a0 a1)
  set_halted : ∀ (a0 : P) (a1 : Bool), xB.set_halted (f a0) a1 = f (xA.set_halted a0 a1)
  set_stopped : ∀ (a0 : P) (a1 : Bool), xB.set_stopped (f a0) a1 = f (xA.set_stopped a0 a1)
  set_hdma_in_progress : ∀ (a0 : P) (a1 : Bool), xB.set_hdma_in_progress (f a0) a1 = f (xA.set_hdma_in_progress a0 a1)
  disable_hdma : ∀ (a0 : P), xB.disable_hdma (f a0) = f (xA.disable_hdma a0)
  load_palettes : ∀ (a0 : P) (a1 : List Nat) (a2 : List Nat), xB.load_palettes (f a0) a1 a2 = f (xA.load_palettes a0 a1 a2)
  load_extra_oam : ∀ (a0 : P) (a1 : List Nat), xB.load_extra_oam (f a0) a1 = f (xA.load_extra_oam a0 a1)
  vram : ∀ (a0 : P), xB.vram (f a0) = xA.vram a0
  set_vram : ∀ (a0 : P) (a1 : List Nat), xB.set_vram (f a0) a1 = f (xA.set_vram a0 a1)
  vram_bank : ∀ (a0 : P), xB.vram_bank (f a0) = xA.vram_bank a0
  oam : ∀ (a0 : P), xB.oam (f a0) = xA.oam a0
  set_oam : ∀ (a0 : P) (a1 : List Nat), xB.set_oam (f a0) a1 = f (xA.set_oam a0 a1)
  paint : ∀ (a0 : P) (a1 : Nat), xB.paint (f a0) a1 = f (xA.paint a0 a1)

/-! ## Fields, operations and reads -/

@[local simp] theorem ag_tick [hA : Nat.Agrees h oA oB] (a : A) : oB.tick (h a) = h (oA.tick a) :=
  hA.tick a
@[local simp] theorem ag_read [hA : Nat.Agrees h oA oB] (a : A) (x : Nat) : oB.read (h a) x = oA.read a x :=
  hA.read a x
@[local simp] theorem ag_write [hA : Nat.Agrees h oA oB] (a : A) (x v : Nat) :
    oB.write (h a) x v = h (oA.write a x v) := hA.write a x v
@[local simp] theorem ag_div_reset [hA : Nat.Agrees h oA oB] (a : A) :
    oB.div_reset (h a) = h (oA.div_reset a) := hA.div_reset a
@[local simp] theorem ag_set_double_speed [hA : Nat.Agrees h oA oB] (a : A) (on : Bool) :
    oB.set_double_speed (h a) on = h (oA.set_double_speed a on) := hA.set_double_speed a on
@[local simp] theorem ag_pcm12 [hA : Nat.Agrees h oA oB] (a : A) : oB.pcm12 (h a) = oA.pcm12 a :=
  hA.pcm12 a
@[local simp] theorem ag_pcm34 [hA : Nat.Agrees h oA oB] (a : A) : oB.pcm34 (h a) = oA.pcm34 a :=
  hA.pcm34 a

variable {rA : GbDmaMachine.GbBusReads P A} {rB : GbDmaMachine.GbBusReads Q B}

variable [Nat.Agrees h oA oB] [PortAgrees f xA xB] [Nat.CoreAgrees f cA cB]

@[simp] theorem rd_other [hR : Nat.Reads f h rA rB] (g : GbCore P A) (a : Nat) :
    rB.read_other (Nat.mapC f h g) a = rA.read_other g a := hR.other g a
@[simp] theorem rd_plain [hR : Nat.Reads f h rA rB] (g : GbCore P A) (a : Nat) :
    rB.read_plain (Nat.mapC f h g) a = Nat.mapC f h (rA.read_plain g a) := hR.plain g a
@[simp] theorem rd_result [hR : Nat.Reads f h rA rB] (g : GbCore P A) (a : Nat) :
    rB.read_plain_result (Nat.mapC f h g) a = rA.read_plain_result g a := hR.result g a

/-- Unfold the specification, rewrite what it reads of the mapped state, split its cases. -/
macro "render_nat " p:ident h:ident f:ident : tactic =>
  `(tactic| (
    unfold $f:ident
    (try simp only [*, Nat.mapC_config, Nat.mapC_init, Nat.mapC_boot, Nat.mapC_counters, Nat.mapC_cpu, Nat.mapC_ppu,
      Nat.mapC_cart, Nat.mapC_wram, Nat.mapC_hram, Nat.mapC_fea0, Nat.mapC_ie, Nat.mapC_iflag, Nat.mapC_timer, Nat.mapC_dma,
      Nat.mapC_hdma, Nat.mapC_serial, Nat.mapC_joypad, Nat.mapC_svbk, Nat.mapC_key0, Nat.mapC_double_speed,
      Nat.mapC_speed_armed, Nat.mapC_switch_pause, Nat.mapC_counter_reset_due, Nat.mapC_stop_mode, Nat.mapC_stall,
      Nat.mapC_boot_mapped, Nat.mapC_cgb_mode, Nat.mapC_ff72, Nat.mapC_ff73, Nat.mapC_ff74, Nat.mapC_ff75, Nat.mapC_rp,
      Nat.mapC_powered, Nat.mapC_tick_phase, Nat.mapC_lcd_off_dots, Nat.mapC_ppu_irq_hold, Nat.mapC_ppu_irq_due,
      Nat.mapC_blank_lcd, Nat.mapC_irq_time, Nat.mapC_halt_cycles, Nat.mapC_apu])
    (try simp only [Nat.mk_fold $p:ident $h:ident])
    (try simp only [Nat.Agrees.tick (h := $h:ident), Nat.Agrees.read (h := $h:ident), Nat.Agrees.write (h := $h:ident), Nat.Agrees.div_reset (h := $h:ident), Nat.Agrees.set_double_speed (h := $h:ident), Nat.Agrees.pcm12 (h := $h:ident), Nat.Agrees.pcm34 (h := $h:ident), Nat.mk_fold $p:ident $h:ident])
    (try simp only [PortAgrees.cc (f := $p:ident), PortAgrees.irq_cc (f := $p:ident), PortAgrees.irq_lines (f := $p:ident), PortAgrees.irq_lines_result (f := $p:ident), PortAgrees.take_hdma (f := $p:ident), PortAgrees.take_hdma_result (f := $p:ident), PortAgrees.vblank_started (f := $p:ident), PortAgrees.lcd_on (f := $p:ident), PortAgrees.hdma_enabled (f := $p:ident), PortAgrees.dma_write (f := $p:ident), PortAgrees.set_compat (f := $p:ident), PortAgrees.set_halted (f := $p:ident), PortAgrees.set_stopped (f := $p:ident), PortAgrees.set_hdma_in_progress (f := $p:ident), PortAgrees.disable_hdma (f := $p:ident), PortAgrees.load_palettes (f := $p:ident), PortAgrees.load_extra_oam (f := $p:ident), PortAgrees.vram (f := $p:ident), PortAgrees.set_vram (f := $p:ident), PortAgrees.vram_bank (f := $p:ident), PortAgrees.oam (f := $p:ident), PortAgrees.set_oam (f := $p:ident), PortAgrees.paint (f := $p:ident), Nat.mk_fold $p:ident $h:ident])
    (try simp only [Nat.CoreAgrees.dot (f := $p:ident), Nat.CoreAgrees.sync_ahead (f := $p:ident), Nat.write_if_ahead_le, Nat.le_refl, Nat.CoreAgrees.read (f := $p:ident), Nat.CoreAgrees.read_result (f := $p:ident), Nat.CoreAgrees.peek (f := $p:ident), Nat.CoreAgrees.write (f := $p:ident), Nat.CoreAgrees.oam_bug (f := $p:ident), Nat.CoreAgrees.hdma_period (f := $p:ident), Nat.CoreAgrees.hdma_period_result (f := $p:ident), Nat.CoreAgrees.enable_hdma (f := $p:ident), Nat.CoreAgrees.set_oam_dma (f := $p:ident), Nat.CoreAgrees.set_double_speed (f := $p:ident), Nat.CoreAgrees.set_render (f := $p:ident), Nat.CoreAgrees.oam_read_blocked (f := $p:ident), Nat.CoreAgrees.oam_read_blocked_result (f := $p:ident), Nat.CoreAgrees.oam_write_blocked (f := $p:ident), Nat.CoreAgrees.oam_write_blocked_result (f := $p:ident), Nat.mk_fold $p:ident $h:ident])
    (try simp [*, Nat.mk_fold $p:ident $h:ident])
    (repeat' split)
    all_goals (first | done | rfl | (simp [*]; done) | (simp_all [Nat.mapC, Nat.Agrees.tick (self := ‹Nat.Agrees _ _ _›), Nat.Agrees.read (self := ‹Nat.Agrees _ _ _›), Nat.Agrees.write (self := ‹Nat.Agrees _ _ _›), Nat.Agrees.div_reset (self := ‹Nat.Agrees _ _ _›), Nat.Agrees.set_double_speed (self := ‹Nat.Agrees _ _ _›), Nat.Agrees.pcm12 (self := ‹Nat.Agrees _ _ _›), Nat.Agrees.pcm34 (self := ‹Nat.Agrees _ _ _›)]; done) | (simp_all [mapA]; done) | (simp [Nat.mapC, *]; done) | skip)))

/-! ## `GbClock` -/

section
open RatboyModel.Prelude
open RatboyModel.Spec.GbMachine (GbApuOps GbCore GbPpuCore GbPpuPort)
open RatboyModel.Spec.Step (clock is_fetch is_halted is_stopped)
open RatboyModel.Spec.CartBoard (cart_tick)
open RatboyModel.Spec.GbDma (ticks_per_t)
open RatboyModel.Spec.GbHdma (held)
open RatboyModel.Spec.State (Phase PExec PFetch PHalted PInterrupt PLocked PStopped)
open RatboyModel.Spec.GbIrq (GbFlagsCore clear counter_if counter_serial counter_timer due flags_of latch_serial latch_serial_if mark_due pending ppu_irqs released request)

@[simp] theorem GbClock_clear_if (x0 : GbCore P A) (x1 : Nat) :
    GbClock.clear_if (Nat.mapC f h x0) x1 = Nat.mapC f h (GbClock.clear_if x0 x1) := by
  render_nat f h GbClock.clear_if

@[simp] theorem GbClock_release_held (x0 : GbCore P A) :
    GbClock.release_held (Nat.mapC f h x0) = Nat.mapC f h (GbClock.release_held x0) := by
  render_nat f h GbClock.release_held

@[simp] theorem GbClock_with_flags (x0 : GbCore P A) (x1 : GbFlagsCore) :
    GbClock.with_flags (Nat.mapC f h x0) x1 = Nat.mapC f h (GbClock.with_flags x0 x1) := by
  render_nat f h GbClock.with_flags

@[simp] theorem GbClock_apply_ppu_irqs (x0 : GbCore P A) (x1 : Nat) (x2 : Nat) (x3 : Nat) :
    GbClock.apply_ppu_irqs (Nat.mapC f h x0) x1 x2 x3 = Nat.mapC f h (GbClock.apply_ppu_irqs x0 x1 x2 x3) := by
  render_nat f h GbClock.apply_ppu_irqs

@[simp] theorem GbClock_ppu_irqs_now (x1 : GbCore P A) (x2 : Nat) (x3 : Nat) :
    GbClock.ppu_irqs_now xB (Nat.mapC f h x1) x2 x3 = Nat.mapC f h (GbClock.ppu_irqs_now xA x1 x2 x3) := by
  render_nat f h GbClock.ppu_irqs_now

@[simp] theorem GbClock_take_ppu_irqs (x1 : GbCore P A) :
    GbClock.take_ppu_irqs xB (Nat.mapC f h x1) = Nat.mapC f h (GbClock.take_ppu_irqs xA x1) := by
  render_nat f h GbClock.take_ppu_irqs

@[simp] theorem GbClock_blit_held (x0 : GbCore P A) :
    GbClock.blit_held (Nat.mapC f h x0) = GbClock.blit_held x0 := by
  render_nat f h GbClock.blit_held

@[simp] theorem GbClock_blank_colour (x0 : GbCore P A) :
    GbClock.blank_colour (Nat.mapC f h x0) = GbClock.blank_colour x0 := by
  render_nat f h GbClock.blank_colour

@[simp] theorem GbClock_paint_blank (x1 : GbCore P A) :
    GbClock.paint_blank xB (Nat.mapC f h x1) = Nat.mapC f h (GbClock.paint_blank xA x1) := by
  render_nat f h GbClock.paint_blank

@[simp] theorem GbClock_blit (x1 : GbCore P A) :
    GbClock.blit xB (Nat.mapC f h x1) = Nat.mapC f h (GbClock.blit xA x1) := by
  render_nat f h GbClock.blit

@[simp] theorem GbClock_counter_t (x0 : GbCore P A) :
    GbClock.counter_t (Nat.mapC f h x0) = Nat.mapC f h (GbClock.counter_t x0) := by
  render_nat f h GbClock.counter_t

@[simp] theorem GbClock_frame_counted (x0 : GbCore P A) :
    GbClock.frame_counted (Nat.mapC f h x0) = Nat.mapC f h (GbClock.frame_counted x0) := by
  render_nat f h GbClock.frame_counted

@[simp] theorem GbClock_vblank_counted (x0 : GbCore P A) :
    GbClock.vblank_counted (Nat.mapC f h x0) = Nat.mapC f h (GbClock.vblank_counted x0) := by
  render_nat f h GbClock.vblank_counted

@[simp] theorem GbClock_count_vblank (x1 : GbCore P A) :
    GbClock.count_vblank xB (Nat.mapC f h x1) = Nat.mapC f h (GbClock.count_vblank xA x1) := by
  render_nat f h GbClock.count_vblank

@[simp] theorem GbClock_count_frame (x1 : GbCore P A) :
    GbClock.count_frame xB (Nat.mapC f h x1) = Nat.mapC f h (GbClock.count_frame xA x1) := by
  render_nat f h GbClock.count_frame

@[simp] theorem GbClock_frame_dot (x1 : GbCore P A) :
    GbClock.frame_dot xB (Nat.mapC f h x1) = Nat.mapC f h (GbClock.frame_dot xA x1) := by
  render_nat f h GbClock.frame_dot

@[simp] theorem GbClock_apu_dot (x1 : GbCore P A) :
    GbClock.apu_dot oB (Nat.mapC f h x1) = Nat.mapC f h (GbClock.apu_dot oA x1) := by
  render_nat f h GbClock.apu_dot

@[simp] theorem GbClock_dot (x3 : GbCore P A) :
    GbClock.dot xB cB oB (Nat.mapC f h x3) = Nat.mapC f h (GbClock.dot xA cA oA x3) := by
  render_nat f h GbClock.dot

@[simp] theorem GbClock_ticked (x0 : GbCore P A) :
    GbClock.ticked (Nat.mapC f h x0) = Nat.mapC f h (GbClock.ticked x0) := by
  render_nat f h GbClock.ticked

@[simp] theorem GbClock_dot_on_even (x3 : GbCore P A) :
    GbClock.dot_on_even xB cB oB (Nat.mapC f h x3) = Nat.mapC f h (GbClock.dot_on_even xA cA oA x3) := by
  render_nat f h GbClock.dot_on_even

@[simp] theorem GbClock_crystal (x0 : GbCore P A) :
    GbClock.crystal (Nat.mapC f h x0) = Nat.mapC f h (GbClock.crystal x0) := by
  render_nat f h GbClock.crystal

@[simp] theorem GbClock_tick (x3 : GbCore P A) :
    GbClock.tick xB cB oB (Nat.mapC f h x3) = Nat.mapC f h (GbClock.tick xA cA oA x3) := by
  render_nat f h GbClock.tick

@[simp] theorem GbClock_ticks_n (n : Nat) (x3 : GbCore P A) :
    GbClock.ticks_n n xB cB oB (Nat.mapC f h x3) = Nat.mapC f h (GbClock.ticks_n n xA cA oA x3) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold GbClock.ticks_n
    rw [ih]
    exact GbClock_tick _

@[simp] theorem GbClock_t_cycle (x3 : GbCore P A) :
    GbClock.t_cycle xB cB oB (Nat.mapC f h x3) = Nat.mapC f h (GbClock.t_cycle xA cA oA x3) := by
  render_nat f h GbClock.t_cycle

@[simp] theorem GbClock_run_t (n : Nat) (x3 : GbCore P A) :
    GbClock.run_t n xB cB oB (Nat.mapC f h x3) = Nat.mapC f h (GbClock.run_t n xA cA oA x3) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold GbClock.run_t
    rw [ih]
    exact GbClock_t_cycle _

@[simp] theorem GbClock_cgb_bit (x0 : GbCore P A) :
    GbClock.cgb_bit (Nat.mapC f h x0) = GbClock.cgb_bit x0 := by
  render_nat f h GbClock.cgb_bit

@[simp] theorem GbClock_latch_serial_g (x0 : GbCore P A) (x1 : Nat) :
    GbClock.latch_serial_g (Nat.mapC f h x0) x1 = Nat.mapC f h (GbClock.latch_serial_g x0 x1) := by
  render_nat f h GbClock.latch_serial_g

@[simp] theorem GbClock_ack_timer_g (x0 : GbCore P A) (x1 : Nat) :
    GbClock.ack_timer_g (Nat.mapC f h x0) x1 = Nat.mapC f h (GbClock.ack_timer_g x0 x1) := by
  render_nat f h GbClock.ack_timer_g

@[simp] theorem GbClock_ack_latched (x0 : GbCore P A) :
    GbClock.ack_latched (Nat.mapC f h x0) = Nat.mapC f h (GbClock.ack_latched x0) := by
  render_nat f h GbClock.ack_latched

@[simp] theorem GbClock_ack_synced (x2 : GbCore P A) :
    GbClock.ack_synced xB cB (Nat.mapC f h x2) = Nat.mapC f h (GbClock.ack_synced xA cA x2) := by
  render_nat f h GbClock.ack_synced

@[simp] theorem GbClock_ack_irq (x2 : GbCore P A) (x3 : Nat) :
    GbClock.ack_irq xB cB (Nat.mapC f h x2) x3 = Nat.mapC f h (GbClock.ack_irq xA cA x2 x3) := by
  render_nat f h GbClock.ack_irq

@[simp] theorem GbClock_held_g (x0 : GbCore P A) :
    GbClock.held_g (Nat.mapC f h x0) = GbClock.held_g x0 := by
  render_nat f h GbClock.held_g

@[simp] theorem GbClock_m_cycle_tail (x1 : GbCore P A) :
    GbClock.m_cycle_tail xB (Nat.mapC f h x1) = Nat.mapC f h (GbClock.m_cycle_tail xA x1) := by
  render_nat f h GbClock.m_cycle_tail

@[simp] theorem GbClock_halt_checking (x0 : GbCore P A) :
    GbClock.halt_checking (Nat.mapC f h x0) = GbClock.halt_checking x0 := by
  render_nat f h GbClock.halt_checking

@[simp] theorem GbClock_halt_prefetch (x0 : GbCore P A) :
    GbClock.halt_prefetch (Nat.mapC f h x0) = GbClock.halt_prefetch x0 := by
  render_nat f h GbClock.halt_prefetch

@[simp] theorem GbClock_irq_age (x1 : GbCore P A) :
    GbClock.irq_age xB (Nat.mapC f h x1) = GbClock.irq_age xA x1 := by
  render_nat f h GbClock.irq_age

/-- `early_wake` with the interrupt's age taken as a number: rewriting the age in place would make
the kernel compute with its 2^64. -/
private def early_woken {X : Type} (g : GbCore P X) (age : Nat) : GbCore P X :=
  cond (g.config.cgb || Nat.blt g.halt_cycles 2 || Nat.beq (pending g.ie g.iflag) 0) g
    (cond (Nat.ble 2 age && Nat.blt age 4)
      { g with cpu := clock g.cpu 255 (pending g.ie g.iflag) } g)

private theorem early_wake_eq {X : Type} (x0 : GbPpuPort P) (g : GbCore P X) :
    GbClock.early_wake x0 g = early_woken g (GbClock.irq_age x0 g) := by
  have e : GbClock.early_wake x0 g =
      (match (g.config.cgb || Nat.blt g.halt_cycles 2 || Nat.beq (pending g.ie g.iflag) 0) with
        | true => g
        | false => (match (Nat.ble 2 (GbClock.irq_age x0 g) && Nat.blt (GbClock.irq_age x0 g) 4) with
          | true => { g with cpu := clock g.cpu 255 (pending g.ie g.iflag) }
          | false => g)) := by
    unfold GbClock.early_wake
    rfl
  rw [e]
  unfold early_woken
  generalize GbClock.irq_age x0 g = q
  generalize (g.config.cgb || Nat.blt g.halt_cycles 2 || Nat.beq (pending g.ie g.iflag) 0) = c
  generalize (Nat.ble 2 q && Nat.blt q 4) = d
  generalize ({ g with cpu := clock g.cpu 255 (pending g.ie g.iflag) } : GbCore P X) = w
  cases c <;> cases d <;> rfl

private theorem early_woken_nat (g : GbCore P A) (q : Nat) :
    early_woken (Nat.mapC f h g) q = Nat.mapC f h (early_woken g q) := by
  unfold early_woken
  simp only [Nat.mapC_config, Nat.mapC_halt_cycles, Nat.mapC_ie, Nat.mapC_iflag, Nat.mapC_cpu]
  cases (g.config.cgb || Nat.blt g.halt_cycles 2 || Nat.beq (pending g.ie g.iflag) 0) <;>
    cases (Nat.ble 2 q && Nat.blt q 4) <;> simp only [cond_true, cond_false] <;> rfl

@[simp] theorem GbClock_early_wake (x1 : GbCore P A) :
    GbClock.early_wake xB (Nat.mapC f h x1) = Nat.mapC f h (GbClock.early_wake xA x1) := by
  rw [early_wake_eq, early_wake_eq, GbClock_irq_age, early_woken_nat]

@[simp] theorem GbClock_dmg_early_wake (x1 : GbCore P A) :
    GbClock.dmg_early_wake xB (Nat.mapC f h x1) = Nat.mapC f h (GbClock.dmg_early_wake xA x1) := by
  render_nat f h GbClock.dmg_early_wake

@[simp] theorem GbClock_shorten_pause_g (x0 : GbCore P A) :
    GbClock.shorten_pause_g (Nat.mapC f h x0) = Nat.mapC f h (GbClock.shorten_pause_g x0) := by
  render_nat f h GbClock.shorten_pause_g

end

/-! ## `GbDmaMachine` -/

section
open RatboyModel.Prelude
open RatboyModel.Spec.GbMachine (GbApuOps GbCore GbPpuCore GbPpuPort)
open RatboyModel.Spec.GbClock (held_g run_t)
open RatboyModel.Spec.Step (is_stopped leave_stop)
open RatboyModel.Spec.CartBoard (or_open read_driven)
open RatboyModel.Spec.CartHuc3 (byte_at)
open RatboyModel.Spec.GbDma (GbDmaSrc SInvalid SOff SRom SSram SVram SWram)
open RatboyModel.Spec.GbHdma (advanced_dma begun checked dest_address dest_taken due_left ended ended_dma enter_halt final_ff55 flagged leave_halt open_source pause_over paused_pause reset_irq reset_now reset_timer running_pause source_taken speed_dropped speed_noted starts_now waits_hblank)
open RatboyModel.Spec.GbConsole (div_reset put_at wram_index)
open RatboyModel.Spec.GbIrq (request)
open RatboyModel.Spec.GbTimer (apu_bit)

variable [Nat.Reads f h rA rB]

@[simp] theorem GbDmaMachine_cart_byte (x0 : GbCore P A) (x1 : Nat) :
    GbDmaMachine.cart_byte (Nat.mapC f h x0) x1 = GbDmaMachine.cart_byte x0 x1 := by
  render_nat f h GbDmaMachine.cart_byte

@[simp] theorem GbDmaMachine_dma_address (x0 : GbCore P A) (x1 : Nat) :
    GbDmaMachine.dma_address (Nat.mapC f h x0) x1 = GbDmaMachine.dma_address x0 x1 := by
  render_nat f h GbDmaMachine.dma_address

@[simp] theorem GbDmaMachine_vram_window (x1 : GbCore P A) :
    GbDmaMachine.vram_window xB (Nat.mapC f h x1) = GbDmaMachine.vram_window xA x1 := by
  render_nat f h GbDmaMachine.vram_window

@[simp] theorem GbDmaMachine_vram_source (x1 : GbCore P A) (x2 : Nat) :
    GbDmaMachine.vram_source xB (Nat.mapC f h x1) x2 = GbDmaMachine.vram_source xA x1 x2 := by
  render_nat f h GbDmaMachine.vram_source

@[simp] theorem GbDmaMachine_wram_source (x0 : GbCore P A) (x1 : Nat) :
    GbDmaMachine.wram_source (Nat.mapC f h x0) x1 = GbDmaMachine.wram_source x0 x1 := by
  render_nat f h GbDmaMachine.wram_source

@[simp] theorem GbDmaMachine_source_at (x0 : GbDmaSrc) (x2 : GbCore P A) (x3 : Nat) :
    GbDmaMachine.source_at x0 xB (Nat.mapC f h x2) x3 = GbDmaMachine.source_at x0 xA x2 x3 := by
  render_nat f h GbDmaMachine.source_at

@[simp] theorem GbDmaMachine_source_byte (x1 : GbCore P A) (x2 : Nat) :
    GbDmaMachine.source_byte xB (Nat.mapC f h x1) x2 = GbDmaMachine.source_byte xA x1 x2 := by
  render_nat f h GbDmaMachine.source_byte

@[simp] theorem GbDmaMachine_advance_g (x1 : GbCore P A) :
    GbDmaMachine.advance_g cB (Nat.mapC f h x1) = Nat.mapC f h (GbDmaMachine.advance_g cA x1) := by
  render_nat f h GbDmaMachine.advance_g

@[simp] theorem GbDmaMachine_finish_dma_g (x1 : GbCore P A) :
    GbDmaMachine.finish_dma_g cB (Nat.mapC f h x1) = Nat.mapC f h (GbDmaMachine.finish_dma_g cA x1) := by
  render_nat f h GbDmaMachine.finish_dma_g

@[simp] theorem GbDmaMachine_dma_put (x1 : GbCore P A) :
    GbDmaMachine.dma_put xB (Nat.mapC f h x1) = Nat.mapC f h (GbDmaMachine.dma_put xA x1) := by
  render_nat f h GbDmaMachine.dma_put

@[simp] theorem GbDmaMachine_dma_end (x1 : GbCore P A) :
    GbDmaMachine.dma_end cB (Nat.mapC f h x1) = Nat.mapC f h (GbDmaMachine.dma_end cA x1) := by
  render_nat f h GbDmaMachine.dma_end

@[simp] theorem GbDmaMachine_dma_stored (x2 : GbCore P A) :
    GbDmaMachine.dma_stored xB cB (Nat.mapC f h x2) = Nat.mapC f h (GbDmaMachine.dma_stored xA cA x2) := by
  render_nat f h GbDmaMachine.dma_stored

@[simp] theorem GbDmaMachine_dma_step (x2 : GbCore P A) :
    GbDmaMachine.dma_step xB cB (Nat.mapC f h x2) = Nat.mapC f h (GbDmaMachine.dma_step xA cA x2) := by
  render_nat f h GbDmaMachine.dma_step

@[simp] theorem GbDmaMachine_noted_halt (x0 : GbCore P A) :
    GbDmaMachine.noted_halt (Nat.mapC f h x0) = Nat.mapC f h (GbDmaMachine.noted_halt x0) := by
  render_nat f h GbDmaMachine.noted_halt

@[simp] theorem GbDmaMachine_dma_begin (x2 : GbCore P A) :
    GbDmaMachine.dma_begin xB cB (Nat.mapC f h x2) = Nat.mapC f h (GbDmaMachine.dma_begin xA cA x2) := by
  render_nat f h GbDmaMachine.dma_begin

@[simp] theorem GbDmaMachine_oam_put (x1 : GbCore P A) (x2 : Nat) (x3 : Nat) :
    GbDmaMachine.oam_put xB (Nat.mapC f h x1) x2 x3 = Nat.mapC f h (GbDmaMachine.oam_put xA x1 x2 x3) := by
  render_nat f h GbDmaMachine.oam_put

@[simp] theorem GbDmaMachine_hdma_stored (x2 : GbCore P A) (x3 : Nat) (x4 : Nat) :
    GbDmaMachine.hdma_stored xB cB (Nat.mapC f h x2) x3 x4 = Nat.mapC f h (GbDmaMachine.hdma_stored xA cA x2 x3 x4) := by
  render_nat f h GbDmaMachine.hdma_stored

@[simp] theorem GbDmaMachine_step_during_hdma (x2 : GbCore P A) (x3 : Nat) (x4 : Nat) :
    GbDmaMachine.step_during_hdma xB cB (Nat.mapC f h x2) x3 x4 = Nat.mapC f h (GbDmaMachine.step_during_hdma xA cA x2 x3 x4) := by
  render_nat f h GbDmaMachine.step_during_hdma

@[simp] theorem GbDmaMachine_take_request (x1 : GbCore P A) :
    GbDmaMachine.take_request xB (Nat.mapC f h x1) = Nat.mapC f h (GbDmaMachine.take_request xA x1) := by
  render_nat f h GbDmaMachine.take_request

@[simp] theorem GbDmaMachine_flag_request (x0 : GbCore P A) :
    GbDmaMachine.flag_request (Nat.mapC f h x0) = Nat.mapC f h (GbDmaMachine.flag_request x0) := by
  render_nat f h GbDmaMachine.flag_request

@[simp] theorem GbDmaMachine_poll (x1 : GbCore P A) :
    GbDmaMachine.poll xB (Nat.mapC f h x1) = Nat.mapC f h (GbDmaMachine.poll xA x1) := by
  render_nat f h GbDmaMachine.poll

@[simp] theorem GbDmaMachine_period_g (x1 : GbCore P A) :
    GbDmaMachine.period_g cB (Nat.mapC f h x1) = Nat.mapC f h (GbDmaMachine.period_g cA x1) := by
  render_nat f h GbDmaMachine.period_g

@[simp] theorem GbDmaMachine_wake_asks (x1 : GbCore P A) :
    GbDmaMachine.wake_asks xB (Nat.mapC f h x1) = GbDmaMachine.wake_asks xA x1 := by
  render_nat f h GbDmaMachine.wake_asks

@[simp] theorem GbDmaMachine_wake_period (x2 : GbCore P A) :
    GbDmaMachine.wake_period xB cB (Nat.mapC f h x2) = GbDmaMachine.wake_period xA cA x2 := by
  render_nat f h GbDmaMachine.wake_period

@[simp] theorem GbDmaMachine_left_halt (x0 : GbCore P A) (x1 : Bool) :
    GbDmaMachine.left_halt (Nat.mapC f h x0) x1 = Nat.mapC f h (GbDmaMachine.left_halt x0 x1) := by
  render_nat f h GbDmaMachine.left_halt

@[simp] theorem GbDmaMachine_halt_exit (x2 : GbCore P A) :
    GbDmaMachine.halt_exit xB cB (Nat.mapC f h x2) = Nat.mapC f h (GbDmaMachine.halt_exit xA cA x2) := by
  render_nat f h GbDmaMachine.halt_exit

@[simp] theorem GbDmaMachine_halt_entry (x0 : GbCore P A) :
    GbDmaMachine.halt_entry (Nat.mapC f h x0) = Nat.mapC f h (GbDmaMachine.halt_entry x0) := by
  render_nat f h GbDmaMachine.halt_entry

@[simp] theorem GbDmaMachine_halt_change (x2 : GbCore P A) :
    GbDmaMachine.halt_change xB cB (Nat.mapC f h x2) = Nat.mapC f h (GbDmaMachine.halt_change xA cA x2) := by
  render_nat f h GbDmaMachine.halt_change

@[simp] theorem GbDmaMachine_note_halted (x0 : GbCore P A) (x1 : Bool) :
    GbDmaMachine.note_halted (Nat.mapC f h x0) x1 = Nat.mapC f h (GbDmaMachine.note_halted x0 x1) := by
  render_nat f h GbDmaMachine.note_halted

@[simp] theorem GbDmaMachine_halt_tracked (x2 : GbCore P A) :
    GbDmaMachine.halt_tracked xB cB (Nat.mapC f h x2) = Nat.mapC f h (GbDmaMachine.halt_tracked xA cA x2) := by
  render_nat f h GbDmaMachine.halt_tracked

@[simp] theorem GbDmaMachine_track_halt (x2 : GbCore P A) :
    GbDmaMachine.track_halt xB cB (Nat.mapC f h x2) = Nat.mapC f h (GbDmaMachine.track_halt xA cA x2) := by
  render_nat f h GbDmaMachine.track_halt

@[simp] theorem GbDmaMachine_enabled_period (x2 : GbCore P A) :
    GbDmaMachine.enabled_period xB cB (Nat.mapC f h x2) = Nat.mapC f h (GbDmaMachine.enabled_period xA cA x2) := by
  render_nat f h GbDmaMachine.enabled_period

@[simp] theorem GbDmaMachine_enabled_high (x2 : GbCore P A) :
    GbDmaMachine.enabled_high xB cB (Nat.mapC f h x2) = GbDmaMachine.enabled_high xA cA x2 := by
  render_nat f h GbDmaMachine.enabled_high

@[simp] theorem GbDmaMachine_note_check (x0 : GbCore P A) (x1 : Bool) :
    GbDmaMachine.note_check (Nat.mapC f h x0) x1 = Nat.mapC f h (GbDmaMachine.note_check x0 x1) := by
  render_nat f h GbDmaMachine.note_check

@[simp] theorem GbDmaMachine_halt_check (x2 : GbCore P A) :
    GbDmaMachine.halt_check xB cB (Nat.mapC f h x2) = Nat.mapC f h (GbDmaMachine.halt_check xA cA x2) := by
  render_nat f h GbDmaMachine.halt_check

@[simp] theorem GbDmaMachine_hdma_start (x1 : GbCore P A) (x2 : Nat) :
    GbDmaMachine.hdma_start xB (Nat.mapC f h x1) x2 = Nat.mapC f h (GbDmaMachine.hdma_start xA x1 x2) := by
  render_nat f h GbDmaMachine.hdma_start

@[simp] theorem GbDmaMachine_read_source (x1 : GbCore P A) (x2 : Nat) :
    GbDmaMachine.read_source rB (Nat.mapC f h x1) x2 = GbDmaMachine.read_source rA x1 x2 := by
  render_nat f h GbDmaMachine.read_source

@[simp] theorem GbDmaMachine_took_source (x0 : GbCore P A) :
    GbDmaMachine.took_source (Nat.mapC f h x0) = Nat.mapC f h (GbDmaMachine.took_source x0) := by
  render_nat f h GbDmaMachine.took_source

@[simp] theorem GbDmaMachine_took_dest (x0 : GbCore P A) :
    GbDmaMachine.took_dest (Nat.mapC f h x0) = Nat.mapC f h (GbDmaMachine.took_dest x0) := by
  render_nat f h GbDmaMachine.took_dest

@[simp] theorem GbDmaMachine_oam_along (x2 : GbCore P A) (x3 : Nat) (x4 : Nat) (x5 : Bool) :
    GbDmaMachine.oam_along xB cB (Nat.mapC f h x2) x3 x4 x5 = Nat.mapC f h (GbDmaMachine.oam_along xA cA x2 x3 x4 x5) := by
  render_nat f h GbDmaMachine.oam_along

@[simp] theorem GbDmaMachine_vram_put (x1 : GbCore P A) (x2 : Nat) (x3 : Nat) :
    GbDmaMachine.vram_put cB (Nat.mapC f h x1) x2 x3 = Nat.mapC f h (GbDmaMachine.vram_put cA x1 x2 x3) := by
  render_nat f h GbDmaMachine.vram_put

@[simp] theorem GbDmaMachine_byte_moved (x2 : GbCore P A) (x3 : Nat) (x4 : Nat) (x5 : Nat) (x6 : Bool) :
    GbDmaMachine.byte_moved xB cB (Nat.mapC f h x2) x3 x4 x5 x6 = Nat.mapC f h (GbDmaMachine.byte_moved xA cA x2 x3 x4 x5 x6) := by
  render_nat f h GbDmaMachine.byte_moved

@[simp] theorem GbDmaMachine_copy_byte (x3 : GbCore P A) (x4 : Bool) :
    GbDmaMachine.copy_byte xB cB rB (Nat.mapC f h x3) x4 = Nat.mapC f h (GbDmaMachine.copy_byte xA cA rA x3 x4) := by
  render_nat f h GbDmaMachine.copy_byte

@[simp] theorem GbDmaMachine_copy_if (x3 : GbCore P A) (x4 : Bool) :
    GbDmaMachine.copy_if xB cB rB (Nat.mapC f h x3) x4 = Nat.mapC f h (GbDmaMachine.copy_if xA cA rA x3 x4) := by
  render_nat f h GbDmaMachine.copy_if

@[simp] theorem GbDmaMachine_window_double (x4 : GbCore P A) :
    GbDmaMachine.window_double xB cB oB rB (Nat.mapC f h x4) = Nat.mapC f h (GbDmaMachine.window_double xA cA oA rA x4) := by
  render_nat f h GbDmaMachine.window_double

@[simp] theorem GbDmaMachine_window_single (x4 : GbCore P A) :
    GbDmaMachine.window_single xB cB oB rB (Nat.mapC f h x4) = Nat.mapC f h (GbDmaMachine.window_single xA cA oA rA x4) := by
  render_nat f h GbDmaMachine.window_single

@[simp] theorem GbDmaMachine_copy_cycle (x4 : GbCore P A) :
    GbDmaMachine.copy_cycle xB cB oB rB (Nat.mapC f h x4) = Nat.mapC f h (GbDmaMachine.copy_cycle xA cA oA rA x4) := by
  render_nat f h GbDmaMachine.copy_cycle

@[simp] theorem GbDmaMachine_copy_cycle_result (x4 : GbCore P A) :
    GbDmaMachine.copy_cycle_result xB cB oB rB (Nat.mapC f h x4) = GbDmaMachine.copy_cycle_result xA cA oA rA x4 := by
  render_nat f h GbDmaMachine.copy_cycle_result

@[simp] theorem GbDmaMachine_end_request (x1 : GbCore P A) :
    GbDmaMachine.end_request xB (Nat.mapC f h x1) = Nat.mapC f h (GbDmaMachine.end_request xA x1) := by
  render_nat f h GbDmaMachine.end_request

@[simp] theorem GbDmaMachine_final_g (x0 : GbCore P A) :
    GbDmaMachine.final_g (Nat.mapC f h x0) = Nat.mapC f h (GbDmaMachine.final_g x0) := by
  render_nat f h GbDmaMachine.final_g

@[simp] theorem GbDmaMachine_off_cleared (x0 : GbCore P A) :
    GbDmaMachine.off_cleared (Nat.mapC f h x0) = Nat.mapC f h (GbDmaMachine.off_cleared x0) := by
  render_nat f h GbDmaMachine.off_cleared

@[simp] theorem GbDmaMachine_disabled (x1 : GbCore P A) :
    GbDmaMachine.disabled xB (Nat.mapC f h x1) = Nat.mapC f h (GbDmaMachine.disabled xA x1) := by
  render_nat f h GbDmaMachine.disabled

@[simp] theorem GbDmaMachine_switch_off (x1 : GbCore P A) :
    GbDmaMachine.switch_off xB (Nat.mapC f h x1) = Nat.mapC f h (GbDmaMachine.switch_off xA x1) := by
  render_nat f h GbDmaMachine.switch_off

@[simp] theorem GbDmaMachine_hdma_finish (x1 : GbCore P A) :
    GbDmaMachine.hdma_finish xB (Nat.mapC f h x1) = Nat.mapC f h (GbDmaMachine.hdma_finish xA x1) := by
  render_nat f h GbDmaMachine.hdma_finish

@[simp] theorem GbDmaMachine_woken (x1 : GbCore P A) :
    GbDmaMachine.woken xB (Nat.mapC f h x1) = Nat.mapC f h (GbDmaMachine.woken xA x1) := by
  render_nat f h GbDmaMachine.woken

@[simp] theorem GbDmaMachine_stop_wake (x1 : GbCore P A) :
    GbDmaMachine.stop_wake xB (Nat.mapC f h x1) = Nat.mapC f h (GbDmaMachine.stop_wake xA x1) := by
  render_nat f h GbDmaMachine.stop_wake

@[simp] theorem GbDmaMachine_counter_reset (x1 : GbCore P A) (x2 : Bool) :
    GbDmaMachine.counter_reset oB (Nat.mapC f h x1) x2 = Nat.mapC f h (GbDmaMachine.counter_reset oA x1 x2) := by
  render_nat f h GbDmaMachine.counter_reset

@[simp] theorem GbDmaMachine_count_reset (x0 : GbCore P A) :
    GbDmaMachine.count_reset (Nat.mapC f h x0) = Nat.mapC f h (GbDmaMachine.count_reset x0) := by
  render_nat f h GbDmaMachine.count_reset

@[simp] theorem GbDmaMachine_after_running (x1 : GbCore P A) :
    GbDmaMachine.after_running oB (Nat.mapC f h x1) = Nat.mapC f h (GbDmaMachine.after_running oA x1) := by
  render_nat f h GbDmaMachine.after_running

@[simp] theorem GbDmaMachine_pending_irqs (x0 : GbCore P A) :
    GbDmaMachine.pending_irqs (Nat.mapC f h x0) = GbDmaMachine.pending_irqs x0 := by
  render_nat f h GbDmaMachine.pending_irqs

@[simp] theorem GbDmaMachine_paused_cpu (x0 : GbCore P A) :
    GbDmaMachine.paused_cpu (Nat.mapC f h x0) = Nat.mapC f h (GbDmaMachine.paused_cpu x0) := by
  render_nat f h GbDmaMachine.paused_cpu

@[simp] theorem GbDmaMachine_paused_count (x0 : GbCore P A) (x1 : Nat) :
    GbDmaMachine.paused_count (Nat.mapC f h x0) x1 = Nat.mapC f h (GbDmaMachine.paused_count x0 x1) := by
  render_nat f h GbDmaMachine.paused_count

@[simp] theorem GbDmaMachine_after_paused (x0 : GbCore P A) :
    GbDmaMachine.after_paused (Nat.mapC f h x0) = Nat.mapC f h (GbDmaMachine.after_paused x0) := by
  render_nat f h GbDmaMachine.after_paused

@[simp] theorem GbDmaMachine_reset_later (x0 : GbCore P A) :
    GbDmaMachine.reset_later (Nat.mapC f h x0) = Nat.mapC f h (GbDmaMachine.reset_later x0) := by
  render_nat f h GbDmaMachine.reset_later

@[simp] theorem GbDmaMachine_switch_counter (x1 : GbCore P A) :
    GbDmaMachine.switch_counter oB (Nat.mapC f h x1) = Nat.mapC f h (GbDmaMachine.switch_counter oA x1) := by
  render_nat f h GbDmaMachine.switch_counter

@[simp] theorem GbDmaMachine_pc_back (x0 : GbCore P A) :
    GbDmaMachine.pc_back (Nat.mapC f h x0) = Nat.mapC f h (GbDmaMachine.pc_back x0) := by
  render_nat f h GbDmaMachine.pc_back

@[simp] theorem GbDmaMachine_prefetch_noted (x0 : GbCore P A) (x1 : Nat) :
    GbDmaMachine.prefetch_noted (Nat.mapC f h x0) x1 = Nat.mapC f h (GbDmaMachine.prefetch_noted x0 x1) := by
  render_nat f h GbDmaMachine.prefetch_noted

@[simp] theorem GbDmaMachine_prefetch_read (x1 : GbCore P A) :
    GbDmaMachine.prefetch_read rB (Nat.mapC f h x1) = Nat.mapC f h (GbDmaMachine.prefetch_read rA x1) := by
  render_nat f h GbDmaMachine.prefetch_read

@[simp] theorem GbDmaMachine_keep_prefetch (x1 : GbCore P A) :
    GbDmaMachine.keep_prefetch rB (Nat.mapC f h x1) = Nat.mapC f h (GbDmaMachine.keep_prefetch rA x1) := by
  render_nat f h GbDmaMachine.keep_prefetch

@[simp] theorem GbDmaMachine_speed_note (x0 : GbCore P A) (x1 : Bool) :
    GbDmaMachine.speed_note (Nat.mapC f h x0) x1 = Nat.mapC f h (GbDmaMachine.speed_note x0 x1) := by
  render_nat f h GbDmaMachine.speed_note

@[simp] theorem GbDmaMachine_speed_drop (x0 : GbCore P A) (x1 : Bool) :
    GbDmaMachine.speed_drop (Nat.mapC f h x0) x1 = Nat.mapC f h (GbDmaMachine.speed_drop x0 x1) := by
  render_nat f h GbDmaMachine.speed_drop

@[simp] theorem GbDmaMachine_prefetch_if (x1 : Bool) (x2 : GbCore P A) :
    GbDmaMachine.prefetch_if rB x1 (Nat.mapC f h x2) = Nat.mapC f h (GbDmaMachine.prefetch_if rA x1 x2) := by
  render_nat f h GbDmaMachine.prefetch_if

@[simp] theorem GbDmaMachine_speed_switch_after (x3 : GbCore P A) (x4 : Bool) :
    GbDmaMachine.speed_switch_after xB cB rB (Nat.mapC f h x3) x4 = Nat.mapC f h (GbDmaMachine.speed_switch_after xA cA rA x3 x4) := by
  render_nat f h GbDmaMachine.speed_switch_after

@[simp] theorem GbDmaMachine_speed_switch_polled (x3 : GbCore P A) :
    GbDmaMachine.speed_switch_polled xB cB rB (Nat.mapC f h x3) = Nat.mapC f h (GbDmaMachine.speed_switch_polled xA cA rA x3) := by
  render_nat f h GbDmaMachine.speed_switch_polled

@[simp] theorem GbDmaMachine_speed_switch (x3 : GbCore P A) :
    GbDmaMachine.speed_switch xB cB rB (Nat.mapC f h x3) = Nat.mapC f h (GbDmaMachine.speed_switch xA cA rA x3) := by
  render_nat f h GbDmaMachine.speed_switch

@[simp] theorem GbDmaMachine_flip_speed (x2 : GbCore P A) :
    GbDmaMachine.flip_speed cB oB (Nat.mapC f h x2) = Nat.mapC f h (GbDmaMachine.flip_speed cA oA x2) := by
  render_nat f h GbDmaMachine.flip_speed

@[simp] theorem GbDmaMachine_switch_speed (x4 : GbCore P A) :
    GbDmaMachine.switch_speed xB cB oB rB (Nat.mapC f h x4) = Nat.mapC f h (GbDmaMachine.switch_speed xA cA oA rA x4) := by
  render_nat f h GbDmaMachine.switch_speed

@[simp] theorem GbDmaMachine_stop_entered (x1 : GbCore P A) :
    GbDmaMachine.stop_entered xB (Nat.mapC f h x1) = Nat.mapC f h (GbDmaMachine.stop_entered xA x1) := by
  render_nat f h GbDmaMachine.stop_entered

@[simp] theorem GbDmaMachine_enter_stop (x2 : GbCore P A) :
    GbDmaMachine.enter_stop xB oB (Nat.mapC f h x2) = Nat.mapC f h (GbDmaMachine.enter_stop xA oA x2) := by
  render_nat f h GbDmaMachine.enter_stop

@[simp] theorem GbDmaMachine_new_stop (x4 : GbCore P A) :
    GbDmaMachine.new_stop xB cB oB rB (Nat.mapC f h x4) = Nat.mapC f h (GbDmaMachine.new_stop xA cA oA rA x4) := by
  render_nat f h GbDmaMachine.new_stop

@[simp] theorem GbDmaMachine_in_stop (x4 : GbCore P A) :
    GbDmaMachine.in_stop xB cB oB rB (Nat.mapC f h x4) = Nat.mapC f h (GbDmaMachine.in_stop xA cA oA rA x4) := by
  render_nat f h GbDmaMachine.in_stop

@[simp] theorem GbDmaMachine_after_clock (x4 : GbCore P A) :
    GbDmaMachine.after_clock xB cB oB rB (Nat.mapC f h x4) = Nat.mapC f h (GbDmaMachine.after_clock xA cA oA rA x4) := by
  render_nat f h GbDmaMachine.after_clock

end

/-! ## `GbBusMachine` -/

section
open RatboyModel.Prelude
open RatboyModel.Spec.GbMachine (GbApuOps GbCore GbPpuCore GbPpuPort)
open RatboyModel.Spec.GbClock (cgb_bit latch_serial_g take_ppu_irqs)
open RatboyModel.Spec.GbDmaMachine (GbBusReads cart_byte poll)
open RatboyModel.Spec.CartBoard (cart_write)
open RatboyModel.Spec.GbDma (GbDmaSrc SInvalid SOff SRom SSram SVram SWram busy in_conflict_area read_key1 write)
open RatboyModel.Spec.GbHdma (GbReq RqGeneral RqHblank address stopped_by)
open RatboyModel.Spec.GbConsole (GbIoCore byte_at compat_hidden div_reset ff50_acts ff50_compat ff50_mode joypad_if joypad_read joypad_seen joypad_selected latched_armed latched_ff75 latched_key0 latched_plain latched_rp latched_svbk lines_now ppu_owned is_ppu_register put_at read_io read_sc unusable_index wram_index write_sc)
open RatboyModel.Spec.GbIrq (register_read written_ie written_if written_serial written_timer write_if_ahead write_if_timer write_if_value)
open RatboyModel.Spec.GbTimer (write_div)

variable [Nat.Reads f h rA rB]

@[simp] theorem GbBusMachine_joypad_update (x0 : GbCore P A) :
    GbBusMachine.joypad_update (Nat.mapC f h x0) = Nat.mapC f h (GbBusMachine.joypad_update x0) := by
  render_nat f h GbBusMachine.joypad_update

@[simp] theorem GbBusMachine_joypad_write (x0 : GbCore P A) (x1 : Nat) :
    GbBusMachine.joypad_write (Nat.mapC f h x0) x1 = Nat.mapC f h (GbBusMachine.joypad_write x0 x1) := by
  render_nat f h GbBusMachine.joypad_write

@[simp] theorem GbBusMachine_boot_mapped_at (x0 : GbCore P A) (x1 : Nat) :
    GbBusMachine.boot_mapped_at (Nat.mapC f h x0) x1 = GbBusMachine.boot_mapped_at x0 x1 := by
  render_nat f h GbBusMachine.boot_mapped_at

@[simp] theorem GbBusMachine_rom_byte (x0 : GbCore P A) (x1 : Nat) :
    GbBusMachine.rom_byte (Nat.mapC f h x0) x1 = GbBusMachine.rom_byte x0 x1 := by
  render_nat f h GbBusMachine.rom_byte

@[simp] theorem GbBusMachine_read_unusable (x0 : GbCore P A) (x1 : Nat) :
    GbBusMachine.read_unusable (Nat.mapC f h x0) x1 = GbBusMachine.read_unusable x0 x1 := by
  render_nat f h GbBusMachine.read_unusable

@[simp] theorem GbBusMachine_io_of (x1 : GbCore P A) (x2 : Nat) :
    GbBusMachine.io_of oB (Nat.mapC f h x1) x2 = GbBusMachine.io_of oA x1 x2 := by
  render_nat f h GbBusMachine.io_of

@[simp] theorem GbBusMachine_read_high (x1 : GbCore P A) (x2 : Nat) :
    GbBusMachine.read_high oB (Nat.mapC f h x1) x2 = GbBusMachine.read_high oA x1 x2 := by
  render_nat f h GbBusMachine.read_high

@[simp] theorem GbBusMachine_read_other (x1 : GbCore P A) (x2 : Nat) :
    GbBusMachine.read_other oB (Nat.mapC f h x1) x2 = GbBusMachine.read_other oA x1 x2 := by
  render_nat f h GbBusMachine.read_other

@[simp] theorem GbBusMachine_hidden (x0 : GbCore P A) (x1 : Nat) :
    GbBusMachine.hidden (Nat.mapC f h x0) x1 = GbBusMachine.hidden x0 x1 := by
  render_nat f h GbBusMachine.hidden

@[simp] theorem GbBusMachine_ppu_read (x1 : GbCore P A) (x2 : Nat) :
    GbBusMachine.ppu_read cB (Nat.mapC f h x1) x2 = Nat.mapC f h (GbBusMachine.ppu_read cA x1 x2) := by
  render_nat f h GbBusMachine.ppu_read

@[simp] theorem GbBusMachine_oam_read_asked (x1 : GbCore P A) :
    GbBusMachine.oam_read_asked cB (Nat.mapC f h x1) = Nat.mapC f h (GbBusMachine.oam_read_asked cA x1) := by
  render_nat f h GbBusMachine.oam_read_asked

@[simp] theorem GbBusMachine_read_plain (x1 : GbCore P A) (x2 : Nat) :
    GbBusMachine.read_plain cB (Nat.mapC f h x1) x2 = Nat.mapC f h (GbBusMachine.read_plain cA x1 x2) := by
  render_nat f h GbBusMachine.read_plain

@[simp] theorem GbBusMachine_read_plain_result (x2 : GbCore P A) (x3 : Nat) :
    GbBusMachine.read_plain_result cB oB (Nat.mapC f h x2) x3 = GbBusMachine.read_plain_result cA oA x2 x3 := by
  render_nat f h GbBusMachine.read_plain_result

/-- The bus reads of the mapped state agree too. -/
instance reads_rnat : Nat.Reads f h (GbBusMachine.reads cA oA) (GbBusMachine.reads cB oB) :=
  { other := fun g a => by simp [GbBusMachine.reads]
    plain := fun g a => by simp [GbBusMachine.reads]
    result := fun g a => by simp [GbBusMachine.reads] }

@[simp] theorem GbBusMachine_conflict_wram (x0 : GbCore P A) (x1 : Nat) :
    GbBusMachine.conflict_wram (Nat.mapC f h x0) x1 = GbBusMachine.conflict_wram x0 x1 := by
  render_nat f h GbBusMachine.conflict_wram

@[simp] theorem GbBusMachine_set_oam_at (x1 : GbCore P A) (x2 : Nat) (x3 : Nat) :
    GbBusMachine.set_oam_at xB (Nat.mapC f h x1) x2 x3 = Nat.mapC f h (GbBusMachine.set_oam_at xA x1 x2 x3) := by
  render_nat f h GbBusMachine.set_oam_at

@[simp] theorem GbBusMachine_conflict_from_wram (x0 : GbCore P A) (x1 : Nat) :
    GbBusMachine.conflict_from_wram (Nat.mapC f h x0) x1 = GbBusMachine.conflict_from_wram x0 x1 := by
  render_nat f h GbBusMachine.conflict_from_wram

@[simp] theorem GbBusMachine_conflict_read (x1 : GbCore P A) (x2 : Nat) :
    GbBusMachine.conflict_read xB (Nat.mapC f h x1) x2 = Nat.mapC f h (GbBusMachine.conflict_read xA x1 x2) := by
  render_nat f h GbBusMachine.conflict_read

@[simp] theorem GbBusMachine_conflict_read_result (x1 : GbCore P A) (x2 : Nat) :
    GbBusMachine.conflict_read_result xB (Nat.mapC f h x1) x2 = GbBusMachine.conflict_read_result xA x1 x2 := by
  render_nat f h GbBusMachine.conflict_read_result

@[simp] theorem GbBusMachine_conflict_write_cgb (x1 : GbCore P A) (x2 : Nat) (x3 : Nat) :
    GbBusMachine.conflict_write_cgb xB (Nat.mapC f h x1) x2 x3 = Nat.mapC f h (GbBusMachine.conflict_write_cgb xA x1 x2 x3) := by
  render_nat f h GbBusMachine.conflict_write_cgb

@[simp] theorem GbBusMachine_conflict_write (x1 : GbCore P A) (x2 : Nat) (x3 : Nat) :
    GbBusMachine.conflict_write xB (Nat.mapC f h x1) x2 x3 = Nat.mapC f h (GbBusMachine.conflict_write xA x1 x2 x3) := by
  render_nat f h GbBusMachine.conflict_write

@[simp] theorem GbBusMachine_write5_stop (x1 : GbCore P A) (x2 : Nat) :
    GbBusMachine.write5_stop xB (Nat.mapC f h x1) x2 = Nat.mapC f h (GbBusMachine.write5_stop xA x1 x2) := by
  render_nat f h GbBusMachine.write5_stop

@[simp] theorem GbBusMachine_off_started (x0 : GbCore P A) :
    GbBusMachine.off_started (Nat.mapC f h x0) = Nat.mapC f h (GbBusMachine.off_started x0) := by
  render_nat f h GbBusMachine.off_started

@[simp] theorem GbBusMachine_general_asked (x0 : GbCore P A) :
    GbBusMachine.general_asked (Nat.mapC f h x0) = Nat.mapC f h (GbBusMachine.general_asked x0) := by
  render_nat f h GbBusMachine.general_asked

@[simp] theorem GbBusMachine_hblank_on (x2 : GbCore P A) :
    GbBusMachine.hblank_on xB cB (Nat.mapC f h x2) = Nat.mapC f h (GbBusMachine.hblank_on xA cA x2) := by
  render_nat f h GbBusMachine.hblank_on

@[simp] theorem GbBusMachine_write5_new (x2 : GbCore P A) (x3 : Nat) :
    GbBusMachine.write5_new xB cB (Nat.mapC f h x2) x3 = Nat.mapC f h (GbBusMachine.write5_new xA cA x2 x3) := by
  render_nat f h GbBusMachine.write5_new

@[simp] theorem GbBusMachine_ff55_taken (x0 : GbCore P A) (x1 : Nat) :
    GbBusMachine.ff55_taken (Nat.mapC f h x0) x1 = Nat.mapC f h (GbBusMachine.ff55_taken x0 x1) := by
  render_nat f h GbBusMachine.ff55_taken

@[simp] theorem GbBusMachine_write5 (x2 : GbCore P A) (x3 : Nat) :
    GbBusMachine.write5 xB cB (Nat.mapC f h x2) x3 = Nat.mapC f h (GbBusMachine.write5 xA cA x2 x3) := by
  render_nat f h GbBusMachine.write5

@[simp] theorem GbBusMachine_hdma_write (x2 : GbCore P A) (x3 : Nat) (x4 : Nat) :
    GbBusMachine.hdma_write xB cB (Nat.mapC f h x2) x3 x4 = Nat.mapC f h (GbBusMachine.hdma_write xA cA x2 x3 x4) := by
  render_nat f h GbBusMachine.hdma_write

@[simp] theorem GbBusMachine_lcd_off_noted (x0 : GbCore P A) :
    GbBusMachine.lcd_off_noted (Nat.mapC f h x0) = Nat.mapC f h (GbBusMachine.lcd_off_noted x0) := by
  render_nat f h GbBusMachine.lcd_off_noted

@[simp] theorem GbBusMachine_lcd_turned_on (x2 : GbCore P A) :
    GbBusMachine.lcd_turned_on xB cB (Nat.mapC f h x2) = Nat.mapC f h (GbBusMachine.lcd_turned_on xA cA x2) := by
  render_nat f h GbBusMachine.lcd_turned_on

@[simp] theorem GbBusMachine_unusable_asked (x1 : GbCore P A) :
    GbBusMachine.unusable_asked cB (Nat.mapC f h x1) = Nat.mapC f h (GbBusMachine.unusable_asked cA x1) := by
  render_nat f h GbBusMachine.unusable_asked

@[simp] theorem GbBusMachine_write_unusable (x1 : GbCore P A) (x2 : Nat) (x3 : Nat) :
    GbBusMachine.write_unusable cB (Nat.mapC f h x1) x2 x3 = Nat.mapC f h (GbBusMachine.write_unusable cA x1 x2 x3) := by
  render_nat f h GbBusMachine.write_unusable

@[simp] theorem GbBusMachine_if_synced (x1 : GbCore P A) :
    GbBusMachine.if_synced cB (Nat.mapC f h x1) = Nat.mapC f h (GbBusMachine.if_synced cA x1) := by
  render_nat f h GbBusMachine.if_synced

@[simp] theorem GbBusMachine_if_timed (x0 : GbCore P A) :
    GbBusMachine.if_timed (Nat.mapC f h x0) = Nat.mapC f h (GbBusMachine.if_timed x0) := by
  render_nat f h GbBusMachine.if_timed

@[simp] theorem GbBusMachine_if_flagged (x2 : GbCore P A) :
    GbBusMachine.if_flagged xB cB (Nat.mapC f h x2) = Nat.mapC f h (GbBusMachine.if_flagged xA cA x2) := by
  render_nat f h GbBusMachine.if_flagged

@[simp] theorem GbBusMachine_if_stored (x0 : GbCore P A) (x1 : Nat) :
    GbBusMachine.if_stored (Nat.mapC f h x0) x1 = Nat.mapC f h (GbBusMachine.if_stored x0 x1) := by
  render_nat f h GbBusMachine.if_stored

@[simp] theorem GbBusMachine_write_if (x2 : GbCore P A) (x3 : Nat) :
    GbBusMachine.write_if xB cB (Nat.mapC f h x2) x3 = Nat.mapC f h (GbBusMachine.write_if xA cA x2 x3) := by
  render_nat f h GbBusMachine.write_if

@[simp] theorem GbBusMachine_div_written (x1 : GbCore P A) :
    GbBusMachine.div_written oB (Nat.mapC f h x1) = Nat.mapC f h (GbBusMachine.div_written oA x1) := by
  render_nat f h GbBusMachine.div_written

@[simp] theorem GbBusMachine_timer_written (x0 : GbCore P A) (x1 : Nat) (x2 : Nat) :
    GbBusMachine.timer_written (Nat.mapC f h x0) x1 x2 = Nat.mapC f h (GbBusMachine.timer_written x0 x1 x2) := by
  render_nat f h GbBusMachine.timer_written

@[simp] theorem GbBusMachine_write_irq_register (x3 : GbCore P A) (x4 : Nat) (x5 : Nat) :
    GbBusMachine.write_irq_register xB cB oB (Nat.mapC f h x3) x4 x5 = Nat.mapC f h (GbBusMachine.write_irq_register xA cA oA x3 x4 x5) := by
  render_nat f h GbBusMachine.write_irq_register

@[simp] theorem GbBusMachine_write_latch (x0 : GbCore P A) (x1 : Nat) (x2 : Nat) :
    GbBusMachine.write_latch (Nat.mapC f h x0) x1 x2 = Nat.mapC f h (GbBusMachine.write_latch x0 x1 x2) := by
  render_nat f h GbBusMachine.write_latch

@[simp] theorem GbBusMachine_unmapped (x1 : GbCore P A) (x2 : Nat) :
    GbBusMachine.unmapped xB (Nat.mapC f h x1) x2 = Nat.mapC f h (GbBusMachine.unmapped xA x1 x2) := by
  render_nat f h GbBusMachine.unmapped

@[simp] theorem GbBusMachine_write_ff50 (x1 : GbCore P A) (x2 : Nat) :
    GbBusMachine.write_ff50 xB (Nat.mapC f h x1) x2 = Nat.mapC f h (GbBusMachine.write_ff50 xA x1 x2) := by
  render_nat f h GbBusMachine.write_ff50

@[simp] theorem GbBusMachine_dma_written (x0 : GbCore P A) (x1 : Nat) :
    GbBusMachine.dma_written (Nat.mapC f h x0) x1 = Nat.mapC f h (GbBusMachine.dma_written x0 x1) := by
  render_nat f h GbBusMachine.dma_written

@[simp] theorem GbBusMachine_serial_written (x0 : GbCore P A) (x1 : Nat) :
    GbBusMachine.serial_written (Nat.mapC f h x0) x1 = Nat.mapC f h (GbBusMachine.serial_written x0 x1) := by
  render_nat f h GbBusMachine.serial_written

@[simp] theorem GbBusMachine_sb_written (x0 : GbCore P A) (x1 : Nat) :
    GbBusMachine.sb_written (Nat.mapC f h x0) x1 = Nat.mapC f h (GbBusMachine.sb_written x0 x1) := by
  render_nat f h GbBusMachine.sb_written

@[simp] theorem GbBusMachine_write_hdma_port (x2 : GbCore P A) (x3 : Nat) (x4 : Nat) :
    GbBusMachine.write_hdma_port xB cB (Nat.mapC f h x2) x3 x4 = Nat.mapC f h (GbBusMachine.write_hdma_port xA cA x2 x3 x4) := by
  render_nat f h GbBusMachine.write_hdma_port

@[simp] theorem GbBusMachine_write_io (x3 : GbCore P A) (x4 : Nat) (x5 : Nat) :
    GbBusMachine.write_io xB cB oB (Nat.mapC f h x3) x4 x5 = Nat.mapC f h (GbBusMachine.write_io xA cA oA x3 x4 x5) := by
  render_nat f h GbBusMachine.write_io

@[simp] theorem GbBusMachine_cart_written (x0 : GbCore P A) (x1 : Nat) (x2 : Nat) :
    GbBusMachine.cart_written (Nat.mapC f h x0) x1 x2 = Nat.mapC f h (GbBusMachine.cart_written x0 x1 x2) := by
  render_nat f h GbBusMachine.cart_written

@[simp] theorem GbBusMachine_ppu_written (x1 : GbCore P A) (x2 : Nat) (x3 : Nat) :
    GbBusMachine.ppu_written cB (Nat.mapC f h x1) x2 x3 = Nat.mapC f h (GbBusMachine.ppu_written cA x1 x2 x3) := by
  render_nat f h GbBusMachine.ppu_written

@[simp] theorem GbBusMachine_ppu_register_written (x2 : GbCore P A) (x3 : Nat) (x4 : Nat) :
    GbBusMachine.ppu_register_written xB cB (Nat.mapC f h x2) x3 x4 = Nat.mapC f h (GbBusMachine.ppu_register_written xA cA x2 x3 x4) := by
  render_nat f h GbBusMachine.ppu_register_written

@[simp] theorem GbBusMachine_wram_written (x0 : GbCore P A) (x1 : Nat) (x2 : Nat) :
    GbBusMachine.wram_written (Nat.mapC f h x0) x1 x2 = Nat.mapC f h (GbBusMachine.wram_written x0 x1 x2) := by
  render_nat f h GbBusMachine.wram_written

@[simp] theorem GbBusMachine_hram_written (x0 : GbCore P A) (x1 : Nat) (x2 : Nat) :
    GbBusMachine.hram_written (Nat.mapC f h x0) x1 x2 = Nat.mapC f h (GbBusMachine.hram_written x0 x1 x2) := by
  render_nat f h GbBusMachine.hram_written

@[simp] theorem GbBusMachine_write_plain (x3 : GbCore P A) (x4 : Nat) (x5 : Nat) :
    GbBusMachine.write_plain xB cB oB (Nat.mapC f h x3) x4 x5 = Nat.mapC f h (GbBusMachine.write_plain xA cA oA x3 x4 x5) := by
  render_nat f h GbBusMachine.write_plain

@[simp] theorem GbBusMachine_dma_hides (x0 : GbCore P A) (x1 : Nat) :
    GbBusMachine.dma_hides (Nat.mapC f h x0) x1 = GbBusMachine.dma_hides x0 x1 := by
  render_nat f h GbBusMachine.dma_hides

@[simp] theorem GbBusMachine_dma_clashes (x0 : GbCore P A) (x1 : Nat) :
    GbBusMachine.dma_clashes (Nat.mapC f h x0) x1 = GbBusMachine.dma_clashes x0 x1 := by
  render_nat f h GbBusMachine.dma_clashes

@[simp] theorem GbBusMachine_cpu_read (x2 : GbCore P A) (x3 : Nat) :
    GbBusMachine.cpu_read xB cB (Nat.mapC f h x2) x3 = Nat.mapC f h (GbBusMachine.cpu_read xA cA x2 x3) := by
  render_nat f h GbBusMachine.cpu_read

@[simp] theorem GbBusMachine_cpu_read_result (x3 : GbCore P A) (x4 : Nat) :
    GbBusMachine.cpu_read_result xB cB oB (Nat.mapC f h x3) x4 = GbBusMachine.cpu_read_result xA cA oA x3 x4 := by
  render_nat f h GbBusMachine.cpu_read_result

@[simp] theorem GbBusMachine_cpu_write (x3 : GbCore P A) (x4 : Nat) (x5 : Nat) :
    GbBusMachine.cpu_write xB cB oB (Nat.mapC f h x3) x4 x5 = Nat.mapC f h (GbBusMachine.cpu_write xA cA oA x3 x4 x5) := by
  render_nat f h GbBusMachine.cpu_write

@[simp] theorem GbBusMachine_sent_byte (x0 : GbCore P A) (x1 : Nat) (x2 : Nat) :
    GbBusMachine.sent_byte (Nat.mapC f h x0) x1 x2 = GbBusMachine.sent_byte x0 x1 x2 := by
  render_nat f h GbBusMachine.sent_byte

end

/-! ## `GbCycle` -/

section
open RatboyModel.Prelude
open RatboyModel.Spec.CartBoard (cart_tick power_cycle)
open RatboyModel.Spec.CartState (CartCore)
open RatboyModel.Spec.GbConsole (off_cycles off_dots off_frames off_tick_phase off_ticks_count)
open RatboyModel.Spec.State (Access AIdle ARead AWrite Core Phase PExec PFetch PHalted PInterrupt PLocked PStopped)
open RatboyModel.Spec.Step (acked clock is_fetch is_halted is_stopped)
open RatboyModel.Spec.GbMachine (GbApuOps GbCore GbPpuCore GbPpuPort)
open RatboyModel.Spec.GbClock (ack_irq dmg_early_wake halt_checking halt_prefetch m_cycle_tail run_t shorten_pause_g)
open RatboyModel.Spec.GbDmaMachine (after_clock copy_cycle copy_cycle_result dma_begin halt_check hdma_finish hdma_start stop_wake track_halt)
open RatboyModel.Spec.GbBusMachine (cpu_read cpu_read_result cpu_write joypad_update reads sent_byte)
open RatboyModel.Spec.GbHdma (GbReq RqGeneral RqHblank RqNone)

variable [Nat.Reads f h rA rB]

@[simp] theorem GbCycle_shown_lines (x0 : GbCore P A) :
    GbCycle.shown_lines (Nat.mapC f h x0) = GbCycle.shown_lines x0 := by
  render_nat f h GbCycle.shown_lines

@[simp] theorem GbCycle_irq_dropped (x0 : GbCore P A) :
    GbCycle.irq_dropped (Nat.mapC f h x0) = Nat.mapC f h (GbCycle.irq_dropped x0) := by
  render_nat f h GbCycle.irq_dropped

@[simp] theorem GbCycle_checked_cycle (x2 : GbCore P A) :
    GbCycle.checked_cycle xB cB (Nat.mapC f h x2) = Nat.mapC f h (GbCycle.checked_cycle xA cA x2) := by
  render_nat f h GbCycle.checked_cycle

@[simp] theorem GbCycle_cpu_lines (x2 : GbCore P A) :
    GbCycle.cpu_lines xB cB (Nat.mapC f h x2) = GbCycle.cpu_lines xA cA x2 := by
  render_nat f h GbCycle.cpu_lines

@[simp] theorem GbCycle_cpu_clocked (x0 : GbCore P A) (x1 : Nat) (x2 : Nat) :
    GbCycle.cpu_clocked (Nat.mapC f h x0) x1 x2 = Nat.mapC f h (GbCycle.cpu_clocked x0 x1 x2) := by
  render_nat f h GbCycle.cpu_clocked

@[simp] theorem GbCycle_prefetched_at_halt (x0 : GbCore P A) (x1 : Nat) :
    GbCycle.prefetched_at_halt (Nat.mapC f h x0) x1 = Nat.mapC f h (GbCycle.prefetched_at_halt x0 x1) := by
  render_nat f h GbCycle.prefetched_at_halt

@[simp] theorem GbCycle_halt_prefetched (x0 : GbCore P A) (x1 : Bool) (x2 : Nat) :
    GbCycle.halt_prefetched (Nat.mapC f h x0) x1 x2 = Nat.mapC f h (GbCycle.halt_prefetched x0 x1 x2) := by
  render_nat f h GbCycle.halt_prefetched

@[simp] theorem GbCycle_clock_cpu (x2 : GbCore P A) (x3 : Nat) :
    GbCycle.clock_cpu xB cB (Nat.mapC f h x2) x3 = Nat.mapC f h (GbCycle.clock_cpu xA cA x2 x3) := by
  render_nat f h GbCycle.clock_cpu

@[simp] theorem GbCycle_cpu_acked (x0 : GbCore P A) :
    GbCycle.cpu_acked (Nat.mapC f h x0) = Nat.mapC f h (GbCycle.cpu_acked x0) := by
  render_nat f h GbCycle.cpu_acked

@[simp] theorem GbCycle_ack_if (x2 : GbCore P A) (x3 : Option Nat) :
    GbCycle.ack_if xB cB (Nat.mapC f h x2) x3 = Nat.mapC f h (GbCycle.ack_if xA cA x2 x3) := by
  render_nat f h GbCycle.ack_if

@[simp] theorem GbCycle_acknowledge (x2 : GbCore P A) :
    GbCycle.acknowledge xB cB (Nat.mapC f h x2) = Nat.mapC f h (GbCycle.acknowledge xA cA x2) := by
  render_nat f h GbCycle.acknowledge

@[simp] theorem GbCycle_complete_cpu (x3 : GbCore P A) (x4 : Nat) :
    GbCycle.complete_cpu xB cB oB (Nat.mapC f h x3) x4 = Nat.mapC f h (GbCycle.complete_cpu xA cA oA x3 x4) := by
  render_nat f h GbCycle.complete_cpu

@[simp] theorem GbCycle_bugged (x1 : GbCore P A) (x2 : Nat) (x3 : Nat) :
    GbCycle.bugged cB (Nat.mapC f h x1) x2 x3 = Nat.mapC f h (GbCycle.bugged cA x1 x2 x3) := by
  render_nat f h GbCycle.bugged

@[simp] theorem GbCycle_bug_of_access (x1 : Access) (x2 : GbCore P A) :
    GbCycle.bug_of_access cB x1 (Nat.mapC f h x2) = Nat.mapC f h (GbCycle.bug_of_access cA x1 x2) := by
  render_nat f h GbCycle.bug_of_access

@[simp] theorem GbCycle_bug_of_idu (x1 : Option Nat) (x2 : GbCore P A) :
    GbCycle.bug_of_idu cB x1 (Nat.mapC f h x2) = Nat.mapC f h (GbCycle.bug_of_idu cA x1 x2) := by
  render_nat f h GbCycle.bug_of_idu

@[simp] theorem GbCycle_oam_bug_access (x1 : Access) (x2 : GbCore P A) :
    GbCycle.oam_bug_access cB x1 (Nat.mapC f h x2) = Nat.mapC f h (GbCycle.oam_bug_access cA x1 x2) := by
  render_nat f h GbCycle.oam_bug_access

@[simp] theorem GbCycle_dmg_oam_bug (x1 : Access) (x2 : GbCore P A) :
    GbCycle.dmg_oam_bug cB x1 (Nat.mapC f h x2) = Nat.mapC f h (GbCycle.dmg_oam_bug cA x1 x2) := by
  render_nat f h GbCycle.dmg_oam_bug

@[simp] theorem GbCycle_accessed (x3 : Access) (x4 : Bool) (x5 : GbCore P A) :
    GbCycle.accessed xB cB oB x3 x4 (Nat.mapC f h x5) = Nat.mapC f h (GbCycle.accessed xA cA oA x3 x4 x5) := by
  render_nat f h GbCycle.accessed

@[simp] theorem GbCycle_access_data (x3 : Access) (x4 : Bool) (x5 : GbCore P A) :
    GbCycle.access_data xB cB oB x3 x4 (Nat.mapC f h x5) = GbCycle.access_data xA cA oA x3 x4 x5 := by
  render_nat f h GbCycle.access_data

@[simp] theorem GbCycle_access_sent (x0 : Access) (x1 : GbCore P A) :
    GbCycle.access_sent x0 (Nat.mapC f h x1) = GbCycle.access_sent x0 x1 := by
  render_nat f h GbCycle.access_sent

@[simp] theorem GbCycle_count_fetch (x0 : GbCore P A) :
    GbCycle.count_fetch (Nat.mapC f h x0) = Nat.mapC f h (GbCycle.count_fetch x0) := by
  render_nat f h GbCycle.count_fetch

@[simp] theorem GbCycle_take_prefetch (x0 : GbCore P A) :
    GbCycle.take_prefetch (Nat.mapC f h x0) = Nat.mapC f h (GbCycle.take_prefetch x0) := by
  render_nat f h GbCycle.take_prefetch

@[simp] theorem GbCycle_prefetch_waits (x0 : GbCore P A) :
    GbCycle.prefetch_waits (Nat.mapC f h x0) = GbCycle.prefetch_waits x0 := by
  render_nat f h GbCycle.prefetch_waits

@[simp] theorem GbCycle_taken_if (x0 : Bool) (x1 : GbCore P A) :
    GbCycle.taken_if x0 (Nat.mapC f h x1) = Nat.mapC f h (GbCycle.taken_if x0 x1) := by
  render_nat f h GbCycle.taken_if

@[simp] theorem GbCycle_dma_stepped (x2 : GbCore P A) :
    GbCycle.dma_stepped xB cB (Nat.mapC f h x2) = Nat.mapC f h (GbCycle.dma_stepped xA cA x2) := by
  render_nat f h GbCycle.dma_stepped

@[simp] theorem GbCycle_before_access (x2 : GbCore P A) :
    GbCycle.before_access xB cB (Nat.mapC f h x2) = Nat.mapC f h (GbCycle.before_access xA cA x2) := by
  render_nat f h GbCycle.before_access

@[simp] theorem GbCycle_cpu_access_with (x3 : Access) (x4 : Bool) (x5 : GbCore P A) :
    GbCycle.cpu_access_with xB cB oB x3 x4 (Nat.mapC f h x5) = Nat.mapC f h (GbCycle.cpu_access_with xA cA oA x3 x4 x5) := by
  render_nat f h GbCycle.cpu_access_with

@[simp] theorem GbCycle_cpu_access (x3 : GbCore P A) :
    GbCycle.cpu_access xB cB oB (Nat.mapC f h x3) = Nat.mapC f h (GbCycle.cpu_access xA cA oA x3) := by
  render_nat f h GbCycle.cpu_access

@[simp] theorem GbCycle_cpu_access_sent (x2 : GbCore P A) :
    GbCycle.cpu_access_sent xB cB (Nat.mapC f h x2) = GbCycle.cpu_access_sent xA cA x2 := by
  render_nat f h GbCycle.cpu_access_sent

@[simp] theorem GbCycle_counted_cycle (x0 : GbCore P A) :
    GbCycle.counted_cycle (Nat.mapC f h x0) = Nat.mapC f h (GbCycle.counted_cycle x0) := by
  render_nat f h GbCycle.counted_cycle

@[simp] theorem GbCycle_prologue (x2 : GbCore P A) :
    GbCycle.prologue xB cB (Nat.mapC f h x2) = Nat.mapC f h (GbCycle.prologue xA cA x2) := by
  render_nat f h GbCycle.prologue

@[simp] theorem GbCycle_serves (x0 : GbCore P A) :
    GbCycle.serves (Nat.mapC f h x0) = GbCycle.serves x0 := by
  render_nat f h GbCycle.serves

@[simp] theorem GbCycle_stall_step (x2 : GbCore P A) :
    GbCycle.stall_step xB cB (Nat.mapC f h x2) = Nat.mapC f h (GbCycle.stall_step xA cA x2) := by
  render_nat f h GbCycle.stall_step

@[simp] theorem GbCycle_woken_cycle (x2 : GbCore P A) :
    GbCycle.woken_cycle xB cB (Nat.mapC f h x2) = Nat.mapC f h (GbCycle.woken_cycle xA cA x2) := by
  render_nat f h GbCycle.woken_cycle

@[simp] theorem GbCycle_body_cpu (x3 : GbCore P A) :
    GbCycle.body_cpu xB cB oB (Nat.mapC f h x3) = Nat.mapC f h (GbCycle.body_cpu xA cA oA x3) := by
  render_nat f h GbCycle.body_cpu

@[simp] theorem GbCycle_body_after (x3 : GbCore P A) :
    GbCycle.body_after xB cB oB (Nat.mapC f h x3) = Nat.mapC f h (GbCycle.body_after xA cA oA x3) := by
  render_nat f h GbCycle.body_after

@[simp] theorem GbCycle_body_runs (x2 : GbCore P A) :
    GbCycle.body_runs xB cB (Nat.mapC f h x2) = GbCycle.body_runs xA cA x2 := by
  render_nat f h GbCycle.body_runs

@[simp] theorem GbCycle_body_sent (x2 : GbCore P A) :
    GbCycle.body_sent xB cB (Nat.mapC f h x2) = GbCycle.body_sent xA cA x2 := by
  render_nat f h GbCycle.body_sent

@[simp] theorem GbCycle_with_short_flags (x0 : GbCore P A) :
    GbCycle.with_short_flags (Nat.mapC f h x0) = Nat.mapC f h (GbCycle.with_short_flags x0) := by
  render_nat f h GbCycle.with_short_flags

@[simp] theorem GbCycle_bytes_done (x1 : GbCore P A) :
    GbCycle.bytes_done xB (Nat.mapC f h x1) = Nat.mapC f h (GbCycle.bytes_done xA x1) := by
  render_nat f h GbCycle.bytes_done

@[simp] theorem GbCycle_window_done (x1 : Bool) (x2 : GbCore P A) :
    GbCycle.window_done xB x1 (Nat.mapC f h x2) = Nat.mapC f h (GbCycle.window_done xA x1 x2) := by
  render_nat f h GbCycle.window_done

@[simp] theorem GbCycle_window (x3 : GbCore P A) :
    GbCycle.window xB cB oB (Nat.mapC f h x3) = Nat.mapC f h (GbCycle.window xA cA oA x3) := by
  render_nat f h GbCycle.window

@[simp] theorem GbCycle_resume_cleared (x0 : GbCore P A) :
    GbCycle.resume_cleared (Nat.mapC f h x0) = Nat.mapC f h (GbCycle.resume_cleared x0) := by
  render_nat f h GbCycle.resume_cleared

@[simp] theorem GbCycle_stepped_if (x2 : Bool) (x3 : GbCore P A) :
    GbCycle.stepped_if xB cB x2 (Nat.mapC f h x3) = Nat.mapC f h (GbCycle.stepped_if xA cA x2 x3) := by
  render_nat f h GbCycle.stepped_if

@[simp] theorem GbCycle_resume_step (x2 : GbCore P A) :
    GbCycle.resume_step xB cB (Nat.mapC f h x2) = Nat.mapC f h (GbCycle.resume_step xA cA x2) := by
  render_nat f h GbCycle.resume_step

@[simp] theorem GbCycle_resume_run (x3 : GbCore P A) :
    GbCycle.resume_run xB cB oB (Nat.mapC f h x3) = Nat.mapC f h (GbCycle.resume_run xA cA oA x3) := by
  render_nat f h GbCycle.resume_run

@[simp] theorem GbCycle_tail_resumed (x0 : GbCore P A) :
    GbCycle.tail_resumed (Nat.mapC f h x0) = Nat.mapC f h (GbCycle.tail_resumed x0) := by
  render_nat f h GbCycle.tail_resumed

@[simp] theorem GbCycle_tail_cycle (x3 : GbCore P A) :
    GbCycle.tail_cycle xB cB oB (Nat.mapC f h x3) = Nat.mapC f h (GbCycle.tail_cycle xA cA oA x3) := by
  render_nat f h GbCycle.tail_cycle

@[simp] theorem GbCycle_hdma_cycle (x3 : GbCore P A) :
    GbCycle.hdma_cycle xB cB oB (Nat.mapC f h x3) = Nat.mapC f h (GbCycle.hdma_cycle xA cA oA x3) := by
  render_nat f h GbCycle.hdma_cycle

@[simp] theorem GbCycle_fetch_from_halt (x0 : GbCore P A) :
    GbCycle.fetch_from_halt (Nat.mapC f h x0) = GbCycle.fetch_from_halt x0 := by
  render_nat f h GbCycle.fetch_from_halt

@[simp] theorem GbCycle_service_read (x2 : Access) (x3 : GbCore P A) :
    GbCycle.service_read xB cB x2 (Nat.mapC f h x3) = Nat.mapC f h (GbCycle.service_read xA cA x2 x3) := by
  render_nat f h GbCycle.service_read

@[simp] theorem GbCycle_service_data (x3 : Access) (x4 : GbCore P A) :
    GbCycle.service_data xB cB oB x3 (Nat.mapC f h x4) = GbCycle.service_data xA cA oA x3 x4 := by
  render_nat f h GbCycle.service_data

@[simp] theorem GbCycle_service_fetch (x2 : GbCore P A) :
    GbCycle.service_fetch xB cB (Nat.mapC f h x2) = Nat.mapC f h (GbCycle.service_fetch xA cA x2) := by
  render_nat f h GbCycle.service_fetch

@[simp] theorem GbCycle_service_byte (x3 : GbCore P A) :
    GbCycle.service_byte xB cB oB (Nat.mapC f h x3) = GbCycle.service_byte xA cA oA x3 := by
  render_nat f h GbCycle.service_byte

@[simp] theorem GbCycle_service_start (x3 : GbCore P A) :
    GbCycle.service_start xB cB oB (Nat.mapC f h x3) = Nat.mapC f h (GbCycle.service_start xA cA oA x3) := by
  render_nat f h GbCycle.service_start

@[simp] theorem GbCycle_m_cycle_hdma (x3 : GbCore P A) :
    GbCycle.m_cycle_hdma xB cB oB (Nat.mapC f h x3) = Nat.mapC f h (GbCycle.m_cycle_hdma xA cA oA x3) := by
  render_nat f h GbCycle.m_cycle_hdma

@[simp] theorem GbCycle_m_cycle_run (x3 : GbCore P A) (x4 : Bool) :
    GbCycle.m_cycle_run xB cB oB (Nat.mapC f h x3) x4 = Nat.mapC f h (GbCycle.m_cycle_run xA cA oA x3 x4) := by
  render_nat f h GbCycle.m_cycle_run

@[simp] theorem GbCycle_m_cycle (x3 : GbCore P A) :
    GbCycle.m_cycle xB cB oB (Nat.mapC f h x3) = Nat.mapC f h (GbCycle.m_cycle xA cA oA x3) := by
  render_nat f h GbCycle.m_cycle

@[simp] theorem GbCycle_m_cycle_sent (x2 : GbCore P A) :
    GbCycle.m_cycle_sent xB cB (Nat.mapC f h x2) = GbCycle.m_cycle_sent xA cA x2 := by
  render_nat f h GbCycle.m_cycle_sent

@[simp] theorem GbCycle_crystal_off (x0 : GbCore P A) :
    GbCycle.crystal_off (Nat.mapC f h x0) = GbCycle.crystal_off x0 := by
  render_nat f h GbCycle.crystal_off

@[simp] theorem GbCycle_off_cycle (x0 : GbCore P A) :
    GbCycle.off_cycle (Nat.mapC f h x0) = Nat.mapC f h (GbCycle.off_cycle x0) := by
  render_nat f h GbCycle.off_cycle

@[simp] theorem GbCycle_buttons_set (x0 : GbCore P A) (x1 : Nat) :
    GbCycle.buttons_set (Nat.mapC f h x0) x1 = Nat.mapC f h (GbCycle.buttons_set x0 x1) := by
  render_nat f h GbCycle.buttons_set

@[simp] theorem GbCycle_cut (x0 : GbCore P A) :
    GbCycle.cut (Nat.mapC f h x0) = Nat.mapC f h (GbCycle.cut x0) := by
  render_nat f h GbCycle.cut

@[simp] theorem GbCycle_powered_cycle (x3 : Bool) (x4 : GbCore P A) :
    GbCycle.powered_cycle xB cB oB x3 (Nat.mapC f h x4) = Nat.mapC f h (GbCycle.powered_cycle xA cA oA x3 x4) := by
  render_nat f h GbCycle.powered_cycle

@[simp] theorem GbCycle_oam_bug_unless (x1 : Access) (x2 : GbCore P A) :
    GbCycle.oam_bug_unless cB x1 (Nat.mapC f h x2) = Nat.mapC f h (GbCycle.oam_bug_unless cA x1 x2) := by
  render_nat f h GbCycle.oam_bug_unless

end

/-! ## `GbBoot` -/

section
open RatboyModel.Prelude
open RatboyModel.Spec.State (Core)
open RatboyModel.Spec.Step (with_regs)
open RatboyModel.Spec.CartState (CartCore)
open RatboyModel.Spec.CartBoard (header_byte)
open RatboyModel.Spec.CartHuc3 (byte_at)
open RatboyModel.Spec.GbConsole (GbRegsCore post_boot_regs)
open RatboyModel.Spec.GbMachine (GbCore)

open RatboyModel.Spec.GbBoot (GbBootChoice)

@[simp] theorem GbBoot_apply_io_regs (x0 : GbCore P A) (x1 : List Nat) (x2 : P) (x3 : List Nat) :
    GbBoot.apply_io_regs (Nat.mapC f h x0) x1 (f x2) x3 = Nat.mapC f h (GbBoot.apply_io_regs x0 x1 x2 x3) := by
  render_nat f h GbBoot.apply_io_regs

@[simp] theorem GbBoot_apply_io (x0 : GbCore P A) (x1 : List Nat) (x2 : P) :
    GbBoot.apply_io (Nat.mapC f h x0) x1 (f x2) = Nat.mapC f h (GbBoot.apply_io x0 x1 x2) := by
  render_nat f h GbBoot.apply_io

@[simp] theorem GbBoot_dmg_cartridge (x0 : GbCore P A) :
    GbBoot.dmg_cartridge (Nat.mapC f h x0) = GbBoot.dmg_cartridge x0 := by
  render_nat f h GbBoot.dmg_cartridge

@[simp] theorem GbBoot_mode_byte (x0 : GbCore P A) (x1 : Bool) :
    GbBoot.mode_byte (Nat.mapC f h x0) x1 = GbBoot.mode_byte x0 x1 := by
  render_nat f h GbBoot.mode_byte

@[simp] theorem GbBoot_header_choice (x0 : GbCore P A) :
    GbBoot.header_choice (Nat.mapC f h x0) = GbBoot.header_choice x0 := by
  render_nat f h GbBoot.header_choice

@[simp] theorem GbBoot_started (x0 : GbCore P A) (x1 : Bool) (x2 : GbBootChoice) :
    GbBoot.started (Nat.mapC f h x0) x1 x2 = Nat.mapC f h (GbBoot.started x0 x1 x2) := by
  render_nat f h GbBoot.started

@[simp] theorem GbBoot_filled (x0 : GbCore P A) (x1 : Bool) (x2 : GbBootChoice) (x3 : P) :
    GbBoot.filled (Nat.mapC f h x0) x1 x2 (f x3) = Nat.mapC f h (GbBoot.filled x0 x1 x2 x3) := by
  render_nat f h GbBoot.filled

@[simp] theorem GbBoot_finished (x0 : GbCore P A) (x1 : Bool) (x2 : P) (x3 : A) :
    GbBoot.finished (Nat.mapC f h x0) x1 (f x2) (h x3) = Nat.mapC f h (GbBoot.finished x0 x1 x2 x3) := by
  render_nat f h GbBoot.finished

@[simp] theorem GbBoot_post_boot (x0 : GbCore P A) (x1 : P) (x2 : A) :
    GbBoot.post_boot (Nat.mapC f h x0) (f x1) (h x2) = Nat.mapC f h (GbBoot.post_boot x0 x1 x2) := by
  render_nat f h GbBoot.post_boot

end

/-! ## `GbPower` -/

section
open RatboyModel.Prelude
open RatboyModel.Spec.GbMachine (GbCore)
open RatboyModel.Spec.GbBoot (apply_io post_boot put_from)
open RatboyModel.Spec.GbConsole (joypad_power_on resets_after serial_idle)
open RatboyModel.Spec.GbDma (idle)
open RatboyModel.Spec.GbHdma (RqNone)
open RatboyModel.Spec.GbTimer (RIdle TimerCore)
open RatboyModel.Spec.State (Core)
open RatboyModel.Spec.Step (power_on)
open RatboyModel.Spec.CartBoard (power_cycle)
open RatboyModel.Spec.CartHuc3 (byte_at)

open RatboyModel.Spec.GbBoot (GbBootChoice)

@[simp] theorem GbPower_fresh (x0 : GbCore P A) (x1 : P) (x2 : A) :
    GbPower.fresh (Nat.mapC f h x0) (f x1) (h x2) = Nat.mapC f h (GbPower.fresh x0 x1 x2) := by
  render_nat f h GbPower.fresh

@[simp] theorem GbPower_started (x0 : GbCore P A) (x1 : P) (x2 : A) :
    GbPower.started (Nat.mapC f h x0) (f x1) (h x2) = Nat.mapC f h (GbPower.started x0 x1 x2) := by
  render_nat f h GbPower.started

@[simp] theorem GbPower_booted_up (x0 : GbCore P A) (x1 : P) (x2 : A) :
    GbPower.booted_up (Nat.mapC f h x0) (f x1) (h x2) = Nat.mapC f h (GbPower.booted_up x0 x1 x2) := by
  render_nat f h GbPower.booted_up

@[simp] theorem GbPower_power_up (x0 : GbCore P A) (x1 : P) (x2 : A) :
    GbPower.power_up (Nat.mapC f h x0) (f x1) (h x2) = Nat.mapC f h (GbPower.power_up x0 x1 x2) := by
  render_nat f h GbPower.power_up

end

/-! ## The whole cycle -/

section
open RatboyModel.Spec.GbCycle

variable (uA : GbCore P A → GbCore P A) (uB : GbCore Q B → GbCore Q B)
  (hu : ∀ s, uB (Nat.mapC f h s) = Nat.mapC f h (uA s))

include hu in
private theorem settled_nat (s : GbCore P A) (power : Bool) :
    GbCycle.settled uB (Nat.mapC f h s) power = Nat.mapC f h (GbCycle.settled uA s power) := by
  have e : ∀ {R X : Type} (u : GbCore R X → GbCore R X) (t : GbCore R X),
      GbCycle.settled u t power = (match t.powered with
        | true => (match power with | true => t | false => GbCycle.cut t)
        | false => (match power with | true => u t | false => t)) := fun _ _ => rfl
  rw [e, e, Nat.mapC_powered]
  cases s.powered <;> cases power
  · rfl
  · exact hu s
  · exact GbCycle_cut s
  · rfl

include hu in
/-- **`cycle` commutes with the change of chips**, given that powering up does. -/
theorem cycle_nat (g : GbCore P A) (buttons : Nat) (power : Bool) :
    GbCycle.cycle xB cB oB uB (Nat.mapC f h g) buttons power =
      Nat.mapC f h (GbCycle.cycle xA cA oA uA g buttons power) := by
  have u : ∀ {R X : Type} (x : GbPpuPort R) (c : GbPpuCore R) (o : GbApuOps X)
      (up : GbCore R X → GbCore R X) (t : GbCore R X),
      GbCycle.cycle x c o up t buttons power =
        GbCycle.powered_cycle x c o power (GbCycle.settled up (GbCycle.buttons_set t buttons) power) :=
    fun _ _ _ _ _ => rfl
  rw [u, u, GbCycle_buttons_set, settled_nat uA uB hu]
  exact GbCycle_powered_cycle _ _

include hu in
/-- The serial byte a cycle starts to send does not depend on the chips' states. -/
theorem cycle_sent_nat [Nat.CoreAgrees f cA cB] [PortAgrees f xA xB] (g : GbCore P A) (buttons : Nat)
    (power : Bool) :
    GbCycle.cycle_sent xB cB uB (Nat.mapC f h g) buttons power =
      GbCycle.cycle_sent xA cA uA g buttons power := by
  cases power
  · rfl
  have u : ∀ {R X : Type} (x : GbPpuPort R) (c : GbPpuCore R) (up : GbCore R X → GbCore R X)
      (t : GbCore R X), GbCycle.cycle_sent x c up t buttons true =
        GbCycle.m_cycle_sent x c (GbCycle.settled up (GbCycle.buttons_set t buttons) true) :=
    fun _ _ _ _ => rfl
  rw [u, u, GbCycle_buttons_set, settled_nat uA uB hu]
  exact GbCycle_m_cycle_sent _

end

#print axioms cycle_nat
#print axioms cycle_sent_nat

end Ratboy.Machine.Link.RNat
