/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.ReachObs
import RatboyModel.Ppu.Port
import RatboyModel.Machine.ReachBoot
/-! The concrete PPU draws (`render = true`) from power-on: no operation the console calls changes
the switch (the boot turns it off and back on). -/

namespace Ratboy.Machine.Reach

open Ratboy.Gb Ratboy.Ppu Ratboy.Machine.Link

private theorem r_load_go (bg obj : ByteArray) (n i : Nat) (p : Ppu) :
    (Ppu.load_palettes_go bg obj n i p).render = p.render := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Ppu.load_palettes_go
    dsimp only
    rw [ih]
    repeat' split
    all_goals rfl

private theorem r_load_extra (b : ByteArray) (n i : Nat) (q : Ppu) :
    (Ppu.load_extra_oam_go b n i q).render = q.render := by
  induction n generalizing i q with
  | zero => rfl
  | succ n ih =>
    unfold Ppu.load_extra_oam_go
    split
    · exact ih _ _
    · rfl

private theorem r_dot (p : Ppu) (v : Video) : (Ppu.dot p v).1.render = p.render := by
  unfold Ppu.dot
  dsimp only
  split <;> rfl

/-- **The console's PPU operations keep the render switch.** -/
theorem unit_render : ObsLaws (P := Ppu.Unit) (fun u => u.ppu.render) where
  dot u := r_dot u.ppu u.video
  set_halted _ _ := rfl
  set_stopped _ _ := rfl
  set_hdma_in_progress _ _ := rfl
  irq_lines _ := rfl
  take_hdma _ := rfl
  dma_write u i v := by
    show (Ppu.dma_write u.ppu i v).render = u.ppu.render
    unfold Ppu.dma_write; split <;> rfl
  set_oam _ _ := rfl
  set_vram _ _ := rfl
  load_extra_oam u b := by
    show (Ppu.load_extra_oam u.ppu b).render = u.ppu.render
    unfold Ppu.load_extra_oam
    exact r_load_extra _ _ _ _
  load_palettes u a b := by
    show (Ppu.load_palettes u.ppu a b).render = u.ppu.render
    unfold Ppu.load_palettes
    exact r_load_go a b 64 0 u.ppu
  set_compat u b := by
    show (Ppu.set_compat u.ppu b).render = u.ppu.render
    unfold Ppu.set_compat
    dsimp only
    split <;> rfl
  read _ _ := rfl
  write u a v := by
    show (Ppu.write u.ppu a v).render = u.ppu.render
    unfold Ppu.write
    dsimp only
    split <;> rfl
  oam_read_blocked _ := rfl
  oam_write_blocked _ := rfl
  sync_ahead _ _ := rfl
  hdma_period _ := rfl
  enable_hdma _ := rfl
  disable_hdma _ := rfl
  set_oam_dma _ _ := rfl
  set_double_speed u b := by
    show (Ppu.set_double_speed u.ppu b).render = u.ppu.render
    unfold Ppu.set_double_speed
    split <;> rfl
  oam_bug _ _ _ := rfl
  paint _ _ := rfl

/-! ## Power-on and the cycle -/

variable {A : Type} [MachineApu A]

private theorem rd_write (u : Ppu.Unit) (a : UInt16) (v : UInt8) :
    (PpuPort.write u a v).ppu.render = u.ppu.render := unit_render.write u a v

private theorem rd_fresh_ppu (cgb : Bool) (init : InitData) :
    (fresh_ppu cgb init : Ppu.Unit).ppu.render = true := by
  have z : (PpuPort.power_on cgb : Ppu.Unit).ppu.render = true := by
    show (Ppu.power_on cgb).render = true
    unfold Ppu.power_on Ppu.with_chip
    rfl
  unfold fresh_ppu
  dsimp only
  have o : ∀ (u : Ppu.Unit) (b : ByteArray), (PpuPort.set_oam u b).ppu.render = u.ppu.render :=
    fun _ _ => rfl
  have v : ∀ (u : Ppu.Unit) (b : ByteArray), (PpuPort.set_vram u b).ppu.render = u.ppu.render :=
    fun _ _ => rfl
  have e : ∀ (u : Ppu.Unit) (b : ByteArray), (PpuPort.load_extra_oam u b).ppu.render = u.ppu.render :=
    unit_render.load_extra_oam
  rw [e, o, v]
  exact z

private theorem rd_boot_lcd (u : Ppu.Unit) (n : Nat) : (PpuPort.boot_lcd u n).ppu.render = true := rfl

private theorem rd_boot_ppu (g : Gb Ppu.Unit A) (c : BootChoice) (dmg : Bool) :
    (boot_ppu g c dmg).ppu.ppu.render = true := by
  unfold boot_ppu
  dsimp only
  exact rd_boot_lcd _ _

private theorem rd_post_boot (g : Gb Ppu.Unit A) : (post_boot g).ppu.ppu.render = true := by
  have f : ∀ (x : Gb Ppu.Unit A) (b : Bool) (c : BootChoice),
      (boot_finish x b c).ppu.ppu.render = x.ppu.ppu.render := by
    intro x b c
    have k : (boot_finish x b c).ppu =
        PpuPort.set_compat x.ppu (x.config.is_cgb && x.key0 &&& 0x04 != 0) := by
      unfold boot_finish; dsimp only; repeat' split
      all_goals rfl
    rw [k]
    exact unit_render.set_compat _ _
  unfold post_boot
  dsimp only
  rw [f]
  exact rd_boot_ppu _ _ _

private theorem rd_apply_io (g : Gb Ppu.Unit A) (init : InitData) :
    (apply_io g init).ppu.ppu.render = g.ppu.ppu.render := by
  have f : ∀ (l : List UInt16) (p : Ppu.Unit),
      (l.foldl (fun p a => PpuPort.write p a (init.io.get! (a &&& 0xFF).toNat)) p).ppu.render
        = p.ppu.render := by
    intro l
    induction l with
    | nil => intro p; rfl
    | cons a l ih => intro p; rw [List.foldl_cons, ih, rd_write]
  have io : ∀ h : Gb Ppu.Unit A, (apply_io_ppu h init).ppu.ppu.render = h.ppu.ppu.render := by
    intro h
    unfold apply_io_ppu
    dsimp only
    split
    · exact (unit_render.load_palettes _ _ _).trans (f _ _)
    · exact f _ _
  unfold apply_io
  dsimp only
  exact io _

private theorem rd_started (g : Gb Ppu.Unit A) (init : InitData) (has : Bool)
    (h : g.ppu.ppu.render = true) :
    (if !has then post_boot (apply_io g init) else apply_io g init).ppu.ppu.render = true := by
  cases has
  · exact rd_post_boot _
  · exact (rd_apply_io _ _).trans h

set_option maxRecDepth 100000 in
theorem fresh_render (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn)
    (counters : Counters) :
    (fresh cart boot init config counters : Gb Ppu.Unit A).ppu.ppu.render = true := by
  unfold fresh
  dsimp only
  refine rd_started _ init _ ?_
  have k := rd_fresh_ppu config.is_cgb init
  generalize (fresh_ppu config.is_cgb init : Ppu.Unit) = p0 at k ⊢
  exact k

theorem power_on_render (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn) :
    (Gb.power_on cart boot init config : Gb Ppu.Unit A).ppu.ppu.render = true :=
  fresh_render _ _ _ _ _

theorem cycle_render (i : Input) (g : Gb Ppu.Unit A) (out : Gb.Output) (ok : g.ppu.ppu.render = true) :
    (Gb.cycle Clock.m_cycle g i out).1.ppu.ppu.render = true := by
  have up : ∀ h : Gb Ppu.Unit A, (power_up h).ppu.ppu.render = g.ppu.ppu.render := fun h => by
    rw [ok]
    unfold power_up
    exact fresh_render _ _ _ _ _
  exact (cycle_obs unit_render g i out up).trans ok

#print axioms cycle_render
#print axioms power_on_render

end Ratboy.Machine.Reach
