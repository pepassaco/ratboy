/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.ReachDmaFlag
import RatboyModel.Machine.ReachBoot
import RatboyModel.Ppu.KeepAll
import RatboyModel.Ppu.Port
import RatboyModel.Machine.ReachRender
/-! With no OAM DMA under way the concrete PPU's DMA flag is off, at power-on and after every
`Machine.cycle`. -/

namespace Ratboy.Machine.Reach

open Ratboy.Gb Ratboy.Ppu Ratboy.Machine.Link
open DmaFlag (FlagLaws DmaOk cycle_dmaok)

private theorem i_dot (p : Ppu) (v : Video) : (Ppu.dot p v).1.oam_dma = p.oam_dma := by
  have e : (Ppu.dot p v).1.toCore = (Ppu.dot_core p.toCore v).1 := Ppu.dot_toCore p v
  show (Ppu.dot p v).1.toCore.oam_dma = p.toCore.oam_dma
  rw [e, Ppu.dot_core_kh]

private theorem i_set (p : Ppu) (on : Bool) : (Ppu.set_oam_dma p on).oam_dma = on := by
  unfold Ppu.set_oam_dma
  dsimp only
  split
  · rename_i h
    exact (eq_of_beq h).symm
  · rw [Ppu.refresh_ev_next_kh]
    split
    · rw [Lcd.set_ev_kh]; rfl
    · rfl

/-- **`FlagLaws` for the concrete PPU's OAM-DMA flag.** -/
theorem unit_oam : FlagLaws (P := Ppu.Unit) (fun u => u.ppu.oam_dma) where
  dot u := i_dot u.ppu u.video
  set_halted _ _ := rfl
  set_stopped _ _ := rfl
  set_hdma_in_progress _ _ := rfl
  irq_lines _ := rfl
  take_hdma _ := rfl
  dma_write u i v := (Ppu.dma_write_od u.ppu i v).1
  set_oam _ _ := rfl
  set_vram _ _ := rfl
  load_extra_oam u b := (Ppu.load_extra_oam_od u.ppu b).1
  load_palettes u a b := (Ppu.load_palettes_od u.ppu a b).1
  set_compat u b := (Ppu.set_compat_od u.ppu b).1
  read u a := (Ppu.read_od u.ppu a).1
  write u a v := (Ppu.write_od u.ppu a v).1
  oam_read_blocked u := (Ppu.oam_read_blocked_od u.ppu).1
  oam_write_blocked u := (Ppu.oam_write_blocked_od u.ppu).1
  sync_ahead u n := (Ppu.sync_ahead_od u.ppu n u.video).1
  hdma_period u := (Ppu.hdma_period_od u.ppu).1
  enable_hdma u := (Ppu.enable_hdma_od u.ppu).1
  disable_hdma u := (Ppu.disable_hdma_od u.ppu).1
  set_oam_dma u b := i_set u.ppu b
  set_double_speed u b := (Ppu.set_double_speed_od u.ppu b).1
  oam_bug u a k := (Ppu.oam_bug_od u.ppu a k).1
  paint _ _ := rfl

variable {A : Type} [MachineApu A]

private theorem of_write (u : Ppu.Unit) (a : UInt16) (v : UInt8) :
    (PpuPort.write u a v).ppu.oam_dma = u.ppu.oam_dma := unit_oam.write u a v

private theorem of_fresh_ppu (cgb : Bool) (init : InitData) :
    (fresh_ppu cgb init : Ppu.Unit).ppu.oam_dma = false := by
  have z : (PpuPort.power_on cgb : Ppu.Unit).ppu.oam_dma = false := by
    show (Ppu.power_on cgb).oam_dma = false
    unfold Ppu.power_on Ppu.with_chip
    dsimp only
    refine (Palette.power_on_palettes_kh _).trans ?_
    rfl
  unfold fresh_ppu
  dsimp only
  have o : ∀ (u : Ppu.Unit) (b : ByteArray), (PpuPort.set_oam u b).ppu.oam_dma = u.ppu.oam_dma :=
    fun _ _ => rfl
  have v : ∀ (u : Ppu.Unit) (b : ByteArray), (PpuPort.set_vram u b).ppu.oam_dma = u.ppu.oam_dma :=
    fun _ _ => rfl
  have e : ∀ (u : Ppu.Unit) (b : ByteArray), (PpuPort.load_extra_oam u b).ppu.oam_dma = u.ppu.oam_dma :=
    unit_oam.load_extra_oam
  rw [e, o, v]
  exact z

private theorem of_dots (n : Nat) (p : Ppu) (v : Video) : (Ppu.Unit.dots n p v).oam_dma = p.oam_dma := by
  induction n generalizing p v with
  | zero => rfl
  | succ n ih =>
    show (Ppu.Unit.dots n (Ppu.dot p v).1 (Ppu.dot p v).2).oam_dma = _
    rw [ih, i_dot]

private theorem of_boot_lcd (u : Ppu.Unit) (n : Nat) : (PpuPort.boot_lcd u n).ppu.oam_dma = u.ppu.oam_dma := by
  have sr : ∀ (x : Ppu) (on : Bool), (Ppu.set_render x on).oam_dma = x.oam_dma := fun x on => by
    unfold Ppu.set_render
    dsimp only
    split <;> rfl
  let q := Ppu.write (Ppu.set_render u.ppu false) 0xFF40 0x91
  have r : (PpuPort.boot_lcd u n).ppu.oam_dma = (Ppu.Unit.dots n q Video.new).oam_dma := sr _ _
  rw [r, of_dots]
  exact (Ppu.write_od _ _ _).1.trans (sr _ _)

private theorem of_palette (u : Ppu.Unit) (spec : UInt16) (index : UInt8) (colours : List UInt16) :
    (write_palette u spec index colours).ppu.oam_dma = u.ppu.oam_dma := by
  unfold write_palette
  dsimp only
  generalize colours.zipIdx = l
  induction l generalizing u with
  | nil => rfl
  | cons c l ih =>
    rw [List.foldl_cons, ih, of_write, of_write, of_write, of_write]

private theorem of_boot_ppu (g : Gb Ppu.Unit A) (c : BootChoice) (dmg : Bool) :
    (boot_ppu g c dmg).ppu.ppu.oam_dma = g.ppu.ppu.oam_dma := by
  unfold boot_ppu
  dsimp only
  rw [of_boot_lcd]
  split
  · rw [of_write, of_write, of_palette, of_palette, of_palette, of_write]
    exact of_write _ _ _
  · exact of_write _ _ _

private theorem of_post_boot (g : Gb Ppu.Unit A) :
    (post_boot g).ppu.ppu.oam_dma = g.ppu.ppu.oam_dma := by
  have s : ∀ (x : Gb Ppu.Unit A) (b : Bool) (c : BootChoice), (boot_start x b c).ppu = x.ppu :=
    fun x b c => by unfold boot_start; dsimp only; repeat' split
                    all_goals rfl
  have cl : ∀ x : Gb Ppu.Unit A, (boot_clear x).ppu.ppu.oam_dma = x.ppu.ppu.oam_dma := fun x => by
    unfold boot_clear
    dsimp only
    exact (unit_oam.load_palettes _ _ _).trans rfl
  have m : ∀ (x : Gb Ppu.Unit A) (b : Bool) (t : UInt8),
      (boot_memory x b t).ppu.ppu.oam_dma = x.ppu.ppu.oam_dma :=
    fun x b t => by unfold boot_memory; dsimp only; rfl
  have f : ∀ (x : Gb Ppu.Unit A) (b : Bool) (c : BootChoice),
      (boot_finish x b c).ppu.ppu.oam_dma = x.ppu.ppu.oam_dma := by
    intro x b c
    have k : (boot_finish x b c).ppu =
        PpuPort.set_compat x.ppu (x.config.is_cgb && x.key0 &&& 0x04 != 0) := by
      unfold boot_finish; dsimp only; repeat' split
      all_goals rfl
    rw [k]
    exact unit_oam.set_compat _ _
  unfold post_boot
  dsimp only
  rw [f, of_boot_ppu, m]
  split
  · rw [cl, s]
  · rw [s]

private theorem of_apply_io (g : Gb Ppu.Unit A) (init : InitData) :
    (apply_io g init).ppu.ppu.oam_dma = g.ppu.ppu.oam_dma := by
  have f : ∀ (l : List UInt16) (p : Ppu.Unit),
      (l.foldl (fun p a => PpuPort.write p a (init.io.get! (a &&& 0xFF).toNat)) p).ppu.oam_dma
        = p.ppu.oam_dma := by
    intro l
    induction l with
    | nil => intro p; rfl
    | cons a l ih => intro p; rw [List.foldl_cons, ih, of_write]
  have io : ∀ h : Gb Ppu.Unit A, (apply_io_ppu h init).ppu.ppu.oam_dma = h.ppu.ppu.oam_dma := by
    intro h
    unfold apply_io_ppu
    dsimp only
    split
    · exact (unit_oam.load_palettes _ _ _).trans (f _ _)
    · exact f _ _
  unfold apply_io
  dsimp only
  exact io _

private theorem of_started (g : Gb Ppu.Unit A) (init : InitData) (has : Bool)
    (h : g.ppu.ppu.oam_dma = false) :
    (if !has then post_boot (apply_io g init) else apply_io g init).ppu.ppu.oam_dma = false := by
  cases has
  · exact (of_post_boot _).trans ((of_apply_io _ _).trans h)
  · exact (of_apply_io _ _).trans h

set_option maxRecDepth 100000 in
/-- A console that has just been built has the flag off. -/
theorem fresh_oam_off (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn)
    (counters : Counters) :
    (fresh cart boot init config counters : Gb Ppu.Unit A).ppu.ppu.oam_dma = false := by
  unfold fresh
  dsimp only
  refine of_started _ init _ ?_
  have k := of_fresh_ppu config.is_cgb init
  generalize (fresh_ppu config.is_cgb init : Ppu.Unit) = p0 at k ⊢
  exact k

/-- No transfer, no flag. -/
def IdleOk (g : Gb Ppu.Unit A) : Prop := g.dma.running = false → g.ppu.ppu.oam_dma = false

theorem power_on_idle (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn) :
    IdleOk (Gb.power_on cart boot init config : Gb Ppu.Unit A) :=
  fun _ => fresh_oam_off _ _ _ _ _

theorem cycle_idle (i : Input) (g : Gb Ppu.Unit A) (out : Gb.Output) (ok : IdleOk g) :
    IdleOk (Gb.cycle Clock.m_cycle g i out).1 := by
  have to : ∀ h : Gb Ppu.Unit A, IdleOk h → DmaOk (fun u => u.ppu.oam_dma) h := fun h k f => by
    cases r : h.dma.running
    · exact absurd ((k r).symm.trans f) (by simp)
    · rfl
  have up : ∀ h : Gb Ppu.Unit A, DmaOk (fun u => u.ppu.oam_dma) (power_up h) := fun h f => by
    have z : (power_up h).ppu.ppu.oam_dma = false := by
      unfold power_up
      exact fresh_oam_off _ _ _ _ _
    exact absurd (z.symm.trans f) (by simp)
  have k := cycle_dmaok unit_oam g i out up (to g ok)
  intro r
  cases f : (Gb.cycle Clock.m_cycle g i out).1.ppu.ppu.oam_dma
  · rfl
  · exact absurd ((k f).symm.trans r) (by simp)

#print axioms cycle_idle
#print axioms power_on_idle

end Ratboy.Machine.Reach
