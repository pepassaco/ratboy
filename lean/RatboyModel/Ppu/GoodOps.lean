/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.GoodPpu
namespace Ratboy.Ppu.GoodPpu
open Ratboy.Gb Ratboy.Ppu Ratboy.Ppu.CatchUp Ratboy.Ppu.GoodDot Ratboy.Quick.Behind

/-! ## Erasure of the fields the invariant does not read

`Good` reads only the timing, LCD, render, FIFO and sprite fields; the palettes, the memories and
`cgb_dmg` are erased. Two display units that agree outside the erased fields (and in `render`,
`fifo`) are both `Good` or both not, so the operations below only have to prove that agreement. -/

/-- The core with the palettes, the memories and `cgb_dmg` erased. -/
def EraseC (c : Core) : Core :=
  { c with bg_palette := #[], sp_palette := #[], dmg_colors := #[], cgb_dmg := false,
           bg_pal := ByteArray.empty, obj_pal := ByteArray.empty, extra_oam := ByteArray.empty,
           vram := ByteArray.empty, oam := ByteArray.empty }

/-- Two display units agree outside the erased fields. -/
abbrev SameUpTo (p q : Ppu) : Prop :=
  EraseC q.toCore = EraseC p.toCore ∧ q.render = p.render ∧ q.fifo = p.fifo

theorem SameUpTo.refl (p : Ppu) : SameUpTo p p := ⟨rfl, rfl, rfl⟩

theorem SameUpTo.trans {p p' q : Ppu} (h1 : SameUpTo p p') (h2 : SameUpTo p' q) : SameUpTo p q :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

/-- Re-attach the non-erased fields of `d` to the erased ones of `c`. -/
def reattach (c d : Core) : Core :=
  { d with bg_palette := c.bg_palette, sp_palette := c.sp_palette, dmg_colors := c.dmg_colors,
           cgb_dmg := c.cgb_dmg, bg_pal := c.bg_pal, obj_pal := c.obj_pal,
           extra_oam := c.extra_oam, vram := c.vram, oam := c.oam }

theorem eraseC_eq {c d : Core} (h : EraseC c = EraseC d) : c = reattach c d := by
  have k := congrArg (reattach c) h
  exact k

/-- `Good` transfers along `SameUpTo`. -/
theorem good_of_sameUpTo {p q : Ppu} (g : GoodU p ∧ (p.cc.toNat < ROOM → GoodC p))
    (h : SameUpTo p q) : GoodU q ∧ (q.cc.toNat < ROOM → GoodC q) := by
  obtain ⟨c, r, f⟩ := q
  obtain ⟨h1, h2, h3⟩ := h
  dsimp only at h1 h2 h3
  subst h2
  subst h3
  rw [eraseC_eq h1]
  obtain ⟨U, C⟩ := g
  exact ⟨⟨U.r717, U.pend, U.ly, U.evly, Refreshed.of_eq U.refreshed rfl rfl rfl,
      U.bnd.congr rfl rfl rfl rfl rfl rfl rfl, U.irq⟩,
    fun r' => let k := C r'; ⟨fun l => (k.tm l).congr rfl rfl rfl rfl rfl rfl rfl,
      M1Near.congr k.m1 rfl rfl rfl, PipeOk.congr k.pipe rfl rfl rfl rfl, k.dsc, Fal.congr k.fal rfl rfl rfl rfl⟩⟩

theorem good_of_same {u u' : Unit} (g : Good u) (h : SameUpTo u.ppu u'.ppu) : Good u' :=
  good_of_sameUpTo g h

/-! ## The palette helpers keep the erasure -/

theorem set_dmg_go_erase (which data : UInt8) : ∀ (fuel i : Nat) (p : Core),
    EraseC (Palette.set_dmg.go which data fuel i p) = EraseC p := by
  intro fuel
  induction fuel with
  | zero => intro i p; rfl
  | succ fuel ih =>
    intro i p
    rw [Palette.set_dmg.go]
    split
    · dsimp only
      rw [ih]
      split <;> rfl
    · rfl

theorem set_dmg_erase (p : Core) (which data : UInt8) :
    EraseC (Palette.set_dmg p which data) = EraseC p :=
  set_dmg_go_erase which data 4 0 p

theorem refresh_cgb_erase : ∀ (fuel i : Nat) (p : Core),
    EraseC (Palette.refresh_cgb fuel i p) = EraseC p := by
  intro fuel
  induction fuel with
  | zero => intro i p; rfl
  | succ fuel ih =>
    intro i p
    rw [Palette.refresh_cgb]
    split
    · dsimp only
      rw [ih]
      rfl
    · rfl

theorem copy_bg_erase : ∀ (fuel i : Nat) (p : Core),
    EraseC (Palette.copy_bg fuel i p) = EraseC p := by
  intro fuel
  induction fuel with
  | zero => intro i p; rfl
  | succ fuel ih =>
    intro i p
    rw [Palette.copy_bg]
    split
    · dsimp only
      rw [ih]
      rfl
    · rfl

theorem copy_obj_erase : ∀ (fuel i : Nat) (p : Core),
    EraseC (Palette.copy_obj fuel i p) = EraseC p := by
  intro fuel
  induction fuel with
  | zero => intro i p; rfl
  | succ fuel ih =>
    intro i p
    rw [Palette.copy_obj]
    split
    · dsimp only
      rw [ih]
      rfl
    · rfl

theorem refresh_palettes_erase (p : Core) : EraseC (Palette.refresh_palettes p) = EraseC p := by
  unfold Palette.refresh_palettes
  split
  · exact refresh_cgb_erase 32 0 p
  · dsimp only
    rw [set_dmg_erase, set_dmg_erase, set_dmg_erase]

theorem copy_cgb_erase (p : Core) :
    EraseC (Palette.copy_cgb_palettes_to_dmg p) = EraseC p := by
  unfold Palette.copy_cgb_palettes_to_dmg
  rw [copy_obj_erase, copy_bg_erase]

/-! ## The PPU-level operations keep the erasure -/

theorem load_palettes_go_same (bg obj : ByteArray) : ∀ (n i : Nat) (p : Ppu),
    SameUpTo p (Ppu.load_palettes_go bg obj n i p) := by
  intro n
  induction n with
  | zero => intro i p; exact SameUpTo.refl p
  | succ n ih =>
    intro i p
    rw [Ppu.load_palettes_go]
    refine SameUpTo.trans ?_ (ih (i + 1) _)
    split <;> split <;> exact ⟨rfl, rfl, rfl⟩

theorem load_extra_oam_go_same (b : ByteArray) : ∀ (n i : Nat) (p : Ppu),
    SameUpTo p (Ppu.load_extra_oam_go b n i p) := by
  intro n
  induction n with
  | zero => intro i p; exact SameUpTo.refl p
  | succ n ih =>
    intro i p
    rw [Ppu.load_extra_oam_go]
    split
    · have h1 : SameUpTo p { p with extra_oam := p.extra_oam.set! i (b.get! i) } := ⟨rfl, rfl, rfl⟩
      exact SameUpTo.trans h1 (ih (i + 1) _)
    · exact SameUpTo.refl p

theorem load_palettes_same (p : Ppu) (bg obj : ByteArray) :
    SameUpTo p (Ppu.load_palettes p bg obj) := by
  unfold Ppu.load_palettes
  dsimp only
  refine SameUpTo.trans (load_palettes_go_same bg obj 64 0 p) ⟨?_, rfl, rfl⟩
  exact refresh_palettes_erase _

theorem set_compat_same (p : Ppu) (on : Bool) : SameUpTo p (Ppu.set_compat p on) := by
  unfold Ppu.set_compat
  split
  · exact ⟨copy_cgb_erase p.toCore, rfl, rfl⟩
  · exact SameUpTo.refl p

theorem dma_write_same (p : Ppu) (i v : UInt8) : SameUpTo p (Ppu.dma_write p i v) := by
  unfold Ppu.dma_write
  split <;> exact ⟨rfl, rfl, rfl⟩

theorem vram_dma_write_same (p : Ppu) (off : UInt16) (v : UInt8) :
    SameUpTo p (Ppu.vram_dma_write p off v) := by
  unfold Ppu.vram_dma_write
  exact ⟨rfl, rfl, rfl⟩

theorem set_vram_same (p : Ppu) (b : ByteArray) : SameUpTo p { p with vram := b } :=
  ⟨rfl, rfl, rfl⟩

theorem set_oam_same (p : Ppu) (b : ByteArray) : SameUpTo p { p with oam := b } :=
  ⟨rfl, rfl, rfl⟩

theorem set_stopped_same (p : Ppu) (b : Bool) : SameUpTo p (Ppu.set_stopped p b) :=
  SameUpTo.refl p

theorem set_hdma_in_progress_same (p : Ppu) (b : Bool) :
    SameUpTo p (Ppu.set_hdma_in_progress p b) :=
  SameUpTo.refl p

/-! ## The Unit-level operations -/

/-- `irq_lines` clears the interrupt request and its time (`irq_time := DISABLED`). -/
theorem good_irq_lines (u : Unit) (g : Good u) : Good (DmaPpu.irq_lines u).1 := by
  obtain ⟨U, C⟩ := g
  exact ⟨⟨U.r717, U.pend, U.ly, U.evly, Refreshed.of_eq U.refreshed rfl rfl rfl,
      U.bnd.congr rfl rfl rfl rfl rfl rfl rfl, fun _ => rfl⟩,
    fun r => let k := C r; ⟨fun l => (k.tm l).congr rfl rfl rfl rfl rfl rfl rfl,
      M1Near.congr k.m1 rfl rfl rfl, PipeOk.congr k.pipe rfl rfl rfl rfl, k.dsc, Fal.congr k.fal rfl rfl rfl rfl⟩⟩

/-- `take_hdma_request` clears `hdma_request`, which `Good` does not read. -/
theorem good_take_hdma_request (u : Unit) (g : Good u) : Good (DmaPpu.take_hdma_request u).1 := by
  obtain ⟨U, C⟩ := g
  exact ⟨⟨U.r717, U.pend, U.ly, U.evly, Refreshed.of_eq U.refreshed rfl rfl rfl,
      U.bnd.congr rfl rfl rfl rfl rfl rfl rfl, U.irq⟩,
    fun r => let k := C r; ⟨fun l => (k.tm l).congr rfl rfl rfl rfl rfl rfl rfl,
      M1Near.congr k.m1 rfl rfl rfl, PipeOk.congr k.pipe rfl rfl rfl rfl, k.dsc, Fal.congr k.fal rfl rfl rfl rfl⟩⟩

theorem good_set_stopped (u : Unit) (b : Bool) (g : Good u) : Good (DmaPpu.set_stopped u b) :=
  good_of_same g (set_stopped_same u.ppu b)

theorem good_set_hdma_in_progress (u : Unit) (b : Bool) (g : Good u) :
    Good (DmaPpu.set_hdma_in_progress u b) :=
  good_of_same g (set_hdma_in_progress_same u.ppu b)

theorem good_dma_write (u : Unit) (i v : UInt8) (g : Good u) : Good (DmaPpu.dma_write u i v) :=
  good_of_same g (dma_write_same u.ppu i v)

theorem good_vram_dma_write (u : Unit) (off : UInt16) (v : UInt8) (g : Good u) :
    Good { u with ppu := Ppu.vram_dma_write u.ppu off v } :=
  good_of_same g (vram_dma_write_same u.ppu off v)

theorem good_put (u : Unit) (i : Nat) (v : UInt8) (g : Good u) :
    Good (Ratboy.Quick.CaseIo.put u i v) :=
  good_of_same g (set_vram_same u.ppu _)

theorem good_set_vram (u : Unit) (b : ByteArray) (g : Good u) : Good (PpuPort.set_vram u b) :=
  good_of_same g (set_vram_same u.ppu b)

theorem good_set_oam (u : Unit) (b : ByteArray) (g : Good u) : Good (PpuPort.set_oam u b) :=
  good_of_same g (set_oam_same u.ppu b)

theorem good_load_extra_oam (u : Unit) (b : ByteArray) (g : Good u) :
    Good (PpuPort.load_extra_oam u b) :=
  good_of_same g (load_extra_oam_go_same b 96 0 u.ppu)

theorem good_load_palettes (u : Unit) (bg obj : ByteArray) (g : Good u) :
    Good (PpuPort.load_palettes u bg obj) :=
  good_of_same g (load_palettes_same u.ppu bg obj)

theorem good_set_compat (u : Unit) (on : Bool) (g : Good u) : Good (PpuPort.set_compat u on) :=
  good_of_same g (set_compat_same u.ppu on)

end Ratboy.Ppu.GoodPpu
