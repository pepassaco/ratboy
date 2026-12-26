/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.GoodOps
import RatboyModel.Ppu.GoodPush
import RatboyModel.Ppu.LoopEnds
import RatboyModel.Gb.Power
import RatboyModel.Ppu.GoodFields
/-! **`Good` at power-up.** A fresh display unit is not `Good` as it stands: `Ppu.power_on` leaves
`ev_next = 0` where the refreshed value is `DISABLED`. It is `Good` once refreshed (`GoodR`), and the
first register write refreshes it. The register writes are taken as a hypothesis (`WriteLaw`, the
form of lcd-good's `good_write_nr` at single speed); everything else is proved here. -/

namespace Ratboy.Ppu.GoodPpu
open Ratboy.Gb Ratboy.Ppu Ratboy.Ppu.CatchUp Ratboy.Ppu.GoodDot Ratboy.Quick.Behind

/-- The display unit with `ev_next` recomputed. -/
def refreshP (p : Ppu) : Ppu := { p with toCore := Ppu.refresh_ev_next p.toCore }

/-- `Good` once `ev_next` is recomputed. -/
theorem refreshP_eq (p : Ppu) :
    refreshP p = { p with toCore := { p.toCore with ev_next := evmin p.toCore } } := by
  unfold refreshP; rw [refresh_eq]

def GoodR (u : Unit) : Prop := Good { u with ppu := refreshP u.ppu }

theorem goodR_of_good {u : Unit} (g : Good u) : GoodR u := by
  have e : refreshP u.ppu = u.ppu := by
    unfold refreshP; rw [Refreshed.eq g.1.refreshed]
  exact good_ppu (u := u) (by show u.ppu = refreshP u.ppu; rw [e]) g

/-- The register writes at single speed, from a state that is `Good` once refreshed. -/
def WriteLaw : Prop :=
  ∀ (u : Unit) (a : UInt16) (v : UInt8), GoodR u → u.ppu.cc.toNat + 8 < ROOM → u.ppu.ds = false →
    Good (PpuPort.write u a v)

/-! ## Agreement outside the erased fields -/

theorem SameUpTo.ds {p q : Ppu} (h : SameUpTo p q) : q.ds = p.ds := by
  have k := congrArg Core.ds h.1; exact k

theorem SameUpTo.cc {p q : Ppu} (h : SameUpTo p q) : q.cc = p.cc := by
  have k := congrArg Core.cc h.1; exact k

theorem sameUpTo_refresh {p q : Ppu} (h : SameUpTo p q) : SameUpTo (refreshP p) (refreshP q) := by
  have e1 : q.ev = p.ev := by have k := congrArg Core.ev h.1; exact k
  have e2 : q.ev_ly = p.ev_ly := by have k := congrArg Core.ev_ly h.1; exact k
  have e3 : evmin q.toCore = evmin p.toCore := by
    unfold evmin; rw [refresh_go_congr p.toCore q.toCore e1, e2]
  rw [refreshP_eq, refreshP_eq]
  refine ⟨?_, h.2.1, h.2.2⟩
  show EraseC { q.toCore with ev_next := evmin q.toCore } = EraseC { p.toCore with ev_next := evmin p.toCore }
  rw [e3]
  generalize evmin p.toCore = m
  have k := congrArg (fun c : Core => { c with ev_next := m }) h.1
  exact k

theorem goodR_of_same {u u' : Unit} (g : GoodR u) (h : SameUpTo u.ppu u'.ppu) : GoodR u' :=
  good_of_same (u' := { u' with ppu := refreshP u'.ppu }) g (sameUpTo_refresh h)

/-! ## The power-on palettes touch only erased fields -/

theorem power_on_bg_erase : ∀ (fuel i : Nat) (p : Core),
    EraseC (Palette.power_on_bg fuel i p) = EraseC p := by
  intro fuel
  induction fuel with
  | zero => intro i p; rfl
  | succ fuel ih =>
    intro i p
    rw [Palette.power_on_bg]
    split
    · rw [ih]; rfl
    · rfl

theorem power_on_dmg_erase : ∀ (fuel i : Nat) (p : Core),
    EraseC (Palette.power_on_dmg fuel i p) = EraseC p := by
  intro fuel
  induction fuel with
  | zero => intro i p; rfl
  | succ fuel ih =>
    intro i p
    rw [Palette.power_on_dmg]
    split
    · rw [ih]; rfl
    · rfl

theorem power_on_palettes_erase (p : Core) : EraseC (Palette.power_on_palettes p) = EraseC p := by
  unfold Palette.power_on_palettes
  dsimp only
  rw [refresh_palettes_erase]
  have h := (power_on_dmg_erase 12 0 _).trans (power_on_bg_erase 64 0 p)
  generalize Palette.power_on_dmg 12 0 (Palette.power_on_bg 64 0 p) = q at h ⊢
  split
  · rw [← h]; rfl
  · exact h

/-! ## The fresh display unit -/

/-- What a fresh record needs to be `Good` once refreshed (LCD off, single speed, idle renderer). -/
structure Fresh (p : Ppu) : Prop where
  r717 : p.r717_pixels = false
  pend : p.pend_n = 0
  ly : p.ly.toNat < 154
  off : (p.lcdc &&& 0x80 == 0) = true
  irq : p.irq = 0 → p.irq_time = DISABLED
  bnd : RunBounds.Bnd p.toCore
  ds : p.ds = false
  fifo : p.fifo.cc.toNat + 1 < 2 ^ 64

theorem goodR_of_fresh {p : Ppu} (h : Fresh p) (v : Video) : GoodR { ppu := p, video := v } := by
  unfold GoodR
  rw [refreshP_eq]
  have hr : Refreshed { p.toCore with ev_next := evmin p.toCore } := by
    have k := refresh_refreshed p.toCore; rw [refresh_eq] at k; exact k
  have hoff : ∀ e : (p.lcdc &&& 0x80 == 0) = false, False := fun e => by rw [h.off] at e; exact absurd e (by decide)
  have hd := h.ds
  refine ⟨⟨h.r717, h.pend, h.ly, fun e => absurd e hoff, hr, h.bnd.congr rfl rfl rfl rfl rfl rfl rfl, h.irq⟩,
    fun _ => ⟨fun e => absurd e hoff, fun e => absurd e hoff, ?_, fun e => absurd (e.symm.trans hd) (by decide),
      fun _ e => absurd (e.symm.trans hd) (by decide)⟩⟩
  intro n _ _
  have hs : FifoSplit.stepOf { p with toCore := { p.toCore with ev_next := evmin p.toCore } } = 1 := by
    unfold FifoSplit.stepOf; rw [show p.ds = false from hd]; rfl
  rw [hs]
  exact ⟨h.fifo, Or.inr (Or.inl (FifoSplit.aligned_single _ _))⟩

theorem goodR_palettes {p : Ppu} (h : Fresh p) (v : Video) :
    GoodR { ppu := { p with toCore := Palette.power_on_palettes p.toCore }, video := v } :=
  goodR_of_same (goodR_of_fresh h v) ⟨power_on_palettes_erase p.toCore, rfl, rfl⟩

theorem goodR_power_on (cgb : Bool) : GoodR (PpuPort.power_on cgb : Unit) := by
  show GoodR (Unit.ofPpu (Ppu.with_chip _))
  unfold Ppu.with_chip
  refine goodR_palettes ?_ _
  cases cgb <;> exact ⟨rfl, rfl, by decide, by decide, fun _ => rfl,
    ⟨GoodKeeps.nb_of _ GoodKeeps.jb_bytes, by decide, by decide, by decide, trivial⟩, rfl, by decide⟩

/-! ## `set_render` -/

/-- A pipeline whose clock is the display unit's is on the dot grid of every target. -/
theorem aligned_at_cc (q : Ppu) (f : Fifo) (hf : f.cc = q.cc) (n : Nat)
    (hn : q.cc.toNat + n * (FifoSplit.stepOf q).toNat < 2 ^ 62) :
    FifoSplit.Aligned (FifoSplit.target q n) (FifoSplit.stepOf q) f := by
  unfold FifoSplit.Aligned
  rw [hf]
  have ht := FifoSplit.target_toNat q n (by omega)
  rw [ht]
  have hs := FifoSplit.stepOf_toNat q
  rw [hs] at hn ⊢
  cases q.ds
  · simp only [Bool.false_eq_true, if_false, Nat.mod_one]
  · simp only [if_true] at hn ⊢; omega

/-- `Good` through a step that keeps the timing core and leaves the pipeline on the grid. -/
theorem good_of_toCore {u u' : Unit} (g : Good u) (hT : u'.ppu.toCore = u.ppu.toCore)
    (hp : u'.ppu.cc.toNat < ROOM →
      (∀ n, u'.ppu.cc.toNat + n * (FifoSplit.stepOf u'.ppu).toNat < 2 ^ 62 → FifoSplit.PipeOk u'.ppu n) ∧
        FifoSplit.Fal u'.ppu) : Good u' := by
  obtain ⟨⟨c, r, f⟩, v⟩ := u'
  dsimp only at hT hp ⊢
  subst hT
  obtain ⟨U, C⟩ := g
  refine ⟨⟨U.r717, U.pend, U.ly, U.evly, U.refreshed, U.bnd, U.irq⟩, fun hr => ?_⟩
  have k := C hr
  exact ⟨k.tm, k.m1, (hp hr).1, k.dsc, (hp hr).2⟩

theorem set_render_toCore (p : Ppu) (on : Bool) : (Ppu.set_render p on).toCore = p.toCore := by
  unfold Ppu.set_render; split <;> rfl

theorem set_render_cc (p : Ppu) (on : Bool) : (Ppu.set_render p on).cc = p.cc :=
  congrArg Core.cc (set_render_toCore p on)

theorem set_render_ds (p : Ppu) (on : Bool) : (Ppu.set_render p on).ds = p.ds :=
  congrArg Core.ds (set_render_toCore p on)

theorem good_set_render (u : Unit) (on : Bool) (g : Good u) :
    Good { u with ppu := Ppu.set_render u.ppu on } := by
  refine good_of_toCore g (set_render_toCore u.ppu on) (fun r => ?_)
  have r0 : u.ppu.cc.toNat < ROOM := by rw [set_render_cc] at r; exact r
  have k := g.2 r0
  dsimp only
  unfold Ppu.set_render
  by_cases h : (on && !u.ppu.render) = true
  · rw [if_pos h]
    dsimp only
    generalize hq : ({ { u.ppu with fifo := Fifo.follow u.ppu u.ppu.fifo } with render := on } : Ppu) = q
    have hf : q.fifo.cc = q.cc := by rw [← hq]; rfl
    have hc : q.cc = u.ppu.cc := by rw [← hq]
    have hd : q.ds = u.ppu.ds := by rw [← hq]
    have r' : q.cc.toNat < 2 ^ 60 := by rw [hc]; exact r0
    have hcn : q.cc.toNat = u.ppu.cc.toNat := by rw [hc]
    refine ⟨fun n hn _ => ⟨?_, Or.inr (Or.inl (aligned_at_cc q _ hf n (by first | exact hn | (rw [hcn]; exact hn) | (rw [← hcn]; exact hn))))⟩,
      fun _ hd2 n hn => ?_⟩
    · show q.fifo.cc.toNat + (FifoSplit.stepOf q).toNat < 2 ^ 64
      rw [hf, FifoSplit.stepOf_toNat]
      split <;> omega
    · have e := aligned_at_cc q _ hf n (by first | exact hn | (rw [hcn]; exact hn) | (rw [← hcn]; exact hn))
      have hs : FifoSplit.stepOf q = 2 := by unfold FifoSplit.stepOf; rw [hd2]; rfl
      rw [hs] at e; exact e
  · rw [if_neg h]
    dsimp only
    cases on
    · exact ⟨fun _ _ e => (by cases e), fun e => (by cases e)⟩
    · have hr : u.ppu.render = true := by
        cases e : u.ppu.render
        · rw [e] at h; exact absurd rfl h
        · rfl
      exact ⟨PipeOk.congr (q := { u.ppu with render := true }) k.pipe hr.symm rfl rfl rfl,
        Fal.congr (q := { u.ppu with render := true }) k.fal hr.symm rfl rfl rfl⟩

/-! ## The boot ROM's dots -/

theorem dot_cc1 (p : Ppu) (v : Video) (hd : p.ds = false) :
    (Ppu.dot p v).1.cc = p.cc + 1 ∧ (Ppu.dot p v).1.ds = false := by
  have hT := dot_toCore p v
  have hc := dot_core_cc p.toCore v
  have e1 : (Ppu.dot p v).1.cc = (Ppu.dot_core p.toCore v).1.cc := by
    show (Ppu.dot p v).1.toCore.cc = _; rw [hT]
  have e2 : (Ppu.dot p v).1.ds = (Ppu.dot_core p.toCore v).1.ds := by
    show (Ppu.dot p v).1.toCore.ds = _; rw [hT]
  rw [e1, e2, hc.1, hc.2.2]
  exact ⟨by rw [show p.toCore.ds = false from hd]; rfl, hd⟩

theorem good_dots : ∀ (m : Nat) (p : Ppu) (v : Video), Good (Unit.ofPpu p) → p.ds = false →
    p.cc.toNat + m + 2 < ROOM →
    Good (Unit.ofPpu (Unit.dots m p v)) ∧ (Unit.dots m p v).ds = false ∧
      (Unit.dots m p v).cc.toNat = p.cc.toNat + m := by
  intro m
  induction m with
  | zero => intro p v g hd _; exact ⟨g, hd, rfl⟩
  | succ m ih =>
    intro p v g hd room
    have g1 : Good (DmaPpu.dot ({ ppu := p, video := v } : Unit)) :=
      good_dot { ppu := p, video := v } (good_ppu rfl g) (by show p.cc.toNat + 2 < ROOM; omega)
    obtain ⟨c1, d1⟩ := dot_cc1 p v hd
    have hc1 : (Ppu.dot p v).1.cc.toNat = p.cc.toNat + 1 := by
      rw [c1, UInt64.toNat_add]; unfold ROOM at room; show (_ + 1) % 2 ^ 64 = _; omega
    obtain ⟨a, b, c⟩ := ih (Ppu.dot p v).1 (Ppu.dot p v).2 (good_ppu rfl g1) d1 (by rw [hc1]; omega)
    refine ⟨a, b, ?_⟩
    show (Unit.dots m (Ppu.dot p v).1 (Ppu.dot p v).2).cc.toNat = _
    rw [c, hc1]; omega

/-- The register writes at single speed with the clock unchanged. -/
theorem write_keep (W : WriteLaw) (u : Unit) (a : UInt16) (v : UInt8) (g : GoodR u) (hd : u.ppu.ds = false)
    (room : u.ppu.cc.toNat + 8 < ROOM) :
    Good (PpuPort.write u a v) ∧ (PpuPort.write u a v).ppu.ds = false ∧
      (PpuPort.write u a v).ppu.cc = u.ppu.cc :=
  ⟨W u a v g room hd, (Ppu_write_ds u.ppu a v).trans hd, FifoSplit.write_cc u.ppu a v⟩

/-- **`boot_lcd`**: LCD on at single speed, the boot ROM's dots, then rendering back on. -/
theorem good_boot_lcd (W : WriteLaw) (u : Unit) (n : Nat) (g : Good u) (hd : u.ppu.ds = false)
    (room : u.ppu.cc.toNat + n + 10 < ROOM) :
    Good (PpuPort.boot_lcd u n) ∧ (PpuPort.boot_lcd u n).ppu.ds = false ∧
      (PpuPort.boot_lcd u n).ppu.cc.toNat = u.ppu.cc.toNat + n := by
  have g1 := good_set_render u false g
  obtain ⟨g2, d2, c2⟩ := write_keep W { u with ppu := Ppu.set_render u.ppu false } 0xFF40 0x91 (goodR_of_good g1)
    ((set_render_ds u.ppu false).trans hd)
    (by show (Ppu.set_render u.ppu false).cc.toNat + 8 < ROOM; rw [set_render_cc]; omega)
  have hc2 : (Ppu.write (Ppu.set_render u.ppu false) 0xFF40 0x91).cc = u.ppu.cc :=
    c2.trans (set_render_cc u.ppu false)
  obtain ⟨g3, d3, c3⟩ := good_dots n (Ppu.write (Ppu.set_render u.ppu false) 0xFF40 0x91) Video.new
    (good_ppu rfl g2) d2 (by rw [hc2]; omega)
  have e : (PpuPort.boot_lcd u n).ppu = Ppu.set_render (Ppu.take_hdma_request (Ppu.irq_lines
      (Unit.dots n (Ppu.write (Ppu.set_render u.ppu false) 0xFF40 0x91) Video.new)).1).1 true := rfl
  rw [show (PpuPort.boot_lcd u n).ppu.ds = _ from congrArg Core.ds (congrArg Ppu.toCore e),
    show (PpuPort.boot_lcd u n).ppu.cc = _ from congrArg Core.cc (congrArg Ppu.toCore e)]
  have G : Good (Unit.ofPpu (Ppu.set_render (Ppu.take_hdma_request (Ppu.irq_lines
      (Unit.dots n (Ppu.write (Ppu.set_render u.ppu false) 0xFF40 0x91) Video.new)).1).1 true)) := by
    generalize Unit.dots n (Ppu.write (Ppu.set_render u.ppu false) 0xFF40 0x91) Video.new = p3 at g3
    have g4 : Good (Unit.ofPpu (Ppu.irq_lines p3).1) := good_ppu rfl (good_irq_lines (Unit.ofPpu p3) g3)
    have g5 : Good (Unit.ofPpu (Ppu.take_hdma_request (Ppu.irq_lines p3).1).1) :=
      good_ppu rfl (good_take_hdma_request _ g4)
    exact good_ppu rfl (good_set_render _ true g5)
  refine ⟨good_ppu (u := Unit.ofPpu _) e.symm G, ?_, ?_⟩
  · rw [set_render_ds]; exact d3
  · rw [set_render_cc]; show _ = _; rw [← hc2]; exact c3

/-! ## The power-up sequence -/

/-- Before the first register write: `Good` once refreshed, single speed, clock 0. -/
structure Pre0 (u : Unit) : Prop where
  good : GoodR u
  ds : u.ppu.ds = false
  cc : u.ppu.cc = 0

/-- After it: `Good`, single speed, clock 0. -/
structure Pre1 (u : Unit) : Prop where
  good : Good u
  ds : u.ppu.ds = false
  cc : u.ppu.cc = 0

theorem Pre1.pre0 {u : Unit} (h : Pre1 u) : Pre0 u := ⟨goodR_of_good h.good, h.ds, h.cc⟩

theorem Pre1.same {u u' : Unit} (h : Pre1 u) (s : SameUpTo u.ppu u'.ppu) : Pre1 u' :=
  ⟨good_of_same h.good s, s.ds.trans h.ds, s.cc.trans h.cc⟩

theorem Pre0.same {u u' : Unit} (h : Pre0 u) (s : SameUpTo u.ppu u'.ppu) : Pre0 u' :=
  ⟨goodR_of_same h.good s, s.ds.trans h.ds, s.cc.trans h.cc⟩

theorem pre1_write (W : WriteLaw) (u : Unit) (a : UInt16) (v : UInt8) (h : Pre0 u) :
    Pre1 (PpuPort.write u a v) := by
  have room : u.ppu.cc.toNat + 8 < ROOM := by rw [h.cc]; decide
  obtain ⟨g, d, c⟩ := write_keep W u a v h.good h.ds room
  exact ⟨g, d, c.trans h.cc⟩

theorem fold_pre1 {α : Type} (g : Unit → α → Unit) (hg : ∀ p a, Pre1 p → Pre1 (g p a)) :
    ∀ (l : List α) (u : Unit), Pre1 u → Pre1 (l.foldl g u) := by
  intro l
  induction l with
  | nil => intro u h; exact h
  | cons a l ih => intro u h; rw [List.foldl_cons]; exact ih _ (hg u a h)

theorem pre1_palette (W : WriteLaw) (u : Unit) (spec : UInt16) (index : UInt8) (colours : List UInt16)
    (h : Pre1 u) : Pre1 (write_palette u spec index colours) := by
  unfold write_palette
  refine fold_pre1 _ (fun p c hp => ?_) _ u h
  dsimp only
  exact pre1_write W _ _ _ (pre1_write W _ _ _ (pre1_write W _ _ _ (pre1_write W _ _ _ hp.pre0).pre0).pre0).pre0

theorem palettes_ds_cc (p : Ppu) (h1 : p.ds = false) (h2 : p.cc = 0) :
    ({ p with toCore := Palette.power_on_palettes p.toCore } : Ppu).ds = false ∧
      ({ p with toCore := Palette.power_on_palettes p.toCore } : Ppu).cc = 0 :=
  have s : SameUpTo p { p with toCore := Palette.power_on_palettes p.toCore } :=
    ⟨power_on_palettes_erase p.toCore, rfl, rfl⟩
  ⟨s.ds.trans h1, s.cc.trans h2⟩

theorem pre0_power_on (cgb : Bool) : Pre0 (PpuPort.power_on cgb : Unit) := by
  have k : (Ppu.with_chip (if cgb then .CgbC else .DmgB)).ds = false ∧
      (Ppu.with_chip (if cgb then .CgbC else .DmgB)).cc = 0 := by
    unfold Ppu.with_chip
    refine palettes_ds_cc _ ?_ ?_ <;> rfl
  exact ⟨goodR_power_on cgb, k.1, k.2⟩

theorem pre0_set_vram (u : Unit) (b : ByteArray) (h : Pre0 u) : Pre0 (PpuPort.set_vram u b) :=
  h.same (set_vram_same u.ppu b)
theorem pre0_set_oam (u : Unit) (b : ByteArray) (h : Pre0 u) : Pre0 (PpuPort.set_oam u b) :=
  h.same (set_oam_same u.ppu b)
theorem pre0_load_extra_oam (u : Unit) (b : ByteArray) (h : Pre0 u) : Pre0 (PpuPort.load_extra_oam u b) :=
  h.same (load_extra_oam_go_same b 96 0 u.ppu)
theorem pre1_set_vram (u : Unit) (b : ByteArray) (h : Pre1 u) : Pre1 (PpuPort.set_vram u b) :=
  h.same (set_vram_same u.ppu b)
theorem pre1_set_oam (u : Unit) (b : ByteArray) (h : Pre1 u) : Pre1 (PpuPort.set_oam u b) :=
  h.same (set_oam_same u.ppu b)
theorem pre1_load_palettes (u : Unit) (bg obj : ByteArray) (h : Pre1 u) :
    Pre1 (PpuPort.load_palettes u bg obj) :=
  h.same (load_palettes_same u.ppu bg obj)

theorem pre0_fresh_ppu (cgb : Bool) (init : InitData) : Pre0 (fresh_ppu cgb init : Unit) :=
  pre0_load_extra_oam _ _ (pre0_set_oam _ _ (pre0_set_vram _ _ (pre0_power_on cgb)))

section Gb
variable {A : Type} [ApuPort A]
set_option linter.unusedSectionVars false

theorem pre1_apply_io (W : WriteLaw) (gb : Gb Unit A) (init : InitData) (h : Pre0 gb.ppu) :
    Pre1 (apply_io gb init).ppu := by
  have io : ∀ g : Gb Unit A, Pre0 g.ppu → Pre1 (apply_io_ppu g init).ppu := by
    intro g hg
    have f : Pre1 (ppu_regs.foldl (fun p a => PpuPort.write p a (init.io.get! (a &&& 0xFF).toNat)) g.ppu) := by
      rw [show ppu_regs = 0xFF42 :: [0xFF43, 0xFF45, 0xFF47, 0xFF48, 0xFF49, 0xFF4A, 0xFF4B] from rfl,
        List.foldl_cons]
      exact fold_pre1 _ (fun p a hp => pre1_write W p a _ hp.pre0) _ _ (pre1_write W _ _ _ hg)
    unfold apply_io_ppu
    dsimp only
    split
    · exact pre1_load_palettes _ _ _ f
    · exact f
  unfold apply_io
  dsimp only
  exact io _ h

theorem good_boot_ppu (W : WriteLaw) (gb : Gb Unit A) (c : BootChoice) (dmg : Bool) (h : Pre1 gb.ppu) :
    Good (boot_ppu gb c dmg).ppu := by
  unfold boot_ppu
  dsimp only
  have hp : Pre1 (if dmg then
      PpuPort.write (PpuPort.write (write_palette (write_palette (write_palette
        (PpuPort.write (PpuPort.write gb.ppu 0xFF47 0xFC) 0xFF6C 0x01) 0xFF68 0 c.bg) 0xFF6A 0 c.obj0)
        0xFF6A 1 c.obj1) 0xFF68 0x88) 0xFF6A 0x90
      else PpuPort.write gb.ppu 0xFF47 0xFC) := by
    have h1 := pre1_write W gb.ppu 0xFF47 0xFC h.pre0
    split
    · exact pre1_write W _ _ _ (pre1_write W _ _ _ (pre1_palette W _ _ _ _ (pre1_palette W _ _ _ _
        (pre1_palette W _ _ _ _ (pre1_write W _ _ _ h1.pre0)))).pre0).pre0
    · exact h1
  generalize (if dmg then _ else _) = p at hp
  have hn := (c.lcd_dots + agb_t gb.config.is_agb).toNat_lt
  exact (good_boot_lcd W p (c.lcd_dots + agb_t gb.config.is_agb).toNat hp.good hp.ds (by rw [hp.cc]; unfold ROOM; simp only [UInt64.toNat_zero]; omega)).1

set_option maxRecDepth 100000 in
theorem good_post_boot (W : WriteLaw) (gb : Gb Unit A) (h : Pre1 gb.ppu) : Good (post_boot gb).ppu := by
  unfold post_boot
  dsimp only
  generalize hd : (gb.config.is_cgb && Cart_header_byte gb.cart 0x0143 &&& 0x80 == 0) = dmg
  generalize boot_choice _ _ _ _ _ _ dmg = c
  have h1 : Pre1 (boot_start gb dmg c).ppu := by
    have k : (boot_start gb dmg c).ppu = gb.ppu := by
      unfold boot_start; dsimp only; repeat' split
      all_goals rfl
    rw [k]; exact h
  have h2 : Pre1 (if gb.config.is_cgb then boot_clear (boot_start gb dmg c) else boot_start gb dmg c).ppu := by
    split
    · unfold boot_clear; dsimp only
      exact pre1_load_palettes _ _ _ (pre1_set_oam _ _ h1)
    · exact h1
  generalize (if gb.config.is_cgb then boot_clear (boot_start gb dmg c) else boot_start gb dmg c) = g2 at h2
  have h3 : Pre1 (boot_memory g2 dmg c.title_b).ppu := by
    unfold boot_memory; dsimp only; exact pre1_set_vram _ _ h2
  have g4 := good_boot_ppu W (boot_memory g2 dmg c.title_b) c dmg h3
  generalize boot_ppu (boot_memory g2 dmg c.title_b) c dmg = g4' at g4
  have k : (boot_finish g4' dmg c).ppu =
      PpuPort.set_compat g4'.ppu (g4'.config.is_cgb && g4'.key0 &&& 0x04 != 0) := by
    unfold boot_finish; dsimp only; repeat' split
    all_goals rfl
  rw [k]
  exact good_set_compat _ _ g4

theorem started_good (W : WriteLaw) (g : Gb Unit A) (init : InitData) (has : Bool) (h : Pre0 g.ppu) :
    Good (if !has then post_boot (apply_io g init) else apply_io g init).ppu := by
  have h1 := pre1_apply_io W g init h
  cases has
  · exact good_post_boot W _ h1
  · exact h1.good

set_option maxRecDepth 100000 in
theorem good_fresh (W : WriteLaw) (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn)
    (counters : Counters) : Good (fresh cart boot init config counters : Gb Unit A).ppu := by
  unfold fresh
  dsimp only
  refine started_good W _ init _ ?_
  have k := pre0_fresh_ppu config.is_cgb init
  generalize (fresh_ppu config.is_cgb init : Unit) = p0 at k ⊢
  exact k

/-- **The display unit is `Good` after `Gb::power_on`.** -/
theorem good_power_on (W : WriteLaw) (cart : Cart.Cart) (boot : ByteArray) (init : InitData)
    (config : PowerOn) : Good (Ratboy.Gb.power_on cart boot init config : Gb Unit A).ppu :=
  good_fresh W _ _ _ _ _

/-- **The display unit is `Good` after a power cycle.** -/
theorem good_power_up (W : WriteLaw) (gb : Gb Unit A) : Good (power_up gb).ppu :=
  good_ppu rfl (good_fresh (A := A) W gb.cart.power_cycle gb.boot gb.init gb.config
    { gb.counters with resets := gb.counters.resets + 1 })

end Gb

end Ratboy.Ppu.GoodPpu
