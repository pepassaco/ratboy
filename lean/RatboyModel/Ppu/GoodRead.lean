/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.GoodUpd
import RatboyModel.Ppu.GoodOps
import RatboyModel.Ppu.GoodPend
import RatboyModel.Ppu.GoodIrq
/-! **`Good` through the read-like operations and `sync_ahead`.** A core-level invariant `GC` (the
core part of `Good`) is chained through the LCD functions these operations call (`Kc`: a step that
keeps `GC`, the clock, LCDC and the speed), then `good_of_core` rebuilds `Good`. -/

namespace Ratboy.Ppu.GoodPpu
open Ratboy.Gb Ratboy.Ppu Ratboy.Ppu.CatchUp Ratboy.Ppu.GoodDot Ratboy.Quick.Behind

/-- The core part of `Good`. -/
structure GC (q : Core) : Prop where
  r717 : q.r717_pixels = false
  pend : q.pend_n = 0
  ly : q.ly.toNat < 154
  bnd : RunBounds.Bnd q
  on : (q.lcdc &&& 0x80 == 0) = false → Pre q

/-- A step from `q` to `q'` at clock `cc` that keeps `GC`, the clock, LCDC and the speed. -/
def Kc (cc : UInt64) (q q' : Core) : Prop :=
  q.cc = cc → cc.toNat + 8 < 2 ^ 60 → (q.ds = true → (q.lcdc &&& 0x80 == 0) = false → 2 ≤ cc.toNat) →
    GC q → GC q' ∧ q'.cc = cc ∧ q'.lcdc = q.lcdc ∧ q'.ds = q.ds

theorem Kc.refl (cc : UInt64) (q : Core) : Kc cc q q := fun e _ _ g => ⟨g, e, rfl, rfl⟩

theorem Kc.trans {cc : UInt64} {a b c : Core} (h : Kc cc a b) (k : Kc cc b c) : Kc cc a c := by
  intro e r d g
  obtain ⟨g1, e1, l1, d1⟩ := h e r d g
  obtain ⟨g2, e2, l2, d2⟩ := k e1 r (fun x y => d (d1 ▸ x) (l1 ▸ y)) g1
  exact ⟨g2, e2, l2.trans l1, d2.trans d1⟩

theorem Kc.ite {cc : UInt64} {c0 : Prop} [Decidable c0] {q x y : Core} (hx : Kc cc q x) (hy : Kc cc q y) :
    Kc cc q (if c0 then x else y) := by
  split <;> assumption

theorem Kc.of_eq {cc : UInt64} {q q' : Core} (h : q' = q) : Kc cc q q' := by
  subst h; exact Kc.refl cc _

theorem fst_ite' {α : Type} (c : Prop) [Decidable c] (x y : Core × α) :
    (if c then x else y).1 = if c then x.1 else y.1 := by split <;> rfl

/-- A step that changes only fields `GC` does not read. -/
theorem Kc.fields {cc : UInt64} {q q' : Core} (a : q'.r717_pixels = q.r717_pixels) (b : q'.pend_n = q.pend_n)
    (c : q'.ly = q.ly) (d : q'.lcdc = q.lcdc) (e : q'.cc = q.cc) (f : q'.ds = q.ds) (g : q'.now = q.now)
    (h : q'.cycles = q.cycles) (i : q'.ly_time = q.ly_time) (j : q'.ev = q.ev) (k : q'.lyc_time = q.lyc_time)
    (l : q'.ev_ly = q.ev_ly) (m : RunBounds.Bnd q → RunBounds.Bnd q') : Kc cc q q' := by
  intro ec _ _ G
  refine ⟨⟨by rw [a]; exact G.r717, by rw [b]; exact G.pend, by rw [c]; exact G.ly, m G.bnd, fun lc => ?_⟩,
    e.trans ec, d, f⟩
  rw [d] at lc
  have P := G.on lc
  refine ⟨by rw [d]; exact P.lcd, by rw [a]; exact P.r717, m P.bnd, by rw [c]; exact P.ly, ?_,
    P.tm.congr g h e i j f k, ?_⟩
  · show q'.ev_ly = q'.ly_time; rw [l, i]; exact P.evly
  · rw [evAt_of_ev j, e]; exact P.m1

/-! ## The leaves -/

theorem kc_update (cc : UInt64) (q : Core) : Kc cc q (Lcd.update q cc) := by
  intro ec r d G
  by_cases lc : (q.lcdc &&& 0x80 == 0) = true
  · have e : Lcd.update q cc = q := by unfold Lcd.update; rw [if_pos lc]
    rw [e]; exact ⟨G, ec, rfl, rfl⟩
  · have lc' : (q.lcdc &&& 0x80 == 0) = false := Bool.eq_false_iff.mpr lc
    have P := G.on lc'
    obtain ⟨P', e1, e2, e3⟩ := pre_update P cc (by rw [ec]; exact r) (fun x => by rw [ec]; exact d x lc')
      (by rw [ec]; exact Nat.le_refl _) (by rw [ec]; exact Nat.le_add_right _ _)
    exact ⟨⟨P'.r717, by rw [GoodPend.pend_update G.r717 cc]; exact G.pend, P'.ly, P'.bnd, fun _ => P'⟩,
      e1.trans ec, e2, e3⟩

theorem kc_predict (cc : UInt64) (q : Core) (x : UInt32) :
    Kc cc q (Predict.predicted_next_xpos_time q x).1 := by
  have hk := Predict.predicted_next_xpos_time_kept q x
  have hv := congrArg Kept.view hk
  have hp := GoodKeeps.predicted_pres q x
  intro ec r d G
  have hpend : (Predict.predicted_next_xpos_time q x).1.pend_n = q.pend_n := by
    have e := congrArg Kept.pend hk
    have r1 : (Predict.predicted_next_xpos_time q x).1.r717_pixels = false :=
      (congrArg LcdView.r717_pixels hv).trans G.r717
    unfold Core.kept at e
    rw [r1, G.r717] at e
    simp only [Bool.false_eq_true, if_false, Option.some.injEq, Prod.mk.injEq] at e
    exact e.1
  exact Kc.fields (congrArg LcdView.r717_pixels hv) hpend (congrArg LcdView.ly hv)
    (congrArg LcdView.lcdc hv) (congrArg LcdView.cc hv) (congrArg LcdView.ds hv)
    (GoodKeeps.rp_nw hp.ren) (GoodKeeps.rp_cy hp.ren) (congrArg LcdView.ly_time hv)
    (congrArg LcdView.ev hv) (congrArg LcdView.lyc_time hv) (congrArg LcdView.ev_ly hv)
    (fun b => GoodKeeps.Bnd.pres b hp) ec r d G

theorem kc_m0set (cc : UInt64) (q : Core) (v : UInt64) : Kc cc q { q with next_m0_time := v } :=
  Kc.fields rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun b => b.congr rfl rfl rfl rfl rfl rfl rfl)

theorem kc_m0 (cc : UInt64) (q : Core) : Kc cc q (Lcd.m0_time_of_current_line q cc).1 := by
  unfold Lcd.m0_time_of_current_line
  dsimp only
  refine Kc.ite ?_ (Kc.refl cc q)
  exact ((kc_update cc q).trans (kc_predict cc _ 167)).trans (kc_m0set cc _ _)

theorem kc_is_hdma (q : Core) : Kc q.cc q (Lcd.is_hdma_period q q.cc).1 := by
  unfold Lcd.is_hdma_period
  split
  · exact Kc.refl _ q
  · exact (kc_update _ q).trans (kc_m0 _ _)

theorem kc_oam_readable (cc : UInt64) (q : Core) : Kc cc q (Lcd.oam_readable q cc).1 := by
  unfold Lcd.oam_readable
  dsimp only
  split
  · exact Kc.refl _ q
  · refine (kc_update cc q).trans ?_
    split
    · exact Kc.refl _ _
    · split
      · exact Kc.refl _ _
      · exact kc_m0 _ _

theorem kc_oam_writable (cc : UInt64) (q : Core) : Kc cc q (Lcd.oam_writable q cc).1 := by
  unfold Lcd.oam_writable
  dsimp only
  split
  · exact Kc.refl _ q
  · refine (kc_update cc q).trans ?_
    split
    · exact Kc.refl _ _
    · split
      · exact Kc.refl _ _
      · exact kc_m0 _ _

theorem kc_vram_readable (cc : UInt64) (q : Core) : Kc cc q (Lcd.vram_readable q cc).1 := by
  unfold Lcd.vram_readable
  dsimp only
  refine (kc_update cc q).trans ?_
  split
  · exact Kc.refl _ _
  · split
    · exact Kc.refl _ _
    · split
      · exact Kc.refl _ _
      · exact kc_m0 _ _

theorem kc_cgbp (cc : UInt64) (q : Core) : Kc cc q (Lcd.cgbp_accessible q cc).1 := by
  unfold Lcd.cgbp_accessible
  dsimp only
  refine (kc_update cc q).trans ?_
  split
  · exact Kc.refl _ _
  · split
    · exact Kc.refl _ _
    · exact kc_m0 _ _

theorem kc_read_color (cc : UInt64) (q : Core) (b : Bool) : Kc cc q (Lcd.read_color q b cc).1 := by
  unfold Lcd.read_color
  dsimp only
  split
  · exact Kc.refl _ q
  · split
    · exact kc_cgbp cc q
    · split
      · exact kc_cgbp cc q
      · exact kc_cgbp cc q

theorem kc_get_stat (cc : UInt64) (q : Core) (lyc : UInt8) : Kc cc q (Lcd.get_stat q lyc cc).1 := by
  unfold Lcd.get_stat
  split
  · exact Kc.refl _ q
  · dsimp only
    refine (kc_update cc q).trans ?_
    rw [fst_ite']
    exact Kc.ite (kc_m0 _ _) (Kc.refl _ _)

theorem kc_get_ly_reg (cc : UInt64) (q : Core) : Kc cc q (Lcd.get_ly_reg q cc).1 := by
  unfold Lcd.get_ly_reg
  split
  · exact Kc.refl _ q
  · dsimp only
    split
    · exact kc_update cc q
    · exact Kc.refl _ q

open Lcd in
theorem kc_read_reg (cc : UInt64) (q : Core) (addr : UInt16) : Kc cc q (Lcd.read_reg q addr cc).1 := by
  by_cases e1 : addr = 0xFF41
  · subst e1
    have h : Lcd.read_reg q 0xFF41 cc = (let r := get_stat q q.io_lyc cc; (r.1, q.io_stat ||| r.2)) := rfl
    rw [h]; exact kc_get_stat cc q _
  by_cases e4 : addr = 0xFF44
  · subst e4
    have h : Lcd.read_reg q 0xFF44 cc = get_ly_reg q cc := rfl
    rw [h]; exact kc_get_ly_reg cc q
  by_cases e15 : addr = 0xFF69
  · subst e15
    have h : Lcd.read_reg q 0xFF69 cc = read_color q true cc := rfl
    rw [h]; exact kc_read_color cc q true
  by_cases e16 : addr = 0xFF6B
  · subst e16
    have h : Lcd.read_reg q 0xFF6B cc = read_color q false cc := rfl
    rw [h]; exact kc_read_color cc q false
  apply Kc.of_eq
  by_cases e0 : addr = 0xFF40
  · subst e0; rfl
  by_cases e2 : addr = 0xFF42
  · subst e2; rfl
  by_cases e3 : addr = 0xFF43
  · subst e3; rfl
  by_cases e5 : addr = 0xFF45
  · subst e5; rfl
  by_cases e6 : addr = 0xFF46
  · subst e6; rfl
  by_cases e7 : addr = 0xFF47
  · subst e7; rfl
  by_cases e8 : addr = 0xFF48
  · subst e8; rfl
  by_cases e9 : addr = 0xFF49
  · subst e9; rfl
  by_cases e10 : addr = 0xFF4A
  · subst e10; rfl
  by_cases e11 : addr = 0xFF4B
  · subst e11; rfl
  by_cases e12 : addr = 0xFF4F
  · subst e12; rfl
  by_cases e13 : addr = 0xFF68
  · subst e13; rfl
  by_cases e14 : addr = 0xFF6A
  · subst e14; rfl
  by_cases e17 : addr = 0xFF6C
  · subst e17; rfl
  unfold Lcd.read_reg Lcd.read_reg.match_1
  rw [dif_neg e0, dif_neg e1, dif_neg e2, dif_neg e3, dif_neg e4, dif_neg e5, dif_neg e6, dif_neg e7,
    dif_neg e8, dif_neg e9, dif_neg e10, dif_neg e11, dif_neg e12, dif_neg e13, dif_neg e14, dif_neg e15,
    dif_neg e16, dif_neg e17]

theorem kc_cpu_read (q : Core) (addr : UInt16) : Kc q.cc q (Lcd.cpu_read q addr).1 := by
  unfold Lcd.cpu_read
  dsimp only
  split
  · split
    · exact kc_vram_readable _ q
    · exact kc_vram_readable _ q
  · split
    · split
      · exact kc_oam_readable _ q
      · exact kc_oam_readable _ q
    · exact kc_read_reg _ q addr

theorem kc_refresh (cc : UInt64) (q : Core) : Kc cc q (Ppu.refresh_ev_next q) := by
  rw [refresh_eq]
  exact Kc.fields rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun b => b.congr rfl rfl rfl rfl rfl rfl rfl)

theorem refreshed_refresh (q : Core) : Refreshed (Ppu.refresh_ev_next q) := refresh_refreshed q

/-! ## Rebuilding `Good` -/

/-- **`Good` from the core part**, for a unit with the same render switch and pipeline, whose core
has the old clock, LCDC and speed and a refreshed event cache. -/
theorem good_of_core (u u' : Unit) (g : Good u) (room : u.ppu.cc.toNat < ROOM)
    (hr : u'.ppu.render = u.ppu.render) (hf : u'.ppu.fifo = u.ppu.fifo) (G : GC u'.ppu.toCore)
    (ec : u'.ppu.cc = u.ppu.cc) (el : u'.ppu.lcdc = u.ppu.lcdc) (ed : u'.ppu.ds = u.ppu.ds)
    (rf : Refreshed u'.ppu.toCore) (hi : GoodIrq.IrqOk u'.ppu.toCore) : Good u' := by
  have C := g.2 room
  refine ⟨⟨G.r717, G.pend, G.ly, fun l => (G.on l).evly, rf, G.bnd, hi⟩, fun _ => ⟨fun l => (G.on l).tm,
    fun l => (G.on l).m1, PipeOk.congr C.pipe hr hf ec ed, fun d l => ?_,
    Fal.congr C.fal hr hf ec ed⟩⟩
  rw [ec]; exact C.dsc (ed ▸ d) (el ▸ l)

/-- `GC` of a `Good` unit's core, below the room. -/
theorem gc_of_good (u : Unit) (g : Good u) (room : u.ppu.cc.toNat < ROOM) : GC u.ppu.toCore := by
  obtain ⟨U, C⟩ := g
  have C' := C room
  exact ⟨U.r717, U.pend, U.ly, U.bnd, fun l => ⟨l, U.r717, U.bnd, U.ly, U.evly l, C'.tm l, C'.m1 l⟩⟩

/-- An operation whose core is `refresh_ev_next (F core)` for a `Kc` step `F`. -/
theorem good_kc (u : Unit) (x : Core) (g : Good u) (room : u.ppu.cc.toNat + 8 < ROOM)
    (k : Kc u.ppu.cc u.ppu.toCore x) (ki : GoodIrq.IrqOk u.ppu.toCore → GoodIrq.IrqOk x) :
    Good { u with ppu := { u.ppu with toCore := Ppu.refresh_ev_next x } } := by
  have hR : ROOM ≤ 2 ^ 60 := Nat.le_refl _
  have C := g.2 (by omega)
  obtain ⟨G, ec, el, ed⟩ := k rfl (by omega) C.dsc (gc_of_good u g (by omega))
  have d2 : x.ds = true → (x.lcdc &&& 0x80 == 0) = false → 2 ≤ u.ppu.cc.toNat := by
    intro a b; rw [ed] at a; rw [el] at b; exact C.dsc a b
  have rf := refreshed_refresh x
  have hi := GoodIrq.ik_refresh_ev_next (ki g.1.irq)
  obtain ⟨G', ec', el', ed'⟩ := kc_refresh u.ppu.cc x ec (by omega) d2 G
  generalize Ppu.refresh_ev_next x = y at rf G' ec' el' ed' hi
  exact good_of_core u { u with ppu := { u.ppu with toCore := y } } g (by omega) rfl rfl G' ec'
    (el'.trans el) (ed'.trans ed) rf hi

/-! ## The operations -/

theorem good_read (u : Unit) (a : UInt16) (g : Good u) (room : u.ppu.cc.toNat + 8 < ROOM) :
    Good (PpuPort.read u a).1 :=
  good_kc u _ g room (kc_cpu_read u.ppu.toCore a) (fun h => GoodIrq.ik_cpu_read h a)

theorem good_hdma_period (u : Unit) (g : Good u) (room : u.ppu.cc.toNat + 8 < ROOM) :
    Good (DmaPpu.hdma_period u).1 :=
  good_kc u _ g room (kc_is_hdma u.ppu.toCore) (fun h => GoodIrq.ik_is_hdma h _)

theorem good_oam_read_blocked (u : Unit) (g : Good u) (room : u.ppu.cc.toNat + 8 < ROOM) :
    Good (PpuPort.oam_read_blocked u).1 :=
  good_kc u _ g room (kc_oam_readable _ u.ppu.toCore) (fun h => GoodIrq.ik_oam_readable h _)

theorem good_oam_write_blocked (u : Unit) (g : Good u) (room : u.ppu.cc.toNat + 8 < ROOM) :
    Good (PpuPort.oam_write_blocked u).1 :=
  good_kc u _ g room (kc_oam_writable _ u.ppu.toCore) (fun h => GoodIrq.ik_oam_writable h _)

theorem good_paint (u : Unit) (c : UInt16) (g : Good u) : Good (DmaPpu.paint u c) :=
  good_ppu rfl g

/-! ## `sync_ahead` and `disable_hdma` -/

theorem kc_update_at (cc c : UInt64) (q : Core) (hc1 : cc.toNat ≤ c.toNat) (hc2 : c.toNat ≤ cc.toNat + 2) :
    Kc cc q (Lcd.update q c) := by
  intro ec r d G
  by_cases lc : (q.lcdc &&& 0x80 == 0) = true
  · have e : Lcd.update q c = q := by unfold Lcd.update; rw [if_pos lc]
    rw [e]; exact ⟨G, ec, rfl, rfl⟩
  · have lc' : (q.lcdc &&& 0x80 == 0) = false := Bool.eq_false_iff.mpr lc
    have P := G.on lc'
    obtain ⟨P', e1, e2, e3⟩ := pre_update P c (by rw [ec]; exact r) (fun x => by rw [ec]; exact d x lc')
      (by rw [ec]; exact hc1) (by rw [ec]; exact hc2)
    exact ⟨⟨P'.r717, by rw [GoodPend.pend_update G.r717 c]; exact G.pend, P'.ly, P'.bnd, fun _ => P'⟩,
      e1.trans ec, e2, e3⟩

theorem kc_flush (cc : UInt64) (q : Core) (v : Video) : Kc cc q (Ppu.flush q v).1 := by
  obtain ⟨px, h⟩ := flush_shape q v
  rw [h]
  intro ec r d G
  exact (Kc.fields (q := q) (q' := { q with pend_px := px, pend_n := 0 }) rfl G.pend.symm rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl (fun b => b.congr rfl rfl rfl rfl rfl rfl rfl)) ec r d G

theorem good_sync_ahead (u : Unit) (k : UInt8) (g : Good u) (room : u.ppu.cc.toNat + 8 < ROOM)
    (hk : k.toNat ≤ 2) : Good (PpuPort.sync_ahead u k) := by
  have hR : ROOM ≤ 2 ^ 60 := Nat.le_refl _
  have C := g.2 (by omega)
  have hc : (u.ppu.cc + k.toUInt64).toNat = u.ppu.cc.toNat + k.toNat := by
    rw [UInt64.toNat_add, UInt8.toNat_toUInt64]; omega
  obtain ⟨G, ec, el, ed⟩ := kc_update_at u.ppu.cc (u.ppu.cc + k.toUInt64) u.ppu.toCore (by omega) (by omega)
    rfl (by omega) C.dsc (gc_of_good u g (by omega))
  have hi0 := GoodIrq.ik_update g.1.irq (u.ppu.cc + k.toUInt64)
  show Good (Unit.sync_ahead u k)
  unfold Unit.sync_ahead Ppu.sync_ahead
  dsimp only
  generalize Lcd.update u.ppu.toCore (u.ppu.cc + k.toUInt64) = x at G ec el ed hi0
  have hi1 := GoodIrq.ik_flush (GoodIrq.ik_refresh_ev_next hi0) u.video
  obtain ⟨px, hfl⟩ := flush_shape (Ppu.refresh_ev_next x) u.video
  have K := (kc_refresh u.ppu.cc x).trans (kc_flush u.ppu.cc (Ppu.refresh_ev_next x) u.video)
  have rf := flush_refreshed _ u.video (refreshed_refresh x)
  clear hfl
  have d2 : x.ds = true → (x.lcdc &&& 0x80 == 0) = false → 2 ≤ u.ppu.cc.toNat := by
    intro a b; rw [ed] at a; rw [el] at b; exact C.dsc a b
  obtain ⟨G', ec', el', ed'⟩ := K ec (by omega) d2 G
  clear K
  generalize Ppu.flush (Ppu.refresh_ev_next x) u.video = r at rf G' ec' el' ed' hi1 ⊢
  exact good_of_core u _ g (by omega) rfl rfl G' ec' (el'.trans el) (ed'.trans ed) rf hi1

theorem tm_set_ev {q : Core} (T : Tm q) (i : Nat) (hi : i < 8) (h3 : i ≠ 3) (w : UInt64)
    (hw : q.cc.toNat < w.toNat ∧ q.now.toNat < w.toNat) :
    Tm (Lcd.set_ev q i w) := by
  have hs : (Lcd.set_ev q i w).ev.size = 8 := by rw [FrameLaw.set_ev_size]; exact T.sz
  have he : ∀ j, (Lcd.set_ev q i w).evAt j = if j = i then w else q.evAt j := by
    intro j
    by_cases hj : j = i
    · subst hj; rw [if_pos rfl]; exact evAt_set_ev_self q j w (by rw [T.sz]; exact hi)
    · rw [if_neg hj]; exact evAt_set_ev q i j w (Ne.symm hj)
  refine ⟨T.neg, T.lo, T.lag, T.lead, T.ahead, T.nowly, T.soon, T.big, T.par, fun j hj => ?_, T.dsl,
    by rw [he 3, if_neg (Ne.symm h3)]; exact T.lyc, hs, ?_, T.soon1, T.cyc, T.cpar⟩
  · rw [he j]; split
    · exact Nat.le_of_lt hw.2
    · exact T.evs j hj
  · show q.ly_time.toNat ≤ _ + 456 * stepN q
    rw [he 3, if_neg (Ne.symm h3)]; exact T.lyev

theorem kc_disable (cc : UInt64) (q : Core) : Kc cc q (Lcd.set_ev q EV_HDMA DISABLED) := by
  intro ec r _ G
  refine ⟨⟨G.r717, G.pend, G.ly, G.bnd.congr rfl rfl rfl rfl rfl rfl rfl, fun lc => ?_⟩, ec, rfl, rfl⟩
  have P := G.on lc
  have hd := dis_toNat
  have hc := q.ly_time.toNat_lt
  have hq : q.cc.toNat + 8 < 2 ^ 60 := by rw [ec]; exact r
  have hlag := P.tm.lag
  refine ⟨P.lcd, P.r717, P.bnd.congr rfl rfl rfl rfl rfl rfl rfl, P.ly, P.evly,
    tm_set_ev P.tm 5 (by decide) (by decide) DISABLED ⟨by rw [hd]; omega, by rw [hd]; omega⟩, ?_⟩
  · show ((Lcd.set_ev q EV_HDMA DISABLED).evAt EV_M1IRQ).toNat ≤ q.cc.toNat + M1_AHEAD
    rw [evAt_set_ev q EV_HDMA EV_M1IRQ DISABLED (by decide)]; exact P.m1

theorem good_disable_hdma (u : Unit) (g : Good u) (room : u.ppu.cc.toNat + 8 < ROOM) :
    Good (DmaPpu.disable_hdma u) :=
  good_kc u _ g room (kc_disable _ u.ppu.toCore) (fun h => GoodIrq.ik_set_ev h _ _)

/-! ## `oam_bug` -/

section Oam
variable {cc : UInt64} {q0 p : Core}

attribute [local irreducible] OamBug.set_byte OamBug.copy_row_go OamBug.secondary OamBug.tertiary
  OamBug.quaternary OamBug.write_corruption OamBug.write_corruption_go OamBug.read_corruption
  OamBug.edge_read OamBug.edge_read_go OamBug.edge_read_last Lcd.oam_readable Lcd.oam_writable

theorem kb_set_byte (h : Kc cc q0 p) (i : Nat) (v : UInt8) : Kc cc q0 (OamBug.set_byte p i v) := by
  unfold OamBug.set_byte
  split
  · exact h.trans (Kc.fields rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (fun b => b.congr rfl rfl rfl rfl rfl rfl rfl))
  · split
    · exact h.trans (Kc.fields rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (fun b => b.congr rfl rfl rfl rfl rfl rfl rfl))
    · exact h

theorem kb_set_word (h : Kc cc q0 p) (i : Nat) (v : UInt16) : Kc cc q0 (OamBug.set_word p i v) := by
  unfold OamBug.set_word
  exact kb_set_byte (kb_set_byte h _ _) _ _

theorem kb_write_corruption_go (row : Nat) : ∀ (fuel i : Nat) (q : Core), Kc cc q0 q →
    Kc cc q0 (OamBug.write_corruption_go row fuel i q) := by
  intro fuel
  induction fuel with
  | zero => intro i q h; simp only [OamBug.write_corruption_go]; exact h
  | succ fuel ih =>
    intro i q h
    unfold OamBug.write_corruption_go
    exact ih _ _ (kb_set_byte h _ _)

theorem kb_copy_row_go (src dst : Nat) : ∀ (fuel i : Nat) (q : Core), Kc cc q0 q →
    Kc cc q0 (OamBug.copy_row_go src dst fuel i q) := by
  intro fuel
  induction fuel with
  | zero => intro i q h; simp only [OamBug.copy_row_go]; exact h
  | succ fuel ih =>
    intro i q h
    unfold OamBug.copy_row_go
    exact ih _ _ (kb_set_byte h _ _)

theorem kb_copy_row (h : Kc cc q0 p) (src dst : Nat) : Kc cc q0 (OamBug.copy_row p src dst) := by
  unfold OamBug.copy_row
  exact kb_copy_row_go src dst 8 0 p h

theorem kb_secondary (h : Kc cc q0 p) (row : Nat) : Kc cc q0 (OamBug.secondary p row) := by
  unfold OamBug.secondary
  try dsimp only
  repeat' (first | split | exact h | apply kb_copy_row | apply kb_set_word | split | dsimp only)

theorem kb_tertiary (h : Kc cc q0 p) (row : Nat) (which : UInt8) : Kc cc q0 (OamBug.tertiary p row which) := by
  unfold OamBug.tertiary
  try dsimp only
  repeat' (first | split | exact h | apply kb_copy_row | apply kb_set_word | split | dsimp only)

theorem kb_quaternary (h : Kc cc q0 p) (row : Nat) : Kc cc q0 (OamBug.quaternary p row) := by
  unfold OamBug.quaternary
  try dsimp only
  repeat' (first | split | exact h | apply kb_copy_row | apply kb_set_word | split | dsimp only)

theorem kb_write_corruption (h : Kc cc q0 p) : Kc cc q0 (OamBug.write_corruption p) := by
  unfold OamBug.write_corruption
  try dsimp only
  repeat' (first | split | exact h | apply kb_write_corruption_go | apply kb_set_word | split | dsimp only)

theorem kb_read_corruption (h : Kc cc q0 p) : Kc cc q0 (OamBug.read_corruption p) := by
  unfold OamBug.read_corruption
  try dsimp only
  repeat' (first | split | exact h | apply kb_copy_row | apply kb_set_word | apply kb_secondary | apply kb_tertiary | apply kb_quaternary | split | dsimp only)

theorem kb_edge_read_go (base : Nat) : ∀ (fuel i : Nat) (q : Core), Kc cc q0 q →
    Kc cc q0 (OamBug.edge_read_go base fuel i q) := by
  intro fuel
  induction fuel with
  | zero => intro i q h; simp only [OamBug.edge_read_go]; exact h
  | succ fuel ih =>
    intro i q h
    unfold OamBug.edge_read_go
    exact ih _ _ (kb_set_byte h _ _)

theorem kb_edge_read_last (h : Kc cc q0 p) (a : Nat) : Kc cc q0 (OamBug.edge_read_last p a) := by
  unfold OamBug.edge_read_last
  try dsimp only
  repeat' (first | split | exact h | apply kb_copy_row | apply kb_set_word | split | dsimp only)

theorem kb_edge_read (h : Kc cc q0 p) (addr : UInt16) : Kc cc q0 (OamBug.edge_read p addr) := by
  unfold OamBug.edge_read
  try dsimp only
  repeat' (first | split | exact h | apply kb_edge_read_go | apply kb_edge_read_last | apply kb_set_word | split | dsimp only)

end Oam

theorem kc_trigger (q : Core) (addr : UInt16) (kind : UInt8) : Kc q.cc q (OamBug.trigger q addr kind) := by
  have ha : Kc q.cc q { q with accessed_oam_row := OamBug.accessed_row q } :=
    Kc.fields rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun b => b.congr rfl rfl rfl rfl rfl rfl rfl)
  have hr : Kc q.cc q (Lcd.oam_readable (Lcd.oam_writable { q with accessed_oam_row := OamBug.accessed_row q } q.cc).1 q.cc).1 :=
    (ha.trans (kc_oam_writable _ _)).trans (kc_oam_readable _ _)
  unfold OamBug.trigger
  dsimp only
  split
  · exact Kc.refl _ q
  · split
    · split
      · exact kb_read_corruption hr
      · split
        · exact kb_edge_read hr _
        · exact hr
    · split
      · exact hr
      · exact kb_write_corruption hr

theorem good_oam_bug (u : Unit) (a : UInt16) (k : UInt8) (g : Good u) (room : u.ppu.cc.toNat + 8 < ROOM) :
    Good (DmaPpu.oam_bug u a k) :=
  good_kc u _ g room (kc_trigger u.ppu.toCore a k) (fun h => GoodIrq.ik_trigger h a k)

end Ratboy.Ppu.GoodPpu
