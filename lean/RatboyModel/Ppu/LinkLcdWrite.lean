/-
The write path of lcd.rt: the model (`Ppu/Lcd.lean`) computes the functions of
`Spec/PpuLcd.lean` up to `cpu_write`. As in `LinkLcdOps.lean`, the runs of the LCD a function
makes are hypotheses, collected per function in the `…L` predicates.
SPDX-License-Identifier: GPL-2.0-only.
-/
import RatboyModel.Ppu.LinkLcdRegs
import RatboyModel.Ppu.LinkRenderTop

namespace Ratboy.Ppu.LinkLcdWrite

open Ratboy.Ppu Ratboy.Ppu.PortLink Ratboy.Ppu.Lcd
open RatboyModel.Spec
open RatboyModel.Prelude
open Ratboy.Ppu.LinkLcd (nblt nble nbeq ev_abs flag_irq_link)
open Ratboy.Ppu.LinkCore (w64_add)
open Ratboy.Ppu.LinkLcdOps
open Ratboy.Ppu.LinkLcdRegs
open Ratboy.Ppu.LinkLcdEvents (set_ev_link predict_ly predict_ev_link disabled_link bne_disabled
  mode3_cycles_change_link schedule_all_link)

attribute [local irreducible] Lcd.update Lcd.schedule_all Lcd.mode3_cycles_change Lcd.get_stat
  PpuLcd.catch_up PpuLcd.schedule_all PpuLcd.mode3_cycles_change PpuLcd.get_stat

theorem bne0 (a m : UInt8) : (a &&& m != 0) = !(Nat.beq (Nat.land a.toNat m.toNat) 0) :=
  Ratboy.Ppu.LinkCore.bit_ne a m

theorem beq0 (a m : UInt8) : (a &&& m == 0) = Nat.beq (Nat.land a.toNat m.toNat) 0 :=
  Ratboy.Ppu.LinkCore.bit_eq a m

theorem beq_self_eq_true' (a : UInt8) : (a == a) = true := beq_iff_eq.mpr rfl

theorem u8_n (a k : UInt8) (n : Nat) (h : k.toNat = n) (ne : a = k → False) :
    Nat.beq a.toNat n = false := by
  rw [nbeq]
  exact decide_eq_false (fun e => ne (UInt8.toNat_inj.mp (e.trans h.symm)))

theorem ds_abs (p : Core) : (absCore p).ds = p.ds := rfl
theorem cgb_abs (p : Core) : (absCore p).cgb = p.cgb := rfl

theorem cc_add (p : Core) (cc k : UInt64) : (cc + k).toNat = PpuLycnt.w64 (cc.toNat + k.toNat) :=
  w64_add cc k

/-! ## Scroll, window and OAM -/

theorem scx_at (p : Core) (cc : UInt64) :
    (cc + 2 * cgbu p).toNat =
      PpuLycnt.w64 (cc.toNat + 2 * PpuLcd.cgbu (absCore p)) := by
  have d := cgbu_le p
  have k : (2 : UInt64).toNat = 2 := rfl
  have e : (2 * cgbu p).toNat = 2 * PpuLcd.cgbu (absCore p) := by
    rw [UInt64.toNat_mul, ← cgbu_nat, k]; omega
  rw [w64_add, e]

theorem wx_at (p : Core) (cc : UInt64) :
    (cc + 1 + cgbu p).toNat =
      PpuLycnt.w64 (cc.toNat + 1 + PpuLcd.cgbu (absCore p)) := by
  have k : (1 : UInt64).toNat = 1 := rfl
  rw [w64_add, w64_add, cgbu_nat, k, w64_w64_add]

theorem scx_change_link (p : Core) (v : UInt8) (cc : UInt64) (hl : p.ly.toNat ≤ 153)
    (u : CatchL p (cc + 2 * cgbu p)) :
    absCore (Lcd.scx_change p v cc) = PpuLcd.scx_change (absCore p) v.toNat cc.toNat := by
  unfold PpuLcd.scx_change
  try dsimp only
  rw [← scx_at, ← u]
  unfold Lcd.scx_change
  have h := catch_ly p (cc + 2 * cgbu p) hl
  generalize Lcd.update p (cc + 2 * cgbu p) = q at h ⊢
  exact mode3_cycles_change_link { q with scx := v } h

theorem scy_change_link (p : Core) (v : UInt8) (cc : UInt64) (u : CatchL p (cc + 2 * cgbu p)) :
    absCore (Lcd.scy_change p v cc) = PpuLcd.scy_change (absCore p) v.toNat cc.toNat := by
  unfold PpuLcd.scy_change
  try dsimp only
  rw [← scx_at, ← u]
  rfl

theorem wx_change_link (p : Core) (v : UInt8) (cc : UInt64) (hl : p.ly.toNat ≤ 153)
    (u : CatchL p (cc + 1 + cgbu p)) :
    absCore (Lcd.wx_change p v cc) = PpuLcd.wx_change (absCore p) v.toNat cc.toNat := by
  unfold PpuLcd.wx_change
  try dsimp only
  rw [← wx_at, ← u]
  unfold Lcd.wx_change
  have h := catch_ly p (cc + 1 + cgbu p) hl
  generalize Lcd.update p (cc + 1 + cgbu p) = q at h ⊢
  exact mode3_cycles_change_link { q with wx := v } h

def wy_q (p : Core) (v : UInt8) (cc : UInt64) : Core :=
  { Lcd.update p (cc + 1 + cgbu p) with wy := v }

def WyL (p : Core) (v : UInt8) (cc : UInt64) : Prop :=
  CatchL p (cc + 1 + cgbu p) ∧
  (((wy_q p v cc).cgb && (wy_q p v cc).lcdc &&& 0x80 != 0) = false → CatchL (wy_q p v cc) (cc + 2))

theorem wy_now_link (q : Core) (hl : q.ly.toNat ≤ 153) :
    absCore (Lcd.mode3_cycles_change { q with wy2 := q.wy }) = PpuLcd.wy_now (absCore q) := by
  unfold PpuLcd.wy_now
  try dsimp only
  exact mode3_cycles_change_link { q with wy2 := q.wy } hl

theorem wy_change_link (p : Core) (v : UInt8) (cc : UInt64) (hl : p.ly.toNat ≤ 153)
    (u : WyL p v cc) :
    absCore (Lcd.wy_change p v cc) = PpuLcd.wy_change (absCore p) v.toNat cc.toNat := by
  obtain ⟨u1, u2⟩ := u
  have h := catch_ly p (cc + 1 + cgbu p) hl
  have s : absCore { Lcd.update p (cc + 1 + cgbu p) with wy := v } =
      { PpuLcd.catch_up (absCore p) (PpuLycnt.w64 (cc.toNat + 1 + PpuLcd.cgbu (absCore p)))
          with wy := v.toNat } := by
    rw [← wx_at, ← u1]; rfl
  unfold PpuLcd.wy_change
  try dsimp only
  have m : Lcd.wy_change p v cc =
      (let q := wy_q p v cc
       if q.cgb && q.lcdc &&& 0x80 != 0 then set_ev q EV_ONESHOT_UPDATEWY2 (cc + 6 - dsu q)
       else
         let r := Lcd.update q (cc + 2)
         Lcd.mode3_cycles_change { r with wy2 := r.wy }) := rfl
  rw [m]
  have hq : (wy_q p v cc).ly.toNat ≤ 153 := h
  have s' : absCore (wy_q p v cc) =
      { PpuLcd.catch_up (absCore p) (PpuLycnt.w64 (cc.toNat + 1 + PpuLcd.cgbu (absCore p)))
          with wy := v.toNat } := s
  rw [← s']
  try dsimp only
  generalize wy_q p v cc = q at hq u2 ⊢
  unfold PpuLcd.wy_later
  try dsimp only
  have b : (q.lcdc &&& 0x80 != 0) = !(q.lcdc &&& 0x80 == 0) := rfl
  rw [cgb_abs, lcd_off_link]
  rw [b] at u2 ⊢
  cases c : q.cgb && !(q.lcdc &&& 0x80 == 0)
  · simp only [Bool.false_eq_true, if_false]
    have e : (cc + 2).toNat = PpuLycnt.w64 (cc.toNat + 2) := w64_add cc 2
    rw [← e, ← u2 c]
    exact wy_now_link _ (catch_ly q _ hq)
  · simp only [if_true]
    have e : (cc + 6 - dsu q).toNat =
        PpuLycnt.sub64 (PpuLycnt.w64 (cc.toNat + 6)) (PpuLcd.dsu (absCore q)) := by
      rw [← Ratboy.Ppu.LinkLcd.sub64_toNat, w64_add, dsu_nat]; rfl
    rw [← e]
    exact set_ev_link q 1 _

set_option maxRecDepth 100000 in
theorem oam_change_ly (p : Core) (cc : UInt64) (hl : p.ly.toNat ≤ 153) :
    (Lcd.oam_change p cc).ly.toNat ≤ 153 := by
  unfold Lcd.oam_change
  split
  · have e : (Sprites.change (Lcd.update p cc) cc).ly = (Lcd.update p cc).ly :=
      by simpa only [Core.lcdView] using
        congrArg LcdView.ly (Ratboy.Ppu.Sprites.change_lcdView (Lcd.update p cc) cc)
    show (Sprites.change (Lcd.update p cc) cc).ly.toNat ≤ 153
    rw [e]; exact catch_ly p cc hl
  · exact hl

theorem oam_change_link (p : Core) (cc : UInt64) (u : (p.lcdc &&& 0x80 != 0) = true → CatchL p cc) :
    absCore (Lcd.oam_change p cc) = PpuLcd.oam_change (absCore p) cc.toNat := by
  unfold Lcd.oam_change PpuLcd.oam_change
  try dsimp only
  rw [lcd_off_link]
  have b : (p.lcdc &&& 0x80 != 0) = !(p.lcdc &&& 0x80 == 0) := rfl
  rw [b] at u ⊢
  cases c : p.lcdc &&& 0x80 == 0
  case true => rfl
  simp only [Bool.not_false, Bool.false_eq_true, if_false, if_true]
  have uu := u (by rw [c]; rfl)
  unfold PpuLcd.oam_scan_again
  try dsimp only
  try dsimp only
  rw [← uu]
  generalize Lcd.update p cc = q
  rw [← Ratboy.Ppu.LinkSprites.change_link, ← Ratboy.Ppu.LinkSprites.schedule_link]
  exact set_ev_link _ _ _

/-! ## Palettes -/

theorem dmg_store_link (p : Core) (which v : UInt8) :
    absCore (match which with
      | 0 => { p with io_bgp := v }
      | 1 => { p with io_obp0 := v }
      | _ => { p with io_obp1 := v }) = PpuLcd.dmg_store (absCore p) which.toNat v.toNat := by
  unfold PpuLcd.dmg_store
  try dsimp only
  split
  · rfl
  · rfl
  · rename_i h0 h1
    rw [u8_n which 0 0 rfl h0, u8_n which 1 1 rfl h1]; rfl

def DmgL (p : Core) (cc : UInt64) : Prop := (!p.cgb || p.cgb_dmg) = true → CatchL p cc

theorem write_dmg_palette_link (p : Core) (which v : UInt8) (cc : UInt64) (u : DmgL p cc) :
    absCore (Lcd.write_dmg_palette p which v cc) =
      PpuLcd.write_dmg_palette (absCore p) which.toNat v.toNat cc.toNat := by
  unfold PpuLcd.write_dmg_palette
  try dsimp only
  have r : absCore (if !p.cgb || p.cgb_dmg then
        Palette.dmg_palette_change (Lcd.update p cc) which v else p) =
      PpuLcd.dmg_recolor (absCore p) which.toNat v.toNat cc.toNat := by
    unfold PpuLcd.dmg_recolor
    try dsimp only
    have d : (absCore p).cgb_dmg = p.cgb_dmg := rfl
    rw [cgb_abs, d]
    cases c : !p.cgb || p.cgb_dmg
    · rfl
    · simp only [if_true]
      rw [Ratboy.Ppu.LinkPalette.dmg_palette_change_link, u c]
  rw [← r]
  unfold Lcd.write_dmg_palette
  exact dmg_store_link _ which v

theorem color_next_reg (reg : UInt8) : (reg &&& ~~~(0x3F : UInt8)).toNat = Nat.land reg.toNat 192 := by
  have e : ~~~(0x3F : UInt8) = 192 := by decide
  rw [e, UInt8.toNat_and]; rfl

theorem color_next_link (reg : UInt8) (compat : Bool) (index : Nat) (hi : index = (reg &&& 0x3F).toNat) :
    ((reg &&& ~~~(0x3F : UInt8)) |||
      ((index.toUInt8 + (if compat then (0 : UInt8) else reg >>> 7)) &&& 0x3F)).toNat =
      PpuLcd.color_next reg.toNat compat := by
  have i : index = Nat.land reg.toNat 63 := by rw [hi, UInt8.toNat_and]; rfl
  have lt : Nat.land reg.toNat 63 < 256 :=
    Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have a : index.toUInt8.toNat = Nat.land reg.toNat 63 := by
    show index % 256 = _
    rw [i]; exact Nat.mod_eq_of_lt lt
  have s : (reg >>> 7).toNat = reg.toNat / 128 := by
    rw [UInt8.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
  have t : (if compat then (0 : UInt8) else reg >>> 7).toNat =
      (match compat with | true => 0 | false => reg.toNat / 128) := by
    cases compat
    · exact s
    · rfl
  unfold PpuLcd.color_next
  try dsimp only
  rw [UInt8.toNat_or, color_next_reg, UInt8.toNat_and, UInt8.toNat_add, a, t]
  rfl

def ColorL (p : Core) (bg : Bool) (v : UInt8) (cc : UInt64) : Prop :=
  p.cgb = true →
    ((if bg then p.bg_pal.get! ((if bg then p.io_bcps else p.io_ocps) &&& 0x3F).toNat
      else p.obj_pal.get! ((if bg then p.io_bcps else p.io_ocps) &&& 0x3F).toNat) != v) = true →
    M0L p cc ∧ ((cgbp_accessible p cc).2 = true → CatchL (cgbp_accessible p cc).1 cc)

/-! ## The catch-up keeps `cgb_dmg` -/

structure Dm (a : Bool) (k : UInt64) (p : Core) : Prop where
  d : p.cgb_dmg = a
  t : p.cc = k

section Keep
variable {a : Bool} {k : UInt64}

theorem Dm.of_view {p q : Core} (h : Dm a k p) (hv : q.lcdView = p.lcdView) : Dm a k q :=
  ⟨(congrArg LcdView.cgb_dmg hv).trans h.d, (congrArg LcdView.cc hv).trans h.t⟩

theorem Dm.set_ev {p : Core} (h : Dm a k p) (i : Nat) (w : UInt64) : Dm a k (Lcd.set_ev p i w) :=
  ⟨h.d, h.t⟩

theorem Dm.flag_irq {p : Core} (h : Dm a k p) (c : UInt8) (t : UInt64) : Dm a k (Lcd.flag_irq p c t) :=
  ⟨h.d, h.t⟩

theorem Dm.ite {c : Prop} [Decidable c] {x y : Core} (hx : Dm a k x) (hy : Dm a k y) :
    Dm a k (if c then x else y) := by split <;> assumption

theorem Dm.predict {p : Core} (h : Dm a k p) (x : UInt32) : Dm a k (Predict.predicted_next_xpos_time p x).1 :=
  h.of_view (Predict.predicted_next_xpos_time_lcdView p x)

theorem Dm.mode3 {p : Core} (h : Dm a k p) : Dm a k (Lcd.mode3_cycles_change p) := by
  unfold Lcd.mode3_cycles_change
  dsimp only
  have h0 : Dm a k { p with next_m0_time := 0 } := ⟨h.d, h.t⟩
  have key : ∀ q : Core, Dm a k q → Dm a k (if (q.evAt EV_HDMA != DISABLED && q.evAt EV_HDMA > q.last_m0_time) = true then
      Lcd.set_ev { (Predict.predicted_next_xpos_time q 167).1 with
        next_m0_time := (Predict.predicted_next_xpos_time q 167).2 } EV_HDMA
        (Predict.predicted_next_xpos_time q 167).2
    else q) := by
    intro q h1
    refine Dm.ite (Dm.set_ev ?_ EV_HDMA _) h1
    exact ⟨(h1.predict 167).d, (h1.predict 167).t⟩
  exact key _ (Dm.ite ((h0.predict 166).set_ev EV_M0IRQ _) h0)

theorem Dm.mem_event {p : Core} (h : Dm a k p) (idx : Nat) (t : UInt64) :
    Dm a k (Lcd.mem_event p idx t) := by
  unfold Lcd.mem_event
  split
  · exact ⟨h.d, h.t⟩
  · have h1 : Dm a k (Irqs.lyc_do_event p).1 := ⟨h.d, h.t⟩
    exact (Dm.ite (h1.flag_irq 2 t) h1).set_ev _ _
  · have h1 : Dm a k (Sprites.do_event p t).1 := h.of_view (Sprites.do_event_lcdView p t)
    exact (h1.set_ev _ _).mode3
  · have h1 : Dm a k (Lcd.flag_hdma_video p) := by
      unfold Lcd.flag_hdma_video; split
      · exact ⟨h.d, h.t⟩
      · exact h
    have h2 := h1.predict 167
    dsimp only
    refine Dm.set_ev ?_ EV_HDMA _
    exact ⟨h2.d, h2.t⟩
  · unfold Lcd.mode2_irq_event
    dsimp only
    refine Dm.set_ev ?_ _ _
    refine Dm.ite (Dm.flag_irq ?_ _ _) ?_ <;> exact ⟨h.d, h.t⟩
  · dsimp only
    have h1 : Dm a k (Irqs.ms_do_m0 p p.ly p.stat_reg p.lyc_src).1 := ⟨h.d, h.t⟩
    have h2 : Dm a k (if (Irqs.ms_do_m0 p p.ly p.stat_reg p.lyc_src).2 = true then
        Lcd.flag_irq (Irqs.ms_do_m0 p p.ly p.stat_reg p.lyc_src).1 2 t
      else (Irqs.ms_do_m0 p p.ly p.stat_reg p.lyc_src).1) := Dm.ite (h1.flag_irq 2 t) h1
    exact Dm.ite ((h2.predict 166).set_ev _ _) (h2.set_ev _ _)
  · exact (h.flag_irq 2 0).set_ev _ _
  · dsimp only
    refine Dm.set_ev (Dm.mode3 ?_) _ _
    exact ⟨h.d, h.t⟩

end Keep

section
attribute [local irreducible] Render.update Lcd.mem_event Predict.predicted_next_xpos_time
  Sprites.do_event

theorem render_dmg (p : Core) (t : UInt64) : (Render.update p t).cgb_dmg = p.cgb_dmg :=
  congrArg LcdView.cgb_dmg (Ratboy.Ppu.Render.update_lcdView p t)

theorem loop_dmg (cc : UInt64) : ∀ (n : Nat) (p : Core),
    (Lcd.update_loop n p cc).cgb_dmg = p.cgb_dmg
  | 0, _ => rfl
  | n + 1, p => by
    rw [update_loop_succ]
    split
    · rfl
    · refine (loop_dmg cc n _).trans ?_
      unfold step
      split
      · exact render_dmg p _
      · exact (Dm.mem_event (a := p.cgb_dmg) (k := (Render.update p _).cc) ⟨render_dmg p _, rfl⟩ _ _).d

theorem catch_dmg (p : Core) (cc : UInt64) : (Lcd.update p cc).cgb_dmg = p.cgb_dmg := by
  unfold Lcd.update
  split
  · rfl
  · exact (render_dmg _ _).trans (loop_dmg cc _ p)

theorem render_cc (p : Core) (t : UInt64) : (Render.update p t).cc = p.cc :=
  congrArg LcdView.cc (Ratboy.Ppu.Render.update_lcdView p t)

theorem loop_cc (t : UInt64) : ∀ (n : Nat) (p : Core), (Lcd.update_loop n p t).cc = p.cc
  | 0, _ => rfl
  | n + 1, p => by
    rw [update_loop_succ]
    split
    · rfl
    · refine (loop_cc t n _).trans ?_
      unfold step
      split
      · exact render_cc p _
      · exact ((Dm.mem_event (a := (Render.update p _).cgb_dmg) (k := p.cc)
          ⟨rfl, render_cc p _⟩ _ _).t)

theorem catch_cc (p : Core) (t : UInt64) : (Lcd.update p t).cc = p.cc := by
  unfold Lcd.update
  split
  · rfl
  · exact (render_cc _ _).trans (loop_cc t _ p)

end

theorem m0_dmg (p : Core) (cc : UInt64) :
    (m0_time_of_current_line p cc).1.cgb_dmg = p.cgb_dmg := by
  unfold m0_time_of_current_line
  dsimp only
  split
  · show (Predict.predicted_next_xpos_time (Lcd.update p cc) 167).1.cgb_dmg = _
    exact (congrArg LcdView.cgb_dmg
      (Ratboy.Ppu.Predict.predicted_next_xpos_time_lcdView _ _)).trans (catch_dmg p cc)
  · rfl

theorem cgbp_dmg (p : Core) (cc : UInt64) : (Lcd.cgbp_accessible p cc).1.cgb_dmg = p.cgb_dmg := by
  unfold Lcd.cgbp_accessible
  dsimp only
  repeat' split
  all_goals first
    | exact catch_dmg p cc
    | exact (m0_dmg _ _).trans (catch_dmg p cc)

theorem u8_bne (a b : UInt8) : (a != b) = !(Nat.beq a.toNat b.toNat) := by
  unfold bne; rw [Ratboy.Ppu.LinkCore.u8_beq]

theorem write_color_link (p : Core) (bg : Bool) (v : UInt8) (cc : UInt64) (hl : p.ly.toNat ≤ 153)
    (u : ColorL p bg v cc) :
    absCore (Lcd.write_color p bg v cc) =
      PpuLcd.write_color (absCore p) bg v.toNat cc.toNat := by
  unfold Lcd.write_color PpuLcd.write_color
  try dsimp only
  rw [cgb_abs]
  unfold ColorL at u
  cases c : p.cgb
  · rfl
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  have uu := u c
  unfold PpuLcd.color_write
  try dsimp only
  have rg : PpuLcd.color_reg (absCore p) bg = (if bg then p.io_bcps else p.io_ocps).toNat := by
    cases bg <;> rfl
  rw [rg]
  generalize hr : (if bg then p.io_bcps else p.io_ocps) = reg at uu ⊢
  have ix : Nat.land reg.toNat 63 = (reg &&& 0x3F).toNat := by rw [UInt8.toNat_and]; rfl
  have cur : PpuLcd.color_current (absCore p) bg (Nat.land reg.toNat 63) =
      (if bg then p.bg_pal.get! (reg &&& 0x3F).toNat
        else p.obj_pal.get! (reg &&& 0x3F).toNat).toNat := by
    rw [ix]
    cases bg
    · exact Ratboy.Ppu.LinkPalette.at_bytes p.obj_pal _
    · exact Ratboy.Ppu.LinkPalette.at_bytes p.bg_pal _
  rw [cur]
  generalize (if bg then p.bg_pal.get! (reg &&& 0x3F).toNat
        else p.obj_pal.get! (reg &&& 0x3F).toNat) = current at uu ⊢
  have d : (absCore p).cgb_dmg = p.cgb_dmg := rfl
  rw [d, ← color_next_link reg p.cgb_dmg (reg &&& 0x3F).toNat rfl, ix]
  have set : absCore (if current != v then
        let r := cgbp_accessible p cc
        if r.2 then Palette.cgb_color_change (Lcd.update r.1 cc) bg (reg &&& 0x3F).toNat v else r.1
      else p) =
      PpuLcd.color_set (absCore p) bg (reg &&& 0x3F).toNat current.toNat v.toNat cc.toNat := by
    unfold PpuLcd.color_set
    try dsimp only
    have n : Nat.beq current.toNat v.toNat = !(current != v) := by rw [u8_bne, Bool.not_not]
    rw [n]
    cases e : current != v
    · rfl
    obtain ⟨m, k⟩ := uu e
    simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true]
    have a := cgbp_accessible_link p cc hl m.1 m.2
    rw [← a]
    try dsimp only
    unfold PpuLcd.color_store
    try dsimp only
    cases f : (cgbp_accessible p cc).2
    · rfl
    · simp only [if_true]
      rw [Ratboy.Ppu.LinkPalette.cgb_color_change_link, k f]
  have chg : ∀ (q : Core) (i : Nat), (Palette.cgb_color_change q bg i v).cgb_dmg = q.cgb_dmg := by
    intro q i
    unfold Palette.cgb_color_change
    dsimp only
    repeat' split
    all_goals rfl
  have keep : (if current != v then
        let r := cgbp_accessible p cc
        if r.2 then Palette.cgb_color_change (Lcd.update r.1 cc) bg (reg &&& 0x3F).toNat v else r.1
      else p).cgb_dmg = p.cgb_dmg := by
    dsimp only
    repeat' split
    · exact (chg _ _).trans ((catch_dmg _ _).trans (cgbp_dmg p cc))
    · exact cgbp_dmg p cc
    · rfl
  rw [← set, ← keep]
  cases bg <;> rfl

/-! ## STAT -/

theorem reg_ly (p : Core) (s l : UInt8) (cc : UInt64) :
    (Irqs.lyc_reg_change p s l cc).ly = p.ly := by
  unfold Irqs.lyc_reg_change
  try dsimp only
  repeat' split
  all_goals rfl

def stat_mid (p : Core) (data : UInt8) (cc : UInt64) : Core :=
  Irqs.lyc_stat_change { Lcd.update p cc with stat_reg := data } data cc

def stat_m0 (q : Core) (data : UInt8) (cc : UInt64) : Core :=
  if data &&& 0x08 != 0 && q.evAt EV_M0IRQ == DISABLED then
    let r := Predict.predicted_next_xpos_time (Lcd.update q cc) 166
    set_ev r.1 EV_M0IRQ r.2
  else q

def stat_ev (q : Core) (data : UInt8) (cc : UInt64) : Core :=
  let q := set_ev q EV_M2IRQ (mode2_irq_schedule q data cc)
  set_ev q EV_LYCIRQ q.lyc_time

def LcdStatL (p : Core) (data : UInt8) (cc : UInt64) : Prop :=
  CatchL p cc ∧
  (((stat_mid p data cc).lcdc &&& 0x80 != 0) = true →
    ((data &&& 0x08 != 0 && (stat_mid p data cc).evAt EV_M0IRQ == DISABLED) = true →
      CatchL (stat_mid p data cc) cc) ∧
    ((stat_ev (stat_m0 (stat_mid p data cc) data cc) data cc).cgb = false →
      CatchL (stat_ev (stat_m0 (stat_mid p data cc) data cc) data cc) cc))

theorem stat_fire_link (r : Core × Bool) :
    absCore (if r.2 then flag_irq r.1 2 0 else r.1) = PpuLcd.stat_fire (absCore r.1, r.2) := by
  unfold PpuLcd.stat_fire
  try dsimp only
  try dsimp only
  cases r.2
  · rfl
  · exact flag_irq_link r.1 2 0

theorem stat_m0_on_link (q : Core) (data : UInt8) (cc : UInt64) (hl : q.ly.toNat ≤ 153)
    (u : (data &&& 0x08 != 0 && q.evAt EV_M0IRQ == DISABLED) = true → CatchL q cc) :
    absCore (stat_m0 q data cc) = PpuLcd.stat_m0_on (absCore q) data.toNat cc.toNat ∧
    (stat_m0 q data cc).ly.toNat ≤ 153 := by
  have c : (data &&& 0x08 != 0 && q.evAt EV_M0IRQ == DISABLED) =
      (Bool.not (Nat.beq (Nat.land data.toNat 8) 0) &&
        Nat.beq (PpuIrqs.ev_at (absCore q) 7) PpuIrqs.disabled) := by
    rw [bne0, Ratboy.Ppu.LinkCore.u64_beq, disabled_link, ev_abs]; rfl
  unfold stat_m0 PpuLcd.stat_m0_on
  try dsimp only
  rw [← c]
  cases e : (data &&& 0x08 != 0 && q.evAt EV_M0IRQ == DISABLED)
  · exact ⟨rfl, hl⟩
  simp only [if_true]
  have h := catch_ly q cc hl
  rw [← u e]
  exact ⟨predict_ev_link _ 7 166 h (by decide), by
    show (Predict.predicted_next_xpos_time (Lcd.update q cc) 166).1.ly.toNat ≤ 153
    rw [predict_ly]; exact h⟩

theorem stat_ev_link (q : Core) (data : UInt8) (cc : UInt64) (hl : q.ly.toNat ≤ 153) :
    absCore (stat_ev q data cc) = PpuLcd.stat_events (absCore q) data.toNat cc.toNat := by
  unfold stat_ev PpuLcd.stat_events
  try dsimp only
  rw [← Ratboy.Ppu.LinkLcd.mode2_irq_schedule_link q data cc hl]
  have a := set_ev_link q 6 (mode2_irq_schedule q data cc)
  rw [show (EV_M2IRQ : Nat) = 6 from rfl]
  generalize set_ev q 6 (mode2_irq_schedule q data cc) = r at a ⊢
  rw [← a]
  exact set_ev_link r 3 _

theorem dmg_trigger_link (q : Core) (old : UInt8) (cc : UInt64) (hl : q.ly.toNat ≤ 153)
    (u : CatchL q cc) :
    absCore (Lcd.stat_triggers_dmg q old cc).1 =
      (PpuLcd.stat_triggers_dmg (absCore q) old.toNat cc.toNat).1 ∧
    (Lcd.stat_triggers_dmg q old cc).2 =
      (PpuLcd.stat_triggers_dmg (absCore q) old.toNat cc.toNat).2 := by
  have hit : ((lyc_cmp_ly q cc).1 == q.lyc_src) =
      Nat.beq (PpuLcd.lyc_cmp_ly (absCore q) cc.toNat).1 (absCore q).lyc_src := by
    rw [Ratboy.Ppu.LinkCore.u8_beq, ← Ratboy.Ppu.LinkLcd.lyc_cmp_ly_link]; rfl
  have b64 : (old &&& 0x40 == 0) = Nat.beq (Nat.land old.toNat 64) 0 := beq0 old 0x40
  have b8 : (old &&& 0x08 == 0) = Nat.beq (Nat.land old.toNat 8) 0 := beq0 old 0x08
  have b16 : (old &&& 0x10 == 0) = Nat.beq (Nat.land old.toNat 16) 0 := beq0 old 0x10
  have n40 : (old &&& 0x40 != 0) = !(Nat.beq (Nat.land old.toNat 64) 0) := bne0 old 0x40
  have lt : decide (q.ly.toUInt64 < VRES) = Nat.blt (absCore q).ly 144 := by
    rw [nblt]; exact decide_eq_decide.mpr UInt64.lt_iff_toNat_lt
  have m : Lcd.stat_triggers_dmg q old cc =
      (let h := (lyc_cmp_ly q cc).1 == q.lyc_src
       if q.ly.toUInt64 < VRES then
         let m0 := q.evAt EV_M0IRQ
         let r := if m0 == DISABLED && decide (q.ly_time - cc < 456 - 80 - 160) then
           Predict.predicted_next_xpos_time (Lcd.update q cc) 166 else (q, m0)
         if r.2 == DISABLED || decide (r.2 < r.1.ly_time) then (r.1, h && old &&& 0x40 == 0)
         else (r.1, old &&& 0x08 == 0 && !(h && old &&& 0x40 != 0))
       else (q, old &&& 0x10 == 0 && !(h && old &&& 0x40 != 0))) := rfl
  rw [m]
  unfold PpuLcd.stat_triggers_dmg PpuLcd.dmg_trigger
  try dsimp only
  rw [← hit, ← lt, ← b16, ← n40]
  try dsimp only
  generalize ((lyc_cmp_ly q cc).1 == q.lyc_src) = h
  by_cases c : q.ly.toUInt64 < VRES
  case neg =>
    rw [if_neg c, decide_eq_false c]
    exact ⟨rfl, rfl⟩
  rw [if_pos c, decide_eq_true c]
  try dsimp only
  have r : (absCore (if q.evAt EV_M0IRQ == DISABLED && decide (q.ly_time - cc < 456 - 80 - 160) then
          Predict.predicted_next_xpos_time (Lcd.update q cc) 166 else (q, q.evAt EV_M0IRQ)).1,
        (if q.evAt EV_M0IRQ == DISABLED && decide (q.ly_time - cc < 456 - 80 - 160) then
          Predict.predicted_next_xpos_time (Lcd.update q cc) 166
          else (q, q.evAt EV_M0IRQ)).2.toNat) =
      PpuLcd.dmg_m0 (absCore q) (PpuIrqs.ev_at (absCore q) 7) cc.toNat := by
    have k : ((456 : UInt64) - 80 - 160).toNat = 216 := rfl
    have cnd : (q.evAt EV_M0IRQ == DISABLED && decide (q.ly_time - cc < 456 - 80 - 160)) =
        (Nat.beq (PpuIrqs.ev_at (absCore q) 7) PpuIrqs.disabled &&
          Nat.blt (PpuLycnt.sub64 (absCore q).ly_time cc.toNat) 216) := by
      rw [Ratboy.Ppu.LinkCore.u64_beq, disabled_link, ev_abs, nblt]
      refine congrArg (_ && ·) (decide_eq_decide.mpr ?_)
      rw [UInt64.lt_iff_toNat_lt, ← Ratboy.Ppu.LinkLcd.sub64_toNat, k]; rfl
    have z : (q.evAt EV_M0IRQ).toNat = PpuIrqs.ev_at (absCore q) 7 := (ev_abs q 7).symm
    unfold PpuLcd.dmg_m0
    try dsimp only
    rw [← cnd]
    cases q.evAt EV_M0IRQ == DISABLED && decide (q.ly_time - cc < 456 - 80 - 160)
    · simp only [Bool.false_eq_true, if_false]
      rw [z]
    · simp only [if_true]
      rw [← u]
      exact Ratboy.Ppu.LinkPredict.predicted_next_xpos_time_link _ 166
        (catch_ly q cc hl) (by decide)
  rw [← r]
  generalize (if q.evAt EV_M0IRQ == DISABLED && decide (q.ly_time - cc < 456 - 80 - 160) then
    Predict.predicted_next_xpos_time (Lcd.update q cc) 166 else (q, q.evAt EV_M0IRQ)) = s
  unfold PpuLcd.dmg_draw
  try dsimp only
  try dsimp only
  have c2 : (s.2 == DISABLED || decide (s.2 < s.1.ly_time)) =
      (Nat.beq s.2.toNat PpuIrqs.disabled || Nat.blt s.2.toNat (absCore s.1).ly_time) := by
    rw [Ratboy.Ppu.LinkCore.u64_beq, disabled_link, nblt]
    exact congrArg (_ || ·) (decide_eq_decide.mpr UInt64.lt_iff_toNat_lt)
  rw [← c2, ← b64, ← b8]
  cases s.2 == DISABLED || decide (s.2 < s.1.ly_time)
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem lcdstat_change_link (p : Core) (data : UInt8) (cc : UInt64) (hl : p.ly.toNat ≤ 153)
    (hcc : cc.toNat + 2 < 18446744073709551616) (u : LcdStatL p data cc) :
    absCore (Lcd.lcdstat_change p data cc) =
      PpuLcd.lcdstat_change (absCore p) data.toNat cc.toNat ∧
    (Lcd.lcdstat_change p data cc).ly.toNat ≤ 153 := by
  obtain ⟨u1, u2⟩ := u
  have h := catch_ly p cc hl
  have mid : absCore (stat_mid p data cc) =
      PpuIrqs.lyc_stat_change
        { PpuLcd.catch_up (absCore p) cc.toNat with stat_reg := data.toNat } data.toNat cc.toNat := by
    unfold stat_mid
    rw [Ratboy.Ppu.LinkCore.lyc_stat_change_link
      { Lcd.update p cc with stat_reg := data } data cc h, ← u1]
    rfl
  have midl : (stat_mid p data cc).ly.toNat ≤ 153 := by
    unfold stat_mid Irqs.lyc_stat_change
    rw [reg_ly]; exact h
  have old : (PpuLcd.catch_up (absCore p) cc.toNat).stat_reg = (Lcd.update p cc).stat_reg.toNat := by
    rw [← u1]; rfl
  have m : Lcd.lcdstat_change p data cc =
      Irqs.ms_stat_change (if (stat_mid p data cc).lcdc &&& 0x80 != 0 then
        let q := stat_ev (stat_m0 (stat_mid p data cc) data cc) data cc
        let r := if q.cgb then (q, stat_triggers_cgb q (Lcd.update p cc).stat_reg data cc)
          else Lcd.stat_triggers_dmg q (Lcd.update p cc).stat_reg cc
        if r.2 then flag_irq r.1 2 0 else r.1
      else stat_mid p data cc) data cc := rfl
  unfold PpuLcd.lcdstat_change PpuLcd.stat_changed
  try dsimp only
  rw [m, old, ← mid]
  generalize (Lcd.update p cc).stat_reg = o
  have fin : ∀ x : Core, x.ly.toNat ≤ 153 →
      ∀ y, absCore x = y →
      absCore (Irqs.ms_stat_change x data cc) =
        PpuIrqs.ms_stat_change y data.toNat cc.toNat ∧
      (Irqs.ms_stat_change x data cc).ly.toNat ≤ 153 := by
    intro x hx y hy
    rw [← hy]
    refine ⟨Ratboy.Ppu.LinkCore.ms_stat_change_link x data cc hcc, ?_⟩
    have e : (Irqs.ms_stat_change x data cc).ly = x.ly := by
      exact (apply_ite Core.ly _ _ _).trans (ite_self _)
    rw [e]; exact hx
  generalize stat_mid p data cc = q at midl u2 ⊢
  unfold PpuLcd.stat_apply
  try dsimp only
  rw [lcd_off_link]
  have b : (q.lcdc &&& 0x80 != 0) = !(q.lcdc &&& 0x80 == 0) := rfl
  rw [b] at u2 ⊢
  cases c : q.lcdc &&& 0x80 == 0
  case true => exact fin _ midl _ rfl
  obtain ⟨u3, u4⟩ := u2 (by rw [c]; rfl)
  simp only [Bool.not_false, if_true]
  unfold PpuLcd.stat_on
  try dsimp only
  obtain ⟨a1, a2⟩ := stat_m0_on_link q data cc midl u3
  have e1 := stat_ev_link (stat_m0 q data cc) data cc a2
  rw [a1] at e1
  rw [← e1]
  have l2 : (stat_ev (stat_m0 q data cc) data cc).ly.toNat ≤ 153 := a2
  generalize stat_ev (stat_m0 q data cc) data cc = s at u4 l2 ⊢
  unfold PpuLcd.stat_check
  try dsimp only
  rw [cgb_abs]
  cases g : s.cgb
  · simp only [Bool.false_eq_true, if_false]
    obtain ⟨d1, d2⟩ := dmg_trigger_link s o cc l2 (u4 g)
    refine fin _ ?_ _ ?_
    · have dl : (Lcd.stat_triggers_dmg s o cc).1.ly.toNat ≤ 153 := by
        have hs := catch_ly s cc l2
        unfold Lcd.stat_triggers_dmg
        try dsimp only
        repeat' split
        all_goals first
          | exact l2
          | (rw [predict_ly]; exact hs)
      split
      · exact dl
      · exact dl
    · rw [stat_fire_link, d1, d2]
  · simp only [if_true]
    refine fin _ ?_ _ ?_
    · split
      · exact l2
      · exact l2
    · rw [stat_fire_link (s, stat_triggers_cgb s o data cc),
        Ratboy.Ppu.LinkLcd.stat_triggers_cgb_link]

set_option maxRecDepth 100000 in
theorem stat_mask : ∀ s m : UInt8,
    (~~~s &&& 0x40 &&& m != 0) = ((s &&& 0x40 == 0) && (m &&& 0x40 != 0)) := by
  intro s m
  have a : ∀ s : UInt8, ~~~s &&& 0x40 = if s &&& 0x40 == 0 then 0x40 else 0 :=
    all_u8 (by decide)
  have b : ∀ m : UInt8, (0x40 &&& m != 0) = (m &&& 0x40 != 0) := all_u8 (by decide)
  have z : ∀ m : UInt8, (0 &&& m != 0) = false := all_u8 (by decide)
  rw [a]
  cases s &&& 0x40 == 0
  · exact z m
  · exact b m

theorem write_stat_link (p : Core) (data : UInt8) (cc : UInt64) (hl : p.ly.toNat ≤ 153)
    (hcc : cc.toNat + 2 < 18446744073709551616) (u : LcdStatL p data cc) :
    absCore (Lcd.write_stat p data cc) = PpuLcd.write_stat (absCore p) data.toNat cc.toNat := by
  unfold PpuLcd.write_stat
  try dsimp only
  rw [← (lcdstat_change_link p data cc hl hcc u).1]
  unfold Lcd.write_stat
  generalize Lcd.lcdstat_change p data cc = q
  have mk : PpuLcd.write_stat_on (absCore q) data.toNat = PpuLcd.stat_store
      (PpuLcd.stat_off_irq (absCore q) (if q.cgb then data else (0xFF : UInt8)).toNat)
      data.toNat := by
    have g : (absCore q).cgb = q.cgb := rfl
    unfold PpuLcd.write_stat_on
    try dsimp only
    rw [g]; cases q.cgb <;> rfl
  rw [mk]
  have irq : absCore (if q.io_lcdc &&& 0x80 == 0 && q.io_stat &&& 0x04 != 0 &&
          (~~~q.io_stat &&& 0x40 &&& (if q.cgb then data else (0xFF : UInt8))) != 0 then flag_irq q 2 0 else q) =
      PpuLcd.stat_off_irq (absCore q) (if q.cgb then data else (0xFF : UInt8)).toNat := by
    unfold PpuLcd.stat_off_irq PpuLcd.lcd_io_off
    try dsimp only
    have c : (q.io_lcdc &&& 0x80 == 0 && q.io_stat &&& 0x04 != 0 &&
          (~~~q.io_stat &&& 0x40 &&& (if q.cgb then data else (0xFF : UInt8))) != 0) =
        (Nat.beq (Nat.land (absCore q).io_lcdc 128) 0 &&
          Bool.not (Nat.beq (Nat.land (absCore q).io_stat 4) 0) &&
          Nat.beq (Nat.land (absCore q).io_stat 64) 0 &&
          Bool.not (Nat.beq (Nat.land (if q.cgb then data else (0xFF : UInt8)).toNat 64) 0)) := by
      rw [stat_mask, beq0, bne0, beq0, bne0, ← Bool.and_assoc]; rfl
    rw [← c]
    cases q.io_lcdc &&& 0x80 == 0 && q.io_stat &&& 0x04 != 0 &&
      (~~~q.io_stat &&& 0x40 &&& (if q.cgb then data else (0xFF : UInt8))) != 0
    · rfl
    · exact flag_irq_link q 2 0
  unfold PpuLcd.stat_store
  try dsimp only
  rw [← irq]
  have io : (if q.io_lcdc &&& 0x80 == 0 && q.io_stat &&& 0x04 != 0 &&
          (~~~q.io_stat &&& 0x40 &&& (if q.cgb then data else (0xFF : UInt8))) != 0 then flag_irq q 2 0 else q).io_stat = q.io_stat := by
    exact (apply_ite Core.io_stat _ _ _).trans (ite_self _)
  generalize (if q.io_lcdc &&& 0x80 == 0 && q.io_stat &&& 0x04 != 0 &&
          (~~~q.io_stat &&& 0x40 &&& (if q.cgb then data else (0xFF : UInt8))) != 0 then flag_irq q 2 0 else q) = r at io ⊢
  have e : absCore { r with io_stat := (r.io_stat &&& 0x87) ||| (data &&& 0x78) } =
      { absCore r with io_stat := Nat.lor (Nat.land (absCore r).io_stat 135)
                                    (Nat.land data.toNat 120) } := by
    have a : ((r.io_stat &&& 0x87) ||| (data &&& 0x78)).toNat =
        Nat.lor (Nat.land (absCore r).io_stat 135) (Nat.land data.toNat 120) := by
      rw [UInt8.toNat_or, UInt8.toNat_and, UInt8.toNat_and]; rfl
    rw [← a]; rfl
  exact e

/-! ## LYC -/

def LycL (p : Core) (data : UInt8) (cc : UInt64) : Prop := data ≠ p.lyc_src → CatchL p cc

theorem lyc_change_link (p : Core) (data : UInt8) (cc : UInt64) (hl : p.ly.toNat ≤ 153)
    (hcc : cc.toNat + 6 < 18446744073709551616) (u : LycL p data cc) :
    absCore (Lcd.lyc_change p data cc) =
      PpuLcd.lyc_change (absCore p) data.toNat cc.toNat := by
  have c : Nat.beq data.toNat (absCore p).lyc_src = (data == p.lyc_src) :=
    (Ratboy.Ppu.LinkCore.u8_beq _ _).symm
  unfold Lcd.lyc_change PpuLcd.lyc_change
  try dsimp only
  rw [c]
  cases e : data == p.lyc_src
  case true => rfl
  simp only [Bool.false_eq_true, if_false]
  have uu : CatchL p cc := u (fun k => by rw [k, beq_self_eq_true'] at e; cases e)
  have h := catch_ly p cc hl
  unfold PpuLcd.lyc_changed
  try dsimp only
  have o : (absCore p).lyc_src = p.lyc_src.toNat := rfl
  rw [o, ← uu]
  generalize p.lyc_src = old
  generalize Lcd.update p cc = q at h ⊢
  have l1 : (Irqs.lyc_lyc_change q data cc).ly.toNat ≤ 153 := by
    unfold Irqs.lyc_lyc_change; rw [reg_ly]; exact h
  rw [← Ratboy.Ppu.LinkCore.lyc_lyc_change_link q data cc h,
    ← Ratboy.Ppu.LinkCore.ms_lyc_change_link _ data cc hcc]
  generalize Irqs.ms_lyc_change (Irqs.lyc_lyc_change q data cc) data cc = s
  unfold PpuLcd.lyc_apply
  try dsimp only
  rw [lcd_off_link]
  have b : (s.lcdc &&& 0x80 != 0) = !(s.lcdc &&& 0x80 == 0) := rfl
  rw [b]
  cases s.lcdc &&& 0x80 == 0
  case true => rfl
  simp only [Bool.not_false, if_true]
  unfold PpuLcd.lyc_on
  try dsimp only
  have se : absCore (set_ev s EV_LYCIRQ s.lyc_time) =
      PpuLcd.set_ev (absCore s) 3 (absCore s).lyc_time := set_ev_link s 3 _
  rw [← se]
  generalize set_ev s EV_LYCIRQ s.lyc_time = t
  rw [← Ratboy.Ppu.LinkLcd.lyc_triggers_link]
  cases lyc_triggers t old data cc
  · rfl
  simp only [if_true]
  unfold PpuLcd.lyc_fire
  try dsimp only
  have d : (absCore t).ds = t.ds := rfl
  rw [cgb_abs, d]
  cases t.cgb && !t.ds
  · exact flag_irq_link t 2 0
  · have e5 : (cc + 5).toNat = PpuLycnt.w64 (cc.toNat + 5) := w64_add cc 5
    rw [← e5]
    exact set_ev_link t 0 _



/-! ## LCDC -/

theorem chg_ly (q : Core) (cc : UInt64) : (Sprites.change q cc).ly = q.ly := by
  simpa only [Core.lcdView] using
    congrArg LcdView.ly (Ratboy.Ppu.Sprites.change_lcdView q cc)

set_option maxRecDepth 100000 in
theorem set_lcdc_ly (p : Core) (d : UInt8) (cc : UInt64) (h : p.ly.toNat ≤ 153) :
    (Render.set_lcdc p d cc).ly.toNat ≤ 153 := by
  let rising : Core :=
    let a := { p with now := cc, last_m0_time := 0 }
    let b := Sprites.enable_display (Lycnt.reset a 0 cc) cc
    let c := { b with we_master := d &&& 0x20 != 0 && b.wy == 0, win_draw_state := 0,
                      state := PState.M3StartF0 }
    { c with cycles := Int64.neg (Render.m3_start_line_cycle c + 2) }
  let other : Core :=
    if (p.lcdc ^^^ d) &&& 0x20 != 0 then
      if d &&& 0x20 == 0 then
        if p.win_draw_state == Ratboy.Ppu.Render.WIN_DRAW_STARTED || p.xpos.toUInt32 == Ratboy.Ppu.Render.XPOS_END then
          { p with win_draw_state := p.win_draw_state &&& ~~~Ratboy.Ppu.Render.WIN_DRAW_STARTED }
        else p
      else if p.win_draw_state == Ratboy.Ppu.Render.WIN_DRAW_START then
        { p with win_draw_state := p.win_draw_state ||| Ratboy.Ppu.Render.WIN_DRAW_STARTED, win_ypos := p.win_ypos + 1 }
      else p
    else p
  let q : Core := if (p.lcdc ^^^ d) &&& d &&& 0x80 != 0 then rising else other
  let last : Core → Core := fun q =>
    if (q.lcdc ^^^ d) &&& 0x04 != 0 then
      let s := if q.lcdc &&& d &&& 0x80 != 0 then Sprites.change q cc else q
      { s with large_sprites_src := d &&& 0x04 != 0 }
    else q
  have m : Render.set_lcdc p d cc = { last q with lcdc := d } := rfl
  have hr : rising.ly.toNat ≤ 153 := by
    have e : rising.ly = (0 : UInt8) := rfl
    rw [e]; decide
  have ho : other.ly = p.ly := by
    dsimp only [other]
    repeat' split
    all_goals rfl
  have hq : q.ly.toNat ≤ 153 := by
    dsimp only [q]
    split
    · exact hr
    · rw [ho]; exact h
  have hl : ∀ q : Core, (last q).ly = q.ly := by
    intro q
    dsimp only [last]
    split
    · show (if (q.lcdc &&& d &&& 0x80 != 0) = true then Sprites.change q cc else q).ly = q.ly
      split
      · exact chg_ly q cc
      · rfl
    · rfl
  rw [m]
  show (last q).ly.toNat ≤ 153
  rw [hl]; exact hq

theorem set_lcdc_link (p : Core) (d : UInt8) (cc : UInt64) :
    absCore (Render.set_lcdc p d cc) = PpuRenderRun.set_lcdc (absCore p) d.toNat cc.toNat :=
  Ratboy.Ppu.LinkRenderTop.set_lcdc_link p d cc

def lcdc_a (p : Core) (data : UInt8) (cc : UInt64) : Core :=
  Render.set_lcdc (Lcd.update p (cc + 1)) ((p.lcdc &&& ~~~(0x10 : UInt8)) ||| (data &&& 0x10))
    (cc + 1)

def lcdc_b (p : Core) (data : UInt8) (cc : UInt64) : Core :=
  Render.set_lcdc (Lcd.update p cc) ((p.lcdc &&& 0x04) ||| (data &&& ~~~(0x04 : UInt8))) cc

def LcdcL (p : Core) (data : UInt8) (cc : UInt64) : Prop :=
  if ((p.lcdc ^^^ data) &&& 0x80 != 0) = true then CatchL p cc
  else if (data &&& 0x80 != 0) = true then
    if p.cgb = true then CatchL p (cc + 1) ∧ CatchL (lcdc_a p data cc) (cc + 2)
    else CatchL p cc ∧ (((p.lcdc ^^^ data) &&& 0x04 != 0) = true →
      CatchL (lcdc_b p data cc) (cc + 2))
  else CatchL p cc

theorem changed_link (old d m : UInt8) :
    ((old ^^^ d) &&& m != 0) = PpuLcd.changed old.toNat d.toNat m.toNat := by
  unfold PpuLcd.changed
  rw [bne0, UInt8.toNat_xor]; rfl

theorem no_events_link :
    (Array.replicate 8 DISABLED).toList.map UInt64.toNat = PpuLcd.no_events := by decide

theorem mode3_if_link (go : Bool) (q : Core) (h : q.ly.toNat ≤ 153) :
    absCore (if go then Lcd.mode3_cycles_change q else q) = PpuLcd.mode3_if go (absCore q) := by
  unfold PpuLcd.mode3_if
  cases go
  · rfl
  · exact mode3_cycles_change_link q h

theorem sprites_at_link (q : Core) (t : UInt64) :
    absCore (set_ev q EV_SPRITEMAP (Sprites.schedule q t)) =
      PpuLcd.sprites_at (absCore q) t.toNat := by
  unfold PpuLcd.sprites_at
  try dsimp only
  rw [← Ratboy.Ppu.LinkSprites.schedule_link]
  exact set_ev_link q 4 _

theorem lcdc_change_link (p : Core) (data : UInt8) (cc : UInt64) (hl : p.ly.toNat ≤ 153)
    (u : LcdcL p data cc) :
    absCore (Lcd.lcdc_change p data cc) =
      PpuLcd.lcdc_change (absCore p) data.toNat cc.toNat := by
  have lc : (absCore p).lcdc = p.lcdc.toNat := rfl
  have c80 : ((p.lcdc ^^^ data) &&& 0x80 != 0) =
      PpuLcd.changed p.lcdc.toNat data.toNat 128 := changed_link _ _ 0x80
  have d80 : (data &&& 0x80 != 0) = !(Nat.beq (Nat.land data.toNat 128) 0) := bne0 data 0x80
  have e1 : (cc + 1).toNat = PpuLycnt.w64 (cc.toNat + 1) := w64_add cc 1
  have e2 : (cc + 2).toNat = PpuLycnt.w64 (cc.toNat + 2) := w64_add cc 2
  unfold LcdcL at u
  unfold PpuLcd.lcdc_change
  try dsimp only
  rw [lc, ← c80]
  have m : Lcd.lcdc_change p data cc =
      (if ((p.lcdc ^^^ data) &&& 0x80 != 0) = true then
        let q := Render.set_lcdc (Lcd.update p cc) data cc
        if (data &&& 0x80 != 0) = true then
          let a := Irqs.lyc_lcd_reset q
          let b := { a with ms_lyc := a.lyc_src }
          let c := { b with ev := (Array.replicate 8 DISABLED).set! EV_HDMA (b.evAt EV_HDMA) }
          Lcd.schedule_all c cc false
        else { q with ev := Array.replicate 8 DISABLED }
      else if (data &&& 0x80 != 0) = true then
        if p.cgb = true then
          let a := lcdc_a p data cc
          let b := Render.set_lcdc (Lcd.update a (cc + 2)) data (cc + 2)
          let c := if ((p.lcdc ^^^ data) &&& 0x04 != 0) = true then
              set_ev b EV_SPRITEMAP (Sprites.schedule b (cc + 2)) else b
          if ((p.lcdc ^^^ data) &&& 0x20 != 0) = true then Lcd.mode3_cycles_change c else c
        else
          let a := lcdc_b p data cc
          let c := if ((p.lcdc ^^^ data) &&& 0x04 != 0) = true then
              let b := Render.set_lcdc (Lcd.update a (cc + 2)) data (cc + 2)
              set_ev b EV_SPRITEMAP (Sprites.schedule b (cc + 2))
            else a
          if ((p.lcdc ^^^ data) &&& (0x20 ||| 0x02) != 0) = true then Lcd.mode3_cycles_change c
          else c
      else Render.set_lcdc (Lcd.update p cc) data cc) := by
    with_unfolding_all rfl
  rw [m]
  cases c : (p.lcdc ^^^ data) &&& 0x80 != 0
  case true =>
    rw [if_pos c] at u
    simp only [if_true]
    have h := catch_ly p cc hl
    have q : absCore (Render.set_lcdc (Lcd.update p cc) data cc) =
        PpuRenderRun.set_lcdc (PpuLcd.catch_up (absCore p) cc.toNat) data.toNat cc.toNat := by
      rw [set_lcdc_link, u]
    have ql := set_lcdc_ly (Lcd.update p cc) data cc h
    rw [← q]
    generalize Render.set_lcdc (Lcd.update p cc) data cc = s at ql ⊢
    unfold PpuLcd.lcdc_power
    try dsimp only
    rw [d80]
    cases z : Nat.beq (Nat.land data.toNat 128) 0
    case true =>
      simp only [Bool.not_true, Bool.false_eq_true, if_false]
      rw [← no_events_link]; rfl
    simp only [Bool.not_false, if_true]
    unfold PpuLcd.power_on PpuLcd.power_clear
    try dsimp only
    rw [← Ratboy.Ppu.LinkCore.lyc_lcd_reset_link]
    have al : (Irqs.lyc_lcd_reset s).ly.toNat ≤ 153 := ql
    generalize Irqs.lyc_lcd_reset s = a at al ⊢
    have bl : ({ a with ms_lyc := a.lyc_src } : Core).ly.toNat ≤ 153 := al
    have bs : absCore { a with ms_lyc := a.lyc_src } =
        { absCore a with ms_lyc := (absCore a).lyc_src } := rfl
    rw [← bs]
    let b : Core := { a with ms_lyc := a.lyc_src }
    have ce : absCore { b with ev := (Array.replicate 8 DISABLED).set! EV_HDMA (b.evAt EV_HDMA) } =
        { absCore b with ev := List.set PpuLcd.no_events 5 (PpuIrqs.ev_at (absCore b) 5) } := by
      have k : ((Array.replicate 8 DISABLED).set! EV_HDMA (b.evAt EV_HDMA)).toList.map UInt64.toNat
          = List.set PpuLcd.no_events 5 (PpuIrqs.ev_at (absCore b) 5) := by
        rw [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, List.map_set, no_events_link,
          ev_abs]
        rfl
      rw [← k]; rfl
    exact (schedule_all_link _ cc false (by exact bl)).trans
      (congrArg (fun x => PpuLcd.schedule_all x cc.toNat false) ce)
  rw [if_neg (Bool.eq_false_iff.mp c)] at u
  simp only [Bool.false_eq_true, if_false]
  unfold PpuLcd.lcdc_same_power
  try dsimp only
  cases d : data &&& 0x80 != 0
  case false =>
    rw [if_neg (Bool.eq_false_iff.mp d)] at u
    have z : Nat.beq (Nat.land data.toNat 128) 0 = true := by
      rw [d80] at d; simpa using d
    rw [z]
    simp only [Bool.false_eq_true, if_false]
    rw [set_lcdc_link, u]
  rw [if_pos d] at u
  have z : Nat.beq (Nat.land data.toNat 128) 0 = false := by
    rw [d80] at d; simpa using d
  have g : (absCore p).cgb = p.cgb := rfl
  rw [z, g]
  simp only [if_true]
  have c4 : ((p.lcdc ^^^ data) &&& 0x04 != 0) = PpuLcd.changed p.lcdc.toNat data.toNat 4 :=
    changed_link _ _ 0x04
  have c32 : ((p.lcdc ^^^ data) &&& 0x20 != 0) = PpuLcd.changed p.lcdc.toNat data.toNat 32 :=
    changed_link _ _ 0x20
  have c34 : ((p.lcdc ^^^ data) &&& (0x20 ||| 0x02) != 0) =
      PpuLcd.changed p.lcdc.toNat data.toNat 34 := changed_link _ _ (0x20 ||| 0x02)
  cases k : p.cgb
  case true =>
    rw [if_pos k] at u
    obtain ⟨u1, u2⟩ := u
    simp only [if_true]
    have al : (lcdc_a p data cc).ly.toNat ≤ 153 :=
      set_lcdc_ly _ _ _ (catch_ly p (cc + 1) hl)
    have a : absCore (lcdc_a p data cc) = PpuRenderRun.set_lcdc
        (PpuLcd.catch_up (absCore p) (PpuLycnt.w64 (cc.toNat + 1)))
        (Nat.lor (Nat.land p.lcdc.toNat 239) (Nat.land data.toNat 16))
        (PpuLycnt.w64 (cc.toNat + 1)) := by
      have v : ((p.lcdc &&& ~~~(0x10 : UInt8)) ||| (data &&& 0x10)).toNat =
          Nat.lor (Nat.land p.lcdc.toNat 239) (Nat.land data.toNat 16) := by
        have n : ~~~(0x10 : UInt8) = 239 := by decide
        rw [n, UInt8.toNat_or, UInt8.toNat_and, UInt8.toNat_and]; rfl
      unfold lcdc_a
      rw [set_lcdc_link, u1, v, e1]
    unfold PpuLcd.lcdc_cgb PpuLcd.lcdc_cgb_late
    try dsimp only
    rw [← a, ← e2, ← c4, ← c32]
    generalize lcdc_a p data cc = q at al u2 ⊢
    have bl := set_lcdc_ly (Lcd.update q (cc + 2)) data (cc + 2) (catch_ly q (cc + 2) al)
    have b : absCore (Render.set_lcdc (Lcd.update q (cc + 2)) data (cc + 2)) =
        PpuRenderRun.set_lcdc (PpuLcd.catch_up (absCore q) (cc + 2).toNat) data.toNat
          (cc + 2).toNat := by
      rw [set_lcdc_link, u2]
    rw [← b]
    generalize Render.set_lcdc (Lcd.update q (cc + 2)) data (cc + 2) = s at bl ⊢
    have cl : (if ((p.lcdc ^^^ data) &&& 0x04 != 0) = true then
        set_ev s EV_SPRITEMAP (Sprites.schedule s (cc + 2)) else s).ly.toNat ≤ 153 := by
      split
      · exact bl
      · exact bl
    have s1 : absCore (if ((p.lcdc ^^^ data) &&& 0x04 != 0) = true then
        set_ev s EV_SPRITEMAP (Sprites.schedule s (cc + 2)) else s) =
        PpuLcd.sprites_if ((p.lcdc ^^^ data) &&& 0x04 != 0) (absCore s) (cc + 2).toNat := by
      unfold PpuLcd.sprites_if
      cases (p.lcdc ^^^ data) &&& 0x04 != 0
      · rfl
      · exact sprites_at_link _ _
    rw [← s1]
    exact mode3_if_link _ _ cl
  rw [if_neg (Bool.eq_false_iff.mp k)] at u
  obtain ⟨u1, u2⟩ := u
  simp only [Bool.false_eq_true, if_false]
  have al : (lcdc_b p data cc).ly.toNat ≤ 153 := set_lcdc_ly _ _ _ (catch_ly p cc hl)
  have a : absCore (lcdc_b p data cc) = PpuRenderRun.set_lcdc
      (PpuLcd.catch_up (absCore p) cc.toNat)
      (Nat.lor (Nat.land p.lcdc.toNat 4) (Nat.land data.toNat 251)) cc.toNat := by
    have v : ((p.lcdc &&& 0x04) ||| (data &&& ~~~(0x04 : UInt8))).toNat =
        Nat.lor (Nat.land p.lcdc.toNat 4) (Nat.land data.toNat 251) := by
      have n : ~~~(0x04 : UInt8) = 251 := by decide
      rw [n, UInt8.toNat_or, UInt8.toNat_and, UInt8.toNat_and]; rfl
    unfold lcdc_b
    rw [set_lcdc_link, u1, v]
  unfold PpuLcd.lcdc_dmg PpuLcd.lcdc_dmg_late
  try dsimp only
  rw [← a, ← c4, ← c34]
  generalize lcdc_b p data cc = q at al u2 ⊢
  have cl : (if ((p.lcdc ^^^ data) &&& 0x04 != 0) = true then
      let b := Render.set_lcdc (Lcd.update q (cc + 2)) data (cc + 2)
      set_ev b EV_SPRITEMAP (Sprites.schedule b (cc + 2))
    else q).ly.toNat ≤ 153 := by
    split
    · exact set_lcdc_ly _ _ _ (catch_ly q (cc + 2) al)
    · exact al
  have s1 : absCore (if ((p.lcdc ^^^ data) &&& 0x04 != 0) = true then
      let b := Render.set_lcdc (Lcd.update q (cc + 2)) data (cc + 2)
      set_ev b EV_SPRITEMAP (Sprites.schedule b (cc + 2))
    else q) = (match ((p.lcdc ^^^ data) &&& 0x04 != 0) with
      | true => PpuLcd.lcdc_dmg_size (absCore q) data.toNat cc.toNat
      | false => absCore q) := by
    cases w : (p.lcdc ^^^ data) &&& 0x04 != 0
    · rfl
    simp only [if_true]
    unfold PpuLcd.lcdc_dmg_size
    try dsimp only
    have b : absCore (Render.set_lcdc (Lcd.update q (cc + 2)) data (cc + 2)) =
        PpuRenderRun.set_lcdc (PpuLcd.catch_up (absCore q) (cc + 2).toNat) data.toNat
          (cc + 2).toNat := by
      rw [set_lcdc_link, u2 w]
    rw [← e2, ← b]
    exact sprites_at_link _ _
  exact (mode3_if_link _ _ cl).trans (congrArg (PpuLcd.mode3_if _) s1)

theorem lcdc_change_ly (p : Core) (data : UInt8) (cc : UInt64) (hl : p.ly.toNat ≤ 153)
    (u : LcdcL p data cc) :
    (absCore (Lcd.lcdc_change p data cc)) =
      PpuLcd.lcdc_change (absCore p) data.toNat cc.toNat := lcdc_change_link p data cc hl u

def WlcdcL (p : Core) (data : UInt8) (cc : UInt64) : Prop :=
  p.io_lcdc ≠ data →
    if ((p.io_lcdc ^^^ data) &&& 0x80 != 0) = true then
      if (data &&& 0x80 != 0) = true then LcdcL p data cc
      else M0L p cc ∧ LcdcL (get_stat p p.io_lyc cc).1 data cc
    else LcdcL p data cc

theorem lcd_on_irq_link (q : Core) (stat : UInt8) :
    absCore (if (q.io_stat &&& 0x40 != 0 && q.io_lyc == 0 && stat &&& 0x04 == 0) = true then
      flag_irq q 2 0 else q) = PpuLcd.lcd_on_irq (absCore q) stat.toNat := by
  unfold PpuLcd.lcd_on_irq
  try dsimp only
  have c : (q.io_stat &&& 0x40 != 0 && q.io_lyc == 0 && stat &&& 0x04 == 0) =
      (Bool.not (Nat.beq (Nat.land (absCore q).io_stat 64) 0) &&
        Nat.beq (absCore q).io_lyc 0 && Nat.beq (Nat.land stat.toNat 4) 0) := by
    rw [bne0, beq0, Ratboy.Ppu.LinkCore.u8_beq]; rfl
  rw [← c]
  cases (q.io_stat &&& 0x40 != 0 && q.io_lyc == 0 && stat &&& 0x04 == 0)
  · rfl
  · exact flag_irq_link q 2 0

theorem lcd_off_state_link (q : Core) (stat : UInt8) (hdma : Bool) :
    absCore (
      let p := { q with io_stat := q.io_stat ||| (stat &&& 0x04) }
      let frame := Render.shl_ds p FRAME_CYCLES
      let p := { p with off_cycles := frame - Render.shl_ds p (4 * 456) }
      if hdma then { p with hdma_request := true } else p) =
      PpuLcd.lcd_off_state (absCore q) stat.toNat hdma := by
  unfold PpuLcd.lcd_off_state PpuLcd.lcd_off_blank
  try dsimp only
  have s : absCore { q with io_stat := q.io_stat ||| (stat &&& 0x04) } =
      { absCore q with io_stat := Nat.lor (absCore q).io_stat (Nat.land stat.toNat 4) } := by
    have a : (q.io_stat ||| (stat &&& 0x04)).toNat =
        Nat.lor (absCore q).io_stat (Nat.land stat.toNat 4) := by
      rw [UInt8.toNat_or, UInt8.toNat_and]; rfl
    rw [← a]; rfl
  rw [← s]
  generalize ({ q with io_stat := q.io_stat ||| (stat &&& 0x04) } : Core) = r
  have o : (Render.shl_ds r FRAME_CYCLES - Render.shl_ds r (4 * 456)).toNat =
      PpuLycnt.sub64 (PpuLycnt.shl_ds (absCore r) 70224) (PpuLycnt.shl_ds (absCore r) 1824) := by
    have k1 : FRAME_CYCLES.toNat = 70224 := rfl
    have k2 : ((4 : UInt64) * 456).toNat = 1824 := rfl
    rw [← Ratboy.Ppu.LinkLcd.sub64_toNat, Ratboy.Ppu.LinkCore.shl_ds_link,
      Ratboy.Ppu.LinkCore.shl_ds_link, k1, k2]
  rw [← o]
  cases hdma <;> rfl

section
attribute [local irreducible] Lcd.lcdc_change PpuLcd.lcdc_change Render.shl_ds
  PpuLycnt.shl_ds

set_option maxHeartbeats 2000000 in
theorem write_lcdc_link (p : Core) (data : UInt8) (cc : UInt64) (hl : p.ly.toNat ≤ 153)
    (u : WlcdcL p data cc) :
    absCore (Lcd.write_lcdc p data cc) =
      PpuLcd.write_lcdc (absCore p) data.toNat cc.toNat := by
  have c : Nat.beq (absCore p).io_lcdc data.toNat = (p.io_lcdc == data) :=
    (Ratboy.Ppu.LinkCore.u8_beq _ _).symm
  unfold PpuLcd.write_lcdc
  try dsimp only
  rw [c]
  cases e : p.io_lcdc == data
  case true =>
    unfold Lcd.write_lcdc
    rw [if_pos e]
  simp only [Bool.false_eq_true, if_false]
  have ne : p.io_lcdc ≠ data := fun k => by
    rw [k, beq_self_eq_true'] at e; cases e
  have uu := u ne
  have m : Lcd.write_lcdc p data cc =
      { (if ((p.io_lcdc ^^^ data) &&& 0x80 != 0) = true then
          let r := if (data &&& 0x80 != 0) = true then (p, p.io_stat) else get_stat p p.io_lyc cc
          let hdma := r.1.evAt EV_HDMA != DISABLED
          let a := Lcd.lcdc_change r.1 data cc
          let b := { a with io_stat := a.io_stat &&& 0xF8 }
          if (data &&& 0x80 != 0) = true then
            if (b.io_stat &&& 0x40 != 0 && b.io_lyc == 0 && r.2 &&& 0x04 == 0) = true then
              flag_irq b 2 0 else b
          else
            let q := { b with io_stat := b.io_stat ||| (r.2 &&& 0x04) }
            let frame := Render.shl_ds q FRAME_CYCLES
            let q := { q with off_cycles := frame - Render.shl_ds q (4 * 456) }
            if hdma then { q with hdma_request := true } else q
        else Lcd.lcdc_change p data cc) with io_lcdc := data } := by
    unfold Lcd.write_lcdc
    rw [if_neg (Bool.eq_false_iff.mp e)]
  rw [m]
  unfold PpuLcd.lcdc_store
  try dsimp only
  have st : ∀ x : Core, absCore { x with io_lcdc := data } =
      { absCore x with io_lcdc := data.toNat } := fun _ => rfl
  rw [st]
  refine congrArg (fun y : PpuState.PpuCore => { y with io_lcdc := data.toNat }) ?_
  have c80 : ((p.io_lcdc ^^^ data) &&& 0x80 != 0) =
      PpuLcd.changed (absCore p).io_lcdc data.toNat 128 := changed_link _ _ 0x80
  have d80 : (data &&& 0x80 != 0) = !(Nat.beq (Nat.land data.toNat 128) 0) := bne0 data 0x80
  unfold PpuLcd.lcdc_written
  try dsimp only
  rw [← c80]
  cases k : (p.io_lcdc ^^^ data) &&& 0x80 != 0
  case false =>
    rw [if_neg (Bool.eq_false_iff.mp k)] at uu
    simp only [Bool.false_eq_true, if_false]
    exact lcdc_change_link p data cc hl uu
  rw [if_pos k] at uu
  simp only [if_true]
  have rr : ∀ r : Core × UInt8, r.1.ly.toNat ≤ 153 → LcdcL r.1 data cc →
      PpuLcd.lcdc_stat (absCore p) data.toNat cc.toNat = (absCore r.1, r.2.toNat) →
      absCore (let hdma := r.1.evAt EV_HDMA != DISABLED
        let a := Lcd.lcdc_change r.1 data cc
        let b := { a with io_stat := a.io_stat &&& 0xF8 }
        if (data &&& 0x80 != 0) = true then
          if (b.io_stat &&& 0x40 != 0 && b.io_lyc == 0 && r.2 &&& 0x04 == 0) = true then
            flag_irq b 2 0 else b
        else
          let q := { b with io_stat := b.io_stat ||| (r.2 &&& 0x04) }
          let frame := Render.shl_ds q FRAME_CYCLES
          let q := { q with off_cycles := frame - Render.shl_ds q (4 * 456) }
          if hdma then { q with hdma_request := true } else q) =
      PpuLcd.lcdc_switch_from (PpuLcd.lcdc_stat (absCore p) data.toNat cc.toNat)
        data.toNat cc.toNat := by
    intro r rl lr es
    rw [es]
    unfold PpuLcd.lcdc_switch_from
    try dsimp only
    have hd : (r.1.evAt EV_HDMA != DISABLED) =
        Bool.not (Nat.beq (PpuIrqs.ev_at (absCore r.1) 5) PpuIrqs.disabled) := by
      rw [bne_disabled, ev_abs]; rfl
    rw [← hd, ← lcdc_change_link r.1 data cc rl lr]
    try dsimp only
    generalize (r.1.evAt EV_HDMA != DISABLED) = hdma
    generalize Lcd.lcdc_change r.1 data cc = a
    unfold PpuLcd.lcdc_after
    try dsimp only
    have b : absCore { a with io_stat := a.io_stat &&& 0xF8 } =
        { absCore a with io_stat := Nat.land (absCore a).io_stat 248 } := by
      have v : (a.io_stat &&& 0xF8).toNat = Nat.land (absCore a).io_stat 248 := by
        rw [UInt8.toNat_and]; rfl
      rw [← v]; rfl
    rw [← b]
    rw [d80]
    cases z : Nat.beq (Nat.land data.toNat 128) 0
    · simp only [Bool.not_false, if_true]
      exact lcd_on_irq_link { a with io_stat := a.io_stat &&& 0xF8 } r.2
    · simp only [Bool.not_true, Bool.false_eq_true, if_false]
      exact lcd_off_state_link { a with io_stat := a.io_stat &&& 0xF8 } r.2 hdma
  cases d : data &&& 0x80 != 0
  case true =>
    rw [if_pos d] at uu
    have z : Nat.beq (Nat.land data.toNat 128) 0 = false := by
      rw [d80] at d; simpa using d
    have es : PpuLcd.lcdc_stat (absCore p) data.toNat cc.toNat = (absCore p, p.io_stat.toNat) := by
      unfold PpuLcd.lcdc_stat
      try dsimp only
      rw [z]; rfl
    have := rr (p, p.io_stat) hl uu es
    rw [d] at this
    simp only [if_true] at this ⊢
    exact this
  rw [if_neg (Bool.eq_false_iff.mp d)] at uu
  have z : Nat.beq (Nat.land data.toNat 128) 0 = true := by
    rw [d80] at d; simpa using d
  have es : PpuLcd.lcdc_stat (absCore p) data.toNat cc.toNat =
      (absCore (get_stat p p.io_lyc cc).1, (get_stat p p.io_lyc cc).2.toNat) := by
    unfold PpuLcd.lcdc_stat
    try dsimp only
    rw [z, get_stat_link p p.io_lyc cc hl uu.1]; rfl
  have := rr (get_stat p p.io_lyc cc) (get_stat_ly p p.io_lyc cc hl) uu.2 es
  rw [d] at this
  simp only [Bool.false_eq_true, if_false] at this ⊢
  exact this

end

/-! ## The register and memory writes -/

/-- The runs a register write at `cc` needs. -/
def RegWriteL (p : Core) (addr : UInt16) (v : UInt8) (cc : UInt64) : Prop :=
  (addr = 0xFF40 → WlcdcL p v cc) ∧ (addr = 0xFF41 → LcdStatL p v cc) ∧
  (addr = 0xFF42 → CatchL p (cc + 2 * cgbu p)) ∧ (addr = 0xFF43 → CatchL p (cc + 2 * cgbu p)) ∧
  (addr = 0xFF45 → LycL p v cc) ∧ ((addr = 0xFF47 ∨ addr = 0xFF48 ∨ addr = 0xFF49) → DmgL p cc) ∧
  (addr = 0xFF4A → WyL p v cc) ∧ (addr = 0xFF4B → CatchL p (cc + 1 + cgbu p)) ∧
  (addr = 0xFF69 → ColorL p true v cc) ∧ (addr = 0xFF6B → ColorL p false v cc)

theorem io_store_link (p : Core) (a : UInt16) (v : UInt8) (q : Core)
    (m : Lcd.write_reg p a v p.cc = q)
    (s : PpuLcd.io_store (absCore p) a.toNat v.toNat = absCore q) :
    absCore (Lcd.write_reg p a v p.cc) = PpuLcd.io_store (absCore p) a.toNat v.toNat := by
  rw [m, s]

theorem reg_scy_link (p : Core) (v : UInt8) (cc : UInt64) (u : CatchL p (cc + 2 * cgbu p)) :
    absCore { Lcd.scy_change p v cc with io_scy := v } =
      PpuLcd.reg_scy (absCore p) v.toNat cc.toNat := by
  unfold PpuLcd.reg_scy
  try dsimp only
  rw [← scy_change_link p v cc u]; rfl

theorem reg_scx_link (p : Core) (v : UInt8) (cc : UInt64) (hl : p.ly.toNat ≤ 153)
    (u : CatchL p (cc + 2 * cgbu p)) :
    absCore { Lcd.scx_change p v cc with io_scx := v } =
      PpuLcd.reg_scx (absCore p) v.toNat cc.toNat := by
  unfold PpuLcd.reg_scx
  try dsimp only
  rw [← scx_change_link p v cc hl u]; rfl

theorem reg_lyc_link (p : Core) (v : UInt8) (cc : UInt64) (hl : p.ly.toNat ≤ 153)
    (hcc : cc.toNat + 6 < 18446744073709551616) (u : LycL p v cc) :
    absCore { Lcd.lyc_change p v cc with io_lyc := v } =
      PpuLcd.reg_lyc (absCore p) v.toNat cc.toNat := by
  unfold PpuLcd.reg_lyc
  try dsimp only
  rw [← lyc_change_link p v cc hl hcc u]; rfl

theorem reg_wy_link (p : Core) (v : UInt8) (cc : UInt64) (hl : p.ly.toNat ≤ 153)
    (u : WyL p v cc) :
    absCore { Lcd.wy_change p v cc with io_wy := v } =
      PpuLcd.reg_wy (absCore p) v.toNat cc.toNat := by
  unfold PpuLcd.reg_wy
  try dsimp only
  rw [← wy_change_link p v cc hl u]; rfl

theorem reg_wx_link (p : Core) (v : UInt8) (cc : UInt64) (hl : p.ly.toNat ≤ 153)
    (u : CatchL p (cc + 1 + cgbu p)) :
    absCore { Lcd.wx_change p v cc with io_wx := v } =
      PpuLcd.reg_wx (absCore p) v.toNat cc.toNat := by
  unfold PpuLcd.reg_wx
  try dsimp only
  rw [← wx_change_link p v cc hl u]; rfl

section
attribute [local irreducible] Lcd.write_lcdc Lcd.write_stat Lcd.scy_change Lcd.scx_change
  Lcd.lyc_change Lcd.wy_change Lcd.wx_change Lcd.write_dmg_palette Lcd.write_color
  PpuLcd.write_lcdc PpuLcd.write_stat PpuLcd.reg_scy PpuLcd.reg_scx PpuLcd.reg_lyc
  PpuLcd.reg_wy PpuLcd.reg_wx PpuLcd.write_dmg_palette PpuLcd.write_color

theorem write_reg_link (p : Core) (addr : UInt16) (v : UInt8) (cc : UInt64)
    (hl : p.ly.toNat ≤ 153) (hcc : cc.toNat + 6 < 18446744073709551616)
    (u : RegWriteL p addr v cc) :
    absCore (Lcd.write_reg p addr v cc) =
      PpuLcd.write_reg (absCore p) addr.toNat v.toNat cc.toNat := by
  obtain ⟨u40, u41, u42, u43, u45, u47, u4a, u4b, u69, u6b⟩ := u
  by_cases h40 : addr = 0xFF40
  · subst h40; exact write_lcdc_link p v cc hl (u40 rfl)
  by_cases h41 : addr = 0xFF41
  · subst h41; exact write_stat_link p v cc hl (by omega) (u41 rfl)
  by_cases h42 : addr = 0xFF42
  · subst h42; exact reg_scy_link p v cc (u42 rfl)
  by_cases h43 : addr = 0xFF43
  · subst h43; exact reg_scx_link p v cc hl (u43 rfl)
  by_cases h45 : addr = 0xFF45
  · subst h45; exact reg_lyc_link p v cc hl hcc (u45 rfl)
  by_cases h46 : addr = 0xFF46
  · subst h46; rfl
  by_cases h47 : addr = 0xFF47
  · subst h47; exact write_dmg_palette_link p 0 v cc (u47 (Or.inl rfl))
  by_cases h48 : addr = 0xFF48
  · subst h48; exact write_dmg_palette_link p 1 v cc (u47 (Or.inr (Or.inl rfl)))
  by_cases h49 : addr = 0xFF49
  · subst h49; exact write_dmg_palette_link p 2 v cc (u47 (Or.inr (Or.inr rfl)))
  by_cases h4A : addr = 0xFF4A
  · subst h4A; exact reg_wy_link p v cc hl (u4a rfl)
  by_cases h4B : addr = 0xFF4B
  · subst h4B; exact reg_wx_link p v cc hl (u4b rfl)
  by_cases h69 : addr = 0xFF69
  · subst h69; exact write_color_link p true v cc hl (u69 rfl)
  by_cases h6B : addr = 0xFF6B
  · subst h6B; exact write_color_link p false v cc hl (u6b rfl)
  by_cases h4F : addr = 0xFF4F
  · subst h4F
    show absCore (if (p.cgb && !p.cgb_dmg) = true then
        { p with vram_bank := v &&& 1, io_vbk := 0xFE ||| v } else p) =
      (match (p.cgb && Bool.not p.cgb_dmg) with
        | true => { absCore p with vram_bank := Nat.land v.toNat 1, io_vbk := Nat.lor 254 v.toNat }
        | false => absCore p)
    cases p.cgb && !p.cgb_dmg
    · rfl
    · have a : (v &&& 1).toNat = Nat.land v.toNat 1 := by rw [UInt8.toNat_and]; rfl
      have b : (0xFE ||| v).toNat = Nat.lor 254 v.toNat := by rw [UInt8.toNat_or]; rfl
      simp only [if_true]
      rw [← a, ← b]; rfl
  by_cases h68 : addr = 0xFF68
  · subst h68
    show absCore (if p.cgb = true then { p with io_bcps := v ||| 0x40 } else p) =
      (match p.cgb with
        | true => { absCore p with io_bcps := Nat.lor v.toNat 64 }
        | false => absCore p)
    have a : (v ||| 0x40).toNat = Nat.lor v.toNat 64 := by rw [UInt8.toNat_or]; rfl
    by_cases h : p.cgb = true
    · have e : (match p.cgb with
          | true => { absCore p with io_bcps := Nat.lor v.toNat 64 }
          | false => absCore p) = { absCore p with io_bcps := Nat.lor v.toNat 64 } := by
        rw [h]
      rw [if_pos h, e, ← a]; rfl
    · rw [if_neg h, Bool.eq_false_iff.mpr h]
  by_cases h6A : addr = 0xFF6A
  · subst h6A
    show absCore (if p.cgb = true then { p with io_ocps := v ||| 0x40 } else p) =
      (match p.cgb with
        | true => { absCore p with io_ocps := Nat.lor v.toNat 64 }
        | false => absCore p)
    have a : (v ||| 0x40).toNat = Nat.lor v.toNat 64 := by rw [UInt8.toNat_or]; rfl
    by_cases h : p.cgb = true
    · have e : (match p.cgb with
          | true => { absCore p with io_ocps := Nat.lor v.toNat 64 }
          | false => absCore p) = { absCore p with io_ocps := Nat.lor v.toNat 64 } := by
        rw [h]
      rw [if_pos h, e, ← a]; rfl
    · rw [if_neg h, Bool.eq_false_iff.mpr h]
  by_cases h6C : addr = 0xFF6C
  · subst h6C
    show absCore (if p.cgb = true then { p with io_opri := v ||| 0xFE } else p) =
      (match p.cgb with
        | true => { absCore p with io_opri := Nat.lor v.toNat 254 }
        | false => absCore p)
    have a : (v ||| 0xFE).toNat = Nat.lor v.toNat 254 := by rw [UInt8.toNat_or]; rfl
    by_cases h : p.cgb = true
    · have e : (match p.cgb with
          | true => { absCore p with io_opri := Nat.lor v.toNat 254 }
          | false => absCore p) = { absCore p with io_opri := Nat.lor v.toNat 254 } := by
        rw [h]
      rw [if_pos h, e, ← a]; rfl
    · rw [if_neg h, Bool.eq_false_iff.mpr h]
  have d : Lcd.write_reg p addr v cc = p := by
    delta Lcd.write_reg Lcd.write_reg.match_1
    dsimp only
    rw [dif_neg h40, dif_neg h41, dif_neg h42, dif_neg h43, dif_neg h45, dif_neg h46,
      dif_neg h47, dif_neg h48, dif_neg h49, dif_neg h4A, dif_neg h4B, dif_neg h4F,
      dif_neg h68, dif_neg h6A, dif_neg h69, dif_neg h6B, dif_neg h6C]
  have s : PpuLcd.write_reg (absCore p) addr.toNat v.toNat cc.toNat = absCore p := by
    unfold PpuLcd.write_reg PpuLcd.write_reg_high PpuLcd.io_store
    dsimp only
    rw [u16_nbeq addr 0xFF40 65344 rfl h40, u16_nbeq addr 0xFF41 65345 rfl h41,
      u16_nbeq addr 0xFF42 65346 rfl h42, u16_nbeq addr 0xFF43 65347 rfl h43,
      u16_nbeq addr 0xFF45 65349 rfl h45, u16_nbeq addr 0xFF46 65350 rfl h46,
      u16_nbeq addr 0xFF47 65351 rfl h47, u16_nbeq addr 0xFF48 65352 rfl h48,
      u16_nbeq addr 0xFF49 65353 rfl h49, u16_nbeq addr 0xFF4A 65354 rfl h4A,
      u16_nbeq addr 0xFF4B 65355 rfl h4B, u16_nbeq addr 0xFF4F 65359 rfl h4F,
      u16_nbeq addr 0xFF68 65384 rfl h68, u16_nbeq addr 0xFF6A 65386 rfl h6A,
      u16_nbeq addr 0xFF69 65385 rfl h69, u16_nbeq addr 0xFF6B 65387 rfl h6B,
      u16_nbeq addr 0xFF6C 65388 rfl h6C]
  rw [d, s]

end

/-- The runs a CPU write needs. -/
def WriteL (p : Core) (addr : UInt16) (v : UInt8) : Prop :=
  if (decide (addr ≥ 0x8000) && decide (addr ≤ 0x9FFF)) = true then
    M0L p p.cc ∧ ((vram_writable p p.cc).2 = true → CatchL (vram_writable p p.cc).1 p.cc)
  else if (decide (addr ≥ 0xFE00) && decide (addr ≤ 0xFEFF)) = true then
    M0L p p.cc ∧ (((oam_writable p p.cc).1.lcdc &&& 0x80 != 0) = true →
      CatchL (oam_writable p p.cc).1 p.cc)
  else RegWriteL p addr v p.cc

/-- `cpu_write`. -/
theorem cpu_write_link (p : Core) (addr : UInt16) (v : UInt8) (hl : p.ly.toNat ≤ 153)
    (hcc : p.cc.toNat + 6 < 18446744073709551616) (u : WriteL p addr v) :
    absCore (Lcd.cpu_write p addr v) =
      PpuLcd.cpu_write (absCore p) addr.toNat v.toNat := by
  have ec : (absCore p).cc = p.cc.toNat := rfl
  unfold Lcd.cpu_write PpuLcd.cpu_write
  try dsimp only
  rw [← u16_range addr 0x8000 0x9FFF 32768 40959 rfl rfl,
    ← u16_range addr 0xFE00 0xFEFF 65024 65279 rfl rfl, ec]
  unfold WriteL at u
  cases c1 : (decide (addr ≥ 0x8000) && decide (addr ≤ 0x9FFF))
  case true =>
    rw [if_pos c1] at u
    obtain ⟨m, k⟩ := u
    simp only [if_true]
    rw [← vram_writable_link p p.cc hl m.1 m.2]
    generalize vram_writable p p.cc = r at k ⊢
    unfold PpuLcd.vram_written
    try dsimp only
    cases w : r.2
    · rfl
    simp only [if_true]
    unfold PpuLcd.vram_store
    try dsimp only
    rw [← k w]
    generalize Lcd.update r.1 p.cc = s
    rw [← Ratboy.Ppu.LinkLcd.vram_index_link]
    have a : (absCore s).vram = PortLink.bytes s.vram := rfl
    have b : PortLink.bytes (s.vram.set! (vram_index s addr) v) =
        List.set (PortLink.bytes s.vram) (vram_index s addr) v.toNat :=
      Ratboy.Ppu.LinkPalette.map_set! UInt8.toNat s.vram.data _ v
    rw [a, ← b]; rfl
  rw [if_neg (Bool.eq_false_iff.mp c1)] at u
  simp only [Bool.false_eq_true, if_false]
  cases c2 : (decide (addr ≥ 0xFE00) && decide (addr ≤ 0xFEFF))
  case true =>
    rw [if_pos c2] at u
    obtain ⟨m, k⟩ := u
    simp only [if_true]
    rw [← oam_writable_link p p.cc hl m.1 m.2]
    generalize oam_writable p p.cc = r at k ⊢
    unfold PpuLcd.oam_written
    try dsimp only
    have e : (addr &&& 0xFF).toNat = Nat.land addr.toNat 255 := by rw [UInt16.toNat_and]; rfl
    have d : (absCore r.1).oam_dma = r.1.oam_dma := rfl
    have g : (absCore r.1).cgb = r.1.cgb := rfl
    rw [← e, d, g, nblt]
    generalize (addr &&& 0xFF).toNat = a
    cases w : (r.2 && !r.1.oam_dma && (decide (a < 160) || r.1.cgb))
    · rfl
    simp only [if_true]
    rw [← oam_change_link r.1 p.cc k]
    generalize oam_change r.1 p.cc = s
    unfold PpuLcd.oam_store
    try dsimp only
    rw [nblt]
    have o : (absCore s).oam = PortLink.bytes s.oam := rfl
    have x : (absCore s).extra_oam = PortLink.bytes s.extra_oam := rfl
    by_cases h : a < 160
    · have b : PortLink.bytes (s.oam.set! a v) = List.set (PortLink.bytes s.oam) a v.toNat :=
        Ratboy.Ppu.LinkPalette.map_set! UInt8.toNat s.oam.data _ v
      rw [if_pos h, decide_eq_true h, o, ← b]; rfl
    · have b : PortLink.bytes (s.extra_oam.set! (a - 160) v) =
          List.set (PortLink.bytes s.extra_oam) (a - 160) v.toNat :=
        Ratboy.Ppu.LinkPalette.map_set! UInt8.toNat s.extra_oam.data _ v
      rw [if_neg h, decide_eq_false h, x, ← b]; rfl
  rw [if_neg (Bool.eq_false_iff.mp c2)] at u
  simp only [Bool.false_eq_true, if_false]
  exact write_reg_link p addr v p.cc hl hcc u

end Ratboy.Ppu.LinkLcdWrite
