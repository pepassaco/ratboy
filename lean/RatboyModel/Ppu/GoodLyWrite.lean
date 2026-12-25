/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.GoodLyOps
/-! The grade `G k` through a register/memory write and `sync_ahead`: they catch up to at most
`cc + 2`, so the grade becomes at most `max k 2`. -/

namespace Ratboy.Ppu.GoodLy
open Ratboy.Ppu Ratboy.Ppu.CatchUp Ratboy.Ppu.GoodDot Ratboy.Ppu.GoodPpu Ratboy.Quick.Behind Ratboy.Gb Ratboy.Machine

set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

/-- Room for every catch-up of a write at clock `cc` under the bound `M`. -/
structure WRoom (M : Nat) (cc : UInt64) : Prop where
  m : cc.toNat + 914 ≤ M
  s : cc.toNat + 8 < 2 ^ 60

variable {M : Nat} {cc : UInt64}

theorem WRoom.r0 (w : WRoom M cc) : Room M cc := by
  have := w.m; have := w.s; constructor <;> omega

theorem WRoom.add (w : WRoom M cc) (j : UInt64) (hj : j.toNat ≤ 2) : Room M (cc + j) := by
  have := w.m; have := w.s
  have e : (cc + j).toNat = cc.toNat + j.toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  constructor <;> omega

theorem WRoom.add2 (w : WRoom M cc) (i j : UInt64) (h : i.toNat + j.toNat ≤ 2) : Room M (cc + i + j) := by
  have := w.s
  have e : (i + j).toNat = i.toNat + j.toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  rw [UInt64.add_assoc]; exact w.add _ (by omega)

theorem cgbu_le (p : Core) : (Lcd.cgbu p).toNat ≤ 1 := by
  unfold Lcd.cgbu; split <;> decide

theorem two_cgbu_le (p : Core) : (2 * Lcd.cgbu p).toNat ≤ 2 := by
  unfold Lcd.cgbu; split <;> decide

/-! ## Bits of LCDC -/

theorem and80 (x : UInt8) : x &&& 0x80 = 0 ∨ x &&& 0x80 = 0x80 := by
  have k : ∀ y : BitVec 8, y &&& 0x80#8 = 0#8 ∨ y &&& 0x80#8 = 0x80#8 := by
    intro y
    have e : ∀ i (h : i < 8), (y &&& 0x80#8)[i] = (y[7] && (0x80#8)[i]) := by
      intro i h
      rw [BitVec.getElem_and]
      match i, h with
      | 7, _ => simp
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => simp
    cases c : y[7]
    · left; apply BitVec.eq_of_getElem_eq; intro i h; rw [e i h, c]; simp
    · right; apply BitVec.eq_of_getElem_eq; intro i h; rw [e i h, c]; simp
  rcases k x.toBitVec with h | h
  · left; exact UInt8.toBitVec_inj.1 h
  · right; exact UInt8.toBitVec_inj.1 h

theorem and_xor_dr (a b c : UInt8) : (a ^^^ b) &&& c = (a &&& c) ^^^ (b &&& c) := by
  apply UInt8.toBitVec_inj.1
  simp only [UInt8.toBitVec_and, UInt8.toBitVec_xor]
  apply BitVec.eq_of_getElem_eq
  intro i h
  simp only [BitVec.getElem_and, BitVec.getElem_xor]
  cases a.toBitVec[i] <;> cases b.toBitVec[i] <;> cases c.toBitVec[i] <;> rfl

theorem and_or_dr (a b c : UInt8) : (a ||| b) &&& c = (a &&& c) ||| (b &&& c) := by
  apply UInt8.toBitVec_inj.1
  simp only [UInt8.toBitVec_and, UInt8.toBitVec_or]
  apply BitVec.eq_of_getElem_eq
  intro i h
  simp only [BitVec.getElem_and, BitVec.getElem_or]
  cases a.toBitVec[i] <;> cases b.toBitVec[i] <;> cases c.toBitVec[i] <;> rfl

theorem bit7_same {a b : UInt8} (h : ((a ^^^ b) &&& 0x80 != 0) = false) : b &&& 0x80 = a &&& 0x80 := by
  have h' : (a ^^^ b) &&& 0x80 = 0 := by simpa using h
  rw [and_xor_dr] at h'
  exact (UInt8.xor_eq_zero_iff.1 h').symm

theorem rising_of {a b : UInt8} (h : ((a ^^^ b) &&& 0x80 != 0) = true) (hb : (b &&& 0x80 != 0) = true) :
    ((a ^^^ b) &&& b &&& 0x80 != 0) = true := by
  have hb' : b &&& 0x80 = 0x80 := (and80 b).resolve_left (by simpa using hb)
  have ha' : a &&& 0x80 = 0 := by
    refine (and80 a).resolve_right (fun ha => ?_)
    rw [and_xor_dr, ha, hb'] at h
    exact absurd h (by decide)
  rw [UInt8.and_assoc, hb', and_xor_dr, ha', hb']
  decide

theorem not_rising_of {a b : UInt8} (e : b &&& 0x80 = a &&& 0x80) : ((a ^^^ b) &&& b &&& 0x80 != 0) = false := by
  have z : (a ^^^ b) &&& 0x80 = 0 := by
    rw [and_xor_dr, e, UInt8.xor_self]
  rw [UInt8.and_assoc, UInt8.and_comm b, ← UInt8.and_assoc, z, UInt8.zero_and]
  decide

/-! ## `set_lcdc` -/

theorem set_lcdc_lcdc' (q : Core) (d : UInt8) (c : UInt64) : (Render.set_lcdc q d c).lcdc = d := rfl

theorem set_lcdc_ly_keep (q : Core) (d : UInt8) (c : UInt64)
    (n : ((q.lcdc ^^^ d) &&& d &&& 0x80 != 0) = false) : (Render.set_lcdc q d c).ly_time = q.ly_time := by
  unfold Render.set_lcdc
  simp only [n, Bool.false_eq_true, if_false]
  repeat' split
  all_goals simp

theorem set_lcdc_ly_rise (q : Core) (d : UInt8) (c : UInt64)
    (n : ((q.lcdc ^^^ d) &&& d &&& 0x80 != 0) = true) (hd : q.ds = true) :
    (Render.set_lcdc q d c).ly_time = c + 912 := by
  have key : (Lycnt.reset { q with now := c, last_m0_time := 0 } 0 c).ly_time = c + 912 := by
    show c + Render.shl_ds _ _ = _
    unfold Render.shl_ds
    simp only [hd, if_true]
    rfl
  unfold Render.set_lcdc
  simp only [n, if_true]
  repeat' split
  all_goals (simp; exact key)

theorem lb_set_lcdc {q : Core} (d : UInt8) (c : UInt64) (h : LB M q) (e : d &&& 0x80 = q.lcdc &&& 0x80) :
    LB M (Render.set_lcdc q d c) := by
  refine ⟨(Render.set_lcdc_ds _ _ _).trans h.1, fun l => ?_⟩
  rw [set_lcdc_lcdc', e] at l
  rw [Render.set_lcdc_ev_ly, set_lcdc_ly_keep q d c (not_rising_of e)]
  exact h.2 l

/-! ## The registers -/

theorem schedule_all_ev_ly' (p : Core) (c : UInt64) (f : Bool) : (Lcd.schedule_all p c f).ev_ly = p.ly_time := by
  unfold Lcd.schedule_all
  dsimp only
  repeat' split
  all_goals simp

theorem lb_lcdc_change {q : Core} (data : UInt8) (h : LB M q) (w : WRoom M cc) : LB M (Lcd.lcdc_change q data cc) := by
  have U := h.update cc w.r0.c1 w.r0.c2
  unfold Lcd.lcdc_change
  dsimp only
  split
  · rename_i edge
    split
    · rename_i on
      have rise : ((((Lcd.update q cc).lcdc ^^^ data) &&& data &&& 0x80) != 0) = true := by
        rw [U.2]; exact rising_of edge on
      have ly := set_lcdc_ly_rise _ data cc rise U.1.1
      have ds : (Render.set_lcdc (Lcd.update q cc) data cc).ds = true := (Render.set_lcdc_ds _ _ _).trans U.1.1
      generalize Render.set_lcdc (Lcd.update q cc) data cc = s at ly ds ⊢
      refine ⟨by simp [ds], fun _ => ⟨?_, ?_⟩⟩
      · simp [schedule_all_ev_ly', Lcd.schedule_all_ly_time]
      · have e : (cc + 912).toNat = cc.toNat + 912 := by
          have := w.s; rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by show cc.toNat + 912 < 2 ^ 64; omega)
        have := w.m
        simp only [Lcd.schedule_all_ly_time, Irqs.lyc_lcd_reset_ly_time, ly, e]
        omega
    · rename_i off
      refine ⟨(Render.set_lcdc_ds _ _ _).trans U.1.1, fun l => ?_⟩
      have l' : (data &&& 0x80 == 0) = false := l
      have off' : (data &&& 0x80 != 0) = false := by simpa using off
      rw [bne, l'] at off'
      exact absurd off' (by decide)
  · rename_i edge
    have same : data &&& 0x80 = q.lcdc &&& 0x80 := bit7_same (by simpa using edge)
    split
    · split
      · have U1 := h.update (cc + 1) (w.add 1 (by decide)).c1 (w.add 1 (by decide)).c2
        have e1 : ((q.lcdc &&& ~~~(0x10 : UInt8)) ||| (data &&& 0x10)) &&& 0x80 = q.lcdc &&& 0x80 := by
          rw [and_or_dr, UInt8.and_assoc, UInt8.and_assoc,
            show ~~~(0x10 : UInt8) &&& 0x80 = 0x80 by decide, show (0x10 : UInt8) &&& 0x80 = 0 by decide,
            UInt8.and_zero, UInt8.or_zero]
        have S1 := lb_set_lcdc _ (cc + 1) U1.1 (e1.trans (by rw [U1.2]))
        have L1 := set_lcdc_lcdc' (Lcd.update q (cc + 1)) ((q.lcdc &&& ~~~(0x10 : UInt8)) ||| (data &&& 0x10)) (cc + 1)
        generalize Render.set_lcdc (Lcd.update q (cc + 1)) ((q.lcdc &&& ~~~(0x10 : UInt8)) ||| (data &&& 0x10)) (cc + 1) = s1 at S1 L1 ⊢
        have U2 := S1.update (cc + 2) (w.add 2 (by decide)).c1 (w.add 2 (by decide)).c2
        have S2 := lb_set_lcdc data (cc + 2) U2.1 (by rw [U2.2, L1, e1, same])
        generalize Render.set_lcdc (Lcd.update s1 (cc + 2)) data (cc + 2) = s2 at S2 ⊢
        have A : LB M (if ((q.lcdc ^^^ data) &&& 0x04 != 0) = true then
            Lcd.set_ev s2 EV_SPRITEMAP (Sprites.schedule s2 (cc + 2)) else s2) :=
          LB.ite (S2.keep (by simp) (by simp) (by simp) (by simp)) S2
        generalize (if ((q.lcdc ^^^ data) &&& 0x04 != 0) = true then
            Lcd.set_ev s2 EV_SPRITEMAP (Sprites.schedule s2 (cc + 2)) else s2) = s3 at A ⊢
        exact LB.ite (A.keep (by simp) (by simp) (by simp) (by simp)) A
      · have e1 : ((q.lcdc &&& 0x04) ||| (data &&& ~~~(0x04 : UInt8))) &&& 0x80 = q.lcdc &&& 0x80 := by
          rw [and_or_dr, UInt8.and_assoc, UInt8.and_assoc,
            show ~~~(0x04 : UInt8) &&& 0x80 = 0x80 by decide, show (0x04 : UInt8) &&& 0x80 = 0 by decide,
            UInt8.and_zero, UInt8.zero_or, same]
        have S1 := lb_set_lcdc _ cc U.1 (e1.trans (by rw [U.2]))
        have L1 := set_lcdc_lcdc' (Lcd.update q cc) ((q.lcdc &&& 0x04) ||| (data &&& ~~~(0x04 : UInt8))) cc
        generalize Render.set_lcdc (Lcd.update q cc) ((q.lcdc &&& 0x04) ||| (data &&& ~~~(0x04 : UInt8))) cc = s1 at S1 L1 ⊢
        have U2 := S1.update (cc + 2) (w.add 2 (by decide)).c1 (w.add 2 (by decide)).c2
        have S2 := lb_set_lcdc data (cc + 2) U2.1 (by rw [U2.2, L1, e1, same])
        generalize Render.set_lcdc (Lcd.update s1 (cc + 2)) data (cc + 2) = s2 at S2 ⊢
        have A : LB M (if ((q.lcdc ^^^ data) &&& 0x04 != 0) = true then
            Lcd.set_ev s2 EV_SPRITEMAP (Sprites.schedule s2 (cc + 2)) else s1) :=
          LB.ite (S2.keep (by simp) (by simp) (by simp) (by simp)) S1
        generalize (if ((q.lcdc ^^^ data) &&& 0x04 != 0) = true then
            Lcd.set_ev s2 EV_SPRITEMAP (Sprites.schedule s2 (cc + 2)) else s1) = s3 at A ⊢
        exact LB.ite (A.keep (by simp) (by simp) (by simp) (by simp)) A
    · exact lb_set_lcdc data cc U.1 (same.trans (by rw [U.2]))

theorem lb_write_lcdc {q : Core} (data : UInt8) (h : LB M q) (w : WRoom M cc) : LB M (Lcd.write_lcdc q data cc) := by
  unfold Lcd.write_lcdc
  dsimp only
  split
  · exact h
  · refine LB.keep (p := if ((q.io_lcdc ^^^ data) &&& 0x80 != 0) = true then _ else _) ?_ rfl rfl rfl rfl
    split
    · have G : LB M (if (data &&& 0x80 != 0) = true then (q, q.io_stat) else Lcd.get_stat q q.io_lyc cc).1 :=
        LB.fst_ite h (lb_get_stat _ h w.r0)
      generalize (if (data &&& 0x80 != 0) = true then (q, q.io_stat) else Lcd.get_stat q q.io_lyc cc) = r at G ⊢
      have C := lb_lcdc_change data G w
      generalize Lcd.lcdc_change r.1 data cc = s at C ⊢
      split
      · split
        · exact C.keep (by simp) (by simp) (by simp) (by simp)
        · exact C.keep rfl rfl rfl rfl
      · split
        · exact C.keep rfl rfl rfl rfl
        · exact C.keep rfl rfl rfl rfl
    · exact lb_lcdc_change data h w

theorem lb_stat_triggers_dmg {q : Core} (old : UInt8) (h : LB M q) (w : WRoom M cc) :
    LB M (Lcd.stat_triggers_dmg q old cc).1 := by
  unfold Lcd.stat_triggers_dmg
  dsimp only
  split
  · have A : LB M (if (q.evAt EV_M0IRQ == DISABLED && decide (q.ly_time - cc < 456 - 80 - 160)) = true then
        Predict.predicted_next_xpos_time (Lcd.update q cc) 166 else (q, q.evAt EV_M0IRQ)).1 :=
      LB.fst_ite ((h.upd w.r0).pred 166) h
    generalize (if (q.evAt EV_M0IRQ == DISABLED && decide (q.ly_time - cc < 456 - 80 - 160)) = true then
        Predict.predicted_next_xpos_time (Lcd.update q cc) 166 else (q, q.evAt EV_M0IRQ)) = r at A ⊢
    exact LB.fst_ite A A
  · exact h

theorem lb_lcdstat_change {q : Core} (data : UInt8) (h : LB M q) (w : WRoom M cc) :
    LB M (Lcd.lcdstat_change q data cc) := by
  unfold Lcd.lcdstat_change
  dsimp only
  refine LB.keep ?_ (Irqs.ms_stat_change_ds _ _ _) (Irqs.ms_stat_change_lcdc _ _ _)
    (Irqs.ms_stat_change_ly_time _ _ _) (Irqs.ms_stat_change_ev_ly _ _ _)
  have U := h.upd w.r0
  generalize Lcd.update q cc = u at U ⊢
  have V : LB M (Irqs.lyc_stat_change { u with stat_reg := data } data cc) :=
    U.keep (by simp) (by simp) (by simp) (by simp)
  generalize Irqs.lyc_stat_change { u with stat_reg := data } data cc = v at V ⊢
  split
  · have A : LB M (if (data &&& 0x08 != 0 && v.evAt EV_M0IRQ == DISABLED) = true then
        Lcd.set_ev (Predict.predicted_next_xpos_time (Lcd.update v cc) 166).1 EV_M0IRQ
          (Predict.predicted_next_xpos_time (Lcd.update v cc) 166).2 else v) :=
      LB.ite (((V.upd w.r0).pred 166).keep (by simp) (by simp) (by simp) (by simp)) V
    generalize (if (data &&& 0x08 != 0 && v.evAt EV_M0IRQ == DISABLED) = true then
        Lcd.set_ev (Predict.predicted_next_xpos_time (Lcd.update v cc) 166).1 EV_M0IRQ
          (Predict.predicted_next_xpos_time (Lcd.update v cc) 166).2 else v) = a at A ⊢
    have B : LB M (Lcd.set_ev a EV_M2IRQ (Lcd.mode2_irq_schedule a data cc)) :=
      A.keep (by simp) (by simp) (by simp) (by simp)
    generalize Lcd.set_ev a EV_M2IRQ (Lcd.mode2_irq_schedule a data cc) = b at B ⊢
    have C : LB M (Lcd.set_ev b EV_LYCIRQ b.lyc_time) := B.keep (by simp) (by simp) (by simp) (by simp)
    generalize Lcd.set_ev b EV_LYCIRQ b.lyc_time = d at C ⊢
    have D : LB M (if d.cgb = true then (d, Lcd.stat_triggers_cgb d u.stat_reg data cc)
        else Lcd.stat_triggers_dmg d u.stat_reg cc).1 := LB.fst_ite C (lb_stat_triggers_dmg _ C w)
    generalize (if d.cgb = true then (d, Lcd.stat_triggers_cgb d u.stat_reg data cc)
        else Lcd.stat_triggers_dmg d u.stat_reg cc) = r at D ⊢
    exact LB.ite (D.keep (by simp) (by simp) (by simp) (by simp)) D
  · exact V

theorem lb_write_stat {q : Core} (data : UInt8) (h : LB M q) (w : WRoom M cc) : LB M (Lcd.write_stat q data cc) := by
  unfold Lcd.write_stat
  dsimp only
  have C := lb_lcdstat_change data h w
  generalize Lcd.lcdstat_change q data cc = s at C ⊢
  refine LB.keep (p := if (s.io_lcdc &&& 0x80 == 0 && s.io_stat &&& 0x04 != 0 &&
      (~~~s.io_stat &&& 0x40 &&& (if s.cgb = true then data else 0xFF)) != 0) = true then Lcd.flag_irq s 2 0 else s)
    ?_ rfl rfl rfl rfl
  exact LB.ite (C.keep (by simp) (by simp) (by simp) (by simp)) C

theorem lb_lyc_change {q : Core} (data : UInt8) (h : LB M q) (w : WRoom M cc) : LB M (Lcd.lyc_change q data cc) := by
  unfold Lcd.lyc_change
  dsimp only
  split
  · exact h
  · have U := h.upd w.r0
    generalize Lcd.update q cc = u at U ⊢
    have V : LB M (Irqs.ms_lyc_change (Irqs.lyc_lyc_change u data cc) data cc) :=
      U.keep (by simp) (by simp) (by simp) (by simp)
    generalize Irqs.ms_lyc_change (Irqs.lyc_lyc_change u data cc) data cc = v at V ⊢
    split
    · have A : LB M (Lcd.set_ev v EV_LYCIRQ v.lyc_time) := V.keep (by simp) (by simp) (by simp) (by simp)
      generalize Lcd.set_ev v EV_LYCIRQ v.lyc_time = a at A ⊢
      split
      · split <;> exact A.keep (by simp) (by simp) (by simp) (by simp)
      · exact A
    · exact V

theorem lb_scx_change {q : Core} (v : UInt8) (h : LB M q) (w : WRoom M cc) : LB M (Lcd.scx_change q v cc) := by
  unfold Lcd.scx_change
  have U := (h.upd (w.add _ (two_cgbu_le q))).keep
    (q := { Lcd.update q (cc + 2 * Lcd.cgbu q) with scx := v }) rfl rfl rfl rfl
  exact U.keep (by simp) (by simp) (by simp) (by simp)

theorem lb_scy_change {q : Core} (v : UInt8) (h : LB M q) (w : WRoom M cc) : LB M (Lcd.scy_change q v cc) := by
  unfold Lcd.scy_change
  exact (h.upd (w.add _ (two_cgbu_le q))).keep rfl rfl rfl rfl

theorem lb_wx_change {q : Core} (v : UInt8) (h : LB M q) (w : WRoom M cc) : LB M (Lcd.wx_change q v cc) := by
  unfold Lcd.wx_change
  have c := cgbu_le q
  have U := (h.upd (w.add2 1 (Lcd.cgbu q) (by show 1 + _ ≤ 2; omega))).keep
    (q := { Lcd.update q (cc + 1 + Lcd.cgbu q) with wx := v }) rfl rfl rfl rfl
  exact U.keep (by simp) (by simp) (by simp) (by simp)

theorem lb_wy_change {q : Core} (v : UInt8) (h : LB M q) (w : WRoom M cc) : LB M (Lcd.wy_change q v cc) := by
  unfold Lcd.wy_change
  dsimp only
  have c := cgbu_le q
  have U := (h.upd (w.add2 1 (Lcd.cgbu q) (by show 1 + _ ≤ 2; omega))).keep
    (q := { Lcd.update q (cc + 1 + Lcd.cgbu q) with wy := v }) rfl rfl rfl rfl
  generalize { Lcd.update q (cc + 1 + Lcd.cgbu q) with wy := v } = a at U ⊢
  split
  · exact U.keep (by simp) (by simp) (by simp) (by simp)
  · have B := U.upd (w.add 2 (by decide))
    generalize Lcd.update a (cc + 2) = b at B ⊢
    exact (B.keep (q := { b with wy2 := b.wy }) rfl rfl rfl rfl).keep (by simp) (by simp) (by simp) (by simp)

theorem lb_oam_change {q : Core} (h : LB M q) (w : WRoom M cc) : LB M (Lcd.oam_change q cc) := by
  unfold Lcd.oam_change
  dsimp only
  split
  · have A : LB M (Sprites.change (Lcd.update q cc) cc) := (h.upd w.r0).keep (by simp) (by simp) (by simp) (by simp)
    generalize Sprites.change (Lcd.update q cc) cc = a at A ⊢
    exact A.keep (by simp) (by simp) (by simp) (by simp)
  · exact h

theorem lb_write_dmg_palette {q : Core} (which v : UInt8) (h : LB M q) (w : WRoom M cc) :
    LB M (Lcd.write_dmg_palette q which v cc) := by
  unfold Lcd.write_dmg_palette
  dsimp only
  have A : LB M (if (!q.cgb || q.cgb_dmg) = true then Palette.dmg_palette_change (Lcd.update q cc) which v else q) :=
    LB.ite ((h.upd w.r0).keep (by simp) (by simp) (by simp) (by simp)) h
  generalize (if (!q.cgb || q.cgb_dmg) = true then Palette.dmg_palette_change (Lcd.update q cc) which v else q) = a at A ⊢
  split <;> exact A.keep rfl rfl rfl rfl

theorem lb_write_color {q : Core} (bg : Bool) (v : UInt8) (h : LB M q) (w : WRoom M cc) :
    LB M (Lcd.write_color q bg v cc) := by
  unfold Lcd.write_color
  dsimp only
  split
  · exact h
  · have K := lb_cgbp h w.r0
    generalize Lcd.cgbp_accessible q cc = r at K ⊢
    generalize (if bg = true then q.io_bcps else q.io_ocps) = reg
    generalize (if bg = true then q.bg_pal.get! (reg &&& 0x3F).toNat else q.obj_pal.get! (reg &&& 0x3F).toNat) = cur
    have A : LB M (if (cur != v) = true then
        (if r.2 = true then Palette.cgb_color_change (Lcd.update r.1 cc) bg (reg &&& 0x3F).toNat v else r.1) else q) :=
      LB.ite (LB.ite ((K.upd w.r0).keep (by simp) (by simp) (by simp) (by simp)) K) h
    generalize (if (cur != v) = true then
        (if r.2 = true then Palette.cgb_color_change (Lcd.update r.1 cc) bg (reg &&& 0x3F).toNat v else r.1) else q) = a at A ⊢
    exact LB.ite (A.keep rfl rfl rfl rfl) (A.keep rfl rfl rfl rfl)

theorem lb_dite0 {cnd : Prop} [Decidable cnd] {t : cnd → Core} {e : ¬cnd → Core}
    (h1 : ∀ h, LB M (t h)) (h2 : ∀ h, LB M (e h)) : LB M (dite cnd t e) := by
  split
  · exact h1 _
  · exact h2 _

theorem lb_write_reg {q : Core} (addr : UInt16) (v : UInt8) (h : LB M q) (w : WRoom M cc) :
    LB M (Lcd.write_reg q addr v cc) := by
  unfold Lcd.write_reg Lcd.write_reg.match_1
  repeat' refine lb_dite0 (fun hh => ?_) (fun _ => ?_)
  · subst hh; exact lb_write_lcdc v h w
  · subst hh; exact lb_write_stat v h w
  · subst hh; exact (lb_scy_change v h w).keep rfl rfl rfl rfl
  · subst hh; exact (lb_scx_change v h w).keep rfl rfl rfl rfl
  · subst hh; exact (lb_lyc_change v h w).keep rfl rfl rfl rfl
  · subst hh; exact h.keep rfl rfl rfl rfl
  · subst hh; exact lb_write_dmg_palette 0 v h w
  · subst hh; exact lb_write_dmg_palette 1 v h w
  · subst hh; exact lb_write_dmg_palette 2 v h w
  · subst hh; exact (lb_wy_change v h w).keep rfl rfl rfl rfl
  · subst hh; exact (lb_wx_change v h w).keep rfl rfl rfl rfl
  · subst hh
    show LB M (if (q.cgb && !q.cgb_dmg) = true then { q with vram_bank := v &&& 1, io_vbk := 0xFE ||| v } else q)
    exact LB.ite (h.keep rfl rfl rfl rfl) h
  · subst hh
    show LB M (if q.cgb = true then { q with io_bcps := v ||| 0x40 } else q)
    exact LB.ite (h.keep rfl rfl rfl rfl) h
  · subst hh
    show LB M (if q.cgb = true then { q with io_ocps := v ||| 0x40 } else q)
    exact LB.ite (h.keep rfl rfl rfl rfl) h
  · subst hh; exact lb_write_color true v h w
  · subst hh; exact lb_write_color false v h w
  · subst hh
    show LB M (if q.cgb = true then { q with io_opri := v ||| 0xFE } else q)
    exact LB.ite (h.keep rfl rfl rfl rfl) h
  · exact h

theorem lb_cpu_write {q : Core} (addr : UInt16) (v : UInt8) (h : LB M q) (w : WRoom M q.cc) :
    LB M (Lcd.cpu_write q addr v) := by
  unfold Lcd.cpu_write
  dsimp only
  split
  · have K := lb_vram_writable h w.r0
    generalize Lcd.vram_writable q q.cc = r at K ⊢
    split
    · exact (K.upd w.r0).keep rfl rfl rfl rfl
    · exact K
  · split
    · have K := lb_oam_writable h w.r0
      generalize Lcd.oam_writable q q.cc = r at K ⊢
      split
      · have A := lb_oam_change K w
        generalize Lcd.oam_change r.1 q.cc = a at A ⊢
        split <;> exact A.keep rfl rfl rfl rfl
      · exact K
    · exact lb_write_reg addr v h w

/-! ## The Unit-level operations -/

theorem wroom_of (k : Nat) (u : Unit) (room : u.ppu.cc.toNat + 8 < ROOM) :
    WRoom (u.ppu.cc.toNat + 912 + max k 2) u.ppu.cc :=
  ⟨by omega, by have : ROOM = 2 ^ 60 := rfl; omega⟩

theorem write_core (p : Ppu) (a : UInt16) (v : UInt8) :
    (Ppu.write p a v).toCore = Ppu.refresh_ev_next (Lcd.cpu_write p.toCore a v) := by
  unfold Ppu.write; dsimp only; split <;> rfl

theorem G_write {k : Nat} (u : Unit) (a : UInt16) (v : UInt8) (g : Good u) (room : u.ppu.cc.toNat + 8 < ROOM)
    (h : G k u) : G (max k 2) (PpuPort.write u a v) := by
  have e : (PpuPort.write u a v).ppu.toCore = Ppu.refresh_ev_next (Lcd.cpu_write u.ppu.toCore a v) :=
    write_core u.ppu a v
  refine G_of_core u g (h.mono (by omega)) _ ?_ ?_ (fun L => ?_)
  · show (PpuPort.write u a v).ppu.toCore.ds = _; rw [e]; simp
  · show (PpuPort.write u a v).ppu.toCore.cc = _; rw [e]; simp
  · rw [e]; exact lb_refresh (lb_cpu_write a v L (wroom_of k u room))

theorem sync_core (p : Ppu) (n : UInt8) (v : Video) : ∃ px, (Ppu.sync_ahead p n v).1.toCore =
    { Ppu.refresh_ev_next (Lcd.update p.toCore (p.cc + n.toUInt64)) with pend_px := px, pend_n := 0 } := by
  unfold Ppu.sync_ahead
  dsimp only
  generalize Ppu.refresh_ev_next (Lcd.update p.toCore (p.cc + n.toUInt64)) = s
  exact flush_shape s v

theorem G_sync_ahead {k : Nat} (u : Unit) (n : UInt8) (g : Good u) (room : u.ppu.cc.toNat + 8 < ROOM)
    (hn : n.toNat ≤ 2) (h : G k u) : G (max k 2) (PpuPort.sync_ahead u n) := by
  obtain ⟨px, e0⟩ := sync_core u.ppu n u.video
  have e : (PpuPort.sync_ahead u n).ppu.toCore =
      { Ppu.refresh_ev_next (Lcd.update u.ppu.toCore (u.ppu.cc + n.toUInt64)) with pend_px := px, pend_n := 0 } := e0
  have d : (Ppu.refresh_ev_next (Lcd.update u.ppu.toCore (u.ppu.cc + n.toUInt64))).ds = u.ppu.ds := by simp
  have c : (Ppu.refresh_ev_next (Lcd.update u.ppu.toCore (u.ppu.cc + n.toUInt64))).cc = u.ppu.cc := by simp
  have st : LB (u.ppu.cc.toNat + 912 + max k 2) u.ppu.toCore →
      LB (u.ppu.cc.toNat + 912 + max k 2)
        (Ppu.refresh_ev_next (Lcd.update u.ppu.toCore (u.ppu.cc + n.toUInt64))) := fun L =>
    lb_refresh (L.upd ((wroom_of k u room).add n.toUInt64 (by simpa using hn)))
  generalize Ppu.refresh_ev_next (Lcd.update u.ppu.toCore (u.ppu.cc + n.toUInt64)) = s at e d c st
  generalize PpuPort.sync_ahead u n = v at e ⊢
  refine G_of_core u g (h.mono (by omega)) v ?_ ?_ (fun L => ?_)
  · exact (congrArg Core.ds e).trans d
  · exact (congrArg Core.cc e).trans c
  · rw [e]; exact (st L).keep rfl rfl rfl rfl

end Ratboy.Ppu.GoodLy
