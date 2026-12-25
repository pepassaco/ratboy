/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.QuickDma
/-! # The mode 1 event stays near the clock

While the LCD is on, the VBlank (mode 1) event is at most three (double-speed) frames ahead of the PPU clock:
`M1Near`. A dot keeps it (when the clock has room): an event runs only once its time `t` is
reached, and the mode 1 event moves itself to `t + FRAME_CYCLES` (doubled at double speed). This
gives quick's `ObsLaws.horizon` and the scheduled mode 1 event `QuietPpu` needs. -/

namespace Ratboy.Ppu

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Quick Ratboy.Quick.Behind Ratboy.Quick.Lib

/-- Two frames at double speed: how far one mode 1 reschedule moves the event past its time. -/
def M1_FRAME : Nat := 140448

/-- The bound of `M1Near`: three frames at double speed (slack for `sync_ahead` and the speed switch). -/
def M1_AHEAD : Nat := 210672

/-- With the LCD on, the mode 1 event is at most three (double-speed) frames ahead of the clock. -/
def M1Near (p : Core) : Prop :=
  (p.lcdc &&& 0x80 == 0) = false → (p.evAt EV_M1IRQ).toNat ≤ p.cc.toNat + M1_AHEAD

/-! ## Events other than mode 1 do not move it -/

/-- The mode 1 event is at `v`. -/
structure M1At (v : UInt64) (p : Core) : Prop where
  ev : p.evAt EV_M1IRQ = v

variable {v : UInt64}

theorem M1At.of_view {p q : Core} (h : M1At v p) (hv : q.lcdView = p.lcdView) : M1At v q := by
  have h2 : q.ev = p.ev := congrArg LcdView.ev hv
  exact ⟨by unfold Core.evAt; rw [h2]; exact h.ev⟩

theorem M1At.set_ev {p : Core} (h : M1At v p) (i : Nat) (w : UInt64) (hi : i ≠ 2) : M1At v (Lcd.set_ev p i w) :=
  ⟨(evAt_set_ev p i 2 w hi).trans h.ev⟩

theorem M1At.flag_irq {p : Core} (h : M1At v p) (b : UInt8) (t : UInt64) : M1At v (Lcd.flag_irq p b t) :=
  ⟨h.ev⟩

theorem M1At.ite {c : Prop} [Decidable c] {a b : Core} (ha : M1At v a) (hb : M1At v b) :
    M1At v (if c then a else b) := by split <;> assumption

theorem M1At.predict {p : Core} (h : M1At v p) (x : UInt32) : M1At v (Predict.predicted_next_xpos_time p x).1 :=
  h.of_view (Predict.predicted_next_xpos_time_lcdView p x)

theorem M1At.mode3 {p : Core} (h : M1At v p) : M1At v (Lcd.mode3_cycles_change p) := by
  unfold Lcd.mode3_cycles_change
  dsimp only
  have h0 : M1At v { p with next_m0_time := 0 } := ⟨h.ev⟩
  have key : ∀ q : Core, M1At v q → M1At v (if (q.evAt EV_HDMA != DISABLED && q.evAt EV_HDMA > q.last_m0_time) = true then
      Lcd.set_ev { (Predict.predicted_next_xpos_time q 167).1 with
        next_m0_time := (Predict.predicted_next_xpos_time q 167).2 } EV_HDMA
        (Predict.predicted_next_xpos_time q 167).2
    else q) := by
    intro q h1
    refine M1At.ite (M1At.set_ev ?_ EV_HDMA _ (by decide)) h1
    exact ⟨(h1.predict 167).ev⟩
  exact key _ (M1At.ite ((h0.predict 166).set_ev EV_M0IRQ _ (by decide)) h0)

theorem M1At.mem_event {p : Core} (h : M1At v p) (idx : Nat) (t : UInt64) (hi : idx ≠ 2) :
    M1At v (Lcd.mem_event p idx t) := by
  unfold Lcd.mem_event
  split
  · exact absurd rfl hi
  · have h1 : M1At v (Irqs.lyc_do_event p).1 := ⟨h.ev⟩
    exact (M1At.ite (h1.flag_irq 2 t) h1).set_ev _ _ (by decide)
  · have h1 : M1At v (Sprites.do_event p t).1 := h.of_view (Sprites.do_event_lcdView p t)
    exact (h1.set_ev _ _ (by decide)).mode3
  · have h1 : M1At v (Lcd.flag_hdma_video p) := by
      unfold Lcd.flag_hdma_video; split
      · exact ⟨h.ev⟩
      · exact h
    have h2 := h1.predict 167
    dsimp only
    refine M1At.set_ev ?_ EV_HDMA _ (by decide)
    exact ⟨h2.ev⟩
  · unfold Lcd.mode2_irq_event
    dsimp only
    refine M1At.set_ev ?_ _ _ (by decide)
    refine M1At.ite (M1At.flag_irq ?_ _ _) ?_ <;> exact ⟨h.ev⟩
  · dsimp only
    have h1 : M1At v (Irqs.ms_do_m0 p p.ly p.stat_reg p.lyc_src).1 := ⟨h.ev⟩
    have h2 : M1At v (if (Irqs.ms_do_m0 p p.ly p.stat_reg p.lyc_src).2 = true then
        Lcd.flag_irq (Irqs.ms_do_m0 p p.ly p.stat_reg p.lyc_src).1 2 t
      else (Irqs.ms_do_m0 p p.ly p.stat_reg p.lyc_src).1) := M1At.ite (h1.flag_irq 2 t) h1
    exact M1At.ite ((h2.predict 166).set_ev _ _ (by decide)) (h2.set_ev _ _ (by decide))
  · exact (h.flag_irq 2 0).set_ev _ _ (by decide)
  · dsimp only
    refine M1At.set_ev (M1At.mode3 ?_) _ _ (by decide)
    exact ⟨h.ev⟩

theorem evAt_set_ev_self (p : Core) (i : Nat) (w : UInt64) (h : i < p.ev.size) :
    (Lcd.set_ev p i w).evAt i = w := by
  unfold Lcd.set_ev Core.evAt
  simp only [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt h,
    Option.getD_some]

theorem size_of_evAt (p : Core) (i : Nat) (h : p.evAt i ≠ DISABLED) : i < p.ev.size := by
  apply Decidable.byContradiction
  intro c
  apply h
  unfold Core.evAt
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt c), Option.getD_none]

theorem shl_frame_le (p : Core) : (Render.shl_ds p FRAME_CYCLES).toNat ≤ M1_FRAME := by
  unfold Render.shl_ds M1_FRAME FRAME_CYCLES
  split <;> decide

/-! ## The event loop -/

section Loop
attribute [local irreducible] Render.update Lcd.mem_event Predict.predicted_next_xpos_time Sprites.do_event

theorem dis_toNat : DISABLED.toNat = 2 ^ 64 - 1 := by unfold DISABLED; rfl

/-- Over the event loop up to `c`, the mode 1 event stays at most `B`, for `B ≥ c + two frames`. -/
theorem update_loop_m1 (c : UInt64) (B : Nat) (hB : c.toNat + M1_FRAME ≤ B) (hc : B < 2 ^ 64 - 1) :
    ∀ (fuel : Nat) (p : Core), (p.evAt EV_M1IRQ).toNat ≤ B →
      ((Lcd.update_loop fuel p c).evAt EV_M1IRQ).toNat ≤ B := by
  intro fuel
  induction fuel with
  | zero => intro p h; exact h
  | succ fuel ih =>
    intro p h
    unfold Lcd.update_loop
    have hv := next_mem_event_val p
    generalize hme : Lcd.next_mem_event p = me at hv ⊢
    dsimp only
    split
    · split
      · exact h
      · apply ih
        have e : (Render.update p p.ev_ly).ev = p.ev := congrArg LcdView.ev (Render.update_lcdView p p.ev_ly)
        show ((Render.update p p.ev_ly).evAt EV_M1IRQ).toNat ≤ B
        unfold Core.evAt; rw [e]; exact h
    · split
      · exact h
      · rename_i hly hlt
        apply ih
        have hr : M1At (p.evAt EV_M1IRQ) (Render.update p me.1) := (M1At.mk rfl).of_view (Render.update_lcdView p me.1)
        by_cases h2 : me.2 = 2
        · -- the mode 1 event runs at its time `me.1 ≤ c`
          have hval : me.1 = p.evAt 2 := by
            rcases hv with ⟨h1, h0⟩ | ⟨h1, _⟩
            · rw [h2] at h0; exact absurd h0 (by decide)
            · rw [h2] at h1; exact h1
          have hle : me.1.toNat ≤ c.toNat := by
            rw [UInt64.lt_iff_toNat_lt] at hlt; omega
          have hne : p.evAt 2 ≠ DISABLED := by
            intro e; rw [hval, e, dis_toNat] at hle; have := c.toNat_lt; omega
          have hsz : 2 < (Render.update p me.1).ev.size := by
            have e : (Render.update p me.1).ev = p.ev := congrArg LcdView.ev (Render.update_lcdView p me.1)
            rw [e]; exact size_of_evAt p 2 hne
          rw [h2]
          show ((Lcd.mem_event (Render.update p me.1) EV_M1IRQ me.1).evAt EV_M1IRQ).toNat ≤ B
          rw [LcdTheorems.mem_event_m1]
          dsimp only
          generalize hq : Lcd.flag_irq (Irqs.ms_do_m1 (Render.update p me.1) (Render.update p me.1).stat_reg).1
            (if (Irqs.ms_do_m1 (Render.update p me.1) (Render.update p me.1).stat_reg).2 = true then 3 else 1) me.1 = q
          have hqs : 2 < q.ev.size := by rw [← hq]; exact hsz
          show ((Lcd.set_ev q EV_M1IRQ (me.1 + Render.shl_ds q FRAME_CYCLES)).evAt EV_M1IRQ).toNat ≤ B
          rw [evAt_set_ev_self q EV_M1IRQ _ hqs, UInt64.toNat_add]
          have := shl_frame_le q
          omega
        · exact (hr.mem_event me.2 me.1 h2).ev ▸ h

end Loop

/-! ## The clock and LCDC over a dot -/

/-- The clock, LCDC, VRAM and its bank, the speed. -/
def c4 (c : Ctl) : UInt64 × UInt8 × ByteArray × UInt8 × Bool := (c.cc, c.lcdc, c.vram, c.vram_bank, c.ds)

section Dot
attribute [local irreducible] Render.update Lcd.mem_event Predict.predicted_next_xpos_time Sprites.do_event

theorem update_loop_c4 (c : UInt64) (fuel : Nat) (p : Core) :
    c4 (Lcd.update_loop fuel p c).ctl = c4 p.ctl := by
  induction fuel generalizing p with
  | zero => rfl
  | succ fuel ih =>
    unfold Lcd.update_loop
    have hv := next_mem_event_val p
    generalize Lcd.next_mem_event p = me at hv ⊢
    have i8 : me.2 < 8 := by
      rcases hv with ⟨_, b⟩ | ⟨_, b⟩
      · rw [b]; decide
      · exact b
    dsimp only
    split
    · split
      · rfl
      · have hly : c4 ({ Lycnt.ly_event (Render.update p p.ev_ly) with
            ev_ly := (Lycnt.ly_event (Render.update p p.ev_ly)).ly_time } : Core).ctl =
            c4 (Render.update p p.ev_ly).ctl := rfl
        exact (ih _).trans (hly.trans (congrArg c4 (ctl_of_view (Render.update_lcdView p p.ev_ly))))
    · split
      · rfl
      · exact (ih _).trans (congrArg c4
          ((mem_event_ctl (Render.update p me.1) me.2 me.1 i8).trans
            (ctl_of_view (Render.update_lcdView p me.1))))

theorem update_c4 (p : Core) (c : UInt64) : c4 (Lcd.update p c).ctl = c4 p.ctl := by
  unfold Lcd.update
  split
  · rfl
  · exact (congrArg c4 (ctl_of_view (Render.update_lcdView _ c))).trans (update_loop_c4 c _ p)

theorem update_m1 (p : Core) (c : UInt64) (B : Nat) (hB : c.toNat + M1_FRAME ≤ B) (hc : B < 2 ^ 64 - 1)
    (h : (p.evAt EV_M1IRQ).toNat ≤ B) : ((Lcd.update p c).evAt EV_M1IRQ).toNat ≤ B := by
  unfold Lcd.update
  split
  · exact h
  · have e : (Render.update (Lcd.update_loop 10000 p c) c).ev = (Lcd.update_loop 10000 p c).ev :=
      congrArg LcdView.ev (Render.update_lcdView _ c)
    show ((Render.update (Lcd.update_loop 10000 p c) c).evAt EV_M1IRQ).toNat ≤ B
    unfold Core.evAt; rw [e]
    exact update_loop_m1 c B hB hc 10000 p h

theorem refresh_ev (p : Core) : (Ppu.refresh_ev_next p).ev = p.ev := by
  unfold Ppu.refresh_ev_next; rfl

theorem flush_ev (p : Core) (v : Video) : (Ppu.flush p v).1.ev = p.ev :=
  congrArg LcdView.ev (flush_view p v)

attribute [local irreducible] Lcd.update Ppu.flush Ppu.refresh_ev_next in
/-- What a dot does to the clock, LCDC and the speed. -/
theorem dot_core_cc (p : Core) (v : Video) :
    (Ppu.dot_core p v).1.cc = p.cc + (if p.ds then 2 else 1) ∧ (Ppu.dot_core p v).1.lcdc = p.lcdc ∧
      (Ppu.dot_core p v).1.ds = p.ds := by
  have key : ∀ (c : UInt64) (q : Core), c4 (Ppu.flush (if c < q.ev_next then Render.update q c
      else Ppu.refresh_ev_next (Lcd.update q c)) v).1.ctl = c4 q.ctl := by
    intro c q
    refine (congrArg c4 (ctl_of_view (flush_view _ v))).trans ?_
    split
    · exact congrArg c4 (ctl_of_view (Render.update_lcdView q c))
    · exact (congrArg c4 (refresh_ctl _)).trans (update_c4 q c)
  unfold Ppu.dot_core
  dsimp only
  generalize (if p.ds then (2 : UInt64) else 1) = step
  split
  · generalize (if p.ds then FRAME_CYCLES * 2 else FRAME_CYCLES) = frame
    by_cases c : p.off_cycles + step ≥ frame
    · rw [if_pos c]; exact ⟨rfl, rfl, rfl⟩
    · rw [if_neg c]; exact ⟨rfl, rfl, rfl⟩
  · have k := key (p.cc + step) { p with hblank_edge := false, vblank_edge := false, cc := p.cc + step }
    exact ⟨congrArg Prod.fst k, congrArg (fun x : UInt64 × UInt8 × ByteArray × UInt8 × Bool => x.2.1) k,
      congrArg (fun x : UInt64 × UInt8 × ByteArray × UInt8 × Bool => x.2.2.2.2) k⟩

attribute [local irreducible] Lcd.update Ppu.flush Ppu.refresh_ev_next in
/-- **A dot keeps `M1Near`** while the clock has room. -/
theorem dot_core_m1 (p : Core) (v : Video) (h : M1Near p) (hc : p.cc.toNat + 2 + M1_AHEAD < 2 ^ 64 - 1) :
    M1Near (Ppu.dot_core p v).1 := by
  intro lcd
  obtain ⟨ecc, elcdc, _⟩ := dot_core_cc p v
  rw [elcdc] at lcd
  have h0 := h lcd
  have hs : (p.cc + (if p.ds then 2 else 1)).toNat = p.cc.toNat + (if p.ds then 2 else 1) := by
    rw [UInt64.toNat_add]; split <;> (simp only [UInt64.toNat_ofNat]; omega)
  have hs2 : (if p.ds then 2 else 1) ≤ 2 := by split <;> omega
  rw [ecc, hs]
  unfold Ppu.dot_core
  dsimp only
  rw [if_neg (by simpa only [Bool.not_eq_true] using lcd)]
  generalize hcd : p.cc + (if p.ds then (2 : UInt64) else 1) = c at hs
  generalize hq : ({ p with hblank_edge := false, vblank_edge := false, cc := c } : Core) = q
  have hqe : q.ev = p.ev := by rw [← hq]
  unfold Core.evAt
  rw [flush_ev]
  have hp : (p.ev.getD EV_M1IRQ DISABLED).toNat ≤ p.cc.toNat + M1_AHEAD := h0
  split
  · have e : (Render.update q c).ev = q.ev := congrArg LcdView.ev (Render.update_lcdView q c)
    rw [e, hqe]; omega
  · rw [refresh_ev]
    have := update_m1 q c (c.toNat + M1_AHEAD) (by unfold M1_FRAME M1_AHEAD; omega) (by omega)
      (by unfold Core.evAt; rw [hqe]; omega)
    unfold Core.evAt at this
    rw [hs] at this
    exact this

end Dot

theorem afterDot_m1 (u : Unit) (h : M1Near u.ppu.toCore) (hc : u.ppu.cc.toNat + 2 + M1_AHEAD < 2 ^ 64 - 1) :
    M1Near (afterDot u).ppu.toCore := by
  rw [afterDot_core]
  exact dot_core_m1 u.ppu.toCore u.video h hc

/-! ## `horizon` -/

theorem cc_add_near (cc x : UInt64) (hx : x.toNat ≤ M1_AHEAD) :
    cc + x ≤ cc ∨ (cc + x).toNat ≤ cc.toNat + M1_AHEAD := by
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_add]
  have := cc.toNat_lt
  omega

theorem frame_off_le (F off : UInt64) (hF : F.toNat ≤ M1_AHEAD) :
    (if F ≤ off then (0 : UInt64) else F - off).toNat ≤ M1_AHEAD := by
  split
  · exact Nat.zero_le _
  · rename_i hlt
    rw [UInt64.le_iff_toNat_le] at hlt
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega)]
    omega

variable {A : Type} [QuickApu A]

/-- **`ObsLaws.horizon`**: with `M1Near`, the next PPU event is within three frames. -/
theorem horizon (gb : Gb Unit A) (ie : UInt8) (k : UInt64) (h : M1Near gb.ppu.ppu.toCore)
    (hk : next_ppu_dot gb ie = some k) : k.toNat < 2 ^ 60 := by
  unfold next_ppu_dot at hk
  split at hk
  · cases hk; decide
  · dsimp only at hk
    split at hk
    · cases hk
      rename_i hne
      generalize hev : next_ppu_ev gb ie = ev at hne ⊢
      have cc_eq : DmaPpu.cc gb.ppu = gb.ppu.ppu.cc := rfl
      rw [cc_eq]
      -- the event is behind the clock or at most three frames ahead
      have near : ev ≤ gb.ppu.ppu.cc ∨ ev.toNat ≤ gb.ppu.ppu.cc.toNat + M1_AHEAD := by
        have base : ∀ e0 : UInt64, (e0 ≤ gb.ppu.ppu.cc ∨ e0.toNat ≤ gb.ppu.ppu.cc.toNat + M1_AHEAD) →
            (if gb.ppu_irq_hold != 0 && decide (gb.ppu_irq_due < e0) then gb.ppu_irq_due else e0) ≤ gb.ppu.ppu.cc ∨
            (if gb.ppu_irq_hold != 0 && decide (gb.ppu_irq_due < e0) then gb.ppu_irq_due else e0).toNat ≤
              gb.ppu.ppu.cc.toNat + M1_AHEAD := by
          intro e0 h0
          split
          · rename_i hd
            have lt : gb.ppu_irq_due < e0 := by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hd; exact hd.2
            rw [UInt64.lt_iff_toNat_lt] at lt
            rcases h0 with h0 | h0
            · left; rw [UInt64.le_iff_toNat_le] at h0 ⊢; omega
            · right; omega
          · exact h0
        rw [← hev]
        unfold next_ppu_ev
        dsimp only
        apply base
        split
        · rename_i off
          refine cc_add_near _ _ (frame_off_le _ _ ?_)
          unfold M1_AHEAD Quick.Behind.FRAME_CYCLES
          split <;> decide
        · rename_i on
          have lcd : (gb.ppu.ppu.lcdc &&& 0x80 == 0) = false := by
            simpa only [Bool.not_eq_true] using on
          have hm := h lcd
          right
          split
          · have := (stat_event_le gb.ppu (QuickPpu.ev gb.ppu Quick.Behind.EV_M1IRQ)).1
            have e : (QuickPpu.ev gb.ppu Quick.Behind.EV_M1IRQ) = gb.ppu.ppu.evAt EV_M1IRQ := rfl
            rw [e] at this ⊢
            omega
          · exact hm
      have hstep : (if QuickPpu.ds gb.ppu = true then (2 : UInt64) else 1).toNat ≤ 2 ∧
          1 ≤ (if QuickPpu.ds gb.ppu = true then (2 : UInt64) else 1).toNat := by
        split <;> decide
      generalize (if QuickPpu.ds gb.ppu = true then (2 : UInt64) else 1) = st at hstep ⊢
      split
      · decide
      · rename_i hgt
        have hlt : gb.ppu.ppu.cc < ev := by
          rw [UInt64.le_iff_toNat_le] at hgt; rw [UInt64.lt_iff_toNat_lt]; omega
        rcases near with n | n
        · exact absurd n hgt
        rw [UInt64.lt_iff_toNat_lt] at hlt
        rw [UInt64.toNat_div, UInt64.toNat_sub_of_le _ _ ?le1, UInt64.toNat_add,
          UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt (by rw [UInt64.lt_iff_toNat_lt]; exact hlt))]
        · unfold M1_AHEAD at n
          have : (1 : UInt64).toNat = 1 := rfl
          have hd : (ev.toNat - gb.ppu.ppu.cc.toNat + st.toNat) % 2 ^ 64 - 1 < 2 ^ 60 := by omega
          exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hd
        · rw [UInt64.le_iff_toNat_le, UInt64.toNat_add,
            UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt (by rw [UInt64.lt_iff_toNat_lt]; exact hlt))]
          have : (1 : UInt64).toNat = 1 := rfl
          unfold M1_AHEAD at n
          omega
    · cases hk

/-- **`ObsLaws`** for any `Good` that reads only the PPU and gives `M1Near` while the clock has
room. -/
theorem obs_laws (G : Unit → Prop) (hG : ∀ u, G u → u.ppu.cc.toNat < ROOM → M1Near u.ppu.toCore) :
    CaseObs.ObsLaws (P := Unit) (A := A) (fun gb => G gb.ppu) where
  good_phase _ _ h := h
  good_apu _ _ h := h
  horizon gb ie k h r hk := horizon gb ie k (hG _ h r) hk

/-- `M1Near` and clock room give `QuietGood`. -/
theorem quietGood_of_near (gb : Gb Unit A) (h : M1Near gb.ppu.ppu.toCore) (hc : gb.ppu.ppu.cc.toNat < 2 ^ 63) :
    QuietGood gb where
  cc := hc
  m1 lcd e := by
    have := h lcd
    rw [show gb.ppu.ppu.toCore.evAt EV_M1IRQ = gb.ppu.ppu.evAt EV_M1IRQ from rfl, e, dis_toNat] at this
    unfold M1_AHEAD at this
    omega

end Ratboy.Ppu
