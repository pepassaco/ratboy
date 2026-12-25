/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.LoopEnds
import RatboyModel.Ppu.QuickAssembly
import RatboyModel.Ppu.GoodHdma
/-! **`Caught` and quick's I/O laws from `Good`.** `Good` does not give `Io` (a state after
`sync_ahead` is not at rest, and with the LCD off `EvLy` may fail), so `Caught` is taken from the
dots: a dot from a `Good` state with room leaves a `Good` state that is `Caught`
(`LoopEnds.good_afterDot'`), and the operations between dots keep `Caught`. -/

namespace Ratboy.Ppu.GoodPpu
open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Ppu Ratboy.Ppu.CatchUp Ratboy.Ppu.GoodDot Ratboy.Quick Ratboy.Quick.Behind

/-! ## What a dot keeps without `EvLy` -/

theorem dot_fields (p : Core) (v : Video) (hl : (p.lcdc &&& 0x80 == 0) = false → EvLy p) (r : Refreshed p) :
    (Ppu.dot_core p v).1.lcdc = p.lcdc ∧ (Ppu.dot_core p v).1.vram_bank = p.vram_bank ∧
      (Ppu.dot_core p v).1.vram = p.vram ∧ (Ppu.dot_core p v).1.ds = p.ds := by
  cases off : (p.lcdc &&& 0x80 == 0)
  case false =>
    have k := dot_keeps p v (hl off) r
    exact ⟨k.lcdc, k.vram_bank, k.vram, k.ds⟩
  case true =>
    unfold Ppu.dot_core
    simp only [off, if_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (repeat' split) <;> rfl

/-- `Caught` reads only the core. -/
theorem caught_core {u : Unit} {R : Core} (e : u.ppu.toCore = R) (r : Refreshed R)
    (s : (R.lcdc &&& 0x80 == 0) = false → Settled R) : Caught u :=
  ⟨by rw [e]; exact r, fun on => by rw [e] at on ⊢; exact s on⟩

theorem caught_ppu {u u' : Unit} (h : u.ppu = u'.ppu) (c : Caught u) : Caught u' :=
  caught_core (congrArg Ppu.toCore h).symm c.refreshed c.settled

/-- With the LCD off, `Good` is `Caught`. -/
theorem caught_of_off (u : Unit) (g : Good u) (off : (u.ppu.lcdc &&& 0x80 == 0) = true) : Caught u :=
  ⟨g.1.refreshed, fun on => absurd (on.symm.trans off) (by decide)⟩

/-- **A dot from a `Good` state with room is `Good` and `Caught`**, and keeps LCDC, the VRAM
mapping and the speed; the clock moves by one step. -/
theorem caught_afterDot (u : Unit) (g : Good u) (room : u.ppu.cc.toNat + 2 < ROOM) :
    Good (afterDot u) ∧ Caught (afterDot u) ∧ (afterDot u).ppu.lcdc = u.ppu.lcdc ∧
      (afterDot u).ppu.vram_bank = u.ppu.vram_bank ∧ (afterDot u).ppu.vram = u.ppu.vram ∧
      (afterDot u).ppu.ds = u.ppu.ds ∧ (afterDot u).ppu.cc.toNat = u.ppu.cc.toNat + stepN u.ppu.toCore := by
  have h := LoopEnds.good_afterDot' u g room
  have e := afterDot_core u
  have f := dot_fields u.ppu.toCore u.video g.1.evly g.1.refreshed
  have hc := dot_core_cc u.ppu.toCore u.video
  have lcdc : (afterDot u).ppu.lcdc = u.ppu.lcdc := (congrArg Core.lcdc e).trans f.1
  refine ⟨h.1, ⟨h.1.1.refreshed, fun on => h.2 (by rw [← lcdc]; exact on)⟩, lcdc,
    (congrArg Core.vram_bank e).trans f.2.1, (congrArg Core.vram e).trans f.2.2.1,
    (congrArg Core.ds e).trans f.2.2.2, ?_⟩
  have hcc : (afterDot u).ppu.cc = u.ppu.cc + (if u.ppu.ds then 2 else 1) := (congrArg Core.cc e).trans hc.1
  have hs : (if u.ppu.ds then (2 : UInt64) else 1).toNat = stepN u.ppu.toCore := by
    unfold stepN; cases u.ppu.ds <;> rfl
  rw [hcc, UInt64.toNat_add, hs]
  have := stepN_cases u.ppu.toCore
  unfold ROOM at room
  exact Nat.mod_eq_of_lt (by omega)

/-- **`Settles` with room**, for `Good`. -/
theorem settles_good (u : Unit) (g : Good u) (room : u.ppu.cc.toNat + 2 < ROOM) :
    Good (afterDot u) ∧ ((u.ppu.lcdc &&& 0x80 == 0) = false → Settled (afterDot u).ppu.toCore) :=
  LoopEnds.good_afterDot' u g room

/-! ## Operations that keep `Caught` -/

theorem caught_of_fields {u u' : Unit} (c : Caught u) (e1 : u'.ppu.ev = u.ppu.ev) (e2 : u'.ppu.ev_ly = u.ppu.ev_ly)
    (e3 : u'.ppu.ev_next = u.ppu.ev_next) (e4 : u'.ppu.lcdc = u.ppu.lcdc) (e5 : u'.ppu.cc = u.ppu.cc)
    (e6 : u'.ppu.cycles = u.ppu.cycles) (e7 : u'.ppu.now = u.ppu.now) (e8 : u'.ppu.ds = u.ppu.ds) : Caught u' := by
  refine ⟨c.refreshed.of_eq e1 e2 e3, fun on => ?_⟩
  have st := c.settled (by rw [← e4]; exact on)
  refine ⟨?_, ?_, ?_⟩
  · show u'.ppu.cc < u'.ppu.ev_next; rw [e5, e3]; exact st.ahead
  · show u'.ppu.cycles < 0; rw [e6]; exact st.spent
  · show u'.ppu.now = u'.ppu.cc ∨ (u'.ppu.ds = true ∧ u'.ppu.now + 1 = u'.ppu.cc)
    rw [e7, e5, e8]; exact st.now

theorem caught_set_halted (u : Unit) (b : Bool) (c : Caught u) : Caught (DmaPpu.set_halted u b) :=
  caught_of_fields c rfl rfl rfl rfl rfl rfl rfl rfl

theorem caught_vram_dma_write (u : Unit) (off : UInt16) (v : UInt8) (c : Caught u) :
    Caught { u with ppu := Ppu.vram_dma_write u.ppu off v } :=
  caught_of_fields c rfl rfl rfl rfl rfl rfl rfl rfl

theorem caught_dma_write (u : Unit) (i v : UInt8) (c : Caught u) : Caught (DmaPpu.dma_write u i v) := by
  show Caught { u with ppu := Ppu.dma_write u.ppu i v }
  unfold Ppu.dma_write
  split
  · exact caught_of_fields c rfl rfl rfl rfl rfl rfl rfl rfl
  · exact c

theorem caught_take_hdma_request (u : Unit) (c : Caught u) : Caught (DmaPpu.take_hdma_request u).1 :=
  caught_of_fields c rfl rfl rfl rfl rfl rfl rfl rfl

theorem caught_set_hdma_in_progress (u : Unit) (b : Bool) (c : Caught u) :
    Caught (DmaPpu.set_hdma_in_progress u b) := c

theorem caught_irq_lines (u : Unit) (c : Caught u) : Caught (DmaPpu.irq_lines u).1 :=
  caught_of_fields c rfl rfl rfl rfl rfl rfl rfl rfl

theorem caught_put (u : Unit) (i : Nat) (v : UInt8) (c : Caught u) : Caught (CaseIo.put u i v) :=
  caught_of_fields c rfl rfl rfl rfl rfl rfl rfl rfl

/-- With the LCD on, a `Caught` PPU's events are all after its clock. -/
theorem caught_lt {u : Unit} (c : Caught u) (on : (u.ppu.lcdc &&& 0x80 == 0) = false) :
    u.ppu.cc.toNat < u.ppu.ev_ly.toNat ∧ (∀ i < NUM_EVENTS, u.ppu.cc.toNat < (u.ppu.evAt i).toNat) ∧
      u.ppu.cc.toNat < DISABLED.toNat := by
  have st := c.settled on
  have hmin : u.ppu.ev_next = evmin u.ppu.toCore := c.refreshed.symm
  have ha := UInt64.lt_iff_toNat_lt.mp st.ahead
  rw [hmin] at ha
  have B := evmin_bounds u.ppu.toCore
  have := (evmin u.ppu.toCore).toNat_lt
  refine ⟨by have := B.1; omega, fun i hi => by have := B.2 i hi; omega, by rw [dis_toNat]; omega⟩

/-- **An operation that recomputes the event cache keeps `Caught`** when it keeps the clocks,
LCDC and speed and, with the LCD on, leaves every event after the clock. -/
theorem caught_of_refresh {u u' : Unit} (q : Core) (e : u'.ppu.toCore = Ppu.refresh_ev_next q) (c : Caught u)
    (hl : q.lcdc = u.ppu.lcdc) (hcc : q.cc = u.ppu.cc) (hcy : q.cycles = u.ppu.cycles) (hn : q.now = u.ppu.now)
    (hd : q.ds = u.ppu.ds)
    (hev : (u.ppu.lcdc &&& 0x80 == 0) = false →
      u.ppu.cc.toNat < q.ev_ly.toNat ∧ ∀ i < NUM_EVENTS, u.ppu.cc.toNat < (q.evAt i).toNat) : Caught u' := by
  rw [refresh_eq] at e
  have k := refresh_refreshed q
  rw [refresh_eq] at k
  have hge : (u.ppu.lcdc &&& 0x80 == 0) = false → u.ppu.cc.toNat + 1 ≤ (evmin q).toNat := fun on =>
    LoopEnds.evmin_ge q _ (hev on).1 (fun i hi => (hev on).2 i (by unfold NUM_EVENTS; omega))
  generalize evmin q = m at e k hge
  refine caught_core e k (fun on => ?_)
  have on' : (u.ppu.lcdc &&& 0x80 == 0) = false := by rw [← hl]; exact on
  have st := c.settled on'
  have h1 : q.cc < m := by rw [hcc]; exact UInt64.lt_iff_toNat_lt.mpr (by have := hge on'; omega)
  have h2 : q.cycles < 0 := by rw [hcy]; exact st.spent
  have h3 : q.now = q.cc ∨ (q.ds = true ∧ q.now + 1 = q.cc) := by rw [hn, hcc, hd]; exact st.now
  exact ⟨h1, h2, h3⟩

/-- Disabling the HDMA slot only moves an event later. -/
theorem caught_disable_hdma (u : Unit) (c : Caught u) : Caught (DmaPpu.disable_hdma u) := by
  have e : (DmaPpu.disable_hdma u).ppu.toCore = Ppu.refresh_ev_next (Lcd.set_ev u.ppu.toCore EV_HDMA DISABLED) :=
    rfl
  refine caught_of_refresh _ e c rfl rfl rfl rfl rfl (fun on => ?_)
  have L := caught_lt c on
  refine ⟨L.1, fun i hi => ?_⟩
  rw [FrameLaw.evAt_set]
  split
  · exact L.2.2
  · exact L.2.1 i hi

/-! ## Operations that recompute the core without running a dot

A `Caught` core has nothing due at its clock (`Lcd.update q q.cc = q`, `Caught.fixed`), so the
catch-ups inside these operations do nothing, and what they change (the mode-0 prediction, VRAM,
the OAM source, one event slot) leaves the clocks, LCDC and every event after the clock. -/

/-- The fields `Caught` reads (and `ly_time`). -/
structure CSame (q q' : Core) : Prop where
  ev : q'.ev = q.ev
  ev_ly : q'.ev_ly = q.ev_ly
  ev_next : q'.ev_next = q.ev_next
  cc : q'.cc = q.cc
  cycles : q'.cycles = q.cycles
  now : q'.now = q.now
  ds : q'.ds = q.ds
  lcdc : q'.lcdc = q.lcdc
  ly_time : q'.ly_time = q.ly_time

theorem CSame.refl (q : Core) : CSame q q := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem CSame.trans {p q r : Core} (a : CSame p q) (b : CSame q r) : CSame p r :=
  ⟨b.ev.trans a.ev, b.ev_ly.trans a.ev_ly, b.ev_next.trans a.ev_next, b.cc.trans a.cc, b.cycles.trans a.cycles,
    b.now.trans a.now, b.ds.trans a.ds, b.lcdc.trans a.lcdc, b.ly_time.trans a.ly_time⟩

theorem same_of_view {q q' : Core} (hv : q'.lcdView = q.lcdView) (hn : q'.now = q.now)
    (hc : q'.cycles = q.cycles) : CSame q q' :=
  ⟨congrArg LcdView.ev hv, congrArg LcdView.ev_ly hv, congrArg LcdView.ev_next hv, congrArg LcdView.cc hv, hc, hn,
    congrArg LcdView.ds hv, congrArg LcdView.lcdc hv, congrArg LcdView.ly_time hv⟩

theorem same_pred (q : Core) (x : UInt32) : CSame q (Predict.predicted_next_xpos_time q x).1 := by
  have hk := Predict.predicted_next_xpos_time_kept q x
  have hv : (Predict.predicted_next_xpos_time q x).1.lcdView = q.lcdView := congrArg Kept.view hk
  have hp := GoodKeeps.predicted_pres q x
  exact same_of_view hv (GoodKeeps.rp_nw hp.ren) (GoodKeeps.rp_cy hp.ren)

theorem same_flag (q : Core) : CSame q (Lcd.flag_hdma_video q) := by
  unfold Lcd.flag_hdma_video; split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact CSame.refl q

/-- `Caught` of a bare core. -/
def CC (q : Core) : Prop := Refreshed q ∧ ((q.lcdc &&& 0x80 == 0) = false → Settled q)

theorem CC.same {q q' : Core} (h : CC q) (s : CSame q q') : CC q' := by
  refine ⟨h.1.of_eq s.ev s.ev_ly s.ev_next, fun on => ?_⟩
  have st := h.2 (by rw [← s.lcdc]; exact on)
  have h1 : q'.cc < q'.ev_next := by rw [s.cc, s.ev_next]; exact st.ahead
  have h2 : q'.cycles < 0 := by rw [s.cycles]; exact st.spent
  have h3 : q'.now = q'.cc ∨ (q'.ds = true ∧ q'.now + 1 = q'.cc) := by rw [s.now, s.cc, s.ds]; exact st.now
  exact ⟨h1, h2, h3⟩

theorem CC.fix {q : Core} (h : CC q) : Lcd.update q q.cc = q := by
  cases off : (q.lcdc &&& 0x80 == 0)
  · exact update_settled q h.1 (h.2 off)
  · exact update_off q q.cc off

theorem caught_cc {u : Unit} (c : Caught u) : CC u.ppu.toCore := ⟨c.refreshed, c.settled⟩

/-- A core with `CC` that the operation's result equals after the cache refresh. -/
theorem caught_of_same {u u' : Unit} (X : Core) (e : u'.ppu.toCore = Ppu.refresh_ev_next X) (c : Caught u)
    (s : CSame u.ppu.toCore X) : Caught u' := by
  have h := (caught_cc c).same s
  rw [h.1.eq] at e
  exact caught_core e h.1 h.2

attribute [local irreducible] Lcd.update Predict.predicted_next_xpos_time in
theorem same_m0 (q : Core) (h : CC q) : CSame q (Lcd.m0_time_of_current_line q q.cc).1 := by
  unfold Lcd.m0_time_of_current_line
  dsimp only
  split
  · rw [h.fix]
    exact (same_pred q 167).trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact CSame.refl q

theorem io_step_pos (q : Core) : 1 ≤ stepN q := by unfold stepN; cases q.ds <;> decide

theorem io_step_le (q : Core) : stepN q ≤ 2 := by unfold stepN; cases q.ds <;> decide

/-- From a settled core the renderer clock plus a step is after the clock. -/
theorem settled_now (q : Core) (st : Settled q) (room : q.cc.toNat < 2 ^ 60) :
    q.cc.toNat + 1 ≤ q.now.toNat + stepN q := by
  have p1 := io_step_pos q
  rcases st.now with e | ⟨d, e⟩
  · rw [e]; omega
  · have s2 : stepN q = 2 := by unfold stepN; rw [d]; rfl
    have e2 := congrArg UInt64.toNat e
    rw [UInt64.toNat_add] at e2
    have one : (1 : UInt64).toNat = 1 := rfl
    rw [one] at e2
    rw [s2]
    omega

attribute [local irreducible] Lcd.update Predict.predicted_next_xpos_time in
/-- The mode-0 time after `m0_time_of_current_line` from a caught-up `Pre` core is after the clock. -/
theorem m0_after (q : Core) (h : CC q) (P : Pre q) (room : q.cc.toNat + 8 < 2 ^ 60) :
    q.cc.toNat < (Lcd.m0_time_of_current_line q q.cc).1.next_m0_time.toNat := by
  unfold Lcd.m0_time_of_current_line
  dsimp only
  split
  · rw [h.fix]
    show q.cc.toNat < (Predict.predicted_next_xpos_time q 167).2.toNat
    have hg := pred_ge P room 167 (Or.inr rfl)
    have hn := settled_now q (h.2 P.lcd) (by omega)
    omega
  · rename_i hk
    exact UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hk)

theorem caught_set_stopped (u : Unit) (b : Bool) (c : Caught u) : Caught (DmaPpu.set_stopped u b) := c

theorem caught_hdma_period (u : Unit) (c : Caught u) : Caught (DmaPpu.hdma_period u).1 := by
  have h := caught_cc c
  have e : (DmaPpu.hdma_period u).1.ppu.toCore =
      Ppu.refresh_ev_next (Lcd.is_hdma_period u.ppu.toCore u.ppu.toCore.cc).1 := rfl
  have s : CSame u.ppu.toCore (Lcd.is_hdma_period u.ppu.toCore u.ppu.toCore.cc).1 := by
    unfold Lcd.is_hdma_period
    split
    · exact CSame.refl _
    · dsimp only
      rw [h.fix]
      exact same_m0 _ h
  exact caught_of_same _ e c s

/-- **A DMA or CPU store into VRAM keeps `Caught`.** -/
theorem caught_vram_write (u : Unit) (a : UInt16) (v : UInt8) (h1 : 0x8000 ≤ a.toNat) (h2 : a.toNat ≤ 0x9FFF)
    (c : Caught u) : Caught (PpuPort.write u a v) := by
  have h := caught_cc c
  have e : (PpuPort.write u a v).ppu.toCore = Ppu.refresh_ev_next (Lcd.cpu_write u.ppu.toCore a v) := by
    show (Ppu.write u.ppu a v).toCore = _
    unfold Ppu.write
    dsimp only
    split <;> rfl
  refine caught_of_same _ e c ?_
  have hc : (decide (a ≥ 0x8000) && decide (a ≤ 0x9FFF)) = true := by
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, ge_iff_le, UInt16.le_iff_toNat_le, UInt16.le_iff_toNat_le]
    exact ⟨h1, h2⟩
  have sw : CSame u.ppu.toCore (Lcd.vram_writable u.ppu.toCore u.ppu.toCore.cc).1 := by
    unfold Lcd.vram_writable
    dsimp only
    rw [h.fix]
    split
    · exact CSame.refl _
    · split
      · exact CSame.refl _
      · split
        · exact CSame.refl _
        · exact same_m0 _ h
  unfold Lcd.cpu_write
  dsimp only
  rw [if_pos hc]
  generalize Lcd.vram_writable u.ppu.toCore u.ppu.toCore.cc = r at sw
  split
  · have hf := (h.same sw).fix
    rw [sw.cc] at hf
    rw [hf]
    exact sw.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact sw

/-- **`enable_hdma` keeps `Caught`** (from `Good` with room: the slot is set to a mode-0 time after
the clock). -/
theorem caught_enable_hdma (u : Unit) (g : Good u) (room : u.ppu.cc.toNat + 8 < ROOM) (c : Caught u) :
    Caught (DmaPpu.enable_hdma u) := by
  have h := caught_cc c
  have e : (DmaPpu.enable_hdma u).ppu.toCore = Ppu.refresh_ev_next (Lcd.enable_hdma u.ppu.toCore) := rfl
  have G := gc_of_good u g (by omega)
  have rm : u.ppu.toCore.cc.toNat + 8 < 2 ^ 60 := room
  generalize hq : u.ppu.toCore = q at h G rm e
  have hcq : u.ppu.cc = q.cc := by rw [← hq]
  have hlq : u.ppu.lcdc = q.lcdc := by rw [← hq]
  have hyq : u.ppu.cycles = q.cycles := by rw [← hq]
  have hnq : u.ppu.now = q.now := by rw [← hq]
  have hdq : u.ppu.ds = q.ds := by rw [← hq]
  have hlt : (q.lcdc &&& 0x80 == 0) = false →
      q.cc.toNat < q.ev_ly.toNat ∧ (∀ i < NUM_EVENTS, q.cc.toNat < (q.evAt i).toNat) := by
    intro on
    have L := caught_lt c (by rw [hlq]; exact on)
    rw [hq] at L
    exact ⟨L.1, L.2.1⟩
  unfold Lcd.enable_hdma at e
  dsimp only at e
  split at e
  · exact caught_of_same _ e c (by rw [hq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  · rename_i hon
    have on : (q.lcdc &&& 0x80 == 0) = false := by simpa using hon
    have P := G.on on
    rw [h.fix] at e
    have hm := m0_after q h P rm
    have sm := same_m0 q h
    generalize Lcd.m0_time_of_current_line q q.cc = r at e hm sm
    have sp : CSame q (if Lcd.hdma_period r.1 r.2 (q.cc + 4) = true then Lcd.flag_hdma_video r.1 else r.1) ∧
        (if Lcd.hdma_period r.1 r.2 (q.cc + 4) = true then Lcd.flag_hdma_video r.1 else r.1).next_m0_time =
          r.1.next_m0_time := by
      split
      · exact ⟨sm.trans (same_flag r.1), flag_hdma_m0 r.1⟩
      · exact ⟨sm, rfl⟩
    generalize (if Lcd.hdma_period r.1 r.2 (q.cc + 4) = true then Lcd.flag_hdma_video r.1 else r.1) = p at e sp
    obtain ⟨sp, pm⟩ := sp
    refine caught_of_refresh _ e c (sp.lcdc.trans hlq.symm) (sp.cc.trans hcq.symm) (sp.cycles.trans hyq.symm)
      (sp.now.trans hnq.symm) (sp.ds.trans hdq.symm) (fun _ => ?_)
    have L := hlt on
    rw [hcq]
    refine ⟨by show q.cc.toNat < p.ev_ly.toNat; rw [sp.ev_ly]; exact L.1, fun i hi => ?_⟩
    rw [FrameLaw.evAt_set]
    split
    · rw [pm]; exact hm
    · have : p.evAt i = q.evAt i := by unfold Core.evAt; rw [sp.ev]
      rw [this]; exact L.2 i hi

set_option maxRecDepth 4000 in
/-- **`set_oam_dma` keeps `Caught`** (from `Good` with room: the sprite-map slot is set to a time
after the clock). -/
theorem caught_set_oam_dma (u : Unit) (a : Bool) (g : Good u) (room : u.ppu.cc.toNat + 8 < ROOM) (c : Caught u) :
    Caught (DmaPpu.set_oam_dma u a) := by
  have h := caught_cc c
  have G := gc_of_good u g (by omega)
  have rm : u.ppu.toCore.cc.toNat + 8 < 2 ^ 60 := room
  have e : (DmaPpu.set_oam_dma u a).ppu.toCore =
      (if (a == u.ppu.oam_dma) = true then u.ppu.toCore
       else Ppu.refresh_ev_next
        (if (Sprites.oam_change_source (Lcd.update u.ppu.toCore u.ppu.cc) a u.ppu.cc).lcdc &&& 0x80 != 0 then
          Lcd.set_ev (Sprites.oam_change_source (Lcd.update u.ppu.toCore u.ppu.cc) a u.ppu.cc) EV_SPRITEMAP
            (Sprites.schedule (Sprites.oam_change_source (Lcd.update u.ppu.toCore u.ppu.cc) a u.ppu.cc) u.ppu.cc)
        else Sprites.oam_change_source (Lcd.update u.ppu.toCore u.ppu.cc) a u.ppu.cc)) := rfl
  split at e
  · exact caught_core e c.refreshed c.settled
  · have hf : Lcd.update u.ppu.toCore u.ppu.cc = u.ppu.toCore := h.fix
    rw [hf] at e
    have hv := Sprites.change_lcdView u.ppu.toCore u.ppu.cc
    have hr := change_rp u.ppu.toCore u.ppu.cc
    have s1 : CSame u.ppu.toCore (Sprites.oam_change_source u.ppu.toCore a u.ppu.cc) :=
      ⟨congrArg LcdView.ev hv, congrArg LcdView.ev_ly hv, congrArg LcdView.ev_next hv, congrArg LcdView.cc hv,
        GoodKeeps.rp_cy hr, GoodKeeps.rp_nw hr, congrArg LcdView.ds hv, congrArg LcdView.lcdc hv,
        congrArg LcdView.ly_time hv⟩
    generalize Sprites.oam_change_source u.ppu.toCore a u.ppu.cc = c1 at e s1
    split at e
    · rename_i hon
      have on : (u.ppu.lcdc &&& 0x80 == 0) = false := by
        rw [← s1.lcdc]; simpa using hon
      have L := caught_lt c on
      have P := G.on on
      have T := P.tm
      have hevly : u.ppu.ev_ly = u.ppu.ly_time := P.evly
      have hsn := T.soon
      have hsl := io_step_le u.ppu.toCore
      have ss : stepN c1 = stepN u.ppu.toCore := by unfold stepN; rw [s1.ds]
      have h1 : u.ppu.cc.toNat < c1.ly_time.toNat := by rw [s1.ly_time, ← hevly]; exact L.1
      have hly : c1.ly_time.toNat < 2 ^ 61 := by
        rw [s1.ly_time]
        have : stepN u.ppu.toCore * 456 ≤ 2 * 456 := Nat.mul_le_mul_right 456 hsl
        change u.ppu.ly_time.toNat ≤ u.ppu.cc.toNat + 456 * stepN u.ppu.toCore + 8 at hsn
        omega
      have LS := line_sched c1 80 u.ppu.cc (by decide) (by omega) h1 hly
      refine caught_of_refresh _ e c s1.lcdc s1.cc s1.cycles s1.now s1.ds (fun _ => ⟨?_, fun i hi => ?_⟩)
      · show u.ppu.cc.toNat < c1.ev_ly.toNat; rw [s1.ev_ly]; exact L.1
      · rw [FrameLaw.evAt_set]
        split
        · exact LS.1
        · have : c1.evAt i = u.ppu.evAt i := by unfold Core.evAt; rw [s1.ev]
          rw [this]; exact L.2.1 i hi
    · exact caught_of_same _ e c s1

/-! ## Runs of T-cycles -/

section Run
variable {A : Type} [ClockApu A]

/-- **T-cycles from a `Good` state with room** keep `Good`, LCDC, the VRAM mapping and the speed,
move the clock by their dots, and leave the PPU `Caught` once they have run a dot. -/
theorem run_good (gb : Gb Unit A) (n : Nat) (good : Good gb.ppu)
    (room : gb.ppu.ppu.cc.toNat + 2 * (n * ticks_per_t gb) < ROOM) :
    Good (run_t n gb).ppu ∧
      (0 < dotsIn gb.tick_phase.toNat (n * ticks_per_t gb) ∨ Caught gb.ppu → Caught (run_t n gb).ppu) ∧
      (run_t n gb).ppu.ppu.lcdc = gb.ppu.ppu.lcdc ∧ (run_t n gb).ppu.ppu.vram_bank = gb.ppu.ppu.vram_bank ∧
      (run_t n gb).ppu.ppu.vram = gb.ppu.ppu.vram ∧ (run_t n gb).ppu.ppu.ds = gb.ppu.ppu.ds ∧
      (run_t n gb).ppu.ppu.cc.toNat =
        gb.ppu.ppu.cc.toNat + stepN gb.ppu.ppu.toCore * dotsIn gb.tick_phase.toNat (n * ticks_per_t gb) := by
  generalize hD : dotsIn gb.tick_phase.toNat (n * ticks_per_t gb) = D
  have hDm : 2 * D ≤ 1 + n * ticks_per_t gb := by rw [← hD]; unfold dotsIn; omega
  generalize hm : n * ticks_per_t gb = m at room hDm
  have hs := stepN_cases gb.ppu.ppu.toCore
  generalize hS : stepN gb.ppu.ppu.toCore = s at hs
  have r := run_ppu (A := A)
    (fun k p => ∀ u : Unit, u.ppu = p → Good u ∧ (0 < k ∨ Caught gb.ppu → Caught u) ∧
      p.lcdc = gb.ppu.ppu.lcdc ∧ p.vram_bank = gb.ppu.ppu.vram_bank ∧ p.vram = gb.ppu.ppu.vram ∧
      p.ds = gb.ppu.ppu.ds ∧ p.cc.toNat = gb.ppu.ppu.cc.toNat + s * k)
    D
    (fun k u hk h w e => by
      obtain ⟨g, _, l1, l2, l3, l4, l5⟩ := h u rfl
      have hsu : stepN u.ppu.toCore = s := by
        rw [← hS]; unfold stepN; rw [show u.ppu.toCore.ds = gb.ppu.ppu.toCore.ds from l4]
      have rm : u.ppu.cc.toNat + 2 < ROOM := by
        have h1 : s * k ≤ 2 * k := Nat.mul_le_mul_right k (by rcases hs with h | h <;> rw [h] <;> decide)
        rw [l5]
        clear hs
        omega
      obtain ⟨g1, c1, m1, m2, m3, m4, m5⟩ := caught_afterDot u g rm
      refine ⟨good_ppu e.symm g1, fun _ => caught_ppu e.symm c1, e ▸ m1.trans l1, e ▸ m2.trans l2,
        e ▸ m3.trans l3, e ▸ m4.trans l4, ?_⟩
      rw [m5, hsu, l5, Nat.mul_succ]; omega)
    n 0 gb
    (fun u e => ⟨good_ppu e.symm good, fun h => caught_ppu e.symm (h.resolve_left (by omega)),
      rfl, rfl, rfl, rfl, by omega⟩)
    (by rw [hD]; omega)
  rw [hD, Nat.zero_add] at r
  exact r (run_t n gb).ppu rfl

/-- **Four T-cycles** (one M-cycle's worth) always run a dot: from `Good` with room they leave
the PPU `Good` and `Caught`. -/
theorem caught_run_t4 (gb : Gb Unit A) (good : Good gb.ppu) (room : gb.ppu.ppu.cc.toNat + 16 < ROOM) :
    Good (run_t 4 gb).ppu ∧ Caught (run_t 4 gb).ppu := by
  have ht : ticks_per_t gb ≤ 2 ∧ 1 ≤ ticks_per_t gb := by unfold ticks_per_t; cases gb.double_speed <;> exact ⟨by decide, by decide⟩
  have r := run_good gb 4 good (by have := Nat.mul_le_mul_left 4 ht.1; omega)
  refine ⟨r.1, r.2.1 (Or.inl ?_)⟩
  unfold dotsIn
  have := Nat.mul_le_mul_left 4 ht.2
  omega

end Run

end Ratboy.Ppu.GoodPpu
