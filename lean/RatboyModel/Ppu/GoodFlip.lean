/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.GoodSched
import RatboyModel.Ppu.GoodIrqW
import RatboyModel.Ppu.GoodPower
import RatboyModel.Ppu.GoodSpeed
import RatboyModel.Ppu.GoodLy
/-! **`Good` through the speed switch** (`set_double_speed`): the catch-up, the LY counter restarted
from the same video cycle at the new dot length, and every event rescheduled. -/

namespace Ratboy.Ppu.GoodPpu
open Ratboy.Gb Ratboy.Ppu Ratboy.Ppu.CatchUp Ratboy.Ppu.GoodDot Ratboy.Quick.Behind
open Ratboy.Ppu.FrameLaw

set_option maxRecDepth 4000

attribute [local irreducible] Lcd.update Sprites.reader_update Sprites.change Lcd.schedule_all evmin
  Lycnt.frame_cycles Lycnt.line_cycles

/-- What a catch-up to `c` leaves, beyond `far_update`. -/
theorem flip_update {q : Core} (P : Pre q) (c : UInt64) (room : q.cc.toNat + 8 < 2 ^ 60)
    (dsc : q.ds = true → 2 ≤ q.cc.toNat) (hc1 : q.cc.toNat ≤ c.toNat) (hc2 : c.toNat ≤ q.cc.toNat + 8) :
    ((Lcd.update q c).now.toNat : Int) - stepN q * (Lcd.update q c).cycles.toInt ≤
        q.cc.toNat + 2 ^ 18 * stepN q ∧
      (q.ds = true → q.cc.toNat % 2 = (Lcd.update q c).ly_time.toNat % 2) ∧
      (Lcd.update q c).ev.size = 8 ∧ (∀ i < NUM_EVENTS, c.toNat < ((Lcd.update q c).evAt i).toNat) := by
  have hss := stepN_cases q
  have L := li_of_tm P.tm P.r717 P.bnd P.ly P.evly c (max c.toNat (q.cc.toNat + 8) + 456 * stepN q) hc1
    hc2 (by omega) (by omega) (by omega) (by rcases hss with e | e <;> rw [e] <;> omega)
  obtain ⟨L', hly, hev⟩ := loop_out L
  obtain ⟨_, kcc, _, kds, _, _, _⟩ := update_loop_keeps c 10000 q P.evly
  have hsq : stepN (Lcd.update_loop 10000 q c) = stepN q := by unfold stepN; rw [kds]
  have hds2 : (Lcd.update_loop 10000 q c).ds = true → 2 ≤ c.toNat :=
    fun hd => by rw [kds] at hd; have := dsc hd; omega
  have cy := li_final_cyc L' hds2 hly hev
  obtain ⟨hk, _⟩ := li_final L' hds2 hly hev
  obtain ⟨_, e2, _, e4, _, _, _, _⟩ := kept_fields hk
  have cp := L'.cpar
  have sz := L'.sz
  rw [lcd_update_on q c P.lcd]
  rw [hsq, kcc] at cy
  refine ⟨cy, fun hd => ?_, by rw [e4]; exact sz, fun i hi => by rw [evAt_of_ev e4]; exact hev i hi⟩
  rw [e2, ← kcc]; exact cp (by rw [kds]; exact hd)

/-- The LY event stays within a line of a clock that is at least a line away. -/
theorem flip_soon {q : Core} (P : Pre q) (c : UInt64) (M : Nat) (hc : c.toNat < 2 ^ 60)
    (h1 : c.toNat + 456 * stepN q ≤ M) (h2 : q.ly_time.toNat ≤ M) : (Lcd.update q c).ly_time.toNat ≤ M := by
  have S := GoodSpeed.loop_soon c M hc 10000 q P.evly h1 h2
  have hv := Render.update_lcdView (Lcd.update_loop 10000 q c) c
  have e : (Lcd.update q c).ly_time = (Lcd.update_loop 10000 q c).ly_time := by
    rw [lcd_update_on q c P.lcd]; exact congrArg LcdView.ly_time hv
  rw [e]; exact S.1

/-- The state `speed_change` reschedules from: the switched dot length and the restarted LY counter. -/
def flipped (U : Core) (vc : UInt64) : Core :=
  let X := { U with now := U.now - Lcd.dsu U }
  let Y := Sprites.reader_update X U.now
  let Z : Core := { Y with oam_lu := Y.oam_lu - (U.now - Y.now) }
  let W : Core := { Z with ds := !Z.ds }
  Lycnt.reset W vc W.now

theorem speed_change_eq (q : Core) (c : UInt64) :
    Lcd.speed_change q c =
      let U := Lcd.update q c
      let R := flipped U (LinkLcdRegs.speed_vc U)
      if R.lcdc &&& 0x80 != 0 then Lcd.schedule_all R R.now true else R := rfl

/-- What `flipped` keeps and sets. -/
structure Flipped (U : Core) (vc : UInt64) (R : Core) : Prop where
  now : R.now = U.now - Lcd.dsu U
  cycles : R.cycles = U.cycles
  cc : R.cc = U.cc
  lcdc : R.lcdc = U.lcdc
  ds : R.ds = !U.ds
  ev : R.ev = U.ev
  r717 : R.r717_pixels = U.r717_pixels
  pend : U.r717_pixels = false → R.pend_n = U.pend_n
  bnd : RunBounds.Bnd U → RunBounds.Bnd R
  fields : ∃ W : Core, W.ds = (!U.ds) ∧ R = Lycnt.reset W vc (U.now - Lcd.dsu U)

theorem flipped_spec (U : Core) (vc : UInt64) : Flipped U vc (flipped U vc) := by
  unfold flipped
  dsimp only
  obtain ⟨X, hX, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10⟩ : ∃ X : Core,
      ({ U with now := U.now - Lcd.dsu U } : Core) = X ∧ X.now = U.now - Lcd.dsu U ∧ X.cycles = U.cycles ∧
      X.cc = U.cc ∧ X.lcdc = U.lcdc ∧ X.ds = U.ds ∧ X.ev = U.ev ∧ X.r717_pixels = U.r717_pixels ∧
      X.pend_n = U.pend_n ∧ (RunBounds.Bnd U → RunBounds.Bnd X) ∧ X.ly = U.ly :=
    ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun b => b.congr rfl rfl rfl rfl rfl rfl rfl, rfl⟩
  rw [hX]
  clear hX
  have hk := Sprites.reader_update_kept X U.now
  have hv := congrArg Kept.view hk
  have hr := GoodKeeps.reader_rp X U.now
  have hbn : RunBounds.Bnd U → RunBounds.Bnd (Sprites.reader_update X U.now) := fun b => by
    have h := RunBounds.change_bnd X U.now (x9 b)
    unfold Sprites.change at h
    dsimp only at h
    generalize Sprites.reader_update X U.now = Y at h ⊢
    exact h.congr rfl rfl rfl rfl rfl rfl rfl
  have hpend : (Sprites.reader_update X U.now).r717_pixels = U.r717_pixels ∧
      (U.r717_pixels = false → (Sprites.reader_update X U.now).pend_n = U.pend_n) := by
    have r : (Sprites.reader_update X U.now).r717_pixels = X.r717_pixels := congrArg LcdView.r717_pixels hv
    refine ⟨r.trans x7, fun h => ?_⟩
    have e := congrArg Kept.pend hk
    have r2 : X.r717_pixels = false := x7.trans h
    have r1 : (Sprites.reader_update X U.now).r717_pixels = false := r.trans r2
    unfold Core.kept at e
    rw [r1, r2] at e
    simp only [Bool.false_eq_true, if_false, Option.some.injEq, Prod.mk.injEq] at e
    exact e.1.trans x8
  have hn : (Sprites.reader_update X U.now).now = U.now - Lcd.dsu U := (GoodKeeps.rp_nw hr).trans x1
  have hcy : (Sprites.reader_update X U.now).cycles = U.cycles := (GoodKeeps.rp_cy hr).trans x2
  have hds := congrArg LcdView.ds hv
  have hcc := congrArg LcdView.cc hv
  have hlc := congrArg LcdView.lcdc hv
  have hev := congrArg LcdView.ev hv
  replace hds := hds.trans x5
  replace hcc := hcc.trans x3
  replace hlc := hlc.trans x4
  replace hev := hev.trans x6
  generalize Sprites.reader_update X U.now = Y at hbn hpend hn hcy hds hcc hlc hev ⊢
  have hds' : (!Y.ds) = !U.ds := by rw [show Y.ds = U.ds from hds]
  refine ⟨hn, hcy, hcc, hlc, hds', hev, hpend.1, hpend.2, fun b => (hbn b).congr rfl rfl rfl rfl rfl rfl rfl,
    ⟨{ { Y with oam_lu := Y.oam_lu - (U.now - Y.now) } with ds := !Y.ds }, hds', ?_⟩⟩
  show Lycnt.reset _ vc Y.now = _
  rw [hn]

/-- **`Good` is kept by the speed switch** (`set_double_speed`). `hG` is the
grade of `GoodLy` after a dot. -/
theorem good_set_double_speed (u : Unit) (on : Bool) (g : Good u) (room : u.ppu.cc.toNat + 8 < ROOM)
    (h2 : 2 ≤ u.ppu.cc.toNat) (hG : GoodLy.G 0 u) :
    Good (DmaPpu.set_double_speed u on) := by
  have hR : ROOM = 2 ^ 60 := rfl
  show Good { u with ppu := Ppu.set_double_speed u.ppu on }
  unfold Ppu.set_double_speed
  split
  · exact good_ppu rfl g
  dsimp only
  generalize hx : Lcd.speed_change u.ppu.toCore (if u.ppu.ds = true then u.ppu.cc else u.ppu.cc + 8) = x
  have U := g.1
  have C := g.2 (by omega)
  have hi : GoodIrq.IrqOk (Ppu.refresh_ev_next x) := by
    rw [← hx]; exact GoodIrq.ik_refresh_ev_next (GoodIrq.ik_speed_change U.irq _)
  -- what the new core must satisfy
  have key : x.r717_pixels = false ∧ x.pend_n = 0 ∧ x.ly.toNat < 154 ∧ RunBounds.Bnd x ∧
      x.cc = u.ppu.cc ∧ x.ds = (!u.ppu.ds) ∧ x.lcdc = u.ppu.lcdc ∧
      ((u.ppu.lcdc &&& 0x80 == 0) = false → Pre x) := by
    rw [← hx, speed_change_eq]
    dsimp only
    have hat : (if u.ppu.ds = true then u.ppu.cc else u.ppu.cc + 8) = GoodSpeed.speedAt u.ppu.toCore := rfl
    rw [hat]
    have F := flipped_spec (Lcd.update u.ppu.toCore (GoodSpeed.speedAt u.ppu.toCore))
      (LinkLcdRegs.speed_vc (Lcd.update u.ppu.toCore (GoodSpeed.speedAt u.ppu.toCore)))
    cases hl : (u.ppu.lcdc &&& 0x80 == 0)
    · -- LCD on
      have P : Pre u.ppu.toCore := ⟨hl, U.r717, U.bnd, U.ly, U.evly hl, C.tm hl, C.m1 hl⟩
      have ds2 : u.ppu.ds = true → 2 ≤ u.ppu.cc.toNat := fun _ => h2
      have hat_n := GoodSpeed.speedAt_toNat u.ppu.toCore (by omega)
      have vlt := GoodSpeed.speed_vc_lt u.ppu.toCore U.r717 U.bnd U.ly U.evly C.tm (by omega) h2
        (fun d l => by have := hG d l; omega)
      have a1 : u.ppu.cc.toNat ≤ (GoodSpeed.speedAt u.ppu.toCore).toNat := by rw [hat_n]; exact Nat.le_add_right _ _
      have a2 : (GoodSpeed.speedAt u.ppu.toCore).toNat ≤ u.ppu.cc.toNat + 8 := by
        rw [hat_n]; split <;> omega
      have FU := far_update P (GoodSpeed.speedAt u.ppu.toCore) (by omega) ds2 a1 a2
      have FX := flip_update P (GoodSpeed.speedAt u.ppu.toCore) (by omega) ds2 a1 a2
      have FS : u.ppu.ds = true → (Lcd.update u.ppu.toCore (GoodSpeed.speedAt u.ppu.toCore)).ly_time.toNat ≤
          u.ppu.cc.toNat + 912 := fun hd => by
        have h0 : (if u.ppu.ds = true then 0 else 8 : Nat) = 0 := by rw [hd]; rfl
        have hs : stepN u.ppu.toCore = 2 := by unfold stepN; show (if u.ppu.ds then 2 else 1) = 2; rw [hd]; rfl
        exact flip_soon P _ _ (by omega) (by rw [hat_n]; show u.ppu.cc.toNat + (if u.ppu.ds then 0 else 8) + _ ≤ _
                                             rw [h0, hs]; omega) (by have := hG hd hl; omega)
      have fpend := GoodPend.pend_update (p := u.ppu.toCore) U.r717 (GoodSpeed.speedAt u.ppu.toCore)
      generalize GoodSpeed.speedAt u.ppu.toCore = c at F vlt FU FX FS hat_n a1 a2 fpend ⊢
      generalize Lcd.update u.ppu.toCore c = V at F vlt FU FX FS fpend ⊢
      obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14⟩ := FU
      obtain ⟨g1, g2, g3, g4⟩ := FX
      have hvc : LinkLcdRegs.speed_vc V = Lycnt.frame_cycles V V.now := by
        unfold LinkLcdRegs.speed_vc
        rw [if_pos (GoodSpeed.bne_of_beq' (by rw [f9]; exact hl))]
      rw [hvc] at vlt F ⊢
      generalize hR0 : flipped V (Lycnt.frame_cycles V V.now) = R at F ⊢
      have Rl : (R.lcdc &&& 0x80 != 0) = true := GoodSpeed.bne_of_beq' (by rw [F.lcdc, f9]; exact hl)
      rw [if_pos Rl]
      -- the restarted LY counter
      have hsV : stepN V = stepN u.ppu.toCore := by unfold stepN; rw [f10]
      have hss := stepN_cases u.ppu.toCore
      have hd12 : 0 < V.ly_time.toNat - V.now.toNat ∧ V.ly_time.toNat - V.now.toNat ≤ 456 * stepN u.ppu.toCore := by
        refine ⟨by omega, ?_⟩
        cases hd : u.ppu.ds
        · have hs : stepN u.ppu.toCore = 1 := by unfold stepN; show (if u.ppu.ds then 2 else 1) = 1; rw [hd]; rfl
          rw [hd] at hat_n
          simp only [Bool.false_eq_true, if_false] at hat_n
          rw [hs] at f2 f4 ⊢
          have : max c.toNat (u.ppu.cc.toNat + 8) = c.toNat := by omega
          rw [this] at f4
          omega
        · have := FS hd
          have hs : stepN u.ppu.toCore = 2 := by unfold stepN; show (if u.ppu.ds then 2 else 1) = 2; rw [hd]; rfl
          rw [hd] at hat_n
          simp only [if_true] at hat_n
          rw [hs] at f2 ⊢
          have p1 := f7 hd
          have p2 := g2 hd
          change u.ppu.cc.toNat % 2 = V.ly_time.toNat % 2 at p2
          omega
      have rest : (Lycnt.line_cycles V V.now).toNat = 456 - (V.ly_time.toNat - V.now.toNat) / stepN u.ppu.toCore ∧
          0 < (V.ly_time.toNat - V.now.toNat) / stepN u.ppu.toCore ∧
          (V.ly_time.toNat - V.now.toNat) / stepN u.ppu.toCore ≤ 456 := by
        have hsub : (V.ly_time - V.now).toNat = V.ly_time.toNat - V.now.toNat :=
          GoodSpeed.toNat_sub' (by omega)
        have hdn : ((if V.ds then (V.ly_time - V.now) >>> 1 else V.ly_time - V.now)).toNat =
            (V.ly_time.toNat - V.now.toNat) / stepN u.ppu.toCore := by
          have hVd : V.ds = u.ppu.ds := f10
          rw [hVd]
          unfold stepN
          show (if u.ppu.ds then (V.ly_time - V.now) >>> 1 else V.ly_time - V.now).toNat =
            (V.ly_time.toNat - V.now.toNat) / (if u.ppu.ds then 2 else 1)
          cases u.ppu.ds
          · simp only [Bool.false_eq_true, if_false, Nat.div_one]; exact hsub
          · simp only [if_true]
            rw [UInt64.toNat_shiftRight, hsub]
            show (V.ly_time.toNat - V.now.toNat) >>> (1 % 64) = _
            rw [Nat.shiftRight_eq_div_pow]
        have hpos : 0 < (V.ly_time.toNat - V.now.toNat) / stepN u.ppu.toCore ∧
            (V.ly_time.toNat - V.now.toNat) / stepN u.ppu.toCore ≤ 456 := by
          rcases hss with e | e
          · rw [e] at hd12 ⊢; rw [Nat.div_one]; exact ⟨hd12.1, by omega⟩
          · have hd : u.ppu.ds = true := by
              cases h : u.ppu.ds
              · unfold stepN at e; change (if u.ppu.ds then 2 else 1) = 2 at e; rw [h] at e; cases e
              · rfl
            have p1 := f7 hd
            have p2 := g2 hd
            have p3 : c.toNat < V.now.toNat + 2 := by rw [e] at f2; exact f2
            rw [e] at hd12 ⊢
            constructor <;> omega
        refine ⟨?_, hpos⟩
        unfold Lycnt.line_cycles
        dsimp only
        generalize (if V.ds then (V.ly_time - V.now) >>> 1 else V.ly_time - V.now) = k at hdn
        rw [UInt64.toNat_toUInt32, GoodSpeed.toNat_sub' (a := 456) (b := k) (by show k.toNat ≤ 456; omega), hdn]
        show (456 - _) % 2 ^ 32 = _
        omega
      obtain ⟨W, Wd, We⟩ := F.fields
      have hdsu : (Lcd.dsu V).toNat = stepN u.ppu.toCore - 1 := by
        unfold Lcd.dsu stepN; rw [f10]; show _ = (if u.ppu.ds then 2 else 1) - 1
        cases u.ppu.ds <;> rfl
      have hnow0 : V.now.toNat < 2 ^ 63 := by omega
      have hdsule : (Lcd.dsu V).toNat ≤ V.now.toNat := by rw [hdsu]; omega
      have hRn : R.now.toNat = V.now.toNat - (stepN u.ppu.toCore - 1) := by
        rw [F.now, GoodSpeed.toNat_sub' hdsule, hdsu]
      have hvmod : (Lycnt.frame_cycles V V.now).toNat =
          V.ly.toNat * 456 + (Lycnt.line_cycles V V.now).toNat := by
        unfold Lycnt.frame_cycles
        have l := UInt32.toNat_toUInt64 (Lycnt.line_cycles V V.now)
        rw [UInt64.toNat_add, UInt64.toNat_mul, l, UInt8.toNat_toUInt64]
        show (V.ly.toNat * 456 % 2 ^ 64 + (Lycnt.line_cycles V V.now).toNat) % 2 ^ 64 = _
        have := rest.1
        omega
      have LR := lycnt_reset_fields W (Lycnt.frame_cycles V V.now) (V.now - Lcd.dsu V) vlt
        (by rw [← F.now, hRn]; omega)
      rw [← We, ← F.now, hRn] at LR
      obtain ⟨l1, _, _, _, l5⟩ := LR
      have hSW : S W = 3 - stepN u.ppu.toCore := by
        unfold S stepN; rw [Wd, f10]; show _ = 3 - (if u.ppu.ds then 2 else 1); cases u.ppu.ds <;> rfl
      have hm : (Lycnt.frame_cycles V V.now).toNat % 456 = (Lycnt.line_cycles V V.now).toNat := by
        have := rest.1; have := rest.2.1; omega
      rw [hSW, hm, rest.1] at l5
      have hRl : R.ly_time.toNat = V.now.toNat - (stepN u.ppu.toCore - 1) +
          (3 - stepN u.ppu.toCore) * ((V.ly_time.toNat - V.now.toNat) / stepN u.ppu.toCore) := by
        rw [l5]; congr 2; have := rest.2.2; omega
      have hRs : stepN R = 3 - stepN u.ppu.toCore := by
        unfold stepN; rw [F.ds, f10]; show _ = 3 - (if u.ppu.ds then 2 else 1); cases u.ppu.ds <;> rfl
      have hRcc : R.cc = u.ppu.cc := F.cc.trans f8
      have Rev : ∀ i, R.evAt i = V.evAt i := evAt_of_ev F.ev
      have sched := GoodSched.pre_schedule_all R true
      have goal : Pre (Lcd.schedule_all R R.now true) ∧ (Lcd.schedule_all R R.now true).cc = R.cc ∧
          (Lcd.schedule_all R R.now true).ds = R.ds ∧ (Lcd.schedule_all R R.now true).lcdc = R.lcdc ∧
          (Lcd.schedule_all R R.now true).pend_n = R.pend_n := by
        have events : ∀ i < NUM_EVENTS, R.now.toNat ≤ (R.evAt i).toNat := fun i hi => by
          rw [Rev, hRn]; have := g4 i hi; omega
        have facts : R.now.toNat ≤ R.cc.toNat + 8 ∧ R.cc.toNat ≤ R.now.toNat + 2 ∧
            R.cc.toNat ≤ R.ly_time.toNat ∧ R.now.toNat < R.ly_time.toNat ∧
            R.ly_time.toNat ≤ R.now.toNat + 456 * stepN R ∧ R.ly_time.toNat ≤ R.cc.toNat + 456 * stepN R + 8 ∧
            (R.ds = false → R.ly_time.toNat ≤ R.cc.toNat + 458) ∧ 6 * CatchUp.stepN R ≤ R.ly_time.toNat ∧
            ((R.now.toNat : Int) - stepN R * R.cycles.toInt ≤ R.cc.toNat + 2 ^ 18 * stepN R) ∧
            (R.ds = true → R.now.toNat % 2 = R.ly_time.toNat % 2) ∧
            (R.ds = true → R.cc.toNat % 2 = R.ly_time.toNat % 2) := by
          rw [hRcc, hRs, F.cycles, F.ds, f10]
          have r1 := rest.2.1
          have r2 := rest.2.2
          have big := f14
          have p2 := c
          cases hd : u.ppu.ds
          · have hs : stepN u.ppu.toCore = 1 := by unfold stepN; show (if u.ppu.ds then 2 else 1) = 1; rw [hd]; rfl
            rw [hd] at hat_n
            simp only [Bool.false_eq_true, if_false] at hat_n
            rw [hs] at hRn hRl f2 g1 r1 r2 hd12 ⊢
            simp only [Nat.div_one, Nat.sub_self, Nat.sub_zero] at hRn hRl r1 r2
            have hV : V.now.toNat = u.ppu.cc.toNat + 8 := by
              change V.now.toNat ≤ c.toNat at f1; omega
            change (V.now.toNat : Int) - 1 * V.cycles.toInt ≤ u.ppu.cc.toNat + 2 ^ 18 * 1 at g1
            have f5' : V.cycles.toInt < 0 := f5
            have e1 : (3 - 1 : Nat) = 2 := rfl
            rw [e1] at hRl ⊢
            have hwv : V.ly_time.toNat - V.now.toNat ≤ 456 := by omega
            refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun h => by simp at h,
              by omega, ?_, fun _ => by omega, fun _ => by omega⟩
            generalize V.cycles.toInt = z at g1 f5' ⊢
            omega
          · have hs : stepN u.ppu.toCore = 2 := by unfold stepN; show (if u.ppu.ds then 2 else 1) = 2; rw [hd]; rfl
            rw [hd] at hat_n
            simp only [if_true, Nat.add_zero] at hat_n
            rw [hs] at hRn hRl f2 g1 r1 r2 hd12 ⊢
            have p1 := f7 hd
            have p2 := g2 hd
            have hV : V.now.toNat = u.ppu.cc.toNat := by
              change V.now.toNat ≤ c.toNat at f1
              change u.ppu.cc.toNat % 2 = V.ly_time.toNat % 2 at p2
              omega
            change (V.now.toNat : Int) - 2 * V.cycles.toInt ≤ u.ppu.cc.toNat + 2 ^ 18 * 2 at g1
            rw [hsV, hs] at big
            have e1 : (3 - 2 : Nat) = 1 := rfl
            have e2 : (2 - 1 : Nat) = 1 := rfl
            simp only [e1, e2] at hRn hRl ⊢
            refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun _ => by omega,
              by omega, ?_, fun h => by simp at h, fun h => by simp at h⟩
            generalize V.cycles.toInt = z at g1 ⊢
            omega
        obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := facts
        exact sched (by rw [F.lcdc, f9]; exact hl) (by rw [F.r717]; exact f13) (F.bnd f6) l1
          (by rw [hRcc]; omega) c1 c2 c3 c4 c5 c6 c7 c8 (by rw [F.cycles]; exact f5) c9 c10 c11
          (by rw [F.ev]; exact g3) (events 0 (by decide)) (events 1 (by decide)) (events 7 (by decide))
      obtain ⟨Pq, q1, q2, q3, q4⟩ := goal
      refine ⟨Pq.r717, ?_, Pq.ly, Pq.bnd, q1.trans hRcc, q2.trans (by rw [F.ds, f10]), q3.trans (F.lcdc.trans f9),
        fun _ => Pq⟩
      rw [q4, F.pend f13, fpend]
      exact U.pend
    · -- LCD off
      have hV : Lcd.update u.ppu.toCore (GoodSpeed.speedAt u.ppu.toCore) = u.ppu.toCore := by
        unfold Lcd.update; rw [if_pos hl]
      rw [hV] at F ⊢
      have hvc : LinkLcdRegs.speed_vc u.ppu.toCore = 0 := by
        unfold LinkLcdRegs.speed_vc
        rw [if_neg (by rw [GoodSpeed.bne_of_beq (x := u.ppu.toCore.lcdc) hl]; exact Bool.false_ne_true)]
      rw [hvc] at F ⊢
      generalize hR0 : flipped u.ppu.toCore 0 = R at F ⊢
      have Rl : (R.lcdc &&& 0x80 != 0) = false := GoodSpeed.bne_of_beq (by rw [F.lcdc]; exact hl)
      rw [if_neg (by rw [Rl]; exact Bool.false_ne_true)]
      obtain ⟨W, _, We⟩ := F.fields
      refine ⟨F.r717.trans U.r717, (F.pend U.r717).trans U.pend, ?_, F.bnd U.bnd, F.cc, F.ds, F.lcdc,
        fun h => by cases h⟩
      rw [We]
      show (((0 : UInt64) / 456).toUInt8).toNat < 154
      decide
  clear hx
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := key
  generalize hy : Ppu.refresh_ev_next x = y at hi ⊢
  obtain ⟨e, ey⟩ : ∃ e, y = { x with ev_next := e } := ⟨evmin x, by rw [← hy]; exact refresh_eq x⟩
  have rf : Refreshed y := by rw [← hy]; exact refreshed_refresh x
  have y1 : y.r717_pixels = false := by rw [ey]; exact k1
  have y2 : y.pend_n = 0 := by rw [ey]; exact k2
  have y3 : y.ly.toNat < 154 := by rw [ey]; exact k3
  have y4 : RunBounds.Bnd y := by rw [ey]; exact k4.congr rfl rfl rfl rfl rfl rfl rfl
  have y5 : y.cc = u.ppu.cc := by rw [ey]; exact k5
  have y6 : y.ds = (!u.ppu.ds) := by rw [ey]; exact k6
  have y7 : y.lcdc = u.ppu.lcdc := by rw [ey]; exact k7
  have y8 : (y.lcdc &&& 0x80 == 0) = false → EvLy y ∧ Tm y ∧ M1Near y := fun l => by
    have P := k8 (by rw [← y7]; exact l)
    rw [ey]
    exact ⟨P.evly, P.tm.congr rfl rfl rfl rfl rfl rfl rfl, M1Near.congr (fun _ => P.m1) rfl rfl rfl⟩
  clear hy ey k8
  refine ⟨⟨y1, y2, y3, fun l => (y8 l).1, rf, y4, hi⟩, fun _ => ⟨fun l => (y8 l).2.1, ?_, ?_, ?_, ?_⟩⟩
  · intro l; exact (y8 l).2.2 l
  · intro n hn _
    have al := aligned_at_cc { u.ppu with toCore := y, fifo := Fifo.follow { u.ppu with toCore := y } u.ppu.fifo }
      (Fifo.follow { u.ppu with toCore := y } u.ppu.fifo) rfl n hn
    refine ⟨?_, Or.inr (Or.inl al)⟩
    show y.cc.toNat + (FifoSplit.stepOf _).toNat < 2 ^ 64
    rw [y5, FifoSplit.stepOf_toNat]; split <;> omega
  · intro _ _; show 2 ≤ y.cc.toNat; rw [y5]; exact h2
  · intro _ hd n hn
    have al := aligned_at_cc { u.ppu with toCore := y, fifo := Fifo.follow { u.ppu with toCore := y } u.ppu.fifo }
      (Fifo.follow { u.ppu with toCore := y } u.ppu.fifo) rfl n hn
    have hs : FifoSplit.stepOf { u.ppu with toCore := y, fifo := Fifo.follow { u.ppu with toCore := y } u.ppu.fifo } = 2 := by
      unfold FifoSplit.stepOf; rw [hd]; rfl
    rw [hs] at al; exact al

end Ratboy.Ppu.GoodPpu
