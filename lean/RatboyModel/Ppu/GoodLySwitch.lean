/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.GoodLyOps
import RatboyModel.Ppu.GoodUpd
/-! The grade after a speed switch: switching into double speed leaves the LY event at most
`912 + 8` after the clock (`G 8`). -/

namespace Ratboy.Ppu.GoodLy
open Ratboy.Ppu Ratboy.Ppu.CatchUp Ratboy.Ppu.GoodPpu Ratboy.Quick.Behind Ratboy.Gb

theorem reset_rest (vc : UInt64) : (456 - (vc - vc / 456 * 456)).toNat ≤ 456 := by
  have h1 : (vc / 456 * 456).toNat = vc.toNat / 456 * 456 := by
    rw [UInt64.toNat_mul, UInt64.toNat_div]
    show vc.toNat / 456 * 456 % 2 ^ 64 = _
    have := vc.toNat_lt; exact Nat.mod_eq_of_lt (by omega)
  have h2 : (vc - vc / 456 * 456).toNat = vc.toNat - vc.toNat / 456 * 456 := by
    rw [GoodSpeed.toNat_sub' (a := vc) (b := vc / 456 * 456) (by rw [h1]; have := Nat.div_mul_le_self vc.toNat 456; omega), h1]
  have h3 : (vc - vc / 456 * 456).toNat ≤ 456 := by rw [h2]; omega
  rw [GoodSpeed.toNat_sub' (a := 456) (b := vc - vc / 456 * 456) (by show _ ≤ 456; exact h3)]
  show 456 - _ ≤ 456
  omega

theorem reset_ly (P : Core) (vc : UInt64) (hd : P.ds = true) (hn : P.now.toNat < 2 ^ 60) :
    (Lycnt.reset P vc P.now).ly_time.toNat ≤ P.now.toNat + 912 := by
  unfold Lycnt.reset
  dsimp only
  unfold Render.shl_ds
  simp only [hd, if_true]
  have hr := reset_rest vc
  generalize (456 - (vc - vc / 456 * 456)) = x at hr ⊢
  rw [UInt64.toNat_add, UInt64.toNat_add]
  have : (x.toNat + x.toNat) % 2 ^ 64 = x.toNat + x.toNat := Nat.mod_eq_of_lt (by omega)
  rw [this]
  have : (P.now.toNat + (x.toNat + x.toNat)) % 2 ^ 64 = P.now.toNat + (x.toNat + x.toNat) :=
    Nat.mod_eq_of_lt (by omega)
  rw [this]; omega


theorem speed_change_into (q : Core) (c : UInt64) (hd : q.ds = false) (hn : (Lcd.update q c).now.toNat < 2 ^ 60) :
    (Lcd.speed_change q c).ds = true ∧ (Lcd.speed_change q c).lcdc = q.lcdc ∧
      (Lcd.speed_change q c).ly_time.toNat ≤ (Lcd.update q c).now.toNat + 912 := by
  have hU1 : (Lcd.update q c).ds = false := by rw [Lcd.update_ds]; exact hd
  have hU2 := LinkLcdOk.update_lcdc q c
  unfold Lcd.speed_change
  generalize Lcd.update q c = U at hU1 hU2 hn ⊢
  have hdsu : Lcd.dsu U = 0 := by unfold Lcd.dsu; rw [hU1]; rfl
  dsimp only
  rw [hdsu]
  generalize (if U.lcdc &&& 0x80 != 0 then Lycnt.frame_cycles U U.now else 0) = vc
  have hn1 : (Sprites.reader_update { U with now := U.now - 0 } U.now).now = U.now := by
    rw [GoodKeeps.rp_nw (GoodKeeps.reader_rp _ _)]; show U.now - 0 = U.now; exact UInt64.sub_zero _
  generalize hP : ({ Sprites.reader_update { U with now := U.now - 0 } U.now with
    oam_lu := (Sprites.reader_update { U with now := U.now - 0 } U.now).oam_lu -
      (U.now - (Sprites.reader_update { U with now := U.now - 0 } U.now).now),
    ds := !(Sprites.reader_update { U with now := U.now - 0 } U.now).ds } : Core) = P
  have hPn : P.now = U.now := by rw [← hP]; exact hn1
  have hPd : P.ds = true := by rw [← hP]; show (!(Sprites.reader_update _ _).ds) = true; simp [hU1]
  have hPl : P.lcdc = U.lcdc := by rw [← hP]; show (Sprites.reader_update _ _).lcdc = _; simp
  rw [hn1, ← hPn]
  have hR := reset_ly P vc hPd (by rw [hPn]; exact hn)
  have r1 : (Lycnt.reset P vc P.now).ds = true := by simp [hPd]
  have r2 : (Lycnt.reset P vc P.now).lcdc = q.lcdc := by simp [hPl, hU2]
  rw [← hPn] at hn
  split
  · refine ⟨(Lcd.schedule_all_ds _ _ _).trans r1, (Lcd.schedule_all_lcdc _ _ _).trans r2, ?_⟩
    rw [Lcd.schedule_all_ly_time]; exact hR
  · exact ⟨r1, r2, hR⟩


theorem speed_change_ds (q : Core) (c : UInt64) : (Lcd.speed_change q c).ds = !q.ds := by
  have hU1 : (Lcd.update q c).ds = q.ds := Lcd.update_ds q c
  unfold Lcd.speed_change
  generalize Lcd.update q c = U at hU1 ⊢
  dsimp only
  have k : ∀ X : Core, X.ds = q.ds → (!X.ds) = !q.ds := fun X h => by rw [h]
  generalize (if U.lcdc &&& 0x80 != 0 then Lycnt.frame_cycles U U.now else 0) = vc
  split
  · refine (Lcd.schedule_all_ds _ _ _).trans ((Lycnt.reset_ds _ _ _).trans ?_)
    exact k _ ((Sprites.reader_update_ds _ _).trans hU1)
  · refine (Lycnt.reset_ds _ _ _).trans ?_
    exact k _ ((Sprites.reader_update_ds _ _).trans hU1)

theorem speed_change_lcdc (q : Core) (c : UInt64) : (Lcd.speed_change q c).lcdc = q.lcdc := by
  have hU1 : (Lcd.update q c).lcdc = q.lcdc := LinkLcdOk.update_lcdc q c
  unfold Lcd.speed_change
  generalize Lcd.update q c = U at hU1 ⊢
  dsimp only
  generalize (if U.lcdc &&& 0x80 != 0 then Lycnt.frame_cycles U U.now else 0) = vc
  split
  · exact (Lcd.schedule_all_lcdc _ _ _).trans ((Lycnt.reset_lcdc _ _ _).trans
      ((Sprites.reader_update_lcdc _ _).trans hU1))
  · exact (Lycnt.reset_lcdc _ _ _).trans ((Sprites.reader_update_lcdc _ _).trans hU1)

/-- **The speed switch leaves grade 8.** -/
theorem G_switch (u : Unit) (on : Bool) (g : Good u) (room : u.ppu.cc.toNat + 8 < ROOM) :
    G 8 (DmaPpu.set_double_speed u on) := by
  have hR : ROOM = 2 ^ 60 := rfl
  obtain ⟨U, C⟩ := g
  have Cc := C (by omega)
  intro hd hl
  show (Ppu.set_double_speed u.ppu on).ly_time.toNat ≤ (Ppu.set_double_speed u.ppu on).cc.toNat + 912 + 8
  change (Ppu.set_double_speed u.ppu on).ds = true at hd
  change ((Ppu.set_double_speed u.ppu on).lcdc &&& 0x80 == 0) = false at hl
  unfold Ppu.set_double_speed at hd hl ⊢
  by_cases hon : (on == u.ppu.ds) = true
  · rw [if_pos hon] at hd hl ⊢
    have T := Cc.tm hl
    have hs := T.soon
    have : CatchUp.stepN u.ppu.toCore = 2 := by unfold CatchUp.stepN; show (if u.ppu.ds then 2 else 1) = 2; rw [hd]; rfl
    rw [this] at hs; omega
  · rw [if_neg hon] at hd hl ⊢
    dsimp only at hd hl ⊢
    change (Ppu.refresh_ev_next (Lcd.speed_change u.ppu.toCore _)).ds = true at hd
    change ((Ppu.refresh_ev_next (Lcd.speed_change u.ppu.toCore _)).lcdc &&& 0x80 == 0) = false at hl
    show (Ppu.refresh_ev_next (Lcd.speed_change u.ppu.toCore _)).ly_time.toNat ≤
      (Ppu.refresh_ev_next (Lcd.speed_change u.ppu.toCore _)).cc.toNat + 912 + 8
    rw [refresh_ev_next_ds, speed_change_ds] at hd
    have hd0 : u.ppu.ds = false := by simpa using hd
    rw [refresh_ev_next_ly_time, refresh_ev_next_cc, Lcd.speed_change_cc]
    rw [refresh_ev_next_lcdc] at hl
    simp only [hd0, Bool.false_eq_true, if_false] at hl ⊢
    have hc8 : (u.ppu.cc + 8).toNat = u.ppu.cc.toNat + 8 := by
      rw [UInt64.toNat_add]; show (_ + 8) % _ = _; omega
    have hlc : (Lcd.speed_change u.ppu.toCore (u.ppu.cc + 8)).lcdc = u.ppu.lcdc :=
      speed_change_lcdc _ _
    have hl0 : (u.ppu.lcdc &&& 0x80 == 0) = false := by rw [hlc] at hl; exact hl
    have P : GoodDot.Pre u.ppu.toCore := ⟨hl0, U.r717, U.bnd, U.ly, U.evly hl0, Cc.tm hl0, Cc.m1 hl0⟩
    have F := GoodDot.far_update P (u.ppu.cc + 8) (by omega) (fun h => by rw [hd0] at h; cases h)
      (by omega) (by omega)
    have I := speed_change_into u.ppu.toCore (u.ppu.cc + 8) hd0 (by have := F.1; omega)
    have := F.1
    omega

end Ratboy.Ppu.GoodLy
