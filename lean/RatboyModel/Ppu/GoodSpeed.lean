/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.GoodSync
import RatboyModel.Ppu.LinkLcdOk
import RatboyModel.Ppu.GoodLink
import RatboyModel.Ppu.LoopEnds
/-! The frame position at a speed switch (`set_double_speed`): after the catch-up to the switch
time, `speed_vc` (the video cycle `Lycnt.reset` restarts from) is inside the frame. -/

namespace Ratboy.Ppu.GoodSpeed
open Ratboy.Ppu Ratboy.Ppu.CatchUp Ratboy.Ppu.GoodDot

/-- The event loop to `c` never puts the LY event more than a line after `c`, unless it already was. -/
theorem loop_soon (c : UInt64) (M : Nat) (hc : c.toNat < 2 ^ 60) :
    ∀ (f : Nat) (q : Core), q.ev_ly = q.ly_time → c.toNat + 456 * stepN q ≤ M → q.ly_time.toNat ≤ M →
      (Lcd.update_loop f q c).ly_time.toNat ≤ M ∧
        (Lcd.update_loop f q c).ev_ly = (Lcd.update_loop f q c).ly_time ∧ (Lcd.update_loop f q c).ds = q.ds := by
  intro f
  induction f with
  | zero => intro q h1 _ h3; exact ⟨h3, h1, by first | trivial | rfl⟩
  | succ f ih =>
    intro q h1 h2 h3
    by_cases hf : q.ev_ly ≤ (Lcd.next_mem_event q).1
    · by_cases hct : c < q.ev_ly
      · rw [Lcd.update_loop]; simp only [if_pos hf, if_pos hct]; exact ⟨h3, h1, by first | trivial | rfl⟩
      · rw [Lcd.update_loop]; simp only [if_pos hf, if_neg hct]
        have hc' : q.ev_ly.toNat ≤ c.toNat := by
          have := mt UInt64.lt_iff_toNat_lt.mpr hct; omega
        obtain ⟨_, e2, _, _, e5, _, _, _⟩ := kept_fields (Render.update_kept q q.ev_ly)
        generalize Render.update q q.ev_ly = R at e2 e5
        have hs : stepN R = stepN q := by unfold stepN; rw [e5]
        have hlt : (Lycnt.ly_event R).ly_time.toNat = R.ly_time.toNat + 456 * stepN R := by
          show (R.ly_time + Lycnt.line_time { R with ly := _ }).toNat = _
          rw [UInt64.toNat_add]
          have : (Lycnt.line_time { R with ly := (if (R.ly + 1).toUInt64 == LINES_PER_FRAME then 0 else R.ly + 1) }).toNat =
              456 * stepN R := by
            unfold Lycnt.line_time stepN; cases R.ds <;> rfl
          have hsc := stepN_cases q
          rw [this, e2, ← h1, hs]; omega
        have K := ih { Lycnt.ly_event R with ev_ly := (Lycnt.ly_event R).ly_time } rfl
          (by show c.toNat + 456 * stepN (Lycnt.ly_event R) ≤ M; exact hs ▸ h2)
          (by show (Lycnt.ly_event R).ly_time.toNat ≤ M; rw [hlt, e2, ← h1, hs]; omega)
        exact ⟨K.1, K.2.1, K.2.2.trans e5⟩
    · by_cases hct : c < (Lcd.next_mem_event q).1
      · rw [Lcd.update_loop]; simp only [if_neg hf, if_pos hct]; exact ⟨h3, h1, by first | trivial | rfl⟩
      · rw [Lcd.update_loop]; simp only [if_neg hf, if_neg hct]
        have hc' : (Lcd.next_mem_event q).1.toNat ≤ c.toNat := by
          have := mt UInt64.lt_iff_toNat_lt.mpr hct; omega
        rcases next_mem_event_val q with ⟨a, _⟩ | ⟨_, b⟩
        · exfalso; rw [a] at hc'
          have : DISABLED.toNat = 2 ^ 64 - 1 := rfl
          omega
        · obtain ⟨_, e2, e3, _, e5, _, _, _⟩ := kept_fields (Render.update_kept q (Lcd.next_mem_event q).1)
          generalize Render.update q (Lcd.next_mem_event q).1 = R at e2 e3 e5
          have k := mem_event_ctl R (Lcd.next_mem_event q).2 (Lcd.next_mem_event q).1 b
          have f2 : (Lcd.mem_event R (Lcd.next_mem_event q).2 (Lcd.next_mem_event q).1).ly_time = R.ly_time :=
            congrArg Ctl.ly_time k
          have f3 : (Lcd.mem_event R (Lcd.next_mem_event q).2 (Lcd.next_mem_event q).1).ev_ly = R.ev_ly :=
            congrArg Ctl.ev_ly k
          have f5 : (Lcd.mem_event R (Lcd.next_mem_event q).2 (Lcd.next_mem_event q).1).ds = R.ds :=
            congrArg Ctl.ds k
          have hs : stepN (Lcd.mem_event R (Lcd.next_mem_event q).2 (Lcd.next_mem_event q).1) = stepN q := by
            unfold stepN; rw [f5, e5]
          have K := ih _ (by rw [f2, f3, e2, e3]; exact h1) (by rw [hs]; exact h2) (by rw [f2, e2]; exact h3)
          exact ⟨K.1, K.2.1, K.2.2.trans (f5.trans e5)⟩


/-- `LI` from `Tm` for a catch-up to `c`, at most 8 after the clock. -/
theorem li_of_tm (p : Core) (hr : p.r717_pixels = false) (hb : RunBounds.Bnd p) (hly : p.ly.toNat < 154)
    (hevly : EvLy p) (T : Tm p) (c : UInt64) (B : Nat) (hc1 : p.cc.toNat ≤ c.toNat) (hc2 : c.toNat ≤ p.cc.toNat + 8)
    (hB1 : c.toNat + 456 * stepN p ≤ B) (hB2 : p.cc.toNat + 456 * stepN p + 8 ≤ B) (hB3 : B ≤ c.toNat + 920)
    (room : c.toNat < 2 ^ 60) : LI c B p := by
  have hl := T.lo
  have hss := stepN_cases p
  refine ⟨hr, hb, hly, hevly, T.neg, ?_, ?_, ?_, Nat.le_of_lt T.nowly, ?_, T.big, T.par,
    fun i hi => T.evs i hi, room, T.lyc, hB1, hB3, T.sz, T.lyev,
    fun hd => Or.inl (by
      have h1 : stepN p = 1 := by unfold stepN; rw [hd]; rfl
      have := T.soon1 hd; rw [h1] at hB2; omega), ⟨by omega, T.cyc⟩, T.cpar⟩
  · generalize (p.cycles.toInt) = y at hl ⊢
    rcases hss with e | e <;> rw [e] at hl hB2 ⊢ <;> omega
  · have := T.lag; omega
  · have := T.lead; omega
  · have := T.soon; omega

theorem toNat_sub' {a b : UInt64} (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat :=
  UInt64.toNat_sub_of_le a b (UInt64.le_iff_toNat_le.mpr h)

/-- The frame cycle at the renderer clock is inside the frame when the LY event is at most a line
ahead. -/
theorem fc_lt (q : Core) (hly : q.ly.toNat < 154) (h1 : q.now.toNat < q.ly_time.toNat)
    (h2 : q.ly_time.toNat ≤ q.now.toNat + 456 * stepN q)
    (hp : q.ds = true → q.now.toNat % 2 = q.ly_time.toNat % 2) :
    (Lycnt.frame_cycles q q.now).toNat < 70224 := by
  unfold Lycnt.frame_cycles Lycnt.line_cycles
  dsimp only
  have hd := toNat_sub' (Nat.le_of_lt h1)
  generalize q.ly_time - q.now = d at hd
  have hD : (if q.ds then d >>> 1 else d).toNat ≤ 456 ∧ 0 < (if q.ds then d >>> 1 else d).toNat := by
    unfold stepN at h2
    cases hq : q.ds
    · simp only [hq, Bool.false_eq_true, if_false] at h2 ⊢; constructor <;> omega
    · have hp' := hp hq
      simp only [hq, if_true] at h2 ⊢
      rw [UInt64.toNat_shiftRight, hd]
      show (q.ly_time.toNat - q.now.toNat) >>> (1 % 64) ≤ 456 ∧ 0 < (q.ly_time.toNat - q.now.toNat) >>> (1 % 64)
      rw [Nat.shiftRight_eq_div_pow, show (1 : Nat) % 64 = 1 from rfl, Nat.pow_one]; constructor <;> omega
  generalize (if q.ds then d >>> 1 else d) = e at hD
  have h3 : ((456 : UInt64) - e).toNat = 456 - e.toNat := toNat_sub' (by show e.toNat ≤ 456; omega)
  have h4 : ((456 - e).toUInt32.toUInt64).toNat = 456 - e.toNat := by
    rw [UInt32.toNat_toUInt64, UInt64.toNat_toUInt32, h3]; omega
  rw [UInt64.toNat_add, UInt64.toNat_mul, h4, UInt8.toNat_toUInt64]
  show (q.ly.toNat * 456 % 2 ^ 64 + (456 - e.toNat)) % 2 ^ 64 < 70224
  have ha : q.ly.toNat * 456 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt ha]
  have hb : q.ly.toNat * 456 + (456 - e.toNat) < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hb]
  omega


/-- The catch-up target of a speed switch (`set_double_speed`'s `at_`). -/
def speedAt (p : Core) : UInt64 := if p.ds then p.cc else p.cc + 8

/-- The bound on the LY event through that catch-up. -/
def speedB (p : Core) : Nat := p.cc.toNat + 456 * stepN p + 8

theorem speedAt_toNat (p : Core) (h : p.cc.toNat + 8 < 2 ^ 64) :
    (speedAt p).toNat = p.cc.toNat + (if p.ds then 0 else 8) := by
  unfold speedAt; cases p.ds
  · simp only [Bool.false_eq_true, if_false]; rw [UInt64.toNat_add]; show (_ + 8) % _ = _; omega
  · simp only [if_true]; omega

theorem bne_of_beq {x : UInt8} (h : (x &&& 0x80 == 0) = true) : (x &&& 0x80 != 0) = false := by
  simp only [bne, h, Bool.not_true]

theorem bne_of_beq' {x : UInt8} (h : (x &&& 0x80 == 0) = false) : (x &&& 0x80 != 0) = true := by
  simp only [bne, h, Bool.not_false]

/-- **The frame position at a speed switch.** After the catch-up to `speedAt`, the video cycle
`speed_change` restarts the LY counter from is inside the frame. At double speed the LY event must
be at most a line after the clock (it can be 2 more right after a `sync_ahead`). -/
theorem speed_vc_lt (p : Core) (hr : p.r717_pixels = false) (hb : RunBounds.Bnd p) (hly : p.ly.toNat < 154)
    (hevly : (p.lcdc &&& 0x80 == 0) = false → EvLy p) (T : (p.lcdc &&& 0x80 == 0) = false → Tm p)
    (room : p.cc.toNat + 8 < 2 ^ 60) (h2 : 2 ≤ p.cc.toNat)
    (hds : p.ds = true → (p.lcdc &&& 0x80 == 0) = false → p.ly_time.toNat ≤ p.cc.toNat + 912) :
    (LinkLcdRegs.speed_vc (Lcd.update p (speedAt p))).toNat < 70224 := by
  cases hl : (p.lcdc &&& 0x80 == 0)
  · have Tp := T hl
    have E := hevly hl
    have hc := speedAt_toNat p (by omega)
    have hss := stepN_cases p
    have hsd : stepN p = if p.ds then 2 else 1 := rfl
    have hif : (if p.ds then 0 else 8 : Nat) ≤ 8 := by split <;> omega
    have hst : stepN p ≤ 2 := by rcases hss with e | e <;> omega
    have L0 : LI (speedAt p) (speedB p) p := by
      apply li_of_tm p hr hb hly E Tp
      all_goals (try unfold speedB)
      all_goals cases hd : p.ds <;> simp only [hd, Bool.false_eq_true, if_false, if_true] at hc hsd ⊢ <;> omega
    have hen := LoopEnds.loop_ends p L0
    have L := loop_inv _ _ (GoodPpu.memStep_of _ _ (LoopEnds.evs_step _ _)) 10000 p L0
    have hTs := Tp.soon
    have S := loop_soon (speedAt p) ((speedAt p).toNat + 456 * stepN p) (by omega) 10000 p E
      (Nat.le_refl _) (by
        cases hd : p.ds <;> simp only [hd, Bool.false_eq_true, if_false, if_true] at hc hsd
        · omega
        · have := hds hd hl; omega)
    have hlc := LinkLcdOk.loop_lcdc (speedAt p) 10000 p
    generalize hq : Lcd.update_loop 10000 p (speedAt p) = q at L S hlc hen
    have EB := evmin_bounds q
    have hly' : (speedAt p).toNat < q.ly_time.toNat := by rw [← L.evly]; omega
    have hev : ∀ i < NUM_EVENTS, (speedAt p).toNat < (q.evAt i).toNat := fun i hi => by
      have := EB.2 i hi; omega
    have hqs : stepN q = stepN p := by unfold stepN; rw [S.2.2]
    have hds2 : q.ds = true → 2 ≤ (speedAt p).toNat := fun _ => by
      cases hd : p.ds <;> simp only [hd, Bool.false_eq_true, if_false, if_true] at hc <;> omega
    obtain ⟨hk, f1, f2, _, _, _, f6⟩ := li_final L hds2 hly' hev
    obtain ⟨e1, e2, _, _, e5, _, _, e8⟩ := kept_fields hk
    have hup : Lcd.update p (speedAt p) = Render.update q (speedAt p) := by
      unfold Lcd.update; rw [if_neg (by rw [hl]; exact Bool.false_ne_true), hq]
    rw [hup]
    unfold LinkLcdRegs.speed_vc
    rw [if_pos (by rw [e8, hlc]; exact bne_of_beq' hl)]
    have hrs : stepN (Render.update q (speedAt p)) = stepN p := by unfold stepN; rw [e5, S.2.2]
    have hsoon := S.1
    apply fc_lt
    · rw [e1]; exact L.ly
    · rw [e2]; omega
    · rw [e2, hrs]
      rw [hqs] at f2
      cases hd : p.ds <;> simp only [hd, Bool.false_eq_true, if_false, if_true] at hsd
      · omega
      · have hp := f6 (by rw [S.2.2]; exact hd)
        omega
    · intro hd; rw [e2]; exact f6 (by rw [← e5]; exact hd)
  · have hup : Lcd.update p (speedAt p) = p := by unfold Lcd.update; rw [if_pos hl]
    rw [hup]
    unfold LinkLcdRegs.speed_vc
    rw [if_neg (by rw [bne_of_beq hl]; exact Bool.false_ne_true)]
    decide


open Ratboy.Ppu.GoodPpu Ratboy.Quick.Behind Ratboy.Ppu.PortLink RatboyModel.Spec in
/-- `speed_vc_lt` from `Good`. -/
theorem good_speed_vc (u : Unit) (g : Good u) (room : u.ppu.cc.toNat + 8 < ROOM) (h2 : 2 ≤ u.ppu.cc.toNat)
    (hds : u.ppu.ds = true → (u.ppu.lcdc &&& 0x80 == 0) = false → u.ppu.ly_time.toNat ≤ u.ppu.cc.toNat + 912) :
    (LinkLcdRegs.speed_vc (Lcd.update u.ppu.toCore (if u.ppu.ds then u.ppu.cc else u.ppu.cc + 8))).toNat < 70224 := by
  have hR : ROOM = 2 ^ 60 := rfl
  obtain ⟨U, C⟩ := g
  have Cc := C (by omega)
  exact speed_vc_lt u.ppu.toCore U.r717 U.bnd U.ly U.evly Cc.tm (by omega) h2 hds

open Ratboy.Ppu.GoodPpu Ratboy.Quick.Behind Ratboy.Ppu.PortLink RatboyModel.Spec in
/-- **`set_double_speed`'s link from `Good`**: `LinkLcdOk.set_double_speed_ok` without its frame
position hypothesis. -/
theorem set_double_speed_good (u : Unit) (on : Bool) (g : Good u) (room : u.ppu.cc.toNat + 8 < ROOM)
    (h2 : 2 ≤ u.ppu.cc.toNat)
    (hds : u.ppu.ds = true → (u.ppu.lcdc &&& 0x80 == 0) = false → u.ppu.ly_time.toNat ≤ u.ppu.cc.toNat + 912) :
    absCore (Ratboy.Ppu.Ppu.set_double_speed u.ppu on).toCore =
      PpuPortLcd.set_double_speed (absCore u.ppu.toCore) on ∧
    absFifo (Ratboy.Ppu.Ppu.set_double_speed u.ppu on).fifo =
      PpuPortLcd.set_double_speed_fifo (absCore u.ppu.toCore) on (absFifo u.ppu.fifo) ∧
    (Ratboy.Ppu.Ppu.set_double_speed u.ppu on).render = u.ppu.render :=
  LinkLcdOk.set_double_speed_ok u.ppu on (good_lcdOk u g (by have : ROOM = 2 ^ 60 := rfl; omega))
    (fun _ => good_speed_vc u g room h2 hds)

end Ratboy.Ppu.GoodSpeed
