/-
The LCD operations of lcd.rt: the model (`Ppu/Lcd.lean`) computes the functions of
`Spec/PpuLcd.lean`. The pixel engine's `update` is linked under bounds (`update_link_bnd`), so
each theorem here takes, as hypotheses, the links of the runs it makes (`UpL`, `CatchL`).
`catch_up_link` reduces a `CatchL` to the `UpL` of the runs of the event loop.
SPDX-License-Identifier: GPL-2.0-only.
-/
import RatboyModel.LinkLemmas
import RatboyModel.Ppu.LinkLcd
import RatboyModel.Ppu.LinkLcdEvents
import RatboyModel.Spec.PpuRenderRun
import RatboyModel.Ppu.LcdTheorems
import RatboyModel.Ppu.BulkKeeps

namespace Ratboy.Ppu.LinkLcdOps

open Ratboy.Ppu Ratboy.Ppu.PortLink Ratboy.Ppu.Lcd
open RatboyModel.Spec
open RatboyModel.Prelude

open Ratboy.Ppu.LinkCore (w64_add)

/-- The run of the pixel engine to `t` from `p` is the specification's. -/
def UpL (p : Core) (t : UInt64) : Prop :=
  absCore (Render.update p t) = PpuRenderRun.update (absCore p) t.toNat

/-- The catch-up of the LCD to `cc` from `p` is the specification's. -/
def CatchL (p : Core) (cc : UInt64) : Prop :=
  absCore (Lcd.update p cc) = PpuLcd.catch_up (absCore p) cc.toNat

theorem lcd_off_link (p : Core) : PpuLcd.lcd_off (absCore p) = (p.lcdc &&& 0x80 == 0) := by
  show Nat.beq (Nat.land p.lcdc.toNat 128) 0 = _
  rw [Ratboy.beq8, UInt8.toNat_and]; rfl

theorem catchL_off (p : Core) (cc : UInt64) (h : (p.lcdc &&& 0x80 == 0) = true) : CatchL p cc := by
  have o : PpuLcd.lcd_off (absCore p) = true := by rw [lcd_off_link]; exact h
  unfold CatchL Lcd.update PpuLcd.catch_up
  try dsimp only
  rw [o, if_pos h]

/-! ## The event loop -/

/-- One turn of the loop after the run to `t`. -/
def step (q : Core) (idx : Nat) (first : Bool) (t : UInt64) : Core :=
  if first then { Lycnt.ly_event q with ev_ly := (Lycnt.ly_event q).ly_time }
  else mem_event q idx t

/-- The time of the next event of the loop, and whether it is the LY counter's. -/
def ly_first (p : Core) : Bool := decide (p.ev_ly ≤ (next_mem_event p).1)

def next_time (p : Core) : UInt64 := if ly_first p then p.ev_ly else (next_mem_event p).1

theorem update_loop_succ (n : Nat) (p : Core) (cc : UInt64) :
    update_loop (n + 1) p cc =
      if cc < next_time p then p
      else update_loop n (step (Render.update p (next_time p)) (next_mem_event p).2 (ly_first p)
        (next_time p)) cc := by
  unfold next_time ly_first step
  by_cases h : p.ev_ly ≤ (next_mem_event p).1
  · simp only [update_loop, h, decide_true, if_true]
  · simp only [update_loop, h, decide_false, Bool.false_eq_true, if_false]

/-- Every run the loop makes is the specification's. -/
def LoopL : Nat → Core → UInt64 → Prop
  | 0, _, _ => True
  | n + 1, p, cc =>
    ¬ cc < next_time p →
      UpL p (next_time p) ∧
      LoopL n (step (Render.update p (next_time p)) (next_mem_event p).2 (ly_first p)
        (next_time p)) cc

theorem update_ly (p : Core) (t : UInt64) : (Render.update p t).ly = p.ly :=
  congrArg LcdView.ly (congrArg Kept.view (Ratboy.Ppu.Render.update_kept p t))

theorem ly_turn_link (q : Core) :
    absCore { Lycnt.ly_event q with ev_ly := (Lycnt.ly_event q).ly_time } =
      PpuLcd.ly_turn (absCore q) := by
  unfold PpuLcd.ly_turn
  try dsimp only
  try dsimp only
  rw [← Ratboy.Ppu.LinkCore.ly_event_link]; rfl

theorem ly_event_le (q : Core) (h : q.ly.toNat ≤ 153) : (Lycnt.ly_event q).ly.toNat ≤ 153 := by
  rw [Ratboy.Ppu.LcdTheorems.ly_event_ly]
  split
  · decide
  · rename_i c
    have : q.ly.toNat ≠ 153 := fun e => c (UInt8.toNat_inj.mp e)
    rw [UInt8.toNat_add]
    have : (1 : UInt8).toNat = 1 := rfl
    omega

theorem step_le (q : Core) (idx : Nat) (f : Bool) (t : UInt64) (h : q.ly.toNat ≤ 153) :
    (step q idx f t).ly.toNat ≤ 153 := by
  unfold step
  cases f
  · simp only [Bool.false_eq_true, if_false]
    rw [Ratboy.Ppu.bk_mem_ly]; exact h
  · exact ly_event_le q h

theorem loop_link (cc : UInt64) : ∀ (n : Nat) (p : Core), p.ly.toNat ≤ 153 → LoopL n p cc →
    absCore (update_loop n p cc) = PpuLcd.update_loop n (absCore p) cc.toNat
  | 0, _, _, _ => rfl
  | n + 1, p, hl, h => by
    have e := Ratboy.Ppu.LinkLcd.next_mem_event_link p
    have e1 : (PpuLcd.next_mem_event (absCore p)).1 = (next_mem_event p).1.toNat := by
      rw [← e]
    have e2 : (PpuLcd.next_mem_event (absCore p)).2 = (next_mem_event p).2 := by
      rw [← e]
    have f : Nat.ble (absCore p).ev_ly (next_mem_event p).1.toNat = ly_first p := by
      rw [Ratboy.ble_dec]
      exact decide_eq_decide.mpr UInt64.le_iff_toNat_le.symm
    have tm : (match ly_first p with
        | true => (absCore p).ev_ly
        | false => (next_mem_event p).1.toNat) = (next_time p).toNat := by
      unfold next_time; cases ly_first p <;> rfl
    have s : PpuLcd.update_loop (n + 1) (absCore p) cc.toNat =
        (match Nat.blt cc.toNat (next_time p).toNat with
        | true => absCore p
        | false => PpuLcd.update_loop n (PpuLcd.update_step (absCore p) (next_mem_event p).2
            (ly_first p) (next_time p).toNat) cc.toNat) := by
      simp only [PpuLcd.update_loop]
      rw [e1, e2, f]
      unfold next_time
      cases ly_first p <;> rfl
    rw [update_loop_succ, s, Ratboy.blt_dec]
    by_cases c : cc < next_time p
    · rw [if_pos c, decide_eq_true (UInt64.lt_iff_toNat_lt.mp c)]
    · rw [if_neg c, decide_eq_false (fun d => c (UInt64.lt_iff_toNat_lt.mpr d))]
      obtain ⟨u, r⟩ := h c
      have hq : (Render.update p (next_time p)).ly.toNat ≤ 153 := by rw [update_ly]; exact hl
      have st : absCore (step (Render.update p (next_time p)) (next_mem_event p).2 (ly_first p)
            (next_time p)) =
          PpuLcd.update_step (absCore p) (next_mem_event p).2 (ly_first p) (next_time p).toNat := by
        unfold step PpuLcd.update_step
        try dsimp only
        try dsimp only
        rw [← u]
        cases ly_first p
        · exact Ratboy.Ppu.LinkLcdEvents.mem_event_link _ _ _ hq
        · exact ly_turn_link _
      try dsimp only
      rw [← st]
      exact loop_link cc n _ (step_le _ _ _ _ hq) r

theorem loop_le (cc : UInt64) : ∀ (n : Nat) (p : Core), p.ly.toNat ≤ 153 →
    (update_loop n p cc).ly.toNat ≤ 153
  | 0, _, h => h
  | n + 1, p, h => by
    rw [update_loop_succ]
    split
    · exact h
    · refine loop_le cc n _ (step_le _ _ _ _ ?_)
      rw [update_ly]; exact h

theorem catch_ly (p : Core) (cc : UInt64) (h : p.ly.toNat ≤ 153) :
    (Lcd.update p cc).ly.toNat ≤ 153 := by
  unfold Lcd.update
  split
  · exact h
  · rw [update_ly]; exact loop_le cc _ p h

/-- `LCD::update`. -/
theorem catch_up_link (p : Core) (cc : UInt64) (hl : p.ly.toNat ≤ 153)
    (loop : LoopL 10000 p cc) (last : UpL (update_loop 10000 p cc) cc) : CatchL p cc := by
  by_cases o : (p.lcdc &&& 0x80 == 0) = true
  · exact catchL_off p cc o
  · have o' : PpuLcd.lcd_off (absCore p) = false := by
      rw [lcd_off_link]; exact Bool.eq_false_iff.mpr o
    unfold CatchL Lcd.update PpuLcd.catch_up
    try dsimp only
    rw [o', if_neg o]
    try dsimp only
    rw [← loop_link cc _ p hl loop]
    exact last

/-! ## Adding small offsets -/

theorem dsu_nat (p : Core) : (dsu p).toNat = PpuLcd.dsu (absCore p) :=
  Ratboy.Ppu.LinkLcd.dsu_link p

theorem cgbu_nat (p : Core) : (cgbu p).toNat = PpuLcd.cgbu (absCore p) :=
  Ratboy.Ppu.LinkLcd.cgbu_link p

theorem w64_w64_add (a b c : Nat) :
    PpuLycnt.w64 (PpuLycnt.w64 (a + b) + c) = PpuLycnt.w64 (a + b + c) := by
  simp only [PpuLycnt.w64]; omega

/-! ## Mode 0 -/

theorem catch_link_ly (p : Core) (cc : UInt64) (h : p.ly.toNat ≤ 153) (u : CatchL p cc) :
    absCore (Lcd.update p cc) = PpuLcd.catch_up (absCore p) cc.toNat ∧
    (Lcd.update p cc).ly.toNat ≤ 153 := ⟨u, catch_ly p cc h⟩

/-- `m0_time_of_current_line`. -/
theorem m0_time_link (p : Core) (cc : UInt64) (hl : p.ly.toNat ≤ 153)
    (u : p.next_m0_time ≤ cc → CatchL p cc) :
    (absCore (m0_time_of_current_line p cc).1, (m0_time_of_current_line p cc).2.toNat) =
      PpuLcd.m0_time (absCore p) cc.toNat := by
  have r : absCore (m0_time_of_current_line p cc).1 = PpuLcd.m0_refresh (absCore p) cc.toNat := by
    have c : Nat.ble (absCore p).next_m0_time cc.toNat = decide (p.next_m0_time ≤ cc) := by
      rw [Ratboy.ble_dec]; exact decide_eq_decide.mpr UInt64.le_iff_toNat_le.symm
    unfold m0_time_of_current_line PpuLcd.m0_refresh
    try dsimp only
    rw [c]
    try dsimp only
    by_cases h : p.next_m0_time ≤ cc
    · have h' : cc ≥ p.next_m0_time := h
      rw [decide_eq_true h, if_pos h']
      try dsimp only
      rw [← u h]
      exact Ratboy.Ppu.LinkLcdEvents.predict_m0_link _ (catch_ly p cc hl)
    · have h' : ¬ cc ≥ p.next_m0_time := h
      rw [decide_eq_false h, if_neg h']
  have v : ∀ q : Core, (if q.next_m0_time < q.ly_time then q.next_m0_time
      else q.last_m0_time).toNat = PpuLcd.m0_result (absCore q) := by
    intro q
    have c : Nat.blt (absCore q).next_m0_time (absCore q).ly_time =
        decide (q.next_m0_time < q.ly_time) := by
      rw [Ratboy.blt_dec]; exact decide_eq_decide.mpr UInt64.lt_iff_toNat_lt.symm
    unfold PpuLcd.m0_result
    try dsimp only
    rw [c]
    by_cases h : q.next_m0_time < q.ly_time
    · rw [if_pos h, decide_eq_true h]; rfl
    · rw [if_neg h, decide_eq_false h]; rfl
  unfold PpuLcd.m0_time
  try dsimp only
  try dsimp only
  rw [← r]
  exact Prod.ext rfl (v _)

theorem m0_ly (p : Core) (cc : UInt64) (h : p.ly.toNat ≤ 153) :
    (m0_time_of_current_line p cc).1.ly.toNat ≤ 153 := by
  unfold m0_time_of_current_line
  try dsimp only
  split
  · show (Predict.predicted_next_xpos_time (Lcd.update p cc) 167).1.ly.toNat ≤ 153
    rw [Ratboy.Ppu.LinkLcdEvents.predict_ly]; exact catch_ly p cc h
  · exact h

/-! ## HDMA -/

/-- `is_hdma_period`. -/
theorem is_hdma_period_link (p : Core) (cc : UInt64) (hl : p.ly.toNat ≤ 153)
    (u : CatchL p cc) (u' : (Lcd.update p cc).next_m0_time ≤ cc → CatchL (Lcd.update p cc) cc) :
    (absCore (is_hdma_period p cc).1, (is_hdma_period p cc).2) =
      PpuLcd.is_hdma_period (absCore p) cc.toNat := by
  unfold is_hdma_period PpuLcd.is_hdma_period
  try dsimp only
  rw [lcd_off_link]
  cases o : p.lcdc &&& 0x80 == 0
  · simp only [Bool.false_eq_true, if_false]
    have m := m0_time_link (Lcd.update p cc) cc (catch_ly p cc hl) u'
    rw [← u, ← m]
    unfold PpuLcd.hdma_at
    try dsimp only
    try dsimp only
    rw [Ratboy.Ppu.LinkLcd.hdma_period_link]
  · rfl

theorem add4 (cc : UInt64) : (cc + 4).toNat = PpuLycnt.w64 (cc.toNat + 4) := w64_add cc 4

/-- `enable_hdma`. -/
theorem enable_hdma_link (p : Core) (hl : p.ly.toNat ≤ 153) (u : CatchL p p.cc)
    (u' : (Lcd.update p p.cc).next_m0_time ≤ p.cc → CatchL (Lcd.update p p.cc) p.cc) :
    absCore (Lcd.enable_hdma p) = PpuLcd.enable_hdma (absCore p) := by
  have ec : (absCore p).cc = p.cc.toNat := rfl
  unfold Lcd.enable_hdma PpuLcd.enable_hdma
  try dsimp only
  rw [lcd_off_link, ec]
  try dsimp only
  cases o : p.lcdc &&& 0x80 == 0
  · simp only [Bool.false_eq_true, if_false]
    have m := m0_time_link (Lcd.update p p.cc) p.cc (catch_ly p p.cc hl) u'
    rw [← u, ← m]
    unfold PpuLcd.enable_hdma_on
    try dsimp only
    try dsimp only
    rw [← add4, ← Ratboy.Ppu.LinkLcd.hdma_period_link]
    generalize m0_time_of_current_line (Lcd.update p p.cc) p.cc = r
    cases hdma_period r.1 r.2 (p.cc + 4)
    · simp only [Bool.false_eq_true, if_false]
      exact Ratboy.Ppu.LinkLcdEvents.set_ev_link _ _ _
    · simp only [if_true]
      rw [Ratboy.Ppu.LinkLcdEvents.set_ev_link, Ratboy.Ppu.LinkLcd.flag_hdma_video_link]
      have n : (Lcd.flag_hdma_video r.1).next_m0_time.toNat =
          (PpuLcd.flag_hdma_video (absCore r.1)).next_m0_time := by
        rw [← Ratboy.Ppu.LinkLcd.flag_hdma_video_link]; rfl
      rw [n]; rfl
  · rfl

/-! ## Blocking -/

theorem inactive_link (p : Core) (cc : UInt64) :
    inactive p cc = PpuLcd.inactive (absCore p) cc.toNat :=
  Ratboy.Ppu.LinkSprites.inactive_after_enable_link p cc

theorem from_m0_link (q : Core) (m t cc : UInt64) (h : t = cc + 2) :
    (absCore q, decide (cc + 2 ≥ m)) = PpuLcd.from_m0 (absCore q, m.toNat) cc.toNat := by
  unfold PpuLcd.from_m0
  try dsimp only
  try dsimp only
  have e : (cc + 2).toNat = PpuLycnt.w64 (cc.toNat + 2) := w64_add cc 2
  rw [← e, Ratboy.ble_dec]
  exact Prod.ext rfl (decide_eq_decide.mpr UInt64.le_iff_toNat_le)

theorem lc_link (p : Core) (cc : UInt64) :
    (Lycnt.line_cycles p cc).toUInt64.toNat = PpuLycnt.line_cycles (absCore p) cc.toNat := by
  rw [← Ratboy.Ppu.LinkCore.line_cycles_link]; rfl

theorem lc_bound (p : Core) (cc : UInt64) :
    PpuLycnt.line_cycles (absCore p) cc.toNat < 4294967296 := by
  rw [← Ratboy.Ppu.LinkCore.line_cycles_link]; exact UInt32.toNat_lt _

theorem dsu_le (p : Core) : (dsu p).toNat ≤ 1 := by unfold dsu; split <;> decide

theorem cgbu_le (p : Core) : (cgbu p).toNat ≤ 1 := by unfold cgbu; split <;> decide

theorem lc_add (p q : Core) (cc k : UInt64) (hk : k.toNat < 4294967296) :
    ((Lycnt.line_cycles p cc).toUInt64 + k).toNat =
      PpuLycnt.line_cycles (absCore p) cc.toNat + k.toNat := by
  have a := lc_bound p cc
  rw [UInt64.toNat_add, lc_link]; omega

theorem ge_vres (p : Core) : decide (p.ly.toUInt64 ≥ VRES) = Nat.ble 144 (absCore p).ly := by
  rw [Ratboy.ble_dec]; exact decide_eq_decide.mpr UInt64.le_iff_toNat_le

/-- The tail both VRAM paths share. -/
theorem vram_at_link (q : Core) (cc lim : UInt64) (n : Nat) (hn : lim.toNat = n)
    (hl : q.ly.toNat ≤ 153)
    (u : q.next_m0_time ≤ cc → CatchL q cc) :
    let r : Core × Bool :=
      if q.lcdc &&& 0x80 == 0 || decide (q.ly.toUInt64 ≥ VRES) then (q, true)
      else if inactive q (cc + 1 - cgbu q + dsu q) then (q, true)
      else if (Lycnt.line_cycles q cc).toUInt64 + dsu q < lim then (q, true)
      else
        let r := m0_time_of_current_line q cc
        (r.1, decide (cc + 2 ≥ r.2))
    (absCore r.1, r.2) = PpuLcd.vram_at (absCore q) cc.toNat n := by
  intro r
  show (absCore r.1, r.2) = PpuLcd.vram_at (absCore q) cc.toNat n
  have e1 : (cc + 1 - cgbu q + dsu q).toNat = PpuLycnt.w64 (PpuLycnt.sub64
      (PpuLycnt.w64 (cc.toNat + 1)) (PpuLcd.cgbu (absCore q)) + PpuLcd.dsu (absCore q)) := by
    rw [w64_add, ← Ratboy.Ppu.LinkLcd.sub64_toNat, w64_add, cgbu_nat, dsu_nat]
    rfl
  have e2 : decide ((Lycnt.line_cycles q cc).toUInt64 + dsu q < lim) =
      Nat.blt (PpuLycnt.line_cycles (absCore q) cc.toNat + PpuLcd.dsu (absCore q)) n := by
    have d := dsu_le q
    rw [Ratboy.blt_dec, ← dsu_nat, ← hn, ← lc_add q q cc (dsu q) (by omega)]
    exact decide_eq_decide.mpr UInt64.lt_iff_toNat_lt
  unfold PpuLcd.vram_at
  try dsimp only
  rw [lcd_off_link, ← ge_vres, ← e1, ← inactive_link, ← e2]
  dsimp only [r]
  cases c1 : (q.lcdc &&& 0x80 == 0 || decide (q.ly.toUInt64 ≥ VRES))
  · simp only [Bool.false_eq_true, if_false]
    cases c2 : inactive q (cc + 1 - cgbu q + dsu q)
    · simp only [Bool.false_eq_true, if_false]
      by_cases c3 : (Lycnt.line_cycles q cc).toUInt64 + dsu q < lim
      · rw [if_pos c3, decide_eq_true c3]
      · rw [if_neg c3, decide_eq_false c3]
        try dsimp only
        rw [← m0_time_link q cc hl u]
        exact from_m0_link _ _ _ cc rfl
    · rfl
  · rfl

/-- `vram_readable`. -/
theorem vram_readable_link (p : Core) (cc : UInt64) (hl : p.ly.toNat ≤ 153) (u : CatchL p cc)
    (u' : (Lcd.update p cc).next_m0_time ≤ cc → CatchL (Lcd.update p cc) cc) :
    (absCore (vram_readable p cc).1, (vram_readable p cc).2) =
      PpuLcd.vram_readable (absCore p) cc.toNat := by
  have n : (76 + 3 * cgbu (Lcd.update p cc)).toNat =
      76 + 3 * PpuLcd.cgbu (absCore (Lcd.update p cc)) := by
    have d := cgbu_le (Lcd.update p cc)
    have a : (76 : UInt64).toNat = 76 := rfl
    have b : (3 : UInt64).toNat = 3 := rfl
    rw [UInt64.toNat_add, UInt64.toNat_mul, ← cgbu_nat, a, b]; omega
  unfold PpuLcd.vram_readable
  try dsimp only
  try dsimp only
  rw [← u]
  exact vram_at_link (Lcd.update p cc) cc _ _ n (catch_ly p cc hl) u'

/-- `vram_writable`. -/
theorem vram_writable_link (p : Core) (cc : UInt64) (hl : p.ly.toNat ≤ 153) (u : CatchL p cc)
    (u' : (Lcd.update p cc).next_m0_time ≤ cc → CatchL (Lcd.update p cc) cc) :
    (absCore (vram_writable p cc).1, (vram_writable p cc).2) =
      PpuLcd.vram_writable (absCore p) cc.toNat := by
  unfold PpuLcd.vram_writable
  try dsimp only
  rw [← u]
  exact vram_at_link (Lcd.update p cc) cc 79 79 rfl (catch_ly p cc hl) u'

/-- `cgbp_accessible`. -/
theorem cgbp_accessible_link (p : Core) (cc : UInt64) (hl : p.ly.toNat ≤ 153) (u : CatchL p cc)
    (u' : (Lcd.update p cc).next_m0_time ≤ cc → CatchL (Lcd.update p cc) cc) :
    (absCore (cgbp_accessible p cc).1, (cgbp_accessible p cc).2) =
      PpuLcd.cgbp_accessible (absCore p) cc.toNat := by
  have hq := catch_ly p cc hl
  unfold cgbp_accessible PpuLcd.cgbp_accessible
  try dsimp only
  rw [← u]
  try dsimp only
  generalize Lcd.update p cc = q at hq u' ⊢
  unfold PpuLcd.cgbp_at
  try dsimp only
  have e2 : decide ((Lycnt.line_cycles q cc).toUInt64 + dsu q < 80) =
      Nat.blt (PpuLycnt.line_cycles (absCore q) cc.toNat + PpuLcd.dsu (absCore q)) 80 := by
    have d := dsu_le q
    have k : (80 : UInt64).toNat = 80 := rfl
    rw [Ratboy.blt_dec, ← dsu_nat, ← k, ← lc_add q q cc (dsu q) (by omega)]
    exact decide_eq_decide.mpr UInt64.lt_iff_toNat_lt
  rw [lcd_off_link, ← ge_vres, ← inactive_link, ← e2]
  cases c1 : (q.lcdc &&& 0x80 == 0 || decide (q.ly.toUInt64 ≥ VRES) || inactive q cc)
  · simp only [Bool.false_eq_true, if_false]
    by_cases c3 : (Lycnt.line_cycles q cc).toUInt64 + dsu q < 80
    · rw [if_pos c3, decide_eq_true c3]
    · rw [if_neg c3, decide_eq_false c3]
      try dsimp only
      rw [← m0_time_link q cc hq u']
      generalize m0_time_of_current_line q cc = r
      unfold PpuLcd.cgbp_after
      try dsimp only
      try dsimp only
      have e : (r.2 + 2).toNat = PpuLycnt.w64 (r.2.toNat + 2) := w64_add r.2 2
      rw [← e, Ratboy.ble_dec]
      exact Prod.ext rfl (decide_eq_decide.mpr UInt64.le_iff_toNat_le)
  · rfl

theorem next_line_link (p : Core) :
    (decide (p.ly.toUInt64 ≥ VRES - 1) && decide (p.ly.toUInt64 < LINES_PER_FRAME - 1)) =
      PpuLcd.oam_next_line (absCore p) := by
  unfold PpuLcd.oam_next_line
  try dsimp only
  have a : (absCore p).ly = p.ly.toNat := rfl
  rw [a, Ratboy.ble_dec, Ratboy.blt_dec]
  exact congr (congrArg _ (decide_eq_decide.mpr UInt64.le_iff_toNat_le))
    (decide_eq_decide.mpr UInt64.lt_iff_toNat_lt)

/-- `oam_readable`. -/
theorem oam_readable_link (p : Core) (cc : UInt64) (hl : p.ly.toNat ≤ 153) (u : CatchL p cc)
    (u' : (Lcd.update p cc).next_m0_time ≤ cc → CatchL (Lcd.update p cc) cc) :
    (absCore (oam_readable p cc).1, (oam_readable p cc).2) =
      PpuLcd.oam_readable (absCore p) cc.toNat := by
  have e1 : (cc + 4).toNat = PpuLycnt.w64 (cc.toNat + 4) := w64_add cc 4
  have hq := catch_ly p cc hl
  unfold Lcd.oam_readable PpuLcd.oam_readable
  try dsimp only
  rw [lcd_off_link, ← e1, ← inactive_link]
  cases c : (p.lcdc &&& 0x80 == 0 || inactive p (cc + 4))
  · simp only [Bool.false_eq_true, if_false]
    rw [← u]
    generalize Lcd.update p cc = q at hq u' ⊢
    unfold PpuLcd.oam_readable_at
    try dsimp only
    have e2 : decide ((Lycnt.line_cycles q cc).toUInt64 + 4 - dsu q ≥ 456) =
        Nat.ble (456 + PpuLcd.dsu (absCore q))
          (PpuLycnt.line_cycles (absCore q) cc.toNat + 4) := by
      have d := dsu_le q
      have a := lc_bound q cc
      have k : (4 : UInt64).toNat = 4 := rfl
      have k' : (456 : UInt64).toNat = 456 := rfl
      have s := lc_add q q cc 4 (by decide)
      have le : dsu q ≤ (Lycnt.line_cycles q cc).toUInt64 + 4 := by
        rw [UInt64.le_iff_toNat_le, s]; omega
      rw [Ratboy.ble_dec, ← dsu_nat]
      apply decide_eq_decide.mpr
      show (456 : UInt64) ≤ _ ↔ _
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ le, s, k, k']
      exact ⟨fun x => by omega, fun x => by omega⟩
    rw [← e2, ← ge_vres, ← next_line_link]
    try dsimp only
    by_cases c2 : (Lycnt.line_cycles q cc).toUInt64 + 4 - dsu q ≥ 456
    · rw [if_pos c2, decide_eq_true c2]
    · rw [if_neg c2, decide_eq_false c2]
      try dsimp only
      by_cases c3 : q.ly.toUInt64 ≥ VRES
      · rw [if_pos c3, decide_eq_true c3]
      · rw [if_neg c3, decide_eq_false c3]
        try dsimp only
        rw [← m0_time_link q cc hq u']
        exact from_m0_link _ _ _ cc rfl
  · rfl

/-- `oam_writable`. -/
theorem oam_writable_link (p : Core) (cc : UInt64) (hl : p.ly.toNat ≤ 153) (u : CatchL p cc)
    (u' : (Lcd.update p cc).next_m0_time ≤ cc → CatchL (Lcd.update p cc) cc) :
    (absCore (oam_writable p cc).1, (oam_writable p cc).2) =
      PpuLcd.oam_writable (absCore p) cc.toNat := by
  have e1 : (cc + 4 + dsu p).toNat =
      PpuLycnt.w64 (cc.toNat + 4 + PpuLcd.dsu (absCore p)) := by
    have k : (4 : UInt64).toNat = 4 := rfl
    rw [w64_add, w64_add, dsu_nat, k, w64_w64_add]
  have hq := catch_ly p cc hl
  unfold Lcd.oam_writable PpuLcd.oam_writable
  try dsimp only
  rw [lcd_off_link, ← e1, ← inactive_link]
  cases c : (p.lcdc &&& 0x80 == 0 || inactive p (cc + 4 + dsu p))
  · simp only [Bool.false_eq_true, if_false]
    rw [← u]
    generalize Lcd.update p cc = q at hq u' ⊢
    unfold PpuLcd.oam_writable_at
    try dsimp only
    have d := cgbu_le q
    have a := lc_bound q cc
    have s1 := lc_add q q cc 3 (by decide)
    have k3 : (3 : UInt64).toNat = 3 := rfl
    have e2 : decide ((Lycnt.line_cycles q cc).toUInt64 + 3 + cgbu q ≥ 456) =
        Nat.ble 456 (PpuLycnt.line_cycles (absCore q) cc.toNat + 3 + PpuLcd.cgbu (absCore q)) := by
      have k : (456 : UInt64).toNat = 456 := rfl
      rw [Ratboy.ble_dec, ← cgbu_nat]
      apply decide_eq_decide.mpr
      show (456 : UInt64) ≤ _ ↔ _
      have t : ((Lycnt.line_cycles q cc).toUInt64 + 3 + cgbu q).toNat =
          PpuLycnt.line_cycles (absCore q) cc.toNat + 3 + (cgbu q).toNat := by
        rw [UInt64.toNat_add, s1, k3]; omega
      rw [UInt64.le_iff_toNat_le, t, k]
    have e3 : ((Lycnt.line_cycles q cc).toUInt64 == 76 && !q.cgb) =
        (Nat.beq (PpuLycnt.line_cycles (absCore q) cc.toNat) 76 && Bool.not (absCore q).cgb) := by
      rw [Ratboy.Ppu.LinkCore.u64_beq, lc_link]; rfl
    try dsimp only
    rw [← e2, ← ge_vres, ← next_line_link]
    by_cases c2 : (Lycnt.line_cycles q cc).toUInt64 + 3 + cgbu q ≥ 456
    · rw [if_pos c2, decide_eq_true c2]
    · rw [if_neg c2, decide_eq_false c2]
      try dsimp only
      by_cases c3 : q.ly.toUInt64 ≥ VRES
      · rw [if_pos c3, decide_eq_true c3]
      · rw [if_neg c3, decide_eq_false c3]
        try dsimp only
        rw [← m0_time_link q cc hq u', ← e3]
        generalize m0_time_of_current_line q cc = r
        unfold PpuLcd.oam_write_end
        try dsimp only
        try dsimp only
        have e : (cc + 2).toNat = PpuLycnt.w64 (cc.toNat + 2) := w64_add cc 2
        rw [← e, Ratboy.ble_dec]
        refine Prod.ext rfl ?_
        show (decide (cc + 2 ≥ r.2) || _) = (decide (r.2.toNat ≤ (cc + 2).toNat) || _)
        exact congrArg (· || _) (decide_eq_decide.mpr UInt64.le_iff_toNat_le)
  · rfl

end Ratboy.Ppu.LinkLcdOps
