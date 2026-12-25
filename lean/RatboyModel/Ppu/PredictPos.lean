/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.RunMeasure
import RatboyModel.Ppu.RunBounds
/-! # The predictor looks forward

`Predict.predicted_next_xpos_time p x` is `now + (cycles until x)`, and the cycle count is at least
76 (or the renderer's own lead `-cycles`, if smaller): so the HDMA and mode-0 events it schedules lie
after the clock that scheduled them, and `update_loop` makes progress. The counts are `UInt32`; `V c x`
says `c` is `x` modulo `2^32`, so the bounds compose without overflow side conditions. -/

namespace Ratboy.Ppu.PredictPos

open Lean Elab Tactic Meta in
/-- Splits the conjunctions among the hypotheses and drops the implications between propositions:
`omega` decides those through `Classical.propDecidable`, which the audit rejects. -/
local elab "clear_imps" : tactic => do
  let rec split (g : MVarId) (fuel : Nat) : MetaM MVarId := g.withContext do
    match fuel with
    | 0 => return g
    | fuel + 1 =>
      for d in (← getLCtx) do
        if d.isImplementationDetail then continue
        let t ← instantiateMVars d.type
        if t.isAppOfArity ``And 2 then
          let gs ← g.cases d.fvarId
          match gs[0]? with
          | some sg => return ← split sg.mvarId fuel
          | none => return g
      return g
  let g ← split (← getMainGoal) 64
  let g ← g.withContext do
    let mut g := g
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      if t.isArrow then
        if (← isProp t.bindingDomain!) then
          g ← (try g.clear d.fvarId catch _ => pure g)
    return g
  replaceMainGoal [g]

/-- `omega` on each part of a conjunction, first without implications among the hypotheses
(see `clear_imps`). -/
local macro "omega_c" : tactic =>
  `(tactic| focus ((repeat' apply And.intro) <;> first | (clear_imps; omega) | omega))
open Ratboy.Ppu Ratboy.Ppu.Render Ratboy.Ppu.Predict

/-- `c` is `x` modulo `2^32`. -/
def V (c : UInt32) (x : Int) : Prop := (c.toNat : Int) = x % 2 ^ 32

theorem V.add {c d : UInt32} {x y : Int} (h1 : V c x) (h2 : V d y) : V (c + d) (x + y) := by
  unfold V at *
  rw [UInt32.toNat_add]
  omega

theorem V.sub1 {c : UInt32} {x : Int} (h : V c x) : V (c - 1) (x - 1) := by
  unfold V at *
  have := c.toNat_lt
  rw [UInt32.toNat_sub]
  have : (1 : UInt32).toNat = 1 := rfl
  omega

theorem V.nat (c : UInt32) : V c c.toNat := by
  unfold V; have := c.toNat_lt; omega

theorem V.eq {c : UInt32} {x : Int} (h : V c x) (h0 : 0 ≤ x) (h1 : x < 2 ^ 32) : (c.toNat : Int) = x := by
  unfold V at h; omega

theorem V.i32 (k : Int32) : V k.toUInt32 k.toInt := by
  unfold V
  show (k.toBitVec.toNat : Int) = k.toBitVec.toInt % 2 ^ 32
  rw [BitVec.toInt_eq_toNat_cond]
  have := k.toBitVec.isLt
  split <;> omega

theorem i_add (a b : Int32) (h0 : -2 ^ 31 ≤ a.toInt + b.toInt) (h1 : a.toInt + b.toInt < 2 ^ 31) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [Int32.toInt_add, Int.bmod_eq_of_le] <;> omega
theorem i_sub (a b : Int32) (h0 : -2 ^ 31 ≤ a.toInt - b.toInt) (h1 : a.toInt - b.toInt < 2 ^ 31) :
    (a - b).toInt = a.toInt - b.toInt := by
  rw [Int32.toInt_sub, Int.bmod_eq_of_le] <;> omega
theorem u32_i32 (x : UInt32) (h : x.toNat < 2 ^ 31) : x.toInt32.toInt = x.toNat := by
  show x.toBitVec.toInt = _
  rw [BitVec.toInt_eq_toNat_cond]
  have : x.toBitVec.toNat = x.toNat := rfl
  rw [this, if_pos (by omega)]

theorem add_loop_sum (p : Core) (ly end_ : Nat) (mx ftx : UInt32) : ∀ (fuel k : Nat) (prev : UInt32) (sum : Int32),
    0 ≤ sum.toInt → sum.toInt + 11 * fuel < 2 ^ 31 →
    sum.toInt ≤ (add_loop p ly end_ mx ftx fuel k prev sum).2.toInt ∧
    (add_loop p ly end_ mx ftx fuel k prev sum).2.toInt ≤ sum.toInt + 11 * fuel := by
  intro fuel
  induction fuel with
  | zero => intro k prev sum _ _; exact ⟨Int.le_refl _, by show sum.toInt ≤ _; omega_c⟩
  | succ fuel ih =>
    intro k prev sum h0 h1
    simp only [add_loop]
    split
    · split
      · exact ⟨Int.le_refl _, by show sum.toInt ≤ _; omega_c⟩
      · generalize hr : (p.oam_buf.get! ((p.sprite_map.get! (ly * 10 + k)).toNat + 1)).toUInt32 - ftx = rel
        have hd7 : (rel % 8).toNat < 8 := by
          rw [UInt32.toNat_mod, show UInt32.toNat 8 = 8 from rfl]; exact Nat.mod_lt _ (by decide)
        have hd : ((rel % 8).toInt32).toInt = (rel % 8).toNat := u32_i32 _ (by omega_c)
        generalize (rel % 8).toInt32 = dist at hd
        generalize rel &&& ~~~7 = tn
        have hc : ∀ cy : Int32, 4 ≤ cy.toInt → cy.toInt ≤ 11 →
            sum.toInt ≤ (add_loop p ly end_ mx ftx fuel (k + 1) tn (sum + cy)).2.toInt ∧
            (add_loop p ly end_ mx ftx fuel (k + 1) tn (sum + cy)).2.toInt ≤ sum.toInt + 11 * (fuel + 1) := by
          intro cy c1 c2
          have e := i_add sum cy (by omega_c) (by omega_c)
          have := ih (k + 1) tn (sum + cy) (by omega_c) (by omega_c)
          omega_c
        split
        · rename_i h
          have hlt : dist.toInt < 5 := by
            have := (Bool.and_eq_true _ _).mp h
            exact Int32.lt_iff_toInt_lt.mp (of_decide_eq_true this.1)
          have h11 : Int32.toInt 11 = 11 := rfl
          exact hc _ (by rw [i_sub _ _ (by omega_c) (by omega_c)]; show 4 ≤ 11 - dist.toInt; omega_c)
            (by rw [i_sub _ _ (by omega_c) (by omega_c)]; show 11 - dist.toInt ≤ 11; omega_c)
        · exact hc 6 (by decide) (by decide)
    · exact ⟨Int.le_refl _, by show sum.toInt ≤ _; omega_c⟩
theorem num_le (p : Core) (ly : Nat) : Sprites.num_sprites p ly ≤ 127 := by
  unfold Sprites.num_sprites
  split
  · omega_c
  · rw [UInt8.toNat_and]; exact Nat.le_trans Nat.and_le_right (by decide)

theorem asc_V (p : Core) (ly start end_ : Nat) (mx ftx prev acc : UInt32) (x : Int) (he : end_ ≤ 127)
    (h : V acc x) : ∃ s, 0 ≤ s ∧ s ≤ 1397 ∧ V (add_sprite_cycles p ly start end_ mx ftx prev acc).2 (x + s) := by
  have hz : (0 : Int32).toInt = 0 := rfl
  have := add_loop_sum p ly end_ mx ftx (end_ - start) start prev 0 (by omega_c) (by omega_c)
  exact ⟨_, by omega_c, by omega_c, h.add (V.i32 _)⟩

/-- The positions the predictor's tile loop starts from. -/
structure PosOk (pos : Pos) : Prop where
  x0 : 0 ≤ pos.xpos.toInt
  x1 : pos.xpos.toInt ≤ 168
  e : pos.xpos.toInt < pos.endx.toInt
  e1 : pos.endx.toInt ≤ 168
  f0 : 0 ≤ pos.fno.toInt
  f1 : pos.fno.toInt ≤ 5

theorem i32_toInt (x : UInt8) : (i32 x).toInt = x.toNat := by
  unfold i32
  have := x.toNat_lt
  rw [Nat.toInt32, Int32.toInt_ofNat_of_lt (by omega_c)]

theorem tile_sprites_V (p : Core) (pos : Pos) (nwx tx : Int32) (c : UInt32) (x : Int) (hp : PosOk pos)
    (h : V c x) : ∃ y, V (tile_sprites p pos nwx tx c).2 y ∧ x ≤ y ∧ y ≤ x + 3000 := by
  unfold tile_sprites
  simp only
  split
  · exact ⟨x, h, Int.le_refl _, by omega_c⟩
  · have hx0 := hp.x0; have hx1 := hp.x1; have hf0 := hp.f0; have hf1 := hp.f1
    generalize Sprites.ensure_sorted p pos.ly.toNat = q
    have hn := num_le q pos.ly.toNat
    generalize hs : i32 _ = spx
    have hsp : 0 ≤ spx.toInt ∧ spx.toInt ≤ 255 := by
      rw [← hs, i32_toInt]; have := UInt8.toNat_lt (q.oam_buf.get! ((q.sprite_map.get! (pos.ly.toNat * 10 + pos.next_sprite)).toNat + 1)); omega_c
    have hd : (pos.fno + spx - pos.xpos).toInt = pos.fno.toInt + spx.toInt - pos.xpos.toInt := by
      rw [i_sub _ _ (by rw [i_add _ _ (by omega_c) (by omega_c)]; omega_c)
        (by rw [i_add _ _ (by omega_c) (by omega_c)]; omega_c), i_add _ _ (by omega_c) (by omega_c)]
    generalize pos.fno + spx - pos.xpos = d at hd
    -- the early sprite
    have he : ∃ x1, V (if (d < 5 && spx ≤ nwx) = true then c + (11 - d).toUInt32 else c) x1 ∧ x ≤ x1 ∧ x1 ≤ x + 179 := by
      split
      · rename_i hc
        have hlt : d.toInt < 5 := Int32.lt_iff_toInt_lt.mp (of_decide_eq_true ((Bool.and_eq_true _ _).mp hc).1)
        have h11 : Int32.toInt 11 = 11 := rfl
        have e : (11 - d).toInt = 11 - d.toInt := i_sub _ _ (by omega_c) (by omega_c)
        exact ⟨_, h.add (V.i32 _), by omega_c, by omega_c⟩
      · exact ⟨x, h, Int.le_refl _, by omega_c⟩
    obtain ⟨x1, h1, a1, b1⟩ := he
    generalize (if (d < 5 && spx ≤ nwx) = true then c + (11 - d).toUInt32 else c) = c1 at h1
    split
    · obtain ⟨s1, s0, s2, hs1⟩ := asc_V q pos.ly.toNat _ (Sprites.num_sprites q pos.ly.toNat) nwx.toUInt32
        (pos.endx.toUInt32 % 8) ((pos.xpos.toUInt32 - pos.endx.toUInt32 % 8) &&& ~~~7) c1 x1 hn h1
      obtain ⟨s3, s4, s5, hs2⟩ := asc_V q pos.ly.toNat _ (Sprites.num_sprites q pos.ly.toNat) tx.toUInt32
        (nwx + 1).toUInt32 1 _ _ hn hs1
      exact ⟨_, hs2, by omega_c, by omega_c⟩
    · obtain ⟨s1, s0, s2, hs1⟩ := asc_V q pos.ly.toNat _ (Sprites.num_sprites q pos.ly.toNat) tx.toUInt32
        (pos.endx.toUInt32 % 8) ((pos.xpos.toUInt32 - pos.endx.toUInt32 % 8) &&& ~~~7) c1 x1 hn h1
      exact ⟨_, hs1, by omega_c, by omega_c⟩

/-! ## The predictor's recursion -/

/-- What the predictor needs of the state. -/
structure HP (p : Core) : Prop where
  r717 : p.r717_pixels = false
  le : p.now.toNat ≤ p.ly_time.toNat
  far : p.ly_time.toNat ≤ p.now.toNat + 1000
  ly : p.ly.toNat < 154
  big : 6 * CatchUp.stepN p ≤ p.ly_time.toNat
  top : p.ly_time.toNat < 2 ^ 61

theorem HP.sorted {p : Core} (h : HP p) (ly : Nat) : HP (Sprites.ensure_sorted p ly) := by
  have v := Sprites.ensure_sorted_lcdView p ly
  have hn : (Sprites.ensure_sorted p ly).now = p.now := (CatchUp.Comm.keeps (CatchUp.ensure_sorted_W ly) p h.r717).1
  have e1 : (Sprites.ensure_sorted p ly).ly_time = p.ly_time := congrArg LcdView.ly_time v
  have e2 : (Sprites.ensure_sorted p ly).ly = p.ly := congrArg LcdView.ly v
  have e3 : (Sprites.ensure_sorted p ly).r717_pixels = p.r717_pixels := congrArg LcdView.r717_pixels v
  exact ⟨e3.trans h.r717, by rw [e1, hn]; exact h.le, by rw [e1, hn]; exact h.far, by rw [e2]; exact h.ly,
    by rw [e1]; unfold CatchUp.stepN; rw [show (Sprites.ensure_sorted p ly).ds = p.ds from congrArg LcdView.ds v]; exact h.big, by rw [e1]; exact h.top⟩

/-- The target positions (166 and 167). -/
def Tx (tx : Int32) : Prop := tx.toInt = 166 ∨ tx.toInt = 167

/-- The count is `y` modulo `2^32`, with `lo ≤ y ≤ hi`. -/
def Out (r : Core × UInt32) (lo hi : Int) : Prop := ∃ y, V r.2 y ∧ lo ≤ y ∧ y ≤ hi

theorem Out.mono {r : Core × UInt32} {lo hi lo' hi' : Int} (h : Out r lo hi) (a : lo' ≤ lo) (b : hi ≤ hi') :
    Out r lo' hi' := by
  obtain ⟨y, h1, h2, h3⟩ := h
  exact ⟨y, h1, by omega_c, by omega_c⟩

def CT (f : Nat) : Prop := ∀ p pos tx c x, HP p → PosOk pos → Tx tx → V c x → 1 ≤ x →
  (tx.toInt < pos.xpos.toInt → 5 ≤ f) → Out (tile f p pos tx c) (min x 76) (max x 12000 + 6000 * (f + 1))
def CW (f : Nat) : Prop := ∀ p pos tx c x, HP p → PosOk pos → Tx tx → V c x → 1 ≤ x →
  (tx.toInt < pos.xpos.toInt → 4 ≤ f) → Out (win f p pos tx c) (min x 76) (max x 12000 + 6000 * (f + 1))
def CN (f : Nat) : Prop := ∀ p wds tx, HP p → Tx tx → 3 ≤ f →
  Out (next_line f p wds tx) 76 (12000 + 6000 * (f + 1))
def CS1 (f : Nat) : Prop := ∀ p xpos ly wm wds tx c x, HP p → Tx tx → V c x → 1 ≤ x →
  Out (m3_start_f1 f p xpos ly wm wds tx c) (min x 76) (max x 12000 + 6000 * (f + 1))
def CS0 (f : Nat) : Prop := ∀ p ly wm wds tx c x, HP p → Tx tx → V c x → 1 ≤ x →
  Out (m3_start_f0 f p ly wm wds tx c) (min x 76) (max x 12000 + 6000 * (f + 1))
def CL0 (f : Nat) : Prop := ∀ p wds tx c x, HP p → Tx tx → V c x → -6 ≤ x → 1 ≤ f →
  Out (m2_ly0 f p wds tx c) 76 (max x 12000 + 6000 * (f + 1))
def CF1 (f : Nat) : Prop := ∀ p wm wds tx c x, HP p → Tx tx → V c x → -9 ≤ x → 1 ≤ f →
  Out (m2_lynon0_f1 f p wm wds tx c) 76 (max x 12000 + 6000 * (f + 1))
def CF0 (f : Nat) : Prop := ∀ p wds tx c x, HP p → Tx tx → V c x → -6 ≤ x → 2 ≤ f →
  Out (m2_lynon0_f0 f p wds tx c) 76 (max x 12000 + 6000 * (f + 1))

theorem s0_step (f : Nat) (ih : CS1 f) : CS0 (f + 1) := by
  intro p ly wm wds tx c x hp ht hc hx
  rw [Predict.m3_start_f0]
  exact (ih _ _ _ _ _ _ _ _ hp ht hc hx).mono (Int.le_refl _) (by omega_c)

theorem l0_step (f : Nat) (ih : CS0 f) : CL0 (f + 1) := by
  intro p wds tx c x hp ht hc hx _
  rw [Predict.m2_ly0]
  have hw : (m3_start_line_cycle p - we_master_check_ly0 p).toUInt64.toUInt32 = 82 := by
    unfold m3_start_line_cycle we_master_check_ly0; cases p.cgb <;> rfl
  simp only [hw]
  have := hc.add (V.nat 82)
  exact (ih _ _ _ _ _ _ _ hp ht this (by have : (82 : UInt32).toNat = 82 := rfl; omega_c)).mono
    (by have : (82 : UInt32).toNat = 82 := rfl; omega_c) (by have : (82 : UInt32).toNat = 82 := rfl; omega_c)

theorem f1_step (f : Nat) (ih : CS0 f) : CF1 (f + 1) := by
  intro p wm wds tx c x hp ht hc hx _
  rw [Predict.m2_lynon0_f1]
  have hw : ((456 : Int64) - WE_MASTER_AFTER + m3_start_line_cycle p).toUInt64.toUInt32 =
      if p.cgb then 86 else 85 := by
    unfold m3_start_line_cycle WE_MASTER_AFTER; cases p.cgb <;> rfl
  simp only [hw]
  have hv : ∃ w : Int, V (if p.cgb then (86 : UInt32) else 85) w ∧ 85 ≤ w ∧ w ≤ 86 := by
    cases p.cgb
    · exact ⟨85, V.nat 85, by omega_c, by omega_c⟩
    · exact ⟨86, V.nat 86, by omega_c, by omega_c⟩
  obtain ⟨w, hw1, hw2, hw3⟩ := hv
  exact (ih _ _ _ _ _ _ _ hp ht (hc.add hw1) (by omega_c)).mono (by omega_c) (by omega_c)

theorem f0_step (f : Nat) (ih : CF1 f) : CF0 (f + 1) := by
  intro p wds tx c x hp ht hc hx hf
  rw [Predict.m2_lynon0_f0]
  have hw : (WE_MASTER_AFTER - WE_MASTER_PRIOR).toUInt64.toUInt32 = 4 := rfl
  simp only [hw]
  have h4 : (4 : UInt32).toNat = 4 := rfl
  exact (ih _ _ _ _ _ _ hp ht (hc.add (V.nat 4)) (by omega_c) (by omega_c)).mono (by omega_c) (by omega_c)

/-- The reset of `next_line`: the clocks to the next mode 2, at least `-6` steps. -/
theorem nl_V (p : Core) (h : HP p) : ∃ x, V (if p.ds then (next_m2_time p - p.now) >>> 1
    else next_m2_time p - p.now).toUInt32 x ∧ -6 ≤ x ∧ x ≤ 11000 := by
  have hm := CatchUp.nm2_toNat p h.ly h.big (by have := h.top; omega_c)
  have hle := h.le; have hfar := h.far; have hly := h.ly; have hbig := h.big; have htop := h.top
  have hd : (next_m2_time p - p.now).toNat = ((next_m2_time p).toNat + (2 ^ 64 - p.now.toNat)) % 2 ^ 64 := by
    rw [UInt64.toNat_sub, Nat.add_comm]
  have hn := p.now.toNat_lt
  have hw : (if p.cgb then 2 else 1) ≤ 2 ∧ 1 ≤ (if p.cgb then 2 else 1) := by cases p.cgb <;> decide
  generalize (if p.cgb then 2 else 1) = w at hm hw
  generalize next_m2_time p - p.now = d at hd
  cases hds : p.ds
  · have hs : CatchUp.stepN p = 1 := by unfold CatchUp.stepN; rw [hds]; rfl
    rw [hs] at hm
    simp only [Bool.false_eq_true, if_false]
    refine ⟨(next_m2_time p).toNat - (p.now.toNat : Int), ?_, ?_, ?_⟩
    · unfold V; rw [UInt64.toNat_toUInt32]; split at hm <;> omega_c
    · split at hm <;> omega_c
    · split at hm <;> omega_c
  · have hs : CatchUp.stepN p = 2 := by unfold CatchUp.stepN; rw [hds]; rfl
    rw [hs] at hm
    simp only [if_true]
    refine ⟨((next_m2_time p).toNat - (p.now.toNat : Int)) / 2, ?_, ?_, ?_⟩
    · unfold V
      rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, show (1 : UInt64).toNat % 64 = 1 from rfl,
        Nat.shiftRight_eq_div_pow]
      split at hm <;> omega_c
    · split at hm <;> omega_c
    · split at hm <;> omega_c

theorem nl_step (f : Nat) (h0 : CL0 f) (h1 : CF0 f) : CN (f + 1) := by
  intro p wds tx hp ht hf
  rw [Predict.next_line]
  obtain ⟨x, hv, hx0, hx1⟩ := nl_V p hp
  generalize (if p.ds then (next_m2_time p - p.now) >>> 1 else next_m2_time p - p.now).toUInt32 = cy at hv
  split
  · exact (h0 _ _ _ _ _ hp ht hv hx0 (by omega_c)).mono (Int.le_refl _) (by omega_c)
  · exact (h1 _ _ _ _ _ hp ht hv hx0 (by omega_c)).mono (Int.le_refl _) (by omega_c)

theorem min_toInt (a b : Int32) : (min_i32 a b).toInt = min a.toInt b.toInt := by
  unfold min_i32; split
  · rename_i h; have := Int32.lt_iff_toInt_lt.mp h; omega_c
  · rename_i h; have := mt Int32.lt_iff_toInt_lt.mpr h; omega_c

theorem le_toInt {a b : Int32} (h : a ≤ b) : a.toInt ≤ b.toInt := Int32.le_iff_toInt_le.mp h
theorem not_le_toInt {a b : Int32} (h : ¬ a ≤ b) : b.toInt < a.toInt := by
  have := mt Int32.le_iff_toInt_le.mpr h; omega_c

theorem u32_nat (n : Nat) (h : n < 2 ^ 32) : (n.toUInt32 : UInt32).toNat = n := by
  simp only [Nat.toUInt32_eq, UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt h

theorem xend : (XPOS_END.toInt32).toInt = 168 := rfl

theorem x0_le (q : Core) (s : UInt32) : (x0_sprite_wait q s).toNat ≤ 5 := by
  unfold x0_sprite_wait
  split
  · decide
  · dsimp only
    split
    · rename_i h; have := UInt32.lt_iff_toNat_lt.mp h; have : (5 : UInt32).toNat = 5 := rfl; omega_c
    · decide

theorem s1_step (f : Nat) (ih : CT f) : CS1 (f + 1) := by
  intro p xpos ly wm wds tx c x hp ht hc hx
  rw [Predict.m3_start_f1]
  have hq := hp.sorted ly.toNat
  generalize Sprites.ensure_sorted p ly.toNat = q at hq ⊢
  have h8n : UInt32.toNat 8 = 8 := rfl
  have ha : ((p.scx.toUInt32 - xpos) % 8).toNat < 8 := by
    rw [UInt32.toNat_mod, h8n]; exact Nat.mod_lt _ (by decide)
  generalize (p.scx.toUInt32 - xpos) % 8 = a at ha ⊢
  have hw : (if a < 80 - xpos then a else 80 - xpos).toNat ≤ 7 := by
    split
    · omega_c
    · rename_i h; have := mt UInt32.lt_iff_toNat_lt.mpr h; omega_c
  generalize (if a < 80 - xpos then a else 80 - xpos) = W at hw ⊢
  have hl : (if p.cgb = true then (0 : UInt32) else 1).toNat ≤ 1 := by split <;> decide
  generalize (if p.cgb = true then (0 : UInt32) else 1) = L at hl ⊢
  generalize hX : x0_sprite_wait q _ = X
  have hx0 : X.toNat ≤ 5 := hX ▸ x0_le _ _
  have hs8 : (p.scx.toUInt32 % 8).toNat < 8 := by
    rw [UInt32.toNat_mod, h8n]; exact Nat.mod_lt _ (by decide)
  have hsub : ((8 : UInt32) - p.scx.toUInt32 % 8).toNat = 8 - (p.scx.toUInt32 % 8).toNat :=
    UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, h8n]; omega_c)
  have he : ((8 : UInt32) - p.scx.toUInt32 % 8).toInt32.toInt = 8 - ((p.scx.toUInt32 % 8).toNat : Int) := by
    rw [u32_i32 _ (by rw [hsub]; omega_c), hsub]; omega_c
  have hf : (if p.scx.toUInt32 % 8 < 5 then (p.scx.toUInt32 % 8).toInt32 else 5).toInt ≤ 5 ∧
      0 ≤ (if p.scx.toUInt32 % 8 < 5 then (p.scx.toUInt32 % 8).toInt32 else 5).toInt := by
    split
    · rename_i h; have := UInt32.lt_iff_toNat_lt.mp h; have : (5 : UInt32).toNat = 5 := rfl
      rw [u32_i32 _ (by omega_c)]; omega_c
    · exact ⟨by decide, by decide⟩
  have hv := ((hc.add (V.nat W)).add (V.nat L)).add (V.nat X)
  have hpos : PosOk { xpos := 0, endx := (8 - p.scx.toUInt32 % 8).toInt32, ly := ly, next_sprite := 0, we_master := wm, wds := wds, fno := if p.scx.toUInt32 % 8 < 5 then (p.scx.toUInt32 % 8).toInt32 else 5 } :=
    ⟨by show 0 ≤ Int32.toInt 0; decide, by show Int32.toInt 0 ≤ 168; decide,
      by show Int32.toInt 0 < _; rw [he, show Int32.toInt 0 = 0 from rfl]; omega_c,
      by show _ ≤ 168; rw [he]; omega_c, hf.2, hf.1⟩
  have hnf : tx.toInt < (0 : Int32).toInt → 5 ≤ f := fun h =>
    absurd h (by rcases ht with e | e <;> rw [e] <;> decide)
  exact (ih q _ tx _ _ hq hpos ht hv (by omega_c) hnf).mono (by omega_c) (by omega_c)

/-- The position `win` hands to `tile`. -/
def npos (pos : Pos) (nx : Int32) : Pos :=
  { pos with xpos := nx, endx := min_i32 XPOS_END.toInt32 (nx + 8), fno := 0 }

theorem win_step (f : Nat) (hT : CT f) (hN : CN f) : CW (f + 1) := by
  intro p pos tx c x hp hpos ht hc hx hf
  have hx0 := hpos.x0; have hx1 := hpos.x1; have he0 := hpos.e; have he1 := hpos.e1
  have hf0 := hpos.f0; have hf1 := hpos.f1
  have htx : tx.toInt = 166 ∨ tx.toInt = 167 := ht
  rw [Predict.win]
  split
  · rename_i hgt
    have : tx.toInt < pos.xpos.toInt := Int32.lt_iff_toInt_lt.mp hgt
    exact (hN _ _ _ hp ht (by have := hf this; omega_c)).mono (by omega_c) (by omega_c)
  · rename_i hle
    dsimp only
    have hle' : pos.xpos.toInt ≤ tx.toInt := by have := mt Int32.lt_iff_toInt_lt.mpr hle; omega_c
    have hex : (wx0_extra p pos.xpos pos.wds).toInt32.toInt ≤ 1 ∧ 0 ≤ (wx0_extra p pos.xpos pos.wds).toInt32.toInt := by
      unfold wx0_extra; split
      · exact ⟨by decide, by decide⟩
      · exact ⟨by decide, by decide⟩
    have h6 : Int32.toInt 6 = 6 := rfl
    have hci : 1 ≤ (if (pos.fno == 0) = true then 6 - pos.fno + (wx0_extra p pos.xpos pos.wds).toInt32
        else 6 - pos.fno).toInt ∧ (if (pos.fno == 0) = true then 6 - pos.fno + (wx0_extra p pos.xpos pos.wds).toInt32
        else 6 - pos.fno).toInt ≤ 7 := by
      have e := i_sub 6 pos.fno (by omega_c) (by omega_c)
      split
      · rw [i_add _ _ (by omega_c) (by omega_c), e]; omega_c
      · rw [e]; omega_c
    generalize (if (pos.fno == 0) = true then 6 - pos.fno + (wx0_extra p pos.xpos pos.wds).toInt32
        else 6 - pos.fno) = cinc at hci ⊢
    have h1 : Int32.toInt 1 = 1 := rfl
    have hxi : 1 ≤ (min_i32 cinc (min_i32 pos.endx (tx + 1) - pos.xpos)).toInt ∧
        (min_i32 cinc (min_i32 pos.endx (tx + 1) - pos.xpos)).toInt ≤ 7 := by
      have et := i_add tx 1 (by omega_c) (by omega_c)
      rw [min_toInt, i_sub _ _ (by rw [min_toInt]; omega_c) (by rw [min_toInt]; omega_c), min_toInt, et]
      omega_c
    generalize min_i32 cinc (min_i32 pos.endx (tx + 1) - pos.xpos) = xinc at hxi ⊢
    have hsp : 0 ≤ (i32 (p.sp_x.get! (if pos.next_sprite < 11 then pos.next_sprite else 10))).toInt ∧
        (i32 (p.sp_x.get! (if pos.next_sprite < 11 then pos.next_sprite else 10))).toInt ≤ 255 := by
      rw [i32_toInt]; have := UInt8.toNat_lt (p.sp_x.get! (if pos.next_sprite < 11 then pos.next_sprite else 10))
      omega_c
    generalize i32 (p.sp_x.get! (if pos.next_sprite < 11 then pos.next_sprite else 10)) = spx at hsp ⊢
    have fin : ∀ (nx ci : Int32), 0 ≤ nx.toInt → nx.toInt ≤ 255 → 1 ≤ ci.toInt → ci.toInt ≤ 7 →
        Out (if nx ≤ tx then tile f p (npos pos nx) tx
          (c + ci.toUInt32) else (p, c + ci.toUInt32 - 1)) (min x 76) (max x 12000 + 6000 * (((f + 1 : Nat) : Int) + 1)) := by
      intro nx ci n0 n1 c0 c1
      have hv := hc.add (V.i32 ci)
      split
      · rename_i hn
        have hn' := le_toInt hn
        have h8 : Int32.toInt 8 = 8 := rfl
        have en := i_add nx 8 (by omega_c) (by omega_c)
        have hz : Int32.toInt 0 = 0 := rfl
        exact (hT _ (npos pos nx) _ _ _ hp ⟨n0, by show nx.toInt ≤ 168; omega_c,
          by show nx.toInt < (min_i32 _ _).toInt; rw [min_toInt, en, xend]; omega_c,
          by show (min_i32 _ _).toInt ≤ _; rw [min_toInt, en, xend]; omega_c,
          by show 0 ≤ Int32.toInt 0; omega_c, by show Int32.toInt 0 ≤ 5; omega_c⟩ ht hv
          (by omega_c) (fun h => absurd h (by show ¬ tx.toInt < nx.toInt; omega_c))).mono (by omega_c) (by omega_c)
      · exact ⟨_, hv.sub1, by omega_c, by omega_c⟩
    have ex := i_add pos.xpos xinc (by omega_c) (by omega_c)
    cases (!Predict.win_en p && p.cgb) <;>
      cases ((Predict.obj_en p || p.cgb) && decide (spx < pos.xpos + xinc))
    · exact fin pos.xpos cinc hx0 (by omega_c) hci.1 hci.2
    · exact fin pos.xpos cinc hx0 (by omega_c) hci.1 hci.2
    · exact fin (pos.xpos + xinc) xinc (by omega_c) (by omega_c) hxi.1 hxi.2
    · exact fin spx cinc hsp.1 hsp.2 hci.1 hci.2

theorem tsO (f : Nat) (q : Core) (pos : Pos) (nwx tx : Int32) (c : UInt32) (x y : Int) (hp : PosOk pos)
    (hv : V c y) (h1 : x ≤ y) (h2 : y ≤ x + 174) (hx : 1 ≤ x) :
    Out (tile_sprites q pos nwx tx c) (min x 76) (max x 12000 + 6000 * (((f + 1 : Nat) : Int) + 1)) := by
  obtain ⟨z, hz, a, b⟩ := tile_sprites_V q pos nwx tx c y hp hv
  exact ⟨z, hz, by omega_c, by omega_c⟩

theorem plainO (f : Nat) (q : Core) (c : UInt32) (x y : Int)
    (hv : V c y) (h1 : x ≤ y) (h2 : y ≤ x + 174) (hx : 1 ≤ x) :
    Out (q, c) (min x 76) (max x 12000 + 6000 * (((f + 1 : Nat) : Int) + 1)) :=
  ⟨y, hv, by omega_c, by omega_c⟩

theorem tailO (f : Nat) (q : Core) (pos : Pos) (nwx tx : Int32) (c1 : UInt32) (x y : Int) (b0 b1 b2 : Bool)
    (hp : PosOk pos) (hc1 : V c1 y) (h1 : x ≤ y) (h2 : y ≤ x + 167) (hx : 1 ≤ x) :
    Out (if b0 = true then tile_sprites q pos nwx tx
        (if b2 = true then (if b1 = true then c1 + 6 else c1) + 1 else (if b1 = true then c1 + 6 else c1))
      else (q, if b2 = true then (if b1 = true then c1 + 6 else c1) + 1 else (if b1 = true then c1 + 6 else c1)))
      (min x 76) (max x 12000 + 6000 * (((f + 1 : Nat) : Int) + 1)) := by
  have h6 : (6 : UInt32).toNat = 6 := rfl
  have h1' : (1 : UInt32).toNat = 1 := rfl
  cases b0 <;> cases b1 <;> cases b2 <;> simp only [Bool.false_eq_true, if_false, if_true]
  · exact plainO f _ _ x _ hc1 (by omega_c) (by omega_c) hx
  · exact plainO f _ _ x _ (hc1.add (V.nat 1)) (by omega_c) (by omega_c) hx
  · exact plainO f _ _ x _ (hc1.add (V.nat 6)) (by omega_c) (by omega_c) hx
  · exact plainO f _ _ x _ ((hc1.add (V.nat 6)).add (V.nat 1)) (by omega_c) (by omega_c) hx
  · exact tsO f _ _ _ _ _ x _ hp hc1 (by omega_c) (by omega_c) hx
  · exact tsO f _ _ _ _ _ x _ hp (hc1.add (V.nat 1)) (by omega_c) (by omega_c) hx
  · exact tsO f _ _ _ _ _ x _ hp (hc1.add (V.nat 6)) (by omega_c) (by omega_c) hx
  · exact tsO f _ _ _ _ _ x _ hp ((hc1.add (V.nat 6)).add (V.nat 1)) (by omega_c) (by omega_c) hx

theorem tile_step (f : Nat) (hW : CW f) (hN : CN f) : CT (f + 1) := by
  intro p pos tx c x hp hpos ht hc hx hf
  have hx0 := hpos.x0; have hx1 := hpos.x1; have he0 := hpos.e; have he1 := hpos.e1
  have hf0 := hpos.f0; have hf1 := hpos.f1
  have htx : tx.toInt = 166 ∨ tx.toInt = 167 := ht
  rw [Predict.tile]
  dsimp only
  generalize (if (pos.wds &&& WIN_DRAW_START != 0) = true then win_start_req p pos.xpos.toUInt32 pos.wds
    else (false, pos.wds)) = ws
  by_cases hws : ws.1 = true
  · rw [if_pos hws]
    have hz : Int32.toInt 0 = 0 := rfl
    have := hW p { pos with wds := ws.2, fno := 0 } tx c x hp ⟨hx0, hx1, he0, he1,
      by show 0 ≤ Int32.toInt 0; omega_c, by show Int32.toInt 0 ≤ 5; omega_c⟩ ht hc hx
      (fun h => by have := hf h; omega_c)
    exact this.mono (Int.le_refl _) (by omega_c)
  · rw [if_neg hws]
    by_cases hgt : pos.xpos > tx
    · rw [if_pos hgt]
      have : tx.toInt < pos.xpos.toInt := Int32.lt_iff_toInt_lt.mp hgt
      exact (hN _ _ _ hp ht (by have := hf this; omega_c)).mono (by omega_c) (by omega_c)
    · rw [if_neg hgt]
      have hle' : pos.xpos.toInt ≤ tx.toInt := by have := mt Int32.lt_iff_toInt_lt.mpr hgt; omega_c
      have ed := i_sub tx pos.xpos (by omega_c) (by omega_c)
      have hc1 := hc.add (V.i32 (tx - pos.xpos))
      generalize c + (tx - pos.xpos).toUInt32 = c1 at hc1
      have hpos' : PosOk { pos with wds := ws.2 } := ⟨hx0, hx1, he0, he1, hf0, hf1⟩
      exact tailO f p _ _ tx c1 x _ _ _ _ hpos' hc1 (by omega_c) (by omega_c) hx

theorem claims : ∀ f, CT f ∧ CW f ∧ CN f ∧ CS1 f ∧ CS0 f ∧ CL0 f ∧ CF1 f ∧ CF0 f := by
  intro f
  induction f with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p pos tx c x _ _ _ hc hx _; rw [Predict.tile]; exact ⟨x, hc, by omega_c, by omega_c⟩
    · intro p pos tx c x _ _ _ hc hx _; rw [Predict.win]; exact ⟨x, hc, by omega_c, by omega_c⟩
    · intro p wds tx _ _ h; exact absurd h (by decide)
    · intro p xpos ly wm wds tx c x _ _ hc hx; rw [Predict.m3_start_f1]; exact ⟨x, hc, by omega_c, by omega_c⟩
    · intro p ly wm wds tx c x _ _ hc hx; rw [Predict.m3_start_f0]; exact ⟨x, hc, by omega_c, by omega_c⟩
    · intro p wds tx c x _ _ _ _ h; exact absurd h (by decide)
    · intro p wm wds tx c x _ _ _ _ h; exact absurd h (by decide)
    · intro p wds tx c x _ _ _ _ h; exact absurd h (by decide)
  | succ f ih =>
    obtain ⟨hT, hW, hN, hS1, hS0, hL0, hF1, hF0⟩ := ih
    exact ⟨tile_step f hW hN, win_step f hT hN, nl_step f hL0 hF0, s1_step f hT, s0_step f hS1,
      l0_step f hS0, f1_step f hS0, f0_step f hF1⟩

/-! ## The renderer clock is kept -/

theorem sorted_now (p : Core) (ly : Nat) (h : p.r717_pixels = false) :
    (Sprites.ensure_sorted p ly).now = p.now ∧ (Sprites.ensure_sorted p ly).r717_pixels = false :=
  ⟨(CatchUp.Comm.keeps (CatchUp.ensure_sorted_W ly) p h).1,
    (congrArg LcdView.r717_pixels (Sprites.ensure_sorted_lcdView p ly)).trans h⟩

theorem now_ite_fst {α : Type} {c : Prop} [Decidable c] {a b : Core × α} {k : UInt64}
    (ha : a.1.now = k) (hb : b.1.now = k) : (if c then a else b).1.now = k := by
  split <;> assumption

theorem ts_now (p : Core) (pos : Pos) (nwx tx : Int32) (c : UInt32) (h : p.r717_pixels = false) :
    (tile_sprites p pos nwx tx c).1.now = p.now := by
  have e := (sorted_now p pos.ly.toNat h).1
  unfold tile_sprites
  dsimp only
  repeat' split
  all_goals exact e

theorem rec_now (n : Nat) :
    (∀ p pos tx c, p.r717_pixels = false → (tile n p pos tx c).1.now = p.now) ∧
    (∀ p pos tx c, p.r717_pixels = false → (win n p pos tx c).1.now = p.now) ∧
    (∀ p wds tx, p.r717_pixels = false → (next_line n p wds tx).1.now = p.now) ∧
    (∀ p x ly wm wds tx c, p.r717_pixels = false → (m3_start_f1 n p x ly wm wds tx c).1.now = p.now) ∧
    (∀ p ly wm wds tx c, p.r717_pixels = false → (m3_start_f0 n p ly wm wds tx c).1.now = p.now) ∧
    (∀ p wds tx c, p.r717_pixels = false → (m2_ly0 n p wds tx c).1.now = p.now) ∧
    (∀ p wm wds tx c, p.r717_pixels = false → (m2_lynon0_f1 n p wm wds tx c).1.now = p.now) ∧
    (∀ p wds tx c, p.r717_pixels = false → (m2_lynon0_f0 n p wds tx c).1.now = p.now) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
      simp only [Predict.tile, Predict.win, Predict.next_line, Predict.m3_start_f1, Predict.m3_start_f0,
        Predict.m2_ly0, Predict.m2_lynon0_f1, Predict.m2_lynon0_f0]
  | succ n ih =>
    obtain ⟨htile, hwin, hnext, hf1, hf0, hly0, hn1, hn0⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p pos tx c h
      simp only [Predict.tile]
      exact now_ite_fst (hwin _ _ _ _ h) (now_ite_fst (hnext _ _ _ h)
        (now_ite_fst (ts_now _ _ _ _ _ h) rfl))
    · intro p pos tx c h
      simp only [Predict.win]
      exact now_ite_fst (hnext _ _ _ h) (now_ite_fst (htile _ _ _ _ h) rfl)
    · intro p wds tx h
      simp only [Predict.next_line]
      exact now_ite_fst (hly0 _ _ _ _ h) (hn0 _ _ _ _ h)
    · intro p x ly wm wds tx c h
      simp only [Predict.m3_start_f1]
      have s := sorted_now p ly.toNat h
      exact (htile _ _ _ _ s.2).trans s.1
    · intro p ly wm wds tx c h
      simp only [Predict.m3_start_f0]
      exact hf1 _ _ _ _ _ _ _ h
    · intro p wds tx c h
      simp only [Predict.m2_ly0]
      exact hf0 _ _ _ _ _ _ h
    · intro p wm wds tx c h
      simp only [Predict.m2_lynon0_f1]
      exact hf0 _ _ _ _ _ _ h
    · intro p wds tx c h
      simp only [Predict.m2_lynon0_f0]
      exact hn1 _ _ _ _ _ h

theorem from_state_now (p : Core) (tx : Int32) (c : UInt32) (h : p.r717_pixels = false) :
    (from_state p tx c).1.now = p.now := by
  obtain ⟨ht, hw, _, hf1, hf0, hly0, hn1, hn0⟩ := rec_now FUEL
  unfold from_state
  dsimp only
  split
  · exact hly0 _ _ _ _ h
  · exact hn0 _ _ _ _ h
  · exact hn1 _ _ _ _ _ h
  · exact hf0 _ _ _ _ _ _ h
  · exact hf1 _ _ _ _ _ _ _ h
  all_goals first
    | exact ht _ _ _ _ h
    | exact hw _ _ _ _ h
    | (unfold load; dsimp only; exact ht _ _ _ _ h)

/-! ## The count from the current state -/

theorem tcO (p : Core) (tx : Int32) (c : UInt32) (x : Int) (endx fno : Int32) (hp : HP p)
    (hx : p.xpos.toNat ≤ 168) (he : (p.xpos.toNat : Int) < endx.toInt) (he1 : endx.toInt ≤ 168)
    (hf0 : 0 ≤ fno.toInt) (hf1 : fno.toInt ≤ 5) (ht : Tx tx) (hc : V c x) (hx1 : 1 ≤ x) :
    Out (tile_cur p endx fno tx c) (min x 76) (max x 12000 + 6000 * ((FUEL : Nat) + 1)) := by
  unfold tile_cur
  exact (claims FUEL).1 p _ tx c x hp ⟨by rw [i32_toInt]; omega_c, by rw [i32_toInt]; omega_c,
    by rw [i32_toInt]; exact he, he1, hf0, hf1⟩ ht hc hx1 (fun _ => by decide)

theorem wcO (p : Core) (tx : Int32) (c : UInt32) (x : Int) (endx fno : Int32) (hp : HP p)
    (hx : p.xpos.toNat ≤ 168) (he : (p.xpos.toNat : Int) < endx.toInt) (he1 : endx.toInt ≤ 168)
    (hf0 : 0 ≤ fno.toInt) (hf1 : fno.toInt ≤ 5) (ht : Tx tx) (hc : V c x) (hx1 : 1 ≤ x) :
    Out (win_cur p endx fno tx c) (min x 76) (max x 12000 + 6000 * ((FUEL : Nat) + 1)) := by
  unfold win_cur
  exact (claims FUEL).2.1 p _ tx c x hp ⟨by rw [i32_toInt]; omega_c, by rw [i32_toInt]; omega_c,
    by rw [i32_toInt]; exact he, he1, hf0, hf1⟩ ht hc hx1 (fun _ => by decide)

theorem ldO (p : Core) (tx : Int32) (c : UInt32) (x : Int) (fno : Int32) (hp : HP p)
    (hm : RunBounds.Mid p) (hf0 : 0 ≤ fno.toInt) (hf1 : fno.toInt ≤ 5) (ht : Tx tx) (hc : V c x) (hx1 : 1 ≤ x) :
    Out (load p fno tx c) (min x 76) (max x 12000 + 6000 * ((FUEL : Nat) + 1) + 6) := by
  obtain ⟨m1, m2, _⟩ := hm
  have h6 : Int32.toInt 6 = 6 := rfl
  have e := i_sub 6 fno (by omega_c) (by omega_c)
  have h5 : Int32.toInt 5 = 5 := rfl
  have hv : ∃ y, V (if (Predict.obj_en p || p.cgb) = true then c + (6 - fno).toUInt32 else c) y ∧ x ≤ y ∧ y ≤ x + 6 := by
    split
    · exact ⟨_, hc.add (V.i32 _), by omega_c, by omega_c⟩
    · exact ⟨x, hc, Int.le_refl _, by omega_c⟩
  obtain ⟨y, hy, a, b⟩ := hv
  unfold load
  dsimp only
  generalize (if (Predict.obj_en p || p.cgb) = true then c + (6 - fno).toUInt32 else c) = c' at hy
  exact ((claims FUEL).1 p _ tx c' y hp ⟨by rw [i32_toInt]; omega_c, by rw [i32_toInt]; omega_c,
    by rw [i32_toInt, i32_toInt]; omega_c, by rw [i32_toInt]; omega_c, by show 0 ≤ Int32.toInt 5; omega_c,
    by show Int32.toInt 5 ≤ 5; omega_c⟩ ht hy
    (by omega_c) (fun _ => by decide)).mono (by omega_c) (by omega_c)

theorem fs_out (p : Core) (tx : Int32) (c : UInt32) (x : Int) (hp : HP p) (hb : RunBounds.Bnd p)
    (ht : Tx tx) (hc : V c x) (hx1 : 1 ≤ x) :
    Out (from_state p tx c) (min x 76) (max x 12000 + 6000 * ((FUEL : Nat) + 1) + 6) := by
  obtain ⟨hT, hW, _, hS1, hS0, hL0, hF1, hF0⟩ := claims FUEL
  have hx := hb.x
  have sh := hb.shape
  have h8 : Int32.toInt 8 = 8 := rfl
  have xe := xend
  have tc : ∀ (e f : Int32), (p.xpos.toNat : Int) < e.toInt → e.toInt ≤ 168 → 0 ≤ f.toInt → f.toInt ≤ 5 →
      Out (tile_cur p e f tx c) (min x 76) (max x 12000 + 6000 * ((FUEL : Nat) + 1) + 6) :=
    fun e f a b d g => (tcO p tx c x e f hp hx a b d g ht hc hx1).mono (Int.le_refl _) (by omega_c)
  have wc : ∀ (e f : Int32), (p.xpos.toNat : Int) < e.toInt → e.toInt ≤ 168 → 0 ≤ f.toInt → f.toInt ≤ 5 →
      Out (win_cur p e f tx c) (min x 76) (max x 12000 + 6000 * ((FUEL : Nat) + 1) + 6) :=
    fun e f a b d g => (wcO p tx c x e f hp hx a b d g ht hc hx1).mono (Int.le_refl _) (by omega_c)
  have ld : ∀ (f : Int32), RunBounds.Mid p → 0 ≤ f.toInt → f.toInt ≤ 5 →
      Out (load p f tx c) (min x 76) (max x 12000 + 6000 * ((FUEL : Nat) + 1) + 6) :=
    fun f m d g => ldO p tx c x f hp m d g ht hc hx1
  have mid : RunBounds.Mid p → (p.xpos.toNat : Int) < (i32 p.endx).toInt ∧ (i32 p.endx).toInt ≤ 168 := by
    intro ⟨m1, m2, _⟩; rw [i32_toInt]; omega_c
  have e8 : (p.xpos.toNat : Int) < 168 → (p.xpos.toNat : Int) < (min_i32 XPOS_END.toInt32 (i32 p.xpos + 8)).toInt ∧
      (min_i32 XPOS_END.toInt32 (i32 p.xpos + 8)).toInt ≤ 168 := by
    intro h
    have e := i_add (i32 p.xpos) 8 (by rw [i32_toInt]; omega_c) (by rw [i32_toInt]; omega_c)
    rw [min_toInt, e, i32_toInt, xe]; omega_c
  unfold from_state
  dsimp only
  split
  · exact (hL0 _ _ _ _ _ hp ht hc (by omega_c) (by decide)).mono (by omega_c) (by omega_c)
  · exact (hF0 _ _ _ _ _ hp ht hc (by omega_c) (by decide)).mono (by omega_c) (by omega_c)
  · exact (hF1 _ _ _ _ _ _ hp ht hc (by omega_c) (by decide)).mono (by omega_c) (by omega_c)
  · exact (hS0 _ _ _ _ _ _ _ hp ht hc hx1).mono (Int.le_refl _) (by omega_c)
  · exact (hS1 _ _ _ _ _ _ _ _ hp ht hc hx1).mono (Int.le_refl _) (by omega_c)
  all_goals rename_i hs; rw [hs] at sh
  · obtain ⟨⟨p1, _, _, _⟩, _⟩ := sh
    have := e8 (by omega_c); exact tc _ _ this.1 this.2 (by decide) (by decide)
  · have := mid sh.1; exact tc _ _ this.1 this.2 (by decide) (by decide)
  · have := mid sh.1; exact tc _ _ this.1 this.2 (by decide) (by decide)
  · have := mid sh.1; exact tc _ _ this.1 this.2 (by decide) (by decide)
  · have := mid sh.1; exact tc _ _ this.1 this.2 (by decide) (by decide)
  · have := mid sh.1; exact tc _ _ this.1 this.2 (by decide) (by decide)
  · exact ld _ sh.1 (by decide) (by decide)
  · exact ld _ sh.1 (by decide) (by decide)
  · exact ld _ sh.1 (by decide) (by decide)
  · exact ld _ sh.1 (by decide) (by decide)
  · exact ld _ sh.1 (by decide) (by decide)
  · exact ld _ sh.1 (by decide) (by decide)
  · obtain ⟨⟨p1, p2, _, _⟩, _⟩ := sh
    refine wc _ _ ?_ ?_ (by decide) (by decide) <;> split
    · exact (e8 (by omega_c)).1
    · rename_i hne
      have hne' : p.xpos ≠ p.endx := fun e => by rw [e] at hne; exact hne (CatchUp.u8_beq_refl p.endx)
      have : p.xpos.toNat < p.endx.toNat := Nat.lt_of_le_of_ne p2 (fun e => hne' (UInt8.toNat_inj.mp e))
      rw [i32_toInt]; omega_c
    · exact (e8 (by omega_c)).2
    · rw [i32_toInt]; omega_c
  · have := mid sh.1; exact wc _ _ this.1 this.2 (by decide) (by decide)
  · have := mid sh.1; exact wc _ _ this.1 this.2 (by decide) (by decide)
  · have := mid sh.1; exact wc _ _ this.1 this.2 (by decide) (by decide)
  · have := mid sh.1; exact wc _ _ this.1 this.2 (by decide) (by decide)
  · have := mid sh.1; exact wc _ _ this.1 this.2 (by decide) (by decide)

theorem V.i64 (k : Int64) : V k.toUInt64.toUInt32 k.toInt := by
  unfold V
  rw [UInt64.toNat_toUInt32]
  show ((k.toBitVec.toNat % 2 ^ 32 : Nat) : Int) = k.toBitVec.toInt % 2 ^ 32
  rw [BitVec.toInt_eq_toNat_cond]
  have := k.toBitVec.isLt
  split <;> omega_c

/-- **The predictor looks forward**: from a state at rest (with the line timing and the renderer's
invariant), `predicted_next_xpos_time` is at least one step after the renderer's clock. -/
theorem predict_gt (p : Core) (xp : UInt32) (hp : HP p) (hb : RunBounds.Bnd p) (hn : p.cycles.toInt < 0)
    (hl : -(2 ^ 30) ≤ p.cycles.toInt) (hx : xp = 166 ∨ xp = 167) :
    p.now.toNat + CatchUp.stepN p ≤ (predicted_next_xpos_time p xp).2.toNat ∧
      (predicted_next_xpos_time p xp).2.toNat < p.now.toNat + 2 ^ 34 := by
  have hng : (Int64.neg p.cycles).toInt = -p.cycles.toInt := by
    show (-p.cycles).toInt = _
    rw [Int64.toInt_neg, Int.bmod_eq_of_le] <;> omega_c
  have hc := V.i64 (Int64.neg p.cycles)
  rw [hng] at hc
  have ht : Tx xp.toInt32 := by
    rcases hx with e | e <;> rw [e]
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨y, hy, y1, y2⟩ := fs_out p xp.toInt32 _ _ hp hb ht hc (by omega_c)
  have hF : (FUEL : Int) = 64 := rfl
  have hye := hy.eq (by omega_c) (by omega_c)
  have hnow := from_state_now p xp.toInt32 (Int64.neg p.cycles).toUInt64.toUInt32 hp.r717
  have hds : (from_state p xp.toInt32 (Int64.neg p.cycles).toUInt64.toUInt32).1.ds = p.ds :=
    congrArg LcdView.ds (congrArg Kept.view (from_state_kept _ _ _))
  unfold predicted_next_xpos_time
  dsimp only
  generalize from_state p xp.toInt32 (Int64.neg p.cycles).toUInt64.toUInt32 = r at hye hnow hds
  have hy64 : r.2.toUInt64.toNat = r.2.toNat := UInt32.toNat_toUInt64 _
  have hle := hp.le; have htop := hp.top
  have hn64 := r.2.toNat_lt
  unfold shl_ds CatchUp.stepN
  rw [hds, hnow]
  cases p.ds <;> simp only [Bool.false_eq_true, if_false, if_true, UInt64.toNat_add, hy64] <;> omega_c

end Ratboy.Ppu.PredictPos
