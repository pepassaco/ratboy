/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.CatchUpQ
/-! The per-state machine stops (`RunOk`): every step of `dispatch_state` with budget left spends
budget, or keeps it and lowers the rank `zr` (the zero-cost steps M3StartF0 → M3StartF1 → Tile →
Win0/Load0), or ends the line (`xpos_end`). After `xpos_end` the budget is the time since the next
mode 2 (`endBudget`), at most 6 before the LY event, and the line's mode 2 waits longer than that, so a
run has at most one `xpos_end`. The measure is `8 · cycles + zr state`. -/

namespace Ratboy.Ppu.CatchUp
open Ratboy.Ppu Ratboy.Ppu.Ppu Ratboy.Ppu.Render Ratboy.Ppu.Sprites

/-- The rank of a state among the zero-cost steps. -/
def zr : PState → Nat
  | .M3StartF0 => 4
  | .M3StartF1 => 3
  | .Tile0 | .Tile1 | .Tile2 | .Tile3 | .Tile4 | .Tile5 => 2
  | .Load1 | .Load2 | .Load3 | .Load4 | .Load5 => 2
  | .Load0 | .Win0 => 1
  | _ => 0

theorem zr_le (s : PState) : zr s ≤ 4 := by cases s <;> decide

/-- `q` is `xpos_end` of `p`'s line. -/
def XE (p q : Core) : Prop :=
  q.cycles = endBudget p.ds p.now (next_m2_time p) ∧
    q.state = (if p.ly.toUInt64 == VRES - 1 then PState.M2Ly0 else PState.M2LyNon0F0)

/-- One step from `p` (rank `z`) to `q`. -/
def Dec (p : Core) (z : Nat) (q : Core) : Prop :=
  (q.cycles.toInt < p.cycles.toInt ∧ p.cycles.toInt - 1000 ≤ q.cycles.toInt) ∨
    (q.cycles.toInt = p.cycles.toInt ∧ zr q.state < z) ∨ XE p q

/-- `p'` is `p` up to fields no step condition reads. -/
structure SameR (p p' : Core) : Prop where
  cyc : p'.cycles = p.cycles
  now : p'.now = p.now
  kept : p'.kept = p.kept

theorem SameR.refl (p : Core) : SameR p p := ⟨rfl, rfl, rfl⟩

theorem SameR.trans {p q r : Core} (a : SameR p q) (b : SameR q r) : SameR p r :=
  ⟨b.cyc.trans a.cyc, b.now.trans a.now, b.kept.trans a.kept⟩

theorem nm2_keep {p q : Core} (hk : q.kept = p.kept) :
    next_m2_time q = next_m2_time p ∧ q.ds = p.ds ∧ q.ly = p.ly := by
  have hv := congrArg Kept.view hk
  have h1 : q.ds = p.ds := congrArg LcdView.ds hv
  have h2 : q.ly = p.ly := congrArg LcdView.ly hv
  have h3 : q.ly_time = p.ly_time := congrArg LcdView.ly_time hv
  have h4 : q.cgb = p.cgb := congrArg LcdView.cgb hv
  refine ⟨?_, h1, h2⟩
  simp only [next_m2_time, Lycnt.line_time, shl_ds, we_master_check_ly0, h1, h2, h3, h4]

theorem XE_of {p p' r : Core} (hn : p'.now = p.now) (hk : p'.kept = p.kept) (h : XE p' r) : XE p r := by
  obtain ⟨e1, e2, e3⟩ := nm2_keep hk
  unfold XE at h ⊢
  rw [← hn, ← e1, ← e2, ← e3]
  exact h

theorem sub_toInt (a k : Int64) (ha : -(2 ^ 62) ≤ a.toInt) (ha' : a.toInt < 2 ^ 62) (hk : 0 ≤ k.toInt)
    (hk' : k.toInt ≤ 1000) : (a - k).toInt = a.toInt - k.toInt := by
  rw [Int64.toInt_sub, Int.bmod_eq_of_le] <;> omega

theorem dec_nc (p p' : Core) (z : Nat) (k : Int64) (s : PState) (hs : SameR p p') (h0 : 0 ≤ p.cycles.toInt)
    (h1 : p.cycles.toInt < 2 ^ 61) (hk : 0 ≤ k.toInt) (hk' : k.toInt ≤ 1000)
    (hz : k.toInt = 0 → zr s < z) : Dec p z (next_call p' k s) := by
  have e : (next_call p' k s).cycles.toInt = p.cycles.toInt - k.toInt := by
    show (p'.cycles - k).toInt = _
    rw [hs.cyc]; exact sub_toInt _ _ (by omega) (by omega) hk hk'
  by_cases k0 : k.toInt = 0
  · exact Or.inr (Or.inl ⟨by omega, hz k0⟩)
  · exact Or.inl ⟨by omega, by omega⟩

theorem one_toInt : (1 : Int64).toInt = 1 := by decide
theorem two_toInt : (2 : Int64).toInt = 2 := by decide

theorem dec_nc1 (p p' : Core) (z : Nat) (s : PState) (hs : SameR p p') (h0 : 0 ≤ p.cycles.toInt)
    (h1 : p.cycles.toInt < 2 ^ 61) : Dec p z (next_call p' 1 s) :=
  dec_nc p p' z 1 s hs h0 h1 (by rw [one_toInt]; omega) (by rw [one_toInt]; omega)
    (by rw [one_toInt]; omega)

theorem dec_xe (p p' : Core) (z : Nat) (hn : p'.now = p.now) (hk : p'.kept = p.kept) :
    Dec p z (xpos_end p') := by
  refine Or.inr (Or.inr (XE_of hn hk ?_))
  rw [xpos_end_eq]
  exact ⟨Int64.sub_zero _, rfl⟩

theorem ifns_state (p : Core) (hr : p.r717_pixels = false) :
    (plot_pixel_if_no_sprite p).state = p.state := by
  unfold plot_pixel_if_no_sprite
  split
  · split
    · obtain ⟨k, hk⟩ := skip_sprites_eq 11 p
      rw [hk]
      exact (plot_keep { p with next_sprite := k } hr).2.2.1
    · rfl
  · exact (plot_keep p hr).2.2.1

theorem ifns_same (p : Core) (hr : p.r717_pixels = false) : SameR p (plot_pixel_if_no_sprite p) :=
  ⟨(plot_ifns_W.keeps p hr).2, (plot_ifns_W.keeps p hr).1, plot_pixel_if_no_sprite_kept p⟩

theorem cw_same (p : Core) : SameR p (check_win p).1 :=
  ⟨congrArg (fun r => r.1.cycles) (check_win_W p.cc p.fb_line p.now p.cycles p), cw_now p,
    check_win_kept p⟩

theorem cw_state (p : Core) : ((check_win p).2 = true → (check_win p).1.state = PState.Win0) ∧
    ((check_win p).2 = false → (check_win p).1.state = p.state) := by
  unfold check_win
  simp only []
  repeat' split
  all_goals first
    | exact ⟨fun h => by simp at h, fun _ => rfl⟩
    | exact ⟨fun _ => rfl, fun h => by simp at h⟩

/-- What the tails of the tile, load and window states have in common. -/
def Tail (p : Core) (q : Core) : Prop := ∀ z, Dec p z q

theorem tail_xe (p p' : Core) (hn : p'.now = p.now) (hk : p'.kept = p.kept) : Tail p (xpos_end p') :=
  fun z => dec_xe p p' z hn hk

theorem tail_nc1 (p p' : Core) (s : PState) (hs : SameR p p') (h0 : 0 ≤ p.cycles.toInt)
    (h1 : p.cycles.toInt < 2 ^ 61) : Tail p (next_call p' 1 s) :=
  fun z => dec_nc1 p p' z s hs h0 h1

theorem tail_eot (p p' : Core) (hs : SameR p p') (h0 : 0 ≤ p.cycles.toInt) (h1 : p.cycles.toInt < 2 ^ 61) :
    Tail p (end_of_tile p') := by
  unfold end_of_tile
  split
  · exact tail_nc1 p p' _ hs h0 h1
  · exact tail_xe p p' hs.now hs.kept

theorem tail_endq (p p' : Core) (s) (hs : SameR p p') (h0 : 0 ≤ p.cycles.toInt)
    (h1 : p.cycles.toInt < 2 ^ 61) : Tail p (endq s p') := by
  unfold endq
  split
  · exact tail_eot p p' hs h0 h1
  · exact tail_nc1 p p' _ hs h0 h1

theorem tail_tile_inc (p p' : Core) (nx) (hs : SameR p p') (hr : p'.r717_pixels = false)
    (h0 : 0 ≤ p.cycles.toInt) (h1 : p.cycles.toInt < 2 ^ 61) : Tail p (tile_inc p' nx) := by
  have hs' := hs.trans (ifns_same p' hr)
  rw [tile_inc_eq]
  split
  · exact tail_xe p _ hs'.now hs'.kept
  · exact tail_nc1 p _ _ hs' h0 h1

theorem tail_load_inc (p p' : Core) (nx) (hs : SameR p p') (hr : p'.r717_pixels = false)
    (h0 : 0 ≤ p.cycles.toInt) (h1 : p.cycles.toInt < 2 ^ 61) : Tail p (load_inc p' nx) := by
  rw [load_inc_eq]
  exact tail_endq p _ nx (hs.trans (ifns_same p' hr)) h0 h1

theorem tail_win_inc (p p' : Core) (nx) (hs : SameR p p') (hr : p'.r717_pixels = false)
    (h0 : 0 ≤ p.cycles.toInt) (h1 : p.cycles.toInt < 2 ^ 61) : Tail p (win_inc p' nx) := by
  rw [win_inc_eq]
  split
  · exact tail_load_inc p p' nx hs hr h0 h1
  · exact tail_nc1 p p' _ hs h0 h1

theorem dec_cwq (p : Core) (z : Nat) (g : Core → Core) (hz : zr PState.Win0 < z)
    (hg : Dec p z (g (check_win p).1)) : Dec p z (cwq g p) := by
  unfold cwq
  split
  · rename_i h
    exact Or.inr (Or.inl ⟨by rw [(cw_same p).cyc], by rw [(cw_state p).1 h]; exact hz⟩)
  · exact hg

theorem f4_tail_tail (p p' : Core) (hs : SameR p p') (h0 : 0 ≤ p.cycles.toInt)
    (h1 : p.cycles.toInt < 2 ^ 61) : Tail p (f4_tail p') := by
  unfold f4_tail
  split
  · exact tail_xe p p' hs.now hs.kept
  · exact tail_nc1 p p' _ hs h0 h1

/-! ### The loops -/

theorem m3_loop_cyc : ∀ (n : Nat) (p : Core), 0 ≤ p.cycles.toInt → p.cycles.toInt < 2 ^ 61 →
    let r := m3_start_f1_loop n p
    r.1.cycles.toInt ≤ p.cycles.toInt ∧ p.cycles.toInt - n ≤ r.1.cycles.toInt ∧
      (r.2 = true → r.1.cycles.toInt < 0) ∧ (r.2 = false → 0 ≤ r.1.cycles.toInt) := by
  intro n
  induction n with
  | zero =>
    intro p h0 _
    exact ⟨Int.le_refl _, by show p.cycles.toInt - 0 ≤ p.cycles.toInt; omega, fun h => (Bool.false_ne_true h).elim,
      fun _ => h0⟩
  | succ n ih =>
    intro p h0 h1
    have hk := m3step_keep p
    have hc : (m3step p).cycles.toInt = p.cycles.toInt - 1 := by rw [hk.2.1, sub1_toInt _ h0]
    rw [m3_loop_succ n p]
    by_cases hx : p.xpos.toUInt32 < MAX_M3START_CYCLES
    case neg =>
      simp only [if_neg hx]
      exact ⟨Int.le_refl _, by omega, fun h => by simp at h, fun _ => h0⟩
    by_cases he : ((p.xpos &&& 7) == (p.scx &&& 7)) = true
    case pos =>
      simp only [if_pos hx, if_pos he]
      exact ⟨Int.le_refl _, by omega, fun h => by simp at h, fun _ => h0⟩
    simp only [if_pos hx, if_neg he]
    by_cases hz : (m3step p).cycles < 0
    case pos =>
      have hz' := (lt0 _).mp hz
      simp only [if_pos hz]
      exact ⟨by omega, by omega, fun _ => hz', fun h => by simp at h⟩
    case neg =>
      have hz' : 0 ≤ (m3step p).cycles.toInt := by have := mt (lt0 _).mpr hz; omega
      simp only [if_neg hz]
      have I := ih (m3step p) hz' (by omega)
      exact ⟨by omega, by omega, I.2.2.1, I.2.2.2⟩

theorem x0_wait_le (p : Core) (f : UInt32) : (x0_sprite_wait p f).toNat ≤ 5 := by
  unfold x0_sprite_wait
  split
  · decide
  · simp only []
    split
    · rename_i h
      have := UInt32.lt_iff_toNat_lt.mp h
      have e : (5 : UInt32).toNat = 5 := rfl
      omega
    · decide

theorem m3_tail_form (q : Core) : ∃ Q k nx, m3_tail q = next_call Q k nx ∧
    Q = { load_sprite_list q with xpos := 0, endx := 8 - ((load_sprite_list q).scx &&& 7) } ∧
    k = (if Q.cgb then (0 : Int64) else 1) + (x0_sprite_wait Q (Q.sp_x.get! 0).toUInt32).toUInt64.toInt64 ∧
    zr nx = 2 :=
  ⟨_, _, _, rfl, rfl, rfl, by split <;> rfl⟩

theorem m3_tail_cyc (q : Core) (hr : q.r717_pixels = false) (h0 : 0 ≤ q.cycles.toInt)
    (h1 : q.cycles.toInt < 2 ^ 61) :
    q.cycles.toInt - 6 ≤ (m3_tail q).cycles.toInt ∧ (m3_tail q).cycles.toInt ≤ q.cycles.toInt ∧
      ((m3_tail q).cycles.toInt = q.cycles.toInt → zr (m3_tail q).state < 3) := by
  have kl := load_sprite_list_W.keeps q hr
  obtain ⟨Q, k, nx, e, hQ, hk, hz⟩ := m3_tail_form q
  have hs : SameR q Q := by
    subst hQ
    exact ⟨kl.2, kl.1, load_sprite_list_kept q⟩
  have hw5 := x0_wait_le Q (Q.sp_x.get! 0).toUInt32
  generalize x0_sprite_wait Q (Q.sp_x.get! 0).toUInt32 = w at hk hw5
  have tw : w.toUInt64.toInt64.toInt = w.toNat := by
    rw [toInt_small _ (by rw [UInt32.toNat_toUInt64]; omega), UInt32.toNat_toUInt64]
  have hcc : (if Q.cgb then (0 : Int64) else 1) = 0 ∨ (if Q.cgb then (0 : Int64) else 1) = 1 := by
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hc' : 0 ≤ (if Q.cgb then (0 : Int64) else 1).toInt ∧ (if Q.cgb then (0 : Int64) else 1).toInt ≤ 1 := by
    rcases hcc with h | h <;> rw [h] <;> decide
  have ek : k.toInt = (if Q.cgb then (0 : Int64) else 1).toInt + w.toNat := by
    rw [hk, toInt_add_small _ _ (by omega) (by omega), tw]
  have ce : (next_call Q k nx).cycles.toInt = q.cycles.toInt - k.toInt := by
    show (Q.cycles - k).toInt = _
    rw [hs.cyc]; exact sub_toInt _ _ (by omega) (by omega) (by omega) (by omega)
  rw [e]
  refine ⟨by rw [ce]; omega, by rw [ce]; omega, fun _ => ?_⟩
  show zr nx < 3
  omega

theorem f5_loop_dec (e : UInt8) : ∀ (n : Nat) (p : Core), p.r717_pixels = false → 0 ≤ p.cycles.toInt →
    p.cycles.toInt < 2 ^ 61 →
    ((tile_f5_loop e n p).cycles.toInt ≤ p.cycles.toInt ∧
      p.cycles.toInt - (n + 1) ≤ (tile_f5_loop e n p).cycles.toInt ∧
      ((tile_f5_loop e n p).cycles.toInt = p.cycles.toInt →
        n = 0 ∨ (tile_f5_loop e n p).state = PState.Win0 ∨ (tile_f5_loop e n p).state = PState.Load0))
    ∨ XE p (tile_f5_loop e n p) := by
  intro n
  induction n with
  | zero =>
    intro p _ _ _
    have : tile_f5_loop e 0 p = p := rfl
    rw [this]; exact Or.inl ⟨Int.le_refl _, by omega, fun _ => Or.inl rfl⟩
  | succ n ih =>
    intro p hr h0 h1
    rw [f5_loop_succ]
    split
    · rename_i h
      have hc := (cw_same p).cyc
      exact Or.inl ⟨by rw [hc]; omega, by rw [hc]; omega, fun _ => Or.inr (Or.inl ((cw_state p).1 h))⟩
    · have hs := cw_same p
      have hrq := r_cw hr
      revert hs hrq
      generalize (check_win p).1 = q
      intro hs hrq
      simp only []
      have hk := f5p_keep q hrq
      have hs5 : SameR p (f5p q) := hs.trans ⟨hk.2.2.2.2.1, hk.2.2.2.1, hk.2.2.2.2.2⟩
      have hm1 : (next_call (f5p q) 1 (f5p q).state).cycles.toInt = p.cycles.toInt - 1 := by
        show ((f5p q).cycles - 1).toInt = _
        rw [hs5.cyc, sub1_toInt _ h0]
      split
      · exact Or.inl ⟨by rw [show ({ q with current_sprite := q.next_sprite, state := PState.Load0 } : Core).cycles
            = q.cycles from rfl, hs.cyc]; omega,
          by rw [show ({ q with current_sprite := q.next_sprite, state := PState.Load0 } : Core).cycles
            = q.cycles from rfl, hs.cyc]; omega, fun _ => Or.inr (Or.inr rfl)⟩
      · split
        · split
          · have : (next_call (f5p q) 1 PState.Tile0).cycles.toInt = p.cycles.toInt - 1 := hm1
            exact Or.inl ⟨by omega, by omega, fun h => by omega⟩
          · exact Or.inr (XE_of hs5.now hs5.kept (by rw [xpos_end_eq]; exact ⟨Int64.sub_zero _, rfl⟩))
        · split
          · exact Or.inl ⟨by omega, by omega, fun h => by omega⟩
          · rename_i hneg
            have h0' : 0 ≤ (next_call (f5p q) 1 (f5p q).state).cycles.toInt := by
              have := mt (lt0 _).mpr hneg; omega
            have I := ih (next_call (f5p q) 1 (f5p q).state) (r717_of_kept hk.2.2.2.2.2 hrq : (f5p q).r717_pixels = false) h0' (by omega)
            rcases I with I | I
            · exact Or.inl ⟨by omega, by omega, fun h => by omega⟩
            · exact Or.inr (XE_of (show (next_call (f5p q) 1 (f5p q).state).now = p.now from hs5.now)
                (show (next_call (f5p q) 1 (f5p q).state).kept = p.kept from hs5.kept) I)

/-! ### One step of the machine -/

theorem cyc_82 (p : Core) : (m3_start_line_cycle p - we_master_check_ly0 p).toInt = 82 := by
  unfold m3_start_line_cycle we_master_check_ly0
  cases p.cgb <;> decide

theorem cyc_4 : (WE_MASTER_AFTER - WE_MASTER_PRIOR).toInt = 4 := by decide

theorem cyc_86 (p : Core) : (456 - WE_MASTER_AFTER + m3_start_line_cycle p).toInt = 85 + (if p.cgb then 1 else 0) := by
  unfold m3_start_line_cycle
  cases p.cgb <;> decide

theorem dstate_dec (p : Core) (hr : p.r717_pixels = false) (h0 : 0 ≤ p.cycles.toInt)
    (h1 : p.cycles.toInt < 2 ^ 61) : Dec p (zr p.state) (dispatch_state p) := by
  have hrc := r_cw hr
  have hcw := cw_same p
  unfold dispatch_state
  cases hs : p.state <;> simp only []
  case M2Ly0 =>
    show Dec p 0 (next_call (m2_pre p) (m3_start_line_cycle p - we_master_check_ly0 p) PState.M3StartF0)
    have c := cyc_82 p
    exact dec_nc p _ 0 _ _ ⟨rfl, rfl, rfl⟩ h0 h1 (by omega) (by omega) (by omega)
  case M2LyNon0F0 =>
    show Dec p 0 (next_call (m2a_pre p) (WE_MASTER_AFTER - WE_MASTER_PRIOR) PState.M2LyNon0F1)
    have hs' : SameR p (m2a_pre p) := by unfold m2a_pre; split <;> exact ⟨rfl, rfl, rfl⟩
    exact dec_nc p _ 0 _ _ hs' h0 h1 (by rw [cyc_4]; omega) (by rw [cyc_4]; omega) (by rw [cyc_4]; omega)
  case M2LyNon0F1 =>
    rw [m2_f1_eq]
    have hs' : SameR p (m2b_pre p) := by unfold m2b_pre; split <;> exact ⟨rfl, rfl, rfl⟩
    have c := cyc_86 (m2b_pre p)
    have : (if (m2b_pre p).cgb then (1 : Int) else 0) ≤ 1 := by split <;> omega
    have : 0 ≤ (if (m2b_pre p).cgb then (1 : Int) else 0) := by split <;> omega
    exact dec_nc p _ 0 _ _ hs' h0 h1 (by omega) (by omega) (by omega)
  case M3StartF0 =>
    unfold m3_start_f0; simp only []
    split
    · exact Or.inr (Or.inl ⟨rfl, by show zr PState.M3StartF1 < 4; decide⟩)
    · exact Or.inr (Or.inl ⟨rfl, by show zr PState.M3StartF1 < 4; decide⟩)
  case M3StartF1 =>
    have L := m3_loop_cyc 80 p h0 h1
    have K := m3_loop_A 0 0 0 (by omega) 80 p h0 (by omega)
    simp only at L K
    rw [m3_f1_eq]
    split
    · rename_i h2
      have := L.2.2.1 h2
      exact Or.inl ⟨by omega, by omega⟩
    · rename_i h2
      have hq0 := L.2.2.2 (by simpa using h2)
      have hrq : (m3_start_f1_loop 80 p).1.r717_pixels = false := r717_of_kept K.1 hr
      have T := m3_tail_cyc _ hrq hq0 (by omega)
      by_cases he : (m3_tail (m3_start_f1_loop 80 p).1).cycles.toInt = p.cycles.toInt
      · exact Or.inr (Or.inl ⟨he, T.2.2 (by omega)⟩)
      · exact Or.inl ⟨by omega, by omega⟩
  case Tile0 =>
    rw [tile_f0_eq p hr]
    refine dec_cwq p _ _ (by decide) ?_
    have k := f0_pre_keep (check_win p).1
    have hc0 : (f0_pre (check_win p).1).cycles = (check_win p).1.cycles := by
      unfold f0_pre fetch_map; dsimp only
      repeat' split
      all_goals rfl
    have hs' : SameR p (f0_pre (check_win p).1) := hcw.trans ⟨hc0, k.1, k.2⟩
    exact tail_tile_inc p _ _ hs' (r717_of_kept k.2 hrc) h0 h1 _
  case Tile1 =>
    show Dec p 2 (cwq (fun q => tile_inc q PState.Tile2) p)
    exact dec_cwq p _ _ (by decide) (tail_tile_inc p _ _ hcw hrc h0 h1 _)
  case Tile2 =>
    show Dec p 2 (cwq (fun q => tile_inc (f2_pre q) PState.Tile3) p)
    exact dec_cwq p _ _ (by decide) (tail_tile_inc p (f2_pre (check_win p).1) _ (hcw.trans ⟨rfl, rfl, rfl⟩) hrc h0 h1 _)
  case Tile3 =>
    show Dec p 2 (cwq (fun q => tile_inc q PState.Tile4) p)
    exact dec_cwq p _ _ (by decide) (tail_tile_inc p _ _ hcw hrc h0 h1 _)
  case Tile4 =>
    show Dec p 2 (cwq (fun q => f4_tail (plot_pixel_if_no_sprite (f4_pre q))) p)
    have h4 : SameR (check_win p).1 (f4_pre (check_win p).1) := ⟨rfl, rfl, rfl⟩
    have hs' := (hcw.trans h4).trans (ifns_same (f4_pre (check_win p).1) hrc)
    exact dec_cwq p _ _ (by decide) (f4_tail_tail p _ hs' h0 h1 _)
  case Tile5 =>
    show Dec p 2 (tile_f5_loop p.endx 512 { p with state := PState.Tile5 })
    rcases f5_loop_dec p.endx 512 { p with state := PState.Tile5 } hr h0 h1 with F | F
    · by_cases he : (tile_f5_loop p.endx 512 { p with state := PState.Tile5 }).cycles.toInt = p.cycles.toInt
      · refine Or.inr (Or.inl ⟨he, ?_⟩)
        rcases F.2.2 he with h | h | h
        · omega
        · rw [h]; decide
        · rw [h]; decide
      · have F1 := F.1
        have F2 := F.2.1
        rw [show ({ p with state := PState.Tile5 } : Core).cycles = p.cycles from rfl] at F1 F2
        exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr (Or.inr (XE_of rfl rfl F))
  case Load0 =>
    show Dec p 1 (next_call (l0_pre p) 1 PState.Load1)
    exact dec_nc1 p _ _ _ ⟨rfl, rfl, rfl⟩ h0 h1
  case Load1 =>
    show Dec p 2 (cwq (fun q => load_inc (l1_pre q) PState.Load2) p)
    exact dec_cwq p _ _ (by decide)
      (tail_load_inc p (l1_pre (check_win p).1) _ (hcw.trans ⟨rfl, rfl, rfl⟩) ((l1_r _).trans hrc) h0 h1 _)
  case Load2 =>
    rw [load_byte_eq]
    exact dec_cwq p _ _ (by decide)
      (tail_load_inc p (lb_pre false (check_win p).1) _ (hcw.trans ⟨rfl, rfl, rfl⟩) ((lb_r _ _).trans hrc) h0 h1 _)
  case Load3 =>
    show Dec p 2 (cwq (fun q => load_inc q PState.Load4) p)
    exact dec_cwq p _ _ (by decide) (tail_load_inc p _ _ hcw hrc h0 h1 _)
  case Load4 =>
    rw [load_byte_eq]
    exact dec_cwq p _ _ (by decide)
      (tail_load_inc p (lb_pre true (check_win p).1) _ (hcw.trans ⟨rfl, rfl, rfl⟩) ((lb_r _ _).trans hrc) h0 h1 _)
  case Load5 =>
    show Dec p 2 (cwq (fun q => f5_tail (plot_pixel_if_no_sprite q)) p)
    have i := ifns_same (check_win p).1 hrc
    have k := f5u_keep (plot_pixel_if_no_sprite (check_win p).1)
    have hs' : SameR p (f5u (plot_pixel_if_no_sprite (check_win p).1)) :=
      (hcw.trans i).trans ⟨by unfold f5u; simp only []; split <;> rfl, k.1, k.2⟩
    exact dec_cwq p _ _ (by decide) (tail_endq p _ _ hs' h0 h1 _)
  case Win0 =>
    show Dec p 1 (w0_end (w0_fetch (w0_swap p)))
    have k := w0_keep p
    have hw0 : (w0_fetch (w0_swap p)).cycles = p.cycles := by
      unfold w0_fetch w0_swap fetch_map; dsimp only
      repeat' split
      all_goals rfl
    have hs' : SameR p (w0_fetch (w0_swap p)) :=
      ⟨hw0, k.1, k.2⟩
    have hr' : (w0_fetch (w0_swap p)).r717_pixels = false := r717_of_kept k.2 hr
    unfold w0_end
    split
    · exact dec_nc p _ 1 2 _ hs' h0 h1 (by rw [two_toInt]; omega) (by rw [two_toInt]; omega)
        (by rw [two_toInt]; omega)
    · exact tail_win_inc p _ _ hs' hr' h0 h1 _
  case Win1 => exact tail_win_inc p p _ (SameR.refl p) hr h0 h1 _
  case Win2 =>
    show Dec p 0 (win_inc (f2_pre p) PState.Win3)
    exact tail_win_inc p (f2_pre p) _ ⟨rfl, rfl, rfl⟩ hr h0 h1 _
  case Win3 => exact tail_win_inc p p _ (SameR.refl p) hr h0 h1 _
  case Win4 =>
    show Dec p 0 (win_inc (f4_pre p) PState.Win5)
    exact tail_win_inc p (f4_pre p) _ ⟨rfl, rfl, rfl⟩ hr h0 h1 _
  case Win5 => exact tail_win_inc p p _ (SameR.refl p) hr h0 h1 _

/-! ### The run -/

theorem bound_keep {D : Nat} {p q : Core} (h : Bound D p) (hn : q.now = p.now) (hk : q.kept = p.kept)
    (hc : q.cycles.toInt < 2 ^ 61) : Bound D q := by
  obtain ⟨e1, e2, _⟩ := nm2_keep hk
  obtain ⟨hr, _, h1, h2, h3, h4, h5⟩ := h
  refine ⟨r717_of_kept hk hr, hc, by rw [hn]; exact h1, by rw [hn, e2]; exact h2, by rw [e1]; exact h3, ?_, h5⟩
  intro hd
  rw [hn, e1]
  exact h4 (by rw [← e2]; exact hd)

/-- The budget `xpos_end` would set on `p`'s line: at most 6, negative on line 143, and not below
`L`. -/
structure EndOk (L : Int) (p : Core) : Prop where
  le : (endBudget p.ds p.now (next_m2_time p)).toInt ≤ 6
  ly143 : p.ly.toUInt64 = VRES - 1 → (endBudget p.ds p.now (next_m2_time p)).toInt < 0
  lo : L ≤ (endBudget p.ds p.now (next_m2_time p)).toInt

theorem EndOk.keep {L : Int} {p q : Core} (h : EndOk L p) (hn : q.now = p.now) (hk : q.kept = p.kept) :
    EndOk L q := by
  obtain ⟨e1, e2, e3⟩ := nm2_keep hk
  obtain ⟨a, b, c⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [hn, e1, e2]; exact a
  · rw [hn, e1, e2, e3]; exact b
  · rw [hn, e1, e2]; exact c

theorem m2a_cyc (q : Core) : (m2a_pre q).cycles = q.cycles := by unfold m2a_pre; split <;> rfl
theorem m2b_cyc (q : Core) : (m2b_pre q).cycles = q.cycles := by unfold m2b_pre; split <;> rfl

/-- After `xpos_end` the run stops within two more states. -/
theorem runs_after_end (L : Int) (D : Nat) (hL : L ≤ -1000) (p q : Core) (hB : Bound D p)
    (hE : EndOk L p) (hn : q.now = p.now) (hk : q.kept = p.kept) (hx : XE p q) :
    ∃ N r, N ≤ 3 ∧ Runs L D q N r := by
  obtain ⟨hc, hs⟩ := hx
  have le := hE.le
  have lo := hE.lo
  rw [← hc] at le lo
  by_cases hneg : q.cycles.toInt < 0
  · exact ⟨0, q, by omega, .done q hneg lo⟩
  have h0 : 0 ≤ q.cycles.toInt := by omega
  have hst : q.state = PState.M2LyNon0F0 := by
    cases h : (p.ly.toUInt64 == VRES - 1)
    · rw [hs, h]; rfl
    · have := hE.ly143 (beq_iff_eq.mp h)
      rw [← hc] at this
      exact absurd this (by omega)
  have hb := bound_keep hB hn hk (by omega)
  have hr : q.r717_pixels = false := hb.1
  have e1 : dispatch_state q = next_call (m2a_pre q) (WE_MASTER_AFTER - WE_MASTER_PRIOR) PState.M2LyNon0F1 := by
    unfold dispatch_state; rw [hst]; rfl
  have c1 : (dispatch_state q).cycles.toInt = q.cycles.toInt - 4 := by
    rw [e1]
    show ((m2a_pre q).cycles - _).toInt = _
    rw [m2a_cyc, sub_toInt _ _ (by omega) (by omega) (by rw [cyc_4]; omega) (by rw [cyc_4]; omega), cyc_4]
  by_cases hneg1 : (dispatch_state q).cycles.toInt < 0
  · exact ⟨1, _, by omega, .step h0 hb (.done _ hneg1 (by omega))⟩
  have h01 : 0 ≤ (dispatch_state q).cycles.toInt := by omega
  have dn := dstate_now q hr h0 (by omega)
  have dk := dispatch_state_kept q
  have hb1 := bound_keep hB (dn.trans hn) (dk.trans hk) (by omega)
  have e2 : dispatch_state (dispatch_state q) = m2_lynon0_f1 (dispatch_state q) := by
    have : (dispatch_state q).state = PState.M2LyNon0F1 := by rw [e1]; rfl
    have gen : ∀ x : Core, x.state = PState.M2LyNon0F1 → dispatch_state x = m2_lynon0_f1 x := by
      intro x hx; unfold dispatch_state; rw [hx]
    exact gen _ this
  have c2 : (dispatch_state (dispatch_state q)).cycles.toInt < 0 ∧
      -1000 ≤ (dispatch_state (dispatch_state q)).cycles.toInt := by
    rw [e2, m2_f1_eq]
    have c := cyc_86 (m2b_pre (dispatch_state q))
    have : (if (m2b_pre (dispatch_state q)).cgb then (1 : Int) else 0) ≤ 1 := by split <;> omega
    have : 0 ≤ (if (m2b_pre (dispatch_state q)).cgb then (1 : Int) else 0) := by split <;> omega
    show ((m2b_pre (dispatch_state q)).cycles - _).toInt < 0 ∧ -1000 ≤ ((m2b_pre (dispatch_state q)).cycles - _).toInt
    rw [m2b_cyc, sub_toInt _ _ (by omega) (by omega) (by omega) (by omega)]
    exact ⟨by omega, by omega⟩
  exact ⟨2, _, by omega, .step h0 hb (.step h01 hb1 (.done _ c2.1 (by omega)))⟩

/-- **The measure**: from a state within `p`'s bounds the per-state machine stops within
`8 · cycles + 4 + 3` states. -/
theorem runs_mu (L : Int) (D : Nat) (hL : L ≤ -1000) (p : Core) (hB : Bound D p) (hE : EndOk L p) :
    ∀ (m : Nat) (q : Core), q.now = p.now → q.kept = p.kept → L ≤ q.cycles.toInt →
      q.cycles.toInt < 2 ^ 61 → 8 * q.cycles.toInt + zr q.state < m →
      ∃ N r, N ≤ m + 3 ∧ Runs L D q N r := by
  intro m
  induction m with
  | zero =>
    intro q _ _ hl _ hm
    have := zr_le q.state
    exact ⟨0, q, by omega, .done q (by omega) hl⟩
  | succ m ih =>
    intro q hn hk hl hc hm
    by_cases hneg : q.cycles.toInt < 0
    · exact ⟨0, q, by omega, .done q hneg hl⟩
    have h0 : 0 ≤ q.cycles.toInt := by omega
    have hb := bound_keep hB hn hk hc
    have hr : q.r717_pixels = false := hb.1
    have dn := dstate_now q hr h0 (by omega)
    have dk := dispatch_state_kept q
    have zq := zr_le q.state
    have zq' := zr_le (dispatch_state q).state
    rcases dstate_dec q hr h0 hc with d | d | d
    · obtain ⟨N, r, hN, R⟩ := ih (dispatch_state q) (dn.trans hn) (dk.trans hk) (by omega) (by omega)
        (by omega)
      exact ⟨N + 1, r, by omega, .step h0 hb R⟩
    · obtain ⟨N, r, hN, R⟩ := ih (dispatch_state q) (dn.trans hn) (dk.trans hk) (by omega) (by omega)
        (by omega)
      exact ⟨N + 1, r, by omega, .step h0 hb R⟩
    · obtain ⟨N, r, hN, R⟩ := runs_after_end L D hL q (dispatch_state q) hb (hE.keep hn hk) dn dk d
      exact ⟨N + 1, r, by omega, .step h0 hb R⟩

/-- Where the run of `Render.update s t` starts. -/
def runStart (s : Core) (t : UInt64) : Core :=
  A s.cc (if (A s.cc s.fb_line (budget s t) s).cycles ≥ 0 then s.ly else s.fb_line) (budget s t) s

/-- **`RunOk` from the measure**: the run starts within the bounds, with a budget below 12000, and
`xpos_end` would restart the line with at most 6 cycles. -/
theorem runOk_of (s : Core) (t : UInt64) (hB : Bound (budget s t) (runStart s t))
    (hE : EndOk (-(2 ^ 61)) (runStart s t)) (hlo : -(2 ^ 61) ≤ (runStart s t).cycles.toInt)
    (hhi : (runStart s t).cycles.toInt < 12000) : RunOk s t := by
  have := zr_le (runStart s t).state
  obtain ⟨N, r, hN, R⟩ := runs_mu (-(2 ^ 61)) _ (by omega) (runStart s t) hB hE 96000 (runStart s t) rfl rfl
    hlo hB.2.1 (by omega)
  exact ⟨N, r, by omega, R⟩

/-! ### `EndOk` from the line timing -/

theorem nm2_toNat (q : Core) (hly : q.ly.toNat < 154) (h1 : 6 * CatchUp.stepN q ≤ q.ly_time.toNat)
    (h2 : q.ly_time.toNat < 2 ^ 62) :
    (next_m2_time q).toNat = q.ly_time.toNat + stepN q *
      (if q.ly.toNat < 143 then 450 else 456 * (154 - q.ly.toNat) + (if q.cgb then 2 else 1)) - 456 * stepN q := by
  have hl8 : q.ly.toUInt64.toNat = q.ly.toNat := UInt8.toNat_toUInt64 _
  have lt : (if q.ly.toUInt64 < VRES - 1 then WE_MASTER_PRIOR.toUInt64
      else 456 * (154 - q.ly.toUInt64) + (we_master_check_ly0 q).toUInt64).toNat =
      (if q.ly.toNat < 143 then 450 else 456 * (154 - q.ly.toNat) + (if q.cgb then 2 else 1)) := by
    by_cases hc : q.ly.toNat < 143
    · have : q.ly.toUInt64 < VRES - 1 := by
        rw [UInt64.lt_iff_toNat_lt, hl8]; exact hc
      rw [if_pos this, if_pos hc]; rfl
    · have : ¬ q.ly.toUInt64 < VRES - 1 := by
        rw [UInt64.lt_iff_toNat_lt, hl8]; exact hc
      rw [if_neg this, if_neg hc]
      have e1 : (154 - q.ly.toUInt64).toNat = 154 - q.ly.toNat := by
        rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hl8]; show q.ly.toNat ≤ 154; omega), hl8]; rfl
      have e2 : (we_master_check_ly0 q).toUInt64.toNat = (if q.cgb then 2 else 1) := by
        unfold we_master_check_ly0; cases q.cgb <;> rfl
      rw [UInt64.toNat_add, UInt64.toNat_mul, e1, e2]
      have : (456 : UInt64).toNat = 456 := rfl
      rw [this]
      have : (if q.cgb then 2 else 1) ≤ 2 := by cases q.cgb <;> decide
      omega
  have hlt : (if q.ly.toNat < 143 then 450 else 456 * (154 - q.ly.toNat) + (if q.cgb then 2 else 1)) ≤ 70224 := by
    have : (if q.cgb then 2 else 1) ≤ 2 := by cases q.cgb <;> decide
    split <;> omega
  unfold next_m2_time
  simp only []
  have hm450 : 450 ≤ (if q.ly.toUInt64 < VRES - 1 then WE_MASTER_PRIOR.toUInt64
      else 456 * (154 - q.ly.toUInt64) + (we_master_check_ly0 q).toUInt64).toNat := by
    have : (if q.cgb then 2 else 1) ≤ 2 := by cases q.cgb <;> decide
    rw [lt]; split <;> omega
  rw [← lt] at hlt ⊢
  generalize (if q.ly.toUInt64 < VRES - 1 then WE_MASTER_PRIOR.toUInt64
      else 456 * (154 - q.ly.toUInt64) + (we_master_check_ly0 q).toUInt64) = m at hlt hm450 ⊢
  have h6 : q.ds = false → 6 ≤ q.ly_time.toNat := fun d => by
    have : stepN q = 1 := by unfold stepN; rw [d]; rfl
    omega
  have h12 : q.ds = true → 12 ≤ q.ly_time.toNat := fun d => by
    have : stepN q = 2 := by unfold stepN; rw [d]; rfl
    omega
  unfold Lycnt.line_time shl_ds stepN
  cases hd : q.ds
  · simp only [Bool.false_eq_true, if_false]
    have := h6 hd
    rw [UInt64.toNat_add, UInt64.toNat_sub]
    show ((2 ^ 64 - 456 + q.ly_time.toNat) % 2 ^ 64 + m.toNat) % 2 ^ 64 = _
    omega
  · simp only [if_true]
    have := h12 hd
    rw [UInt64.toNat_add, UInt64.toNat_sub, UInt64.toNat_add]
    show ((2 ^ 64 - 912 + q.ly_time.toNat) % 2 ^ 64 + (m.toNat + m.toNat) % 2 ^ 64) % 2 ^ 64 = _
    omega

/-- **`EndOk` from the line timing**: the run's clock is at most the LY event and not far behind it. -/
theorem endOk_of (q : Core) (L : Int) (hly : q.ly.toNat < 154) (h1 : 6 * CatchUp.stepN q ≤ q.ly_time.toNat)
    (h2 : q.ly_time.toNat < 2 ^ 61) (hn : q.now.toNat ≤ q.ly_time.toNat)
    (hn' : q.ly_time.toNat ≤ q.now.toNat + 2 ^ 40)
    (hpar : q.ds = true → q.now.toNat % 2 = q.ly_time.toNat % 2) (hL : L ≤ -(2 ^ 42)) : EndOk L q := by
  have hm := nm2_toNat q hly h1 (by omega)
  have hs := stepN_cases q
  have hcg : (if q.cgb then 2 else 1) ≤ 2 ∧ 1 ≤ (if q.cgb then 2 else 1) := by
    cases q.cgb
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
  generalize (if q.cgb then 2 else 1) = w at hm hcg
  have hb : (next_m2_time q).toNat < 2 ^ 62 := by
    rw [hm]; rcases hs with h | h <;> rw [h] <;> split <;> omega
  have hp : q.ds = true → q.now.toNat % 2 = (next_m2_time q).toNat % 2 := by
    intro hd
    have h2' : stepN q = 2 := by unfold stepN; rw [hd]; rfl
    rw [hm, h2', hpar hd]
    split <;> omega
  have e := endBudget_toInt q.ds q.now (next_m2_time q) (by omega) hb hp
  have es : (if q.ds then (2 : Int) else 1) = (stepN q : Int) := by unfold stepN; cases q.ds <;> rfl
  rw [es] at e
  rw [hm] at e
  have hly' : q.ly.toUInt64 = VRES - 1 → q.ly.toNat = 143 := by
    intro h
    have := congrArg UInt64.toNat h
    rw [UInt8.toNat_toUInt64] at this
    exact this
  refine ⟨?_, fun h => ?_, ?_⟩
  · rw [e]; rcases hs with h | h <;> rw [h] <;> split <;> omega
  · have h143 := hly' h
    rw [e]; rcases hs with h | h <;> rw [h] <;> split <;> omega
  · rw [e]; rcases hs with h | h <;> rw [h] <;> split <;> omega

/-- **`RunOk` from the line timing**: a renderer call from a state at rest (`cycles < 0`) to a
target `t` between the renderer's clock and the LY event, which is at most 10000 ahead. -/
theorem runOk_timing (s : Core) (t : UInt64) (hr : s.r717_pixels = false)
    (hc0 : -(2 ^ 60) ≤ s.cycles.toInt) (hc : s.cycles.toInt < 0) (hst : s.now.toNat ≤ t.toNat)
    (htl : t.toNat ≤ s.ly_time.toNat) (hfar : s.ly_time.toNat ≤ s.now.toNat + 10000)
    (hly : s.ly.toNat < 154) (h912 : 6 * CatchUp.stepN s ≤ s.ly_time.toNat) (hbig : s.ly_time.toNat < 2 ^ 61)
    (hpar : s.ds = true → s.now.toNat % 2 = s.ly_time.toNat % 2) : RunOk s t := by
  have hb : budget s t = (t.toNat - s.now.toNat) / stepN s := by
    unfold budget; rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hst)]
  have hs := stepN_cases s
  have hss : stepN s = if s.ds then 2 else 1 := rfl
  have hD : budget s t ≤ 10000 := by rw [hb]; rcases hs with h | h <;> rw [h] <;> omega
  have hD2 : stepN s * budget s t ≤ t.toNat - s.now.toNat := by
    rw [hb]; rcases hs with h | h <;> rw [h] <;> omega
  have hn : (runStart s t).now.toNat = s.now.toNat + (if s.ds then 2 else 1) * budget s t :=
    shl_toNat s.ds s.now (budget s t) (by omega)
  rw [← hss] at hn
  have hcy : (runStart s t).cycles.toInt = s.cycles.toInt + budget s t :=
    A_cycles_toInt _ _ _ s (by omega) (by omega) (by omega)
  have hm := nm2_toNat s hly h912 (by omega)
  have hm' : next_m2_time (runStart s t) = next_m2_time s := rfl
  have hw : (if s.cgb then 2 else 1) ≤ 2 := by
    cases s.cgb
    · decide
    · decide
  generalize (if s.cgb then 2 else 1) = w at hm hw
  have hpar' : s.ds = true → stepN s = 2 := by intro h; rw [hss, h]; rfl
  have hB : Bound (budget s t) (runStart s t) := by
    refine ⟨hr, by omega, by omega, ?_, ?_, ?_, by omega⟩
    · show (if s.ds then 2 else 1) * budget s t ≤ _
      rw [← hss]; omega
    · rw [hm', hm]; rcases hs with h | h <;> rw [h] <;> split <;> omega
    · intro hd
      have h2 := hpar' hd
      rw [hm', hm, hn, h2]
      have := hpar hd
      split <;> omega
  have hE : EndOk (-(2 ^ 61)) (runStart s t) :=
    endOk_of (runStart s t) _ hly h912 (by show s.ly_time.toNat < _; omega)
      (by show _ ≤ s.ly_time.toNat; omega) (by show s.ly_time.toNat ≤ _; omega)
      (by
        intro hd
        have h2 := hpar' hd
        have := hpar hd
        show _ = s.ly_time.toNat % 2
        rw [hn, h2]; omega)
      (by omega)
  exact runOk_of s t hB hE (by omega) (by omega)

end Ratboy.Ppu.CatchUp
