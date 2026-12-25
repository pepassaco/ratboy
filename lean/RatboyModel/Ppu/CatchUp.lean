/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.CatchUpB
namespace Ratboy.Ppu.CatchUp
open Ratboy.Ppu Ratboy.Ppu.Ppu Ratboy.Ppu.Render Ratboy.Ppu.Sprites

/-! ## Splitting a run -/

/-- What the split needs of each state of a run with up to `D` cycles of later budget. -/
def Bound (D : Nat) (q : Core) : Prop :=
  q.r717_pixels = false ∧ q.cycles.toInt < 2 ^ 61 ∧ q.now.toNat + 2 * D < 2 ^ 62 ∧ (if q.ds then 2 else 1) * D ≤ q.now.toNat ∧
  (next_m2_time q).toNat < 2 ^ 62 ∧ (q.ds = true → q.now.toNat % 2 = (next_m2_time q).toNat % 2) ∧
  D < 2 ^ 32

/-- The per-state machine started in `p` stops after `n` states in `r`, every state on the way
satisfying `Bound D`. -/
inductive Runs (L : Int) (D : Nat) : Core → Nat → Core → Prop
  | done (p : Core) : p.cycles.toInt < 0 → L ≤ p.cycles.toInt → Runs L D p 0 p
  | step {p : Core} {n : Nat} {r : Core} : 0 ≤ p.cycles.toInt → Bound D p →
      Runs L D (dispatch_state p) n r → Runs L D p (n + 1) r

theorem Runs.sloop {L D p n r} (h : Runs L D p n r) : CatchUp.sloop n p = r ∧ r.cycles.toInt < 0 := by
  induction h with
  | done p h _ => exact ⟨rfl, h⟩
  | step h0 _ _ ih =>
    refine ⟨?_, ih.2⟩
    have : _ ≥ (0 : Int64) := (ge0 _).mpr h0
    simp only [CatchUp.sloop, if_pos this]
    exact ih.1

theorem Runs.det {L D L' D' p n r n' r'} (h : Runs L D p n r) (h' : Runs L' D' p n' r') :
    r = r' := by
  induction h generalizing n' r' with
  | done p h _ =>
    cases h' with
    | done => rfl
    | step h0 => exact False.elim (by omega)
  | step h0 _ _ ih =>
    cases h' with
    | done _ h => exact False.elim (by omega)
    | step _ _ h' => exact ih h'

theorem cycles_of_A (x y) (d : Nat) (p : Core) (hd : d < 2 ^ 32)
    (h0 : -(2 ^ 62) ≤ (A x y d p).cycles.toInt) (h1 : (A x y d p).cycles.toInt < 2 ^ 61) :
    p.cycles.toInt = (A x y d p).cycles.toInt - d := by
  have td := toInt_nat d (by omega)
  have e : p.cycles = (A x y d p).cycles - d.toUInt64.toInt64 :=
    (Int64.add_sub_cancel _ _).symm
  rw [e, Int64.toInt_sub, td, Int.bmod_eq_of_le] <;> omega

theorem shl_back (x y) (d D : Nat) (p : Core) (h : Bound D (A x y d p)) (hd : d ≤ D) :
    (A x y d p).now.toNat = p.now.toNat + (if p.ds then 2 else 1) * d := by
  obtain ⟨_, _, h1, h2, _, _, h3⟩ := h
  rw [show (A x y d p).ds = p.ds from rfl] at h2
  have e : d.toUInt64.toNat = d := by
    simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  have hn : (A x y d p).now = p.now + shl_ds p d.toUInt64 := rfl
  have hlt := p.now.toNat_lt
  rw [hn] at h1 h2 ⊢
  unfold shl_ds at h1 h2 ⊢
  cases hds : p.ds <;> simp only [hds, Bool.false_eq_true, if_false, if_true, UInt64.toNat_add, e] at h1 h2 ⊢ <;> omega

/-- The bounds of the state before `d` cycles were added. -/
theorem Bound_back (x y) (d D : Nat) (p : Core) (h : Bound D (A x y d p)) (hd : d ≤ D)
    (hc : p.cycles.toInt < 2 ^ 61) : XOk d p ∧ Bound (D - d) p := by
  have hn := shl_back x y d D p h hd
  obtain ⟨hr, _, h1, h2, h3, h4, h5⟩ := h
  rw [show (A x y d p).ds = p.ds from rfl] at h2
  have hm : next_m2_time (A x y d p) = next_m2_time p := rfl
  rw [hm] at h3 h4
  have hpar : p.ds = true → p.now.toNat % 2 = (next_m2_time p).toNat % 2 := by
    intro hds
    have := h4 hds
    rw [hn] at this
    simp only [hds, if_true] at this
    omega
  have hs : (if p.ds then 2 else 1) = 1 ∨ (if p.ds then 2 else 1) = 2 := by
    split <;> simp
  refine ⟨Or.inr ⟨?_, h3, hpar, by omega⟩, hr, hc, ?_, ?_, h3, hpar, by omega⟩
  all_goals rcases hs with hs | hs <;> rw [hs] at hn h2 <;> (try rw [hs]) <;> omega

/-- Splitting a run of the per-state machine: run with `d` cycles less, add them, run again. -/
theorem runs_split {L D q N r} (h : Runs L D q N r) (x y) (d : Nat) (p : Core) (hq : q = A x y d p)
    (hd : d ≤ D) (hr : p.r717_pixels = false) (hL : -(2 ^ 62) ≤ L) (hL' : L ≤ -1) (hD : D < 2 ^ 32) :
    ∃ r1 m m2, m ≤ N ∧ Runs (L - d) (D - d) p m r1 ∧ m2 ≤ N ∧ Runs L D (A x y d r1) m2 r := by
  induction h generalizing p with
  | done q h0 h1 =>
    subst hq
    have hc := cycles_of_A x y d p (by omega) (by omega) (by omega)
    exact ⟨p, 0, 0, Nat.le_refl _, .done p (by omega) (by omega), Nat.le_refl _, .done _ h0 h1⟩
  | @step q n r h0 hb hrun ih =>
    subst hq
    have hb1 : (A x y d p).cycles.toInt < 2 ^ 61 := hb.2.1
    have hc := cycles_of_A x y d p (by omega) (by omega) hb1
    by_cases hp : p.cycles.toInt < 0
    · exact ⟨p, 0, n + 1, Nat.zero_le _, .done p hp (by omega), Nat.le_refl _, .step h0 hb hrun⟩
    have hp0 : 0 ≤ p.cycles.toInt := by omega
    obtain ⟨hX, hbp⟩ := Bound_back x y d D p hb hd (by omega)
    rcases dstate_step x y d (by omega) p hr hX hp0 (by omega) with hs | ⟨a, b, c, _, hnow, hk, g⟩
    · have hr' : (dispatch_state p).r717_pixels = false := r717_of_kept (dispatch_state_kept p) hr
      obtain ⟨r1, m, m2, i1, i2, i3, i4⟩ := ih (dispatch_state p) hs hr'
      exact ⟨r1, m + 1, m2, by omega, .step hp0 hbp i2, by omega, i4⟩
    · refine ⟨dispatch_state p, 1, n + 1, by omega,
        .step hp0 hbp (.done _ ((lt0 _).mp a) (by omega)), Nat.le_refl _, ?_⟩
      have hr' : (dispatch_state p).r717_pixels = false := r717_of_kept hk hr
      have hA := A_cycles_toInt x y d (dispatch_state p) (by omega) (by omega)
        (by have := (lt0 _).mp a; omega)
      have hds : (dispatch_state p).ds = p.ds := ds_of_kept hk
      have hn : (A x y d (dispatch_state p)).now = (A x y d p).now := by
        show _ + shl_ds _ _ = _ + shl_ds _ _
        unfold shl_ds; rw [hnow, hds]
      have hm : next_m2_time (A x y d (dispatch_state p)) = next_m2_time (A x y d p) := by
        show next_m2_time (dispatch_state p) = next_m2_time p
        have hv := congrArg Kept.view hk
        have h2 : (dispatch_state p).ly = p.ly := congrArg LcdView.ly hv
        have h3 : (dispatch_state p).ly_time = p.ly_time := congrArg LcdView.ly_time hv
        have h4 : (dispatch_state p).cgb = p.cgb := congrArg LcdView.cgb hv
        simp only [next_m2_time, Lycnt.line_time, shl_ds, we_master_check_ly0, hds, h2, h3, h4]
      refine .step c ?_ (g ▸ hrun)
      have := (lt0 _).mp a
      obtain ⟨_, _, b3, b4, b5, b6, b7⟩ := hb
      refine ⟨hr', by omega, by rw [hn]; exact b3, by rw [hn, show (A x y d (dispatch_state p)).ds = p.ds from hds]; exact b4, by rw [hm]; exact b5, ?_, b7⟩
      rw [hn, hm]
      show (dispatch_state p).ds = true → _
      rw [hds]; exact b6

/-! ## The fast paths -/

/-- What the split assumes of the fast paths, in state `s`: a fast path that applies does exactly
what some (positive) number of states of the per-state machine does. -/
def FastOk (s : Core) : Prop :=
  ∀ t, Fast.tile_state s = (t, true) → ∃ k, 0 < k ∧ t = sloop k s

/-- `FastOk` in every state the per-state machine reaches from `s`. -/
def FastRun (s : Core) : Prop := ∀ j, FastOk (sloop j s)

theorem sloop_halted (n : Nat) (s : Core) (h : s.cycles.toInt < 0) : sloop n s = s := by
  cases n with
  | zero => rfl
  | succ n =>
    have : ¬ s.cycles ≥ 0 := by intro c; have := (ge0 _).mp c; omega
    simp only [sloop, if_neg this]

theorem sloop_add (a b : Nat) (s : Core) : sloop (a + b) s = sloop b (sloop a s) := by
  induction a generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [sloop]
    split
    · exact ih _
    · rename_i h
      have : s.cycles.toInt < 0 := by have := mt (ge0 _).mpr h; omega
      rw [sloop_halted b s this]

theorem sloop_r717 (n : Nat) (s : Core) (h : s.r717_pixels = false) : (sloop n s).r717_pixels = false := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih =>
    simp only [sloop]
    split
    · exact ih _ (r717_of_kept (dispatch_state_kept s) h)
    · exact h

theorem run_loop_halted (n : Nat) (s : Core) (h : s.cycles.toInt < 0) : run_loop n s = s := by
  cases n with
  | zero => rfl
  | succ n =>
    have : ¬ s.cycles ≥ 0 := by intro c; have := (ge0 _).mp c; omega
    simp only [run_loop, if_neg this]

/-- With `FastRun`, `run` (with the fast paths) is the per-state machine. -/
theorem run_loop_eq_sloop : ∀ (fuel m : Nat) (s : Core), s.r717_pixels = false → FastRun s →
    (sloop m s).cycles.toInt < 0 → m ≤ fuel → run_loop fuel s = sloop m s := by
  intro fuel
  induction fuel with
  | zero =>
    intro m s _ _ _ hm
    have : m = 0 := by omega
    subst this; rfl
  | succ fuel ih =>
    intro m s hr hf hend hm
    by_cases h : s.cycles.toInt < 0
    · rw [run_loop_halted _ _ h, sloop_halted _ _ h]
    have hc : s.cycles ≥ 0 := (ge0 _).mpr (by omega)
    have key : ∀ k, 0 < k → run_loop fuel (sloop k s) = sloop m s := by
      intro k hk
      have e : sloop m s = sloop (m - k) (sloop k s) := by
        rw [← sloop_add]
        by_cases hkm : k ≤ m
        · rw [Nat.add_sub_cancel' hkm]
        · have : m - k = 0 := by omega
          rw [this, Nat.add_zero]
          obtain ⟨j, rfl⟩ : ∃ j, k = m + j := ⟨k - m, by omega⟩
          rw [sloop_add, sloop_halted j _ hend]
      rw [e]
      refine ih (m - k) (sloop k s) (sloop_r717 _ _ hr) (fun j => ?_) (e ▸ hend) (by omega)
      rw [← sloop_add]; exact hf _
    simp only [run_loop, if_pos hc]
    unfold dispatch
    simp only [hr, Bool.not_false, if_true]
    split
    · rename_i hfast
      obtain ⟨k, hk, he⟩ := hf 0 (Fast.tile_state s).1 (Prod.ext rfl hfast)
      rw [he]; exact key k hk
    · have : dispatch_state s = sloop 1 s := by simp only [sloop, if_pos hc]
      rw [this]; exact key 1 (by omega)

theorem run_eq {L D s n r} (h : Runs L D s n r) (hr : s.r717_pixels = false) (hf : FastRun s)
    (hn : n ≤ 100000) : Render.run s = r := by
  have e := h.sloop
  unfold Render.run
  rw [run_loop_eq_sloop 100000 n s hr hf (by rw [e.1]; exact e.2) hn, e.1]

/-! ## `Render.update` -/

/-- The state `Render.update z t` hands to `run`: clock and budget brought to `t`. -/
def runIn (z : Core) (t : UInt64) : Core :=
  let diff := (t - z.now).toInt64
  let cycles := if z.ds then diff >>> 1 else diff
  { z with now := z.now + shl_ds z cycles.toUInt64, cycles := z.cycles + cycles, fb_line := z.ly }

theorem budget_of (ds : Bool) (a : UInt64) (h : a.toNat < 2 ^ 62) :
    (if ds then a.toInt64 >>> 1 else a.toInt64)
      = (a.toNat / (if ds then 2 else 1)).toUInt64.toInt64 := by
  have t1 := toInt_small a h
  have t2 := toInt_nat (a.toNat / (if ds then 2 else 1)) (by split <;> omega)
  apply Int64.toInt.inj
  rw [t2]
  cases ds
  · simp only [Bool.false_eq_true, if_false, t1, Nat.div_one]
  · simp only [if_true]
    have h2 : (a >>> 1).toNat = a.toNat / 2 := by
      rw [UInt64.toNat_shiftRight]
      show a.toNat >>> (1 % 64) = _
      rw [Nat.shiftRight_eq_div_pow]
    have e' : a.toInt64 >>> 1 = (a >>> 1).toInt64 := by
      apply Int64.toBitVec_inj.mp
      rw [Int64.toBitVec_shiftRight]
      show BitVec.ofInt 64 (a.toInt64.toInt >>> (1 : Nat)) = (a >>> 1).toBitVec
      rw [t1, show (a.toNat : Int) >>> (1 : Nat) = ((a.toNat / 2 : Nat) : Int) by
        rw [Int.shiftRight_eq_div_pow]; omega, BitVec.ofInt_natCast]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat]
      show _ = (a >>> 1).toNat
      rw [h2]; omega
    rw [e', toInt_small _ (by rw [h2]; omega), h2]

theorem update_eq (z : Core) (t : UInt64) (c : Nat) (h : (t - z.now).toNat < 2 ^ 62)
    (hc : (t - z.now).toNat / (if z.ds then 2 else 1) = c) :
    Render.update z t = (if (A z.cc z.fb_line c z).cycles ≥ 0 then Render.run (A z.cc z.ly c z)
      else A z.cc z.fb_line c z) ∧ runIn z t = A z.cc z.ly c z := by
  have e := budget_of z.ds _ h
  rw [hc] at e
  constructor
  · unfold Render.update
    simp only [e]
    rfl
  · unfold runIn
    simp only [e]
    rfl

theorem A_A (x y x' y') (m d : Nat) (p : Core) (h : m + d < 2 ^ 62) :
    A x y d (A x' y' m p) = A x y (m + d) p := by
  have hn : (m + d).toUInt64 = m.toUInt64 + d.toUInt64 := by
    apply UInt64.toNat_inj.mp
    simp only [Nat.toUInt64_eq, UInt64.toNat_add, UInt64.toNat_ofNat']
    omega
  have hs : ∀ a b : UInt64, shl_ds p (a + b) = shl_ds p a + shl_ds p b := by
    intro a b
    unfold shl_ds
    split
    · apply UInt64.toNat_inj.mp
      simp only [UInt64.toNat_add]
      omega
    · rfl
  have hi : (m + d).toUInt64.toInt64 = m.toUInt64.toInt64 + d.toUInt64.toInt64 := by
    rw [hn]; rfl
  unfold A W
  simp only [hn, hs]
  congr 1
  · show p.now + shl_ds p m.toUInt64 + shl_ds p d.toUInt64 = _
    rw [UInt64.add_assoc]
  · rw [← hn, hi, Int64.add_assoc]

/-! ## `catch_up n` is `n` dots, LCD on, renderer and no events -/

theorem cdots_succ (n : Nat) (c : Core) : cdots (n + 1) c = (dot_core (cdots n c) Video.new).1 := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    show cdots (n + 1) (dot_core c Video.new).1 = _
    rw [ih]; rfl

theorem flush_idle (p : Core) (v : Video) (h : p.pend_n = 0) : flush p v = (p, v) := by
  have : flush_go 256 0 p v = (p, v) := by
    unfold flush_go
    rw [h, if_neg (by simp)]
  unfold flush
  rw [this]
  show ({ p with pend_n := 0 }, v) = (p, v)
  rw [← h]

theorem dot_core_run (c : Core) (s : Nat) (hs : (if c.ds then (2 : UInt64) else 1) = s.toUInt64)
    (hl : ¬ c.lcdc &&& 0x80 = 0) (hcc : c.cc + s.toUInt64 < c.ev_next) (hr : c.r717_pixels = false)
    (hp : c.pend_n = 0) (z : Core)
    (hz : z = { c with hblank_edge := false, vblank_edge := false, cc := c.cc + s.toUInt64 }) :
    (dot_core c Video.new).1 = Render.update z (c.cc + s.toUInt64) := by
  have h1 : (Render.update z (c.cc + s.toUInt64)).pend_n = 0 := by
    have := (update_pend z (c.cc + s.toUInt64) (by rw [hz]; exact hr)).1
    rw [this, hz]; exact hp
  have hl' : (c.lcdc &&& 0x80 == 0) = false := by simpa using hl
  unfold dot_core
  simp only [hs, hl', Bool.false_eq_true, if_false, if_pos hcc, ← hz] 
  rw [flush_idle _ _ h1]

/-- The hypotheses on the start state. -/
structure Idle (p : Core) (n s : Nat) : Prop where
  lcd : ¬ p.lcdc &&& 0x80 = 0
  step : (if p.ds then (2 : UInt64) else 1) = s.toUInt64
  noEvent : p.cc.toNat + s * n < p.ev_next.toNat
  pixels : p.r717_pixels = false
  pend : p.pend_n = 0
  lag : p.now.toNat ≤ p.cc.toNat
  near : p.cc.toNat - p.now.toNat < 2 ^ 31
  short : n < 2 ^ 31

def noEdges (p : Core) : Core := { p with hblank_edge := false, vblank_edge := false }

/-! ### What a run keeps -/

theorem sloop_kept (n : Nat) (s : Core) : (sloop n s).kept = s.kept := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [sloop]
    split
    · exact (ih _).trans (dispatch_state_kept s)
    · rfl

theorem A_self (p : Core) : A p.cc p.fb_line 0 p = p := by
  have h : shl_ds p (0 : Nat).toUInt64 = 0 := by unfold shl_ds; split <;> rfl
  have z : p.cycles + (0 : Nat).toUInt64.toInt64 = p.cycles := Int64.add_zero _
  unfold A
  rw [h, z, UInt64.add_zero]
  rfl

theorem dstate_fb (p : Core) (hr : p.r717_pixels = false) (h0 : 0 ≤ p.cycles.toInt)
    (h1 : p.cycles.toInt < 2 ^ 62) : (dispatch_state p).fb_line = p.fb_line := by
  rcases dstate_step p.cc p.fb_line 0 (by omega) p hr (Or.inl rfl) h0 h1 with h | ⟨a, _, c, _⟩
  · rw [A_self] at h
    have e := congrArg Core.fb_line h
    exact e
  · have := (lt0 _).mp a
    have e : (A p.cc p.fb_line 0 (dispatch_state p)).cycles = (dispatch_state p).cycles :=
      Int64.add_zero _
    rw [e] at c; omega

theorem Runs.keeps {L D s n r} (h : Runs L D s n r) (hr : s.r717_pixels = false) :
    r.kept = s.kept ∧ r.now = s.now ∧ r.fb_line = s.fb_line := by
  refine ⟨?_, ?_⟩
  · rw [← h.sloop.1]; exact sloop_kept _ _
  induction h with
  | done => exact ⟨rfl, rfl⟩
  | step h0 hb _ ih =>
    have h1 := hb.2.1
    have i := ih (r717_of_kept (dispatch_state_kept _) hr)
    exact ⟨i.1.trans (dstate_now _ hr h0 (by omega)), i.2.trans (dstate_fb _ hr h0 (by omega))⟩

theorem Runs.start {L D s n r} (h : Runs L D s n r) (hL : -(2 ^ 62) ≤ L) :
    -(2 ^ 62) ≤ s.cycles.toInt ∧ s.cycles.toInt < 2 ^ 61 := by
  cases h with
  | done _ h h' => exact ⟨by omega, by omega⟩
  | step h0 hb _ => have := hb.2.1; exact ⟨by omega, by omega⟩

theorem update_runs {L D n z t c m r} (e : Render.update z t =
      (if (A z.cc z.fb_line c z).cycles ≥ 0 then Render.run (A z.cc z.ly c z) else A z.cc z.fb_line c z))
    (h : Runs L D (A z.cc (if (A z.cc z.fb_line c z).cycles ≥ 0 then z.ly else z.fb_line) c z) m r)
    (hr : z.r717_pixels = false) (hf : FastRun (A z.cc z.ly c z)) (hm : m ≤ n) (hn : n ≤ 100000) :
    Render.update z t = r := by
  rw [e]
  by_cases hc : (A z.cc z.fb_line c z).cycles ≥ 0
  · rw [if_pos hc] at h ⊢
    exact run_eq h hr hf (by omega)
  · rw [if_neg hc] at h ⊢
    have hlt : (A z.cc z.fb_line c z).cycles.toInt < 0 := by
      have := mt (ge0 _).mpr hc; omega
    have := h.sloop.1
    rw [sloop_halted _ _ hlt] at this
    exact this

theorem noEdges_eq (c : Core) (h : c.hblank_edge = false) (v : c.vblank_edge = false) :
    noEdges c = c := by
  cases c
  simp only at h v
  subst h v
  rfl

/-! ### The dots -/

/-- **LCD on, no events, the renderer running.** After `k` dots the core is where the per-state
machine stops when started once with the budget of all `k` dots. -/
theorem cdots_update (p : Core) (n s : Nat) (hs : s = stepN p) (I : Idle p n s)
    (b : Nat) (hb : b = (p.cc.toNat - p.now.toNat) / s)
    (y : UInt8) (N : Nat) (rN : Core) (hN : N ≤ 100000)
    (hy : y = if (A (p.cc + (s * n).toUInt64) p.fb_line (b + n) (noEdges p)).cycles ≥ 0 then p.ly else p.fb_line)
    (hrun : Runs (-(2 ^ 61)) n (A (p.cc + (s * n).toUInt64) y (b + n) (noEdges p)) N rN)
    (hfast : ∀ k, k < n → FastRun (runIn
      { noEdges (cdots k p) with cc := p.cc + (s * (k + 1)).toUInt64 } (p.cc + (s * (k + 1)).toUInt64))) :
    ∀ k, 0 < k → k ≤ n → ∀ m r L D, Runs L D (A (p.cc + (s * k).toUInt64)
        (if (A (p.cc + (s * k).toUInt64) p.fb_line (b + k) (noEdges p)).cycles ≥ 0 then p.ly else p.fb_line)
        (b + k) (noEdges p)) m r → cdots k p = r := by
  have hs2 : s = 1 ∨ s = 2 := hs ▸ stepN_cases p
  have hbs : s * b ≤ p.cc.toNat - p.now.toNat ∧ p.cc.toNat - p.now.toNat < s * b + s := by
    rcases hs2 with h | h <;> rw [hb, h] <;> exact ⟨by omega, by omega⟩
  have hb31 : b < 2 ^ 31 := by
    have := I.near
    rcases hs2 with h | h <;> rw [h] at hbs <;> omega
  have hsn : p.cc.toNat + s * n < 2 ^ 64 := by
    have := I.noEvent
    have := p.ev_next.toNat_lt
    omega
  have hn31 := I.short
  -- the clock of dot `k`
  have ht : ∀ k, k ≤ n → (p.cc + (s * k).toUInt64).toNat = p.cc.toNat + s * k := by
    intro k hk
    have : s * k ≤ s * n := Nat.mul_le_mul_left s hk
    simp only [Nat.toUInt64_eq, UInt64.toNat_add, UInt64.toNat_ofNat']
    omega
  have hdsz : ∀ q : Core, q.ds = p.ds → (if q.ds then (2 : UInt64) else 1) = s.toUInt64 := by
    intro q h; rw [h]; exact I.step
  have hdsn : ∀ q : Core, q.ds = p.ds → (if q.ds then 2 else 1) = s := by
    intro q h; rw [h, hs]; rfl
  -- the traces of the smaller budgets
  have traces : ∀ k, k ≤ n → ∀ y' : UInt8, y' = (if (A (p.cc + (s * n).toUInt64) p.fb_line (b + n) (noEdges p)).cycles ≥ 0 then p.ly else p.fb_line) →
      ∀ z : UInt8, ∃ m r, m ≤ N ∧ Runs (-(2 ^ 61) - (n - k : Nat)) k
        (A (p.cc + (s * k).toUInt64) z (b + k) (noEdges p)) m r := by
    intro k hk _ _ z
    have e : A (p.cc + (s * n).toUInt64) y (b + n) (noEdges p)
        = A (p.cc + (s * n).toUInt64) y (n - k) (A (p.cc + (s * k).toUInt64) z (b + k) (noEdges p)) := by
      rw [A_A _ _ _ _ _ _ _ (by omega)]
      congr 1; omega
    obtain ⟨r1, m, _, hm, h1, _, _⟩ := runs_split hrun _ _ (n - k) _ e (by omega) I.pixels
      (by omega) (by omega) (by omega)
    have en : n - (n - k) = k := by omega
    rw [en] at h1
    exact ⟨m, r1, hm, h1⟩
  intro k
  induction k with
  | zero => intro h; exact False.elim (Nat.lt_irrefl 0 h)
  | succ k ih =>
    intro _ hk m r L D htr
    -- the trace of this budget, with the step count bounded
    obtain ⟨m', r', hm', h'⟩ := traces (k + 1) hk y hy
      (if (A (p.cc + (s * (k + 1)).toUInt64) p.fb_line (b + (k + 1)) (noEdges p)).cycles ≥ 0 then p.ly else p.fb_line)
    have er := Runs.det htr h'
    subst er
    clear htr
    rw [cdots_succ]
    have hf := hfast k (by omega)
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · subst hk0
      clear ih
      have hcc : p.cc + s.toUInt64 = p.cc + (s * (0 + 1)).toUInt64 := by
        rw [Nat.zero_add, Nat.mul_one]
      have hev : p.cc + s.toUInt64 < p.ev_next := by
        rw [hcc, UInt64.lt_iff_toNat_lt, ht _ hk]
        have := I.noEvent
        have : s * (0 + 1) ≤ s * n := Nat.mul_le_mul_left s hk
        omega
      show (dot_core p Video.new).1 = r
      rw [dot_core_run p s I.step I.lcd hev I.pixels I.pend
        { noEdges p with cc := p.cc + (s * (0 + 1)).toUInt64 } (by rw [hcc]; rfl), hcc]
      have hz : (p.cc + (s * (0 + 1)).toUInt64 - p.now).toNat = p.cc.toNat + s - p.now.toNat := by
        have h1 := ht (0 + 1) hk
        have := I.lag
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]
        omega
      have u := update_eq { noEdges p with cc := p.cc + (s * (0 + 1)).toUInt64 }
        (p.cc + (s * (0 + 1)).toUInt64) (b + (0 + 1))
        (by show (p.cc + (s * (0 + 1)).toUInt64 - p.now).toNat < 2 ^ 62
            have := I.near
            rw [hz]; omega)
        (by show (p.cc + (s * (0 + 1)).toUInt64 - p.now).toNat / (if p.ds then 2 else 1) = b + (0 + 1)
            have := I.lag
            rw [hz, hdsn p rfl, hb, show p.cc.toNat + s - p.now.toNat = (p.cc.toNat - p.now.toNat) + s by omega,
              Nat.add_div_right _ (by omega)])
      refine update_runs u.1 h' I.pixels ?_ hm' hN
      change FastRun (runIn { noEdges p with cc := p.cc + (s * (0 + 1)).toUInt64 } (p.cc + (s * (0 + 1)).toUInt64)) at hf
      rw [u.2] at hf
      exact hf
    · -- the state after `k` dots
      obtain ⟨mk, rk, hmk, hk'⟩ := traces k (by omega) y hy
        (if (A (p.cc + (s * k).toUInt64) p.fb_line (b + k) (noEdges p)).cycles ≥ 0 then p.ly else p.fb_line)
      have ek := ih hk0 (by omega) mk rk _ _ hk'
      clear ih
      rw [ek] at hf ⊢
      have kp := hk'.keeps (show (A (p.cc + (s * k).toUInt64) _ (b + k) (noEdges p)).r717_pixels = false from I.pixels)
      have hv := congrArg Kept.view kp.1
      have vcc : rk.cc = p.cc + (s * k).toUInt64 := congrArg LcdView.cc hv
      have vds : rk.ds = p.ds := congrArg LcdView.ds hv
      have vlcd : rk.lcdc = p.lcdc := congrArg LcdView.lcdc hv
      have vev : rk.ev_next = p.ev_next := congrArg LcdView.ev_next hv
      have vr : rk.r717_pixels = false := (congrArg LcdView.r717_pixels hv).trans I.pixels
      have vly : rk.ly = p.ly := congrArg LcdView.ly hv
      have vh : rk.hblank_edge = false := congrArg LcdView.hblank_edge hv
      have vv : rk.vblank_edge = false := congrArg LcdView.vblank_edge hv
      have vp : rk.pend_n = 0 := by
        have h := congrArg Kept.pend kp.1
        have vr' : (A (p.cc + (s * k).toUInt64) (if (A (p.cc + (s * k).toUInt64) p.fb_line (b + k) (noEdges p)).cycles ≥ 0 then p.ly else p.fb_line) (b + k) (noEdges p)).r717_pixels = false := I.pixels
        simp only [Core.kept, vr, vr', Bool.false_eq_true, if_false, Option.some.injEq, Prod.mk.injEq] at h
        exact h.1.trans I.pend
      have vne : noEdges rk = rk := noEdges_eq rk vh vv
      have htk : rk.cc + s.toUInt64 = p.cc + (s * (k + 1)).toUInt64 := by
        rw [vcc, UInt64.add_assoc]
        congr 1
        apply UInt64.toNat_inj.mp
        have : s * (k + 1) ≤ s * n := Nat.mul_le_mul_left s hk
        rw [Nat.mul_add, Nat.mul_one] at this ⊢
        simp only [Nat.toUInt64_eq, UInt64.toNat_add, UInt64.toNat_ofNat']
        omega
      have hev : rk.cc + s.toUInt64 < rk.ev_next := by
        rw [htk, vev, UInt64.lt_iff_toNat_lt, ht _ hk]
        have := I.noEvent
        have : s * (k + 1) ≤ s * n := Nat.mul_le_mul_left s hk
        omega
      rw [dot_core_run rk s (hdsz rk vds) (by rw [vlcd]; exact I.lcd) hev vr vp
        { noEdges rk with cc := p.cc + (s * (k + 1)).toUInt64 } (by rw [htk]; rfl), htk]
      have vnow : rk.now.toNat = p.now.toNat + s * (b + k) := by
        have hb0 := (hk'.start (by omega))
        have e1 : rk.now = p.now + shl_ds p (b + k).toUInt64 := kp.2.1
        rw [e1]
        have e : (b + k).toUInt64.toNat = b + k := by
          simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
          exact Nat.mod_eq_of_lt (by omega)
        have h1 := ht k (by omega)
        have h2 : s * (b + k) = s * b + s * k := Nat.mul_add _ _ _
        have h3 := I.lag
        have h4 := p.cc.toNat_lt
        have h7 : s * k ≤ s * n := Nat.mul_le_mul_left s (by omega)
        have h5 : p.now.toNat + s * (b + k) < 2 ^ 64 := by omega
        have h6 := hdsn p rfl
        unfold shl_ds
        cases hd : p.ds <;> simp only [hd, Bool.false_eq_true, if_false, if_true, UInt64.toNat_add, e] at h6 ⊢ <;>
          subst h6 <;> omega
      have hz : (p.cc + (s * (k + 1)).toUInt64 - rk.now).toNat
          = (p.cc.toNat - p.now.toNat - s * b) + s := by
        have h1 := ht (k + 1) hk
        have h2 : s * (b + k) = s * b + s * k := Nat.mul_add _ _ _
        have h3 : s * (k + 1) = s * k + s := by rw [Nat.mul_add, Nat.mul_one]
        have := I.lag
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1, vnow]
        omega
      have u := update_eq { noEdges rk with cc := p.cc + (s * (k + 1)).toUInt64 }
        (p.cc + (s * (k + 1)).toUInt64) 1
        (by show (p.cc + (s * (k + 1)).toUInt64 - rk.now).toNat < 2 ^ 62
            rw [hz]; omega)
        (by show (p.cc + (s * (k + 1)).toUInt64 - rk.now).toNat / (if rk.ds then 2 else 1) = 1
            rw [hz, hdsn rk vds, Nat.add_div_right _ (by omega), Nat.div_eq_of_lt (by omega)])
      change FastRun (runIn { noEdges rk with cc := p.cc + (s * (k + 1)).toUInt64 } (p.cc + (s * (k + 1)).toUInt64)) at hf
      rw [u.2] at hf
      rw [vne] at u hf ⊢
      have vfb : rk.fb_line = (if (A (p.cc + (s * k).toUInt64) p.fb_line (b + k) (noEdges p)).cycles ≥ 0 then p.ly else p.fb_line) := kp.2.2
      by_cases hq : (A (p.cc + (s * k).toUInt64) p.fb_line (b + k) (noEdges p)).cycles ≥ 0
      case neg =>
        -- the renderer has not caught up yet: `rk` is the start state itself
        rw [if_neg hq] at hk' vfb
        have hlt : (A (p.cc + (s * k).toUInt64) p.fb_line (b + k) (noEdges p)).cycles.toInt < 0 := by
          have := mt (ge0 _).mpr hq; omega
        have erk : A (p.cc + (s * k).toUInt64) p.fb_line (b + k) (noEdges p) = rk := by
          have := hk'.sloop.1
          rwa [sloop_halted _ _ hlt] at this
        have eA : ∀ z : UInt8, A (p.cc + (s * (k + 1)).toUInt64) z 1
            { rk with cc := p.cc + (s * (k + 1)).toUInt64 }
            = A (p.cc + (s * (k + 1)).toUInt64) z (b + (k + 1)) (noEdges p) := by
          intro z
          show A (p.cc + (s * (k + 1)).toUInt64) z 1 rk = _
          rw [← erk, A_A _ _ _ _ _ _ _ (by omega)]
          rfl
        have u1 := u.1
        simp only [eA] at u1 hf
        rw [u1]
        try simp only [vfb, vly]
        try rw [vfb] 
        try rw [vly]
        try rw [vly] at hf
        by_cases hc : (A (p.cc + (s * (k + 1)).toUInt64) p.fb_line (b + (k + 1)) (noEdges p)).cycles ≥ 0
        · rw [if_pos hc] at h' ⊢
          exact run_eq h' I.pixels hf (by omega)
        · rw [if_neg hc] at h' ⊢
          have hlt : (A (p.cc + (s * (k + 1)).toUInt64) p.fb_line (b + (k + 1)) (noEdges p)).cycles.toInt < 0 := by
            have := mt (ge0 _).mpr hc; omega
          have := h'.sloop.1
          rwa [sloop_halted _ _ hlt] at this
      case pos =>
        rw [if_pos hq] at hk' vfb
        have eA : ∀ z : UInt8, A (p.cc + (s * (k + 1)).toUInt64) z (b + (k + 1)) (noEdges p)
            = A (p.cc + (s * (k + 1)).toUInt64) z 1
                (A (p.cc + (s * k).toUInt64) p.ly (b + k) (noEdges p)) := by
          intro z
          rw [A_A _ _ _ _ _ _ _ (by omega)]
          rfl
        have hc : (A (p.cc + (s * (k + 1)).toUInt64) p.fb_line (b + (k + 1)) (noEdges p)).cycles ≥ 0 := by
          have hst := h'.start (by omega)
          have e1 : (A (p.cc + (s * (k + 1)).toUInt64) (if (A (p.cc + (s * (k + 1)).toUInt64) p.fb_line (b + (k + 1)) (noEdges p)).cycles ≥ 0 then p.ly else p.fb_line) (b + (k + 1)) (noEdges p)).cycles
              = (A (p.cc + (s * (k + 1)).toUInt64) p.fb_line (b + (k + 1)) (noEdges p)).cycles := rfl
          rw [e1, eA] at hst
          have := cycles_of_A _ _ 1 _ (by omega) hst.1 hst.2
          have e2 : (A (p.cc + (s * k).toUInt64) p.ly (b + k) (noEdges p)).cycles
              = (A (p.cc + (s * k).toUInt64) p.fb_line (b + k) (noEdges p)).cycles := rfl
          rw [e2] at this
          have h0 := (ge0 _).mp hq
          rw [eA]
          exact (ge0 _).mpr (by omega)
        rw [if_pos hc, eA] at h'
        obtain ⟨r1, m1, m2, _, h1, hm2, h2⟩ := runs_split h' _ _ 1 _ rfl (by omega)
          (show (A (p.cc + (s * k).toUInt64) p.ly (b + k) (noEdges p)).r717_pixels = false from I.pixels)
          (by omega) (by omega) (by omega)
        have e1 : r1 = rk := Runs.det h1 hk'
        rw [e1] at h2
        have u1 := u.1
        rw [u1]
        have vly' : ({ rk with cc := p.cc + (s * (k + 1)).toUInt64 } : Core).ly = p.ly := vly
        have vfb' : ({ rk with cc := p.cc + (s * (k + 1)).toUInt64 } : Core).fb_line = p.ly := vfb
        rw [vly', vfb']
        rw [vly'] at hf
        change FastRun (A (p.cc + (s * (k + 1)).toUInt64) p.ly 1 rk) at hf
        change (if (A (p.cc + (s * (k + 1)).toUInt64) p.ly 1 rk).cycles ≥ 0
          then Render.run (A (p.cc + (s * (k + 1)).toUInt64) p.ly 1 rk)
          else A (p.cc + (s * (k + 1)).toUInt64) p.ly 1 rk) = r
        by_cases hc' : (A (p.cc + (s * (k + 1)).toUInt64) p.ly 1 rk).cycles ≥ 0
        · rw [if_pos hc']
          exact run_eq h2 vr hf (by omega)
        · rw [if_neg hc']
          have hlt : (A (p.cc + (s * (k + 1)).toUInt64) p.ly 1 rk).cycles.toInt < 0 := by
            have := mt (ge0 _).mpr hc'; omega
          have := h2.sloop.1
          rwa [sloop_halted _ _ hlt] at this

/-- **`catch_up n` is `n` dots** with the LCD on and no event inside the `n` dots, the renderer
running. `hrun`: the per-state machine, given the whole budget, stops within `run`'s fuel.
`hall`, `hfast`: the fast paths agree with the per-state machine in the runs `catch_up` and the
`dot`s start. -/
theorem catch_up_idle (p : Ppu) (n : Nat) (v : Video) (s : Nat) (hs : s = stepN p.toCore)
    (hn : 0 < n) (I : Idle p.toCore n s)
    (b : Nat) (hb : b = (p.cc.toNat - p.now.toNat) / s)
    (y : UInt8) (N : Nat) (rN : Core) (hN : N ≤ 100000)
    (hy : y = if (A (p.cc + (s * n).toUInt64) p.fb_line (b + n) (noEdges p.toCore)).cycles ≥ 0
      then p.ly else p.fb_line)
    (hrun : Runs (-(2 ^ 61)) n (A (p.cc + (s * n).toUInt64) y (b + n) (noEdges p.toCore)) N rN)
    (hall : FastRun (runIn { noEdges p.toCore with cc := p.cc + (s * n).toUInt64 }
      (p.cc + (s * n).toUInt64)))
    (hfast : ∀ k, k < n → FastRun (runIn
      { noEdges (cdots k p.toCore) with cc := p.cc + (s * (k + 1)).toUInt64 }
      (p.cc + (s * (k + 1)).toUInt64))) :
    (catch_up p n.toUInt64 v).1.toCore = (dots n p v).1.toCore := by
  have hn31 := I.short
  have hs2 : s = 1 ∨ s = 2 := hs ▸ stepN_cases p.toCore
  have hsn : p.cc.toNat + s * n < 2 ^ 64 := by
    have := I.noEvent
    have := p.ev_next.toNat_lt
    omega
  have htn : (p.cc + (s * n).toUInt64).toNat = p.cc.toNat + s * n := by
    simp only [Nat.toUInt64_eq, UInt64.toNat_add, UInt64.toNat_ofNat']
    omega
  rw [catch_up_core p n v hn (by omega), dots_toCore]
  have hd := cdots_update p.toCore n s hs I b hb y N rN hN hy hrun hfast n hn (Nat.le_refl _) N rN
    (-(2 ^ 61)) n (hy ▸ hrun)
  rw [hd]
  have hsk : skipped p.toCore n = { p.toCore with cc := p.cc + (s * (n - 1)).toUInt64 } := by
    have hl : (p.lcdc &&& 0x80 == 0) = false := by simpa using I.lcd
    have e : (if p.ds then (2 : UInt64) else 1) * (n.toUInt64 - 1) = (s * (n - 1)).toUInt64 := by
      have h := skip_eq p.toCore (n - 1)
      rw [show n - 1 + 1 = n by omega, ← hs, Nat.mul_comm (n - 1)] at h
      exact h
    simp only [skipped, e, hl, Bool.false_eq_true, if_false]
  have htk : (skipped p.toCore n).cc + s.toUInt64 = p.cc + (s * n).toUInt64 := by
    rw [hsk]
    show p.cc + (s * (n - 1)).toUInt64 + s.toUInt64 = _
    rw [UInt64.add_assoc]
    congr 1
    apply UInt64.toNat_inj.mp
    have : s * (n - 1) + s = s * n := by
      rw [← Nat.mul_succ]; congr 1; omega
    simp only [Nat.toUInt64_eq, UInt64.toNat_add, UInt64.toNat_ofNat']
    omega
  have hev : (skipped p.toCore n).cc + s.toUInt64 < (skipped p.toCore n).ev_next := by
    rw [htk, show (skipped p.toCore n).ev_next = p.ev_next by rw [hsk], UInt64.lt_iff_toNat_lt, htn]
    exact I.noEvent
  rw [dot_core_run (skipped p.toCore n) s (by rw [hsk]; exact I.step) (by rw [hsk]; exact I.lcd) hev
    (by rw [hsk]; exact I.pixels) (by rw [hsk]; exact I.pend)
    { noEdges p.toCore with cc := p.cc + (s * n).toUInt64 } (by rw [htk, hsk]; rfl), htk]
  have hz : (p.cc + (s * n).toUInt64 - p.now).toNat = (p.cc.toNat - p.now.toNat) + s * n := by
    have := I.lag
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), htn]
    omega
  have hsb : (if p.ds then 2 else 1) = s := by rw [hs]; rfl
  have u := update_eq { noEdges p.toCore with cc := p.cc + (s * n).toUInt64 }
    (p.cc + (s * n).toUInt64) (b + n)
    (by show (p.cc + (s * n).toUInt64 - p.now).toNat < 2 ^ 62
        have := I.near
        have : s * n ≤ 2 * n := Nat.mul_le_mul_right n (by omega)
        rw [hz]; omega)
    (by show (p.cc + (s * n).toUInt64 - p.now).toNat / (if p.ds then 2 else 1) = b + n
        rw [hz, hsb, hb, Nat.add_mul_div_left _ _ (by omega)])
  rw [u.2] at hall
  exact update_runs u.1 (hy ▸ hrun) I.pixels hall (Nat.le_refl _) hN

end Ratboy.Ppu.CatchUp
