/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.Sound
import RatboyModel.Quick.AssemblyW
/-! # quick = cycle: the `skip_halt` and `halted_cycle` steps

`Sound.Cases.step` for `StepKind.skip` (`case_skip`) and `StepKind.halted` (`case_halted`).
`skip_halt`'s jump is `cycles_to` halted M-cycles (`skip_halt_eq`), none of which reaches the
next event or a stop point (`cycles_to_bounds`). -/

namespace Ratboy.Quick.CaseHalt

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Quick.Behind Ratboy.Quick.Frame Ratboy.Quick.Assembly
  Ratboy.Quick.AssemblyW Ratboy.Quick.CaseCart Ratboy.Quick.Lib Ratboy.Quick.Loop Ratboy.Quick.Sound

variable {P A : Type} [LibPpu P] [QuickApu A]

/-! ## `skip_halt` is `cycles_to` halted M-cycles -/

/-- `k` saturating increments. -/
def satN : Nat → UInt32 → UInt32
  | 0, a => a
  | k + 1, a => satN k (sat_add a 1)

theorem sat_add_toNat (a b : UInt32) : (sat_add a b).toNat = min (a.toNat + b.toNat) 0xFFFFFFFF := by
  unfold sat_add
  split
  · rename_i h
    show 0xFFFFFFFF = _
    omega
  · rename_i h
    rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]
    omega

theorem satN_toNat (k : Nat) (a : UInt32) : (satN k a).toNat = min (a.toNat + k) 0xFFFFFFFF := by
  induction k generalizing a with
  | zero =>
    have := a.toNat_lt
    show a.toNat = _
    omega
  | succ k ih =>
    show (satN k (sat_add a 1)).toNat = _
    rw [ih, sat_add_toNat, show (1 : UInt32).toNat = 1 from rfl]
    omega

/-- `UInt64.one_mul` without its classical proof (as `CaseBlock.one_mul64`). -/
theorem one_mul64' (x : UInt64) : 1 * x = x := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_mul, show (1 : UInt64).toNat = 1 from rfl, Nat.one_mul]
  exact Nat.mod_eq_of_lt x.toBitVec.isLt

theorem sum_mul (t x : UInt64) (n : Nat) :
    t + x + UInt64.ofNat n * x = t + UInt64.ofNat (n + 1) * x := by
  rw [UInt64.ofNat_add, UInt64.add_mul, show UInt64.ofNat 1 = 1 from rfl, one_mul64',
    UInt64.add_assoc, UInt64.add_comm x]

theorem sum_one (t : UInt64) (n : Nat) : t + 1 + UInt64.ofNat n = t + UInt64.ofNat (n + 1) := by
  rw [UInt64.ofNat_add, show UInt64.ofNat 1 = 1 from rfl, UInt64.add_assoc, UInt64.add_comm 1]

/-- The console after `k` halted M-cycles, written out. -/
theorem advhN_eq (k : Nat) (g : Gb P A) : advhN k g =
    { g with
      counters := { g.counters with
        cycles := g.counters.cycles + UInt64.ofNat k,
        ticks := g.counters.ticks + UInt64.ofNat k * UInt64.ofNat (4 * ticks_per_t g) },
      halt_cycles := satN k g.halt_cycles } := by
  induction k generalizing g with
  | zero =>
    have e1 : g.counters.cycles + UInt64.ofNat 0 = g.counters.cycles := UInt64.add_zero _
    have e2 : g.counters.ticks + UInt64.ofNat 0 * UInt64.ofNat (4 * ticks_per_t g) = g.counters.ticks := by
      rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.zero_mul, UInt64.add_zero]
    rw [e1, e2]
    rfl
  | succ k ih =>
    have e1 := sum_one g.counters.cycles k
    have e2 := sum_mul g.counters.ticks (UInt64.ofNat (4 * ticks_per_t g)) k
    rw [← e1, ← e2]
    show advhN k (advh g) = _
    rw [ih (advh g)]
    rfl

theorem advhN_ticks (k : Nat) (g : Gb P A)
    (h : g.counters.ticks.toNat + k * (4 * ticks_per_t g) < 2 ^ 64) :
    (advhN k g).counters.ticks.toNat = g.counters.ticks.toNat + k * (4 * ticks_per_t g) := by
  have m : 4 ≤ 4 * ticks_per_t g ∧ 4 * ticks_per_t g ≤ 8 := by
    unfold ticks_per_t; split <;> exact ⟨by omega, by omega⟩
  have hk : k < 2 ^ 64 := by
    have : k * 1 ≤ k * (4 * ticks_per_t g) := Nat.mul_le_mul_left k (by omega)
    omega
  rw [advhN_eq]
  show (g.counters.ticks + UInt64.ofNat k * UInt64.ofNat (4 * ticks_per_t g)).toNat = _
  rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (a := 4 * ticks_per_t g) (by omega),
    Nat.mod_eq_of_lt (a := k * (4 * ticks_per_t g)) (by omega), Nat.mod_eq_of_lt h]

theorem ceil_bound (d n m : Nat) (hm : 0 < m) (hd : 0 < d)
    (hn : n = d / m + (if d % m = 0 then 0 else 1)) : 0 < n ∧ (n - 1) * m < d := by
  have h1 := Nat.div_add_mod d m
  have h2 := Nat.mod_lt d hm
  rw [Nat.mul_comm] at h1
  subst hn
  generalize d / m = a at h1 ⊢
  generalize d % m = r at h1 h2 ⊢
  split
  · rename_i h
    have : a ≠ 0 := by
      intro e; rw [e, Nat.zero_mul] at h1; omega
    refine ⟨by omega, ?_⟩
    rw [Nat.add_zero, Nat.sub_mul, Nat.one_mul]
    have : 1 * m ≤ a * m := Nat.mul_le_mul_right m (by omega)
    omega
  · refine ⟨by omega, ?_⟩
    rw [Nat.add_sub_cancel]
    omega

/-- `Nat.and_two_pow_sub_one_eq_mod` for the two masks of `cycles_to`, without its classical
proof. -/
theorem and_mask3 (x : Nat) : x &&& (2 ^ 2 - 1) = x % 2 ^ 2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_mod_two_pow]
  show (x.testBit i && Nat.testBit 3 i) = (decide (i < 2) && x.testBit i)
  match i with
  | 0 => exact Bool.and_comm _ _
  | 1 => exact Bool.and_comm _ _
  | j + 2 =>
    have e : Nat.testBit 3 (j + 2) = false := by
      rw [Nat.testBit_succ, Nat.testBit_succ]; exact Nat.zero_testBit j
    rw [e, Bool.and_false, decide_eq_false (by omega), Bool.false_and]

theorem and_mask7 (x : Nat) : x &&& (2 ^ 3 - 1) = x % 2 ^ 3 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_mod_two_pow]
  show (x.testBit i && Nat.testBit 7 i) = (decide (i < 3) && x.testBit i)
  match i with
  | 0 => exact Bool.and_comm _ _
  | 1 => exact Bool.and_comm _ _
  | 2 => exact Bool.and_comm _ _
  | j + 3 =>
    have e : Nat.testBit 7 (j + 3) = false := by
      rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]; exact Nat.zero_testBit j
    rw [e, Bool.and_false, decide_eq_false (by omega), Bool.false_and]

/-- The count `cycles_to` rounds up to. -/
theorem round_up (d s mask : UInt64) (m : Nat) (hm : 4 ≤ m)
    (h1 : (d >>> s).toNat = d.toNat / m) (h2 : (d &&& mask).toNat = d.toNat % m) :
    ((d >>> s) + (if (d &&& mask != 0) = true then 1 else 0)).toNat =
      d.toNat / m + (if d.toNat % m = 0 then 0 else 1) := by
  have hlt := d.toNat_lt
  have hq : d.toNat / m ≤ d.toNat / 4 := Nat.div_le_div_left hm (by omega)
  have e : (d &&& mask != 0) = true ↔ ¬ d.toNat % m = 0 := by
    rw [bne_iff_ne, ← h2]
    constructor
    · intro h x
      exact h (UInt64.toNat_inj.mp (by rw [x]; rfl))
    · intro h x
      exact h (by rw [x]; rfl)
  by_cases h : d.toNat % m = 0
  · rw [if_neg (fun x => e.mp x h), if_pos h, UInt64.add_zero, h1, Nat.add_zero]
  · rw [if_pos (e.mpr h), if_neg h, UInt64.toNat_add, h1, show (1 : UInt64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]

/-- **What `cycles_to` promises**: the last of its M-cycles starts before `until` and before the
stop's tick, and it does not count past the stop's cycle. -/
theorem cycles_to_bounds (gb : Gb P A) («until» : UInt64) (stop : Lib.Stop)
    (h : 0 < cycles_to gb «until» stop) :
    gb.counters.ticks.toNat + (cycles_to gb «until» stop - 1) * (4 * ticks_per_t gb) < «until».toNat ∧
    gb.counters.ticks.toNat + (cycles_to gb «until» stop - 1) * (4 * ticks_per_t gb) < stop.ticks.toNat ∧
    (gb.counters.cycles.toNat < stop.cycles.toNat →
      gb.counters.cycles.toNat + cycles_to gb «until» stop ≤ stop.cycles.toNat) ∧
    cycles_to gb «until» stop < 2 ^ 64 := by
  revert h
  unfold cycles_to
  dsimp only
  have ht : (if stop.ticks < «until» then stop.ticks else «until»).toNat ≤ «until».toNat ∧
      (if stop.ticks < «until» then stop.ticks else «until»).toNat ≤ stop.ticks.toNat := by
    split
    · rename_i h; rw [UInt64.lt_iff_toNat_lt] at h; exact ⟨by omega, by omega⟩
    · rename_i h; rw [UInt64.lt_iff_toNat_lt] at h; exact ⟨by omega, by omega⟩
  generalize (if stop.ticks < «until» then stop.ticks else «until») = target at ht ⊢
  split
  · intro h; exact absurd h (Nat.lt_irrefl 0)
  rename_i hn
  rw [UInt64.le_iff_toNat_le] at hn
  have hd : (target - gb.counters.ticks).toNat = target.toNat - gb.counters.ticks.toNat :=
    UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega)
  have htl := target.toNat_lt
  have key : ∀ n0 : Nat, 0 < n0 →
      (n0 - 1) * (4 * ticks_per_t gb) < target.toNat - gb.counters.ticks.toNat → n0 < 2 ^ 64 →
      ∀ k, k = (if (decide (stop.cycles > gb.counters.cycles) &&
          decide ((stop.cycles - gb.counters.cycles).toNat < n0)) = true then
            (stop.cycles - gb.counters.cycles).toNat else n0) → 0 < k →
      gb.counters.ticks.toNat + (k - 1) * (4 * ticks_per_t gb) < «until».toNat ∧
      gb.counters.ticks.toNat + (k - 1) * (4 * ticks_per_t gb) < stop.ticks.toNat ∧
      (gb.counters.cycles.toNat < stop.cycles.toNat → gb.counters.cycles.toNat + k ≤ stop.cycles.toNat) ∧
      k < 2 ^ 64 := by
    intro n0 _ hb h64 k hk _
    have hsub : gb.counters.cycles.toNat < stop.cycles.toNat →
        (stop.cycles - gb.counters.cycles).toNat = stop.cycles.toNat - gb.counters.cycles.toNat := by
      intro h
      exact UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega)
    have kn : k ≤ n0 ∧ (gb.counters.cycles.toNat < stop.cycles.toNat →
        gb.counters.cycles.toNat + k ≤ stop.cycles.toNat) := by
      split at hk
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, UInt64.lt_iff_toNat_lt] at hc
        have := hsub hc.1
        exact ⟨by omega, fun _ => by omega⟩
      · rename_i hc
        refine ⟨by omega, fun h => ?_⟩
        have e := hsub h
        have : ¬ (stop.cycles - gb.counters.cycles).toNat < n0 := by
          intro x
          apply hc
          rw [Bool.and_eq_true]
          exact ⟨decide_eq_true (by rw [gt_iff_lt, UInt64.lt_iff_toNat_lt]; exact h), decide_eq_true x⟩
        omega
    have le : (k - 1) * (4 * ticks_per_t gb) ≤ (n0 - 1) * (4 * ticks_per_t gb) :=
      Nat.mul_le_mul_right _ (by omega)
    obtain ⟨k1, k2⟩ := kn
    obtain ⟨t1, t2⟩ := ht
    clear hsub
    refine ⟨?_, ?_, k2, ?_⟩
    · clear k2; omega
    · clear k2; omega
    · clear k2; omega
  have hdpos : 0 < (target - gb.counters.ticks).toNat := by omega
  intro hpos
  cases hds : gb.double_speed
  · have m : 4 * ticks_per_t gb = 8 := by unfold ticks_per_t; rw [hds]; rfl
    simp only [hds, Bool.false_eq_true, if_false] at hpos ⊢
    have r := round_up (target - gb.counters.ticks) 3 (((1 : UInt64) <<< (3 : UInt64)) - 1) 8 (by omega)
      (by rw [UInt64.toNat_shiftRight, show (3 : UInt64).toNat % 64 = 3 from rfl, Nat.shiftRight_eq_div_pow])
      (by
        rw [UInt64.toNat_and, show (((1 : UInt64) <<< (3 : UInt64)) - 1).toNat = (2 ^ 3 - 1 : Nat) from rfl,
          and_mask7])
    rw [r] at hpos ⊢
    have c := ceil_bound _ _ 8 (by omega) hdpos rfl
    refine key _ c.1 (by rw [m, ← hd]; exact c.2) ?_ _ rfl hpos
    have := (target - gb.counters.ticks).toNat_lt
    split <;> omega
  · have m : 4 * ticks_per_t gb = 4 := by unfold ticks_per_t; rw [hds]; rfl
    simp only [hds, if_true] at hpos ⊢
    have r := round_up (target - gb.counters.ticks) 2 (((1 : UInt64) <<< (2 : UInt64)) - 1) 4 (by omega)
      (by rw [UInt64.toNat_shiftRight, show (2 : UInt64).toNat % 64 = 2 from rfl, Nat.shiftRight_eq_div_pow])
      (by
        rw [UInt64.toNat_and, show (((1 : UInt64) <<< (2 : UInt64)) - 1).toNat = (2 ^ 2 - 1 : Nat) from rfl,
          and_mask3])
    rw [r] at hpos ⊢
    have c := ceil_bound _ _ 4 (by omega) hdpos rfl
    refine key _ c.1 (by rw [m, ← hd]; exact c.2) ?_ _ rfl hpos
    have := (target - gb.counters.ticks).toNat_lt
    split <;> omega

/-- What `skip_halt` checks, and its count. -/
theorem skip_halt_cond {gb g : Gb P A} {«until» : UInt64} {stop : Lib.Stop}
    (h : skip_halt gb «until» stop = some g) :
    gb.hdma.was_halted = true ∧ gb.dma.halted_before = true ∧ gb.ie &&& gb.iflag &&& 0x1F = 0 ∧
      0 < cycles_to gb «until» stop := by
  unfold skip_halt at h
  split at h
  · cases h
  rename_i hc
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_false', bne_eq_false_iff_eq] at hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hc
  dsimp only at h
  split at h
  · cases h
  rename_i hn
  exact ⟨h1, h2, h3, Nat.pos_of_ne_zero hn⟩

/-- **`skip_halt` is `cycles_to` halted M-cycles.** -/
theorem skip_halt_eq {gb g : Gb P A} {«until» : UInt64} {stop : Lib.Stop}
    (h : skip_halt gb «until» stop = some g) : g = advhN (cycles_to gb «until» stop) gb := by
  have hpos := (skip_halt_cond h).2.2.2
  have h64 := (cycles_to_bounds gb «until» stop hpos).2.2.2
  unfold skip_halt at h
  split at h
  · cases h
  dsimp only at h
  generalize cycles_to gb «until» stop = n at h h64 hpos ⊢
  split at h
  · cases h
  injection h with h
  subst h
  rw [advhN_eq, m_ticks_eq]
  have en : n.toUInt64 = UInt64.ofNat n := rfl
  have es : sat_add gb.halt_cycles (if n > 0xFFFFFFFF then 0xFFFFFFFF else n.toUInt32) =
      satN n gb.halt_cycles := by
    apply UInt32.toNat_inj.mp
    rw [sat_add_toNat, satN_toNat]
    split
    · rw [show (0xFFFFFFFF : UInt32).toNat = 0xFFFFFFFF from rfl]; omega
    · rw [show n.toUInt32 = UInt32.ofNat n from rfl, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [en, es]

/-! ## The invariant through halted M-cycles -/

theorem hits_two_le (p len : Nat) : hits p len 2 ≤ len := by
  unfold hits; dsimp only; split <;> omega

/-- The APU's debt stays in range while the tick count does. -/
theorem owed_ok {Good : Gb P A → Prop} {q : Lag} {gb : Gb P A} {n : Nat} (w : LagW Good q gb n)
    (howe : q.apu_owed.toNat < 2 ^ 59 - 2 ^ 18) (p j : Nat)
    (ht : gb.counters.ticks.toNat + j * (4 * ticks_per_t gb) + 8 < 2 ^ 59 - 2 ^ 18) :
    q.apu_owed.toNat + hits p ((n + 4 * j + 4) * ticks_per_t gb) 2 < 2 ^ 64 := by
  have h := hits_two_le p ((n + 4 * j + 4) * ticks_per_t gb)
  have m : ticks_per_t gb ≤ 2 := by unfold ticks_per_t; split <;> omega
  have e : (n + 4 * j + 4) * ticks_per_t gb =
      n * ticks_per_t gb + j * (4 * ticks_per_t gb) + 4 * ticks_per_t gb := by
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm 4 j, Nat.mul_assoc]
  have := w.len
  omega

theorem lagw_advhN {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag}
    (howe : q.apu_owed.toNat < 2 ^ 59 - 2 ^ 18) :
    ∀ (k : Nat) (gb : Gb P A) (n : Nat), LagW Good q gb n →
      gb.counters.ticks.toNat + k * (4 * ticks_per_t gb) < 2 ^ 59 - 2 ^ 18 - 8 →
      LagW Good q (advhN k gb) (n + 4 * k) := by
  intro k
  induction k with
  | zero => intro gb n w _; exact w
  | succ k ih =>
    intro gb n w ht
    rw [Nat.succ_mul] at ht
    have m : 4 ≤ 4 * ticks_per_t gb ∧ 4 * ticks_per_t gb ≤ 8 := by
      unfold ticks_per_t; split <;> exact ⟨by omega, by omega⟩
    have w' := lagw_advh law w (by omega) (owed_ok w howe gb.tick_phase.toNat 0 (by omega))
    have t1 : (advh gb).counters.ticks.toNat = gb.counters.ticks.toNat + 4 * ticks_per_t gb := by
      have := advhN_ticks 1 gb (by omega)
      rw [Nat.one_mul] at this
      exact this
    have := ih (advh gb) (n + 4) w' (by
      rw [t1, show ticks_per_t (advh gb) = ticks_per_t gb from rfl]; omega)
    rw [show n + 4 * (k + 1) = n + 4 + 4 * k by omega]
    exact this

/-- The T-cycles behind a console after halted M-cycles are those behind it before. -/
theorem run_advhN (q : Lag) (gb : Gb P A) (c : Cart.Cart) (k j : Nat) :
    (run_t j (base q (advhN k gb) c)).iflag = (run_t j (base q gb c)).iflag ∧
      (run_t j (base q (advhN k gb) c)).counters.frames = (run_t j (base q gb c)).counters.frames := by
  have e : base q (advhN k gb) c = Commute.Hc (satN k gb.halt_cycles)
      (Gc gb.cpu gb.wram gb.hram (gb.counters.cycles + UInt64.ofNat k) gb.counters.instructions
        (base q gb c)) := by
    rw [advhN_eq]; rfl
  rw [e, Commute.run_t_Hc, Behind.run_t_Gc j gb.cpu gb.wram gb.hram (gb.counters.cycles + UInt64.ofNat k)
    gb.counters.instructions (base q gb c) rfl]
  exact ⟨rfl, rfl⟩

theorem run_advhN_hold (q : Lag) (gb : Gb P A) (c : Cart.Cart) (k j : Nat) :
    (run_t j (base q (advhN k gb) c)).ppu_irq_hold = (run_t j (base q gb c)).ppu_irq_hold := by
  have e : base q (advhN k gb) c = Commute.Hc (satN k gb.halt_cycles)
      (Gc gb.cpu gb.wram gb.hram (gb.counters.cycles + UInt64.ofNat k) gb.counters.instructions
        (base q gb c)) := by
    rw [advhN_eq]; rfl
  rw [e, Commute.run_t_Hc, Behind.run_t_Gc j gb.cpu gb.wram gb.hram (gb.counters.cycles + UInt64.ofNat k)
    gb.counters.instructions (base q gb c) rfl]
  rfl

/-- `k` halted M-cycles keep the window. -/
theorem win_advhN {lim : UInt64} {m : UInt8} {q : Loop.Quick} {gb : Gb P A} {c : Cart.Cart} (k : Nat)
    (h : Stop.Win lim m q gb c) : Stop.Win lim m q (advhN k gb) c := by
  intro j hlt hr
  have tpt : ticks_per_t (advhN k gb) = ticks_per_t gb := by rw [advhN_eq]; rfl
  rw [tpt] at hlt hr
  have r := run_advhN q.lag gb c k j
  have quiet := h j hlt hr
  have eif : (advhN k gb).iflag = gb.iflag := by rw [advhN_eq]
  have eho : (advhN k gb).ppu_irq_hold = gb.ppu_irq_hold := by rw [advhN_eq]
  have efr : (advhN k gb).counters.frames = gb.counters.frames := by rw [advhN_eq]
  rw [r.1, r.2, run_advhN_hold q.lag gb c k j, eif, eho, efr]
  exact quiet

theorem vr_advhN (k : Nat) (gb : Gb P A) (b : ByteArray) : Stop.vr (advhN k gb) b = advhN k (Stop.vr gb b) := by
  rw [advhN_eq, advhN_eq]; rfl

theorem and_swap (a b c : UInt8) : a &&& b &&& c = b &&& a &&& c := by
  rw [UInt8.and_comm a b]

/-- Before the next event, `IE & IF` and the frame count of the real state are the lagging
console's, `j` halted M-cycles on. -/
theorem view_advhN (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle)
    {q : Loop.Quick} {gb : Gb P A} {n j : Nat} (hq : ∀ c, Stop.Quiet q gb c)
    (w : LagW Good q.lag (advhN j gb) (n + 4 * j))
    (hlt : q.lag.synced.toNat + (n + 4 * j) * ticks_per_t gb < q.next_event.toNat) :
    (advhN j gb).ie &&& (flushed chunk q.lag (advhN j gb)).iflag &&& 0x1F =
        (advhN j gb).ie &&& (advhN j gb).iflag &&& 0x1F ∧
      (real chunk q.lag (advhN j gb)).counters.frames = gb.counters.frames := by
  have f := flushed_lagW chunk law w gb.cart
  have r := run_advhN q.lag gb gb.cart j (n + 4 * j)
  have quiet := hq gb.cart (n + 4 * j) hlt (by
    have e : ticks_per_t (advhN j gb) = ticks_per_t gb := by rw [advhN_eq]; rfl
    have l := w.len; rw [e] at l; have := w.tick; have := w.sync; have := w.cart; omega)
  have eie : (advhN j gb).ie = gb.ie := by rw [advhN_eq]
  have eif : (advhN j gb).iflag = gb.iflag := by rw [advhN_eq]
  constructor
  · have e : (flushed chunk q.lag (advhN j gb)).iflag =
        (run_t (n + 4 * j) (base q.lag gb gb.cart)).iflag := by
      rw [f]; exact r.1
    rw [e, eie, eif, and_swap, quiet.1, and_swap]
  · show (flushed chunk q.lag (advhN j gb)).counters.frames = _
    rw [f]
    exact r.2.trans quiet.2

/-! ## The stop condition -/

/-- With the stop condition false, what it says of the counts, the frames and the output. -/
theorem not_stopped {gb : Gb P A} {out : Output} {stop : Lib.Stop} {f0 : UInt64} {s0 : Nat}
    (h : should_stop gb out stop f0 s0 = false) :
    gb.counters.ticks.toNat < stop.ticks.toNat ∧ gb.counters.cycles.toNat < stop.cycles.toNat ∧
      (stop.on_frame && gb.counters.frames != f0) = false ∧
      (stop.on_serial && out.serial.length != s0) = false := by
  unfold should_stop at h
  split at h
  · cases h
  rename_i h1
  split at h
  · cases h
  rename_i h2
  split at h
  · cases h
  rename_i h3
  simp only [Bool.or_eq_true, not_or, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le] at h1
  exact ⟨by omega, by omega, Bool.eq_false_iff.mpr h2, Bool.eq_false_iff.mpr h3⟩

theorem stop_false (g : Gb P A) (out : Output) (stop : Lib.Stop) (f0 : UInt64) (s0 : Nat)
    (ht : g.counters.ticks.toNat < stop.ticks.toNat) (hc : g.counters.cycles.toNat < stop.cycles.toNat)
    (hf : (stop.on_frame && g.counters.frames != f0) = false)
    (hs : (stop.on_serial && out.serial.length != s0) = false) (hph : g.cpu.phase = .halted) :
    should_stop g out stop f0 s0 = false := by
  have ha : at_stop_pc g stop = false := by
    have : Cpu.at_fetch g.cpu = false := by unfold Cpu.at_fetch; rw [hph]; rfl
    unfold at_stop_pc
    rw [this, Bool.and_false]
    rfl
  have h1 : ¬ (decide (g.counters.ticks ≥ stop.ticks) || decide (g.counters.cycles ≥ stop.cycles)) = true := by
    simp only [Bool.or_eq_true, not_or, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le]
    exact ⟨by omega, by omega⟩
  unfold should_stop
  rw [if_neg h1, if_neg (by rw [hf]; exact Bool.false_ne_true),
    if_neg (by rw [hs]; exact Bool.false_ne_true), ha]
  split <;> rfl

/-! ## What `plain` gives -/

structure Plain (gb : Gb P A) (input : Input) : Prop where
  dma : gb.dma.running = false
  copy : gb.hdma.copying = false
  req : gb.hdma.request = .None
  pre : gb.hdma.prefetched = false
  noirq : gb.hdma.no_irq = false
  en : DmaPpu.hdma_enabled gb.ppu = false
  stop : gb.stop_mode = false
  pause : gb.switch_pause = 0
  buttons : gb.joypad.buttons = input.buttons
  lines : gb.joypad.lines_now = gb.joypad.lines
  jheld : gb.cpu.joypad_held = (gb.joypad.lines != 0x0F)

theorem plain_facts {gb : Gb P A} {input : Input} (h : plain gb input = true) : Plain gb input := by
  unfold plain at h
  rw [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h0, h⟩ := h
  unfold plain_but_dma at h
  split at h
  · cases h
  rename_i h1
  split at h
  · cases h
  rename_i h2
  split at h
  · cases h
  rename_i h3
  split at h
  · cases h
  split at h
  · cases h
  rename_i h5
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, bne_eq_false_iff_eq] at h1 h2 h3 h5
  dsimp only at h
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
  exact ⟨h0, h1.1.1, h1.1.2, h2.1.1, h2.2, h3.1.1, h3.1.2, h3.2, h5, h.1, h.1 ▸ h.2⟩

theorem stall_zero {s : UInt32} (h : ¬ s > 0) : s = 0 := by
  apply UInt32.toNat_inj.mp
  have : ¬ (0 : UInt32).toNat < s.toNat := fun x => h (UInt32.lt_iff_toNat_lt.mpr x)
  rw [show (0 : UInt32).toNat = 0 from rfl] at this ⊢
  omega

/-! ## `StepKind.skip` -/

/-- **`skip_halt` keeps the cases.** -/
theorem case_skip (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) (input : Input)
    (stop : Lib.Stop) (f0 : UInt64) (s0 : Nat) (l : Final.L P A) (g : Gb P A) (inv : Inv Good l)
    (hs : should_stop l.2.1 l.2.2 stop f0 s0 = false)
    -- `StepKind.skip`
    (hi : input.power = true) (hpw : l.2.1.powered = true) (hpl : plain l.2.1 input = true)
    (hstall : ¬ l.2.1.stall > 0) (hph : l.2.1.cpu.phase = .halted)
    (hk : skip_halt l.2.1 l.1.next_event stop = some g)
    -- the extra facts
    (hnext : l.2.1.cpu.next = .idle) (hidu : l.2.1.cpu.idu_addr = none)
    (hack : l.2.1.cpu.irq_ack = none) (howe : l.1.lag.apu_owed.toNat < 2 ^ 59 - 2 ^ 18)
    (hfar : l.1.next_event.toNat ≤ 2 ^ 59 - 2 ^ 18 - 16 ∨ stop.ticks.toNat ≤ 2 ^ 59 - 2 ^ 18 - 16)
    (hidle : Idle (base l.1.lag l.2.1 l.2.1.cart))
    (hen : ∀ j, j < cycles_to l.2.1 l.1.next_event stop →
      DmaPpu.hdma_enabled (flushed chunk l.1.lag (advhN j l.2.1)).ppu = false)
    (hrq : ∀ j, j < cycles_to l.2.1 l.1.next_event stop →
      DmaPpu.take_hdma_request (real chunk l.1.lag (advhN j l.2.1)).ppu =
        ((real chunk l.1.lag (advhN j l.2.1)).ppu, false)) :
    CaseOk chunk input stop f0 s0 (Inv Good) l (l.1, g, l.2.2) := by
  obtain ⟨q, gb, out⟩ := l
  obtain ⟨⟨n, w⟩, iquiet, imap, _, ihold, ivq, iifc⟩ := inv
  dsimp only at w iquiet imap ihold ivq iifc hs hpw hpl hstall hph hk hnext hidu hack howe hfar hidle hen hrq ⊢
  have p := plain_facts hpl
  have hst : gb.stall = 0 := stall_zero hstall
  obtain ⟨hwas, hbefore, hpend0, hpos⟩ := skip_halt_cond hk
  have hg := skip_halt_eq hk
  have b := cycles_to_bounds gb q.next_event stop hpos
  obtain ⟨_, hcyc, hfr, hser⟩ := not_stopped hs
  generalize hkd : cycles_to gb q.next_event stop = k at hg b hpos hen hrq
  obtain ⟨b1, b2, b3, _⟩ := b
  have b3 := b3 hcyc
  have m : 4 ≤ 4 * ticks_per_t gb ∧ 4 * ticks_per_t gb ≤ 8 := by
    unfold ticks_per_t; split <;> exact ⟨by omega, by omega⟩
  have hsucc : (k - 1) * (4 * ticks_per_t gb) + 4 * ticks_per_t gb = k * (4 * ticks_per_t gb) := by
    rw [← Nat.succ_mul, show (k - 1).succ = k by omega]
  have htot : gb.counters.ticks.toNat + k * (4 * ticks_per_t gb) < 2 ^ 59 - 2 ^ 18 - 8 := by
    rcases hfar with h | h <;> omega
  have hmono : ∀ j, j < k → j * (4 * ticks_per_t gb) ≤ (k - 1) * (4 * ticks_per_t gb) :=
    fun j hj => Nat.mul_le_mul_right _ (by omega)
  -- the states in between
  have wj : ∀ j, j ≤ k → LagW Good q.lag (advhN j gb) (n + 4 * j) := by
    intro j hj
    have : j * (4 * ticks_per_t gb) ≤ k * (4 * ticks_per_t gb) := Nat.mul_le_mul_right _ hj
    exact lagw_advhN law howe j gb n w (by omega)
  have view : ∀ j, j < k → _ := fun j hj =>
    view_advhN chunk law (q := q) (gb := gb) (n := n) (j := j) iquiet (wj j (by omega)) (by
      have e : (n + 4 * j) * ticks_per_t gb = n * ticks_per_t gb + j * (4 * ticks_per_t gb) := by
        rw [Nat.add_mul, Nat.mul_comm 4 j, Nat.mul_assoc]
      have := w.len; have := w.sync; have := w.cart; have := hmono j hj
      omega)
  have at_ : ∀ j, j < k → HaltedAt chunk q.lag (advhN j gb) (n + 4 * j) := by
    intro j hj
    have hm := hmono j hj
    have t := advhN_ticks j gb (by omega)
    have tpt : ticks_per_t (advhN j gb) = ticks_per_t gb := by rw [advhN_eq]; rfl
    have ph : (advhN j gb).tick_phase = gb.tick_phase := by rw [advhN_eq]
    exact { room := by omega
            owed := by rw [tpt, ph]; exact owed_ok w howe _ j (by omega)
            pend := (view j hj).1
            en := hen j hj
            rq := hrq j hj }
  have iter : ∀ j, j ≤ k → (real chunk q.lag (advhN j gb), out) =
      Sim.iter (Final.ref input) j (real chunk q.lag gb, out) := by
    intro j hj
    exact halted_iter_w chunk law input hi out j q.lag gb n gb.cart w hpw p.buttons p.lines p.jheld
      p.stop hph hnext hidu hack hwas p.copy hst p.req p.noirq p.pre p.dma hbefore p.pause hpend0 hidle
      (fun i hi' => at_ i (by omega))
  subst hg
  refine ⟨k, hpos, iter k (Nat.le_refl _), ?_, ?_⟩
  · intro j _ hj
    rw [← iter j (by omega)]
    have hm := hmono j hj
    have t := advhN_ticks j gb (by omega)
    have rr := rest_real_w chunk law (wj j (by omega))
    have cy : (advhN j gb).counters.cycles.toNat = gb.counters.cycles.toNat + j := by
      have hlt := stop.cycles.toNat_lt
      rw [advhN_eq]
      show (gb.counters.cycles + UInt64.ofNat j).toNat = _
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := j) (by omega),
        Nat.mod_eq_of_lt (by omega)]
    have cpu : (advhN j gb).cpu = gb.cpu := by rw [advhN_eq]
    apply stop_false
    · rw [Stop.real_ticks]; show (advhN j gb).counters.ticks.toNat < _; omega
    · show (real chunk q.lag (advhN j gb)).counters.cycles.toNat < _
      rw [rr.cycles, cy]; omega
    · show (stop.on_frame && (real chunk q.lag (advhN j gb)).counters.frames != f0) = false
      rw [(view j hj).2]; exact hfr
    · exact hser
    · show (real chunk q.lag (advhN j gb)).cpu.phase = .halted
      rw [rr.cpu, cpu]; exact hph
  · refine { lag := ⟨_, wj k (Nat.le_refl _)⟩, quiet := ?_, map := ?_, room := ?_, hold := ?_, vq := ?_, ifc := ?_ }
    · intro c j hlt hr
      dsimp only at hlt hr ⊢
      have tpt : ticks_per_t (advhN k gb) = ticks_per_t gb := by rw [advhN_eq]; rfl
      rw [tpt] at hlt hr
      have r := run_advhN q.lag gb c k j
      have quiet := iquiet c j hlt hr
      have eie : (advhN k gb).ie = gb.ie := by rw [advhN_eq]
      have eif : (advhN k gb).iflag = gb.iflag := by rw [advhN_eq]
      have efr : (advhN k gb).counters.frames = gb.counters.frames := by rw [advhN_eq]
      rw [r.1, r.2, eie, eif, efr]
      exact quiet
    · dsimp only
      rw [advhN_eq]
      exact imap
    · show (advhN k gb).counters.ticks.toNat < 2 ^ 59 - 2 ^ 18
      rw [advhN_ticks k gb (by omega)]; omega
    · intro c j hlt hr
      dsimp only at hlt hr ⊢
      have tpt : ticks_per_t (advhN k gb) = ticks_per_t gb := by rw [advhN_eq]; rfl
      rw [tpt] at hlt hr
      have quiet := ihold c j hlt hr
      have eie : (advhN k gb).ie = gb.ie := by rw [advhN_eq]
      have eho : (advhN k gb).ppu_irq_hold = gb.ppu_irq_hold := by rw [advhN_eq]
      rw [run_advhN_hold q.lag gb c k j, eie, eho]
      exact quiet
    · intro c b
      dsimp only
      have eie : (advhN k gb).ie = gb.ie := by rw [advhN_eq]
      rw [vr_advhN, eie]
      exact win_advhN k (ivq c b)
    · intro hv c b
      dsimp only
      rw [vr_advhN]
      exact win_advhN k (iifc hv c b)

/-! ## `StepKind.halted` -/

/-- The halted M-cycle keeps the window. -/
theorem win_halted {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {lim : UInt64} {m : UInt8}
    {q : Loop.Quick} {gb : Gb P A} {c : Cart.Cart} (hph : gb.cpu.phase = .halted)
    (hidle : Idle (base q.lag gb c)) (hen : DmaPpu.hdma_enabled gb.ppu = false)
    (h : Stop.Win lim m q gb c) :
    Stop.Win lim m q { advhc gb with ppu := DmaPpu.set_halted (advhc gb).ppu (held (advhc gb)) } c := by
  intro j hj hr
  have hj' : q.lag.synced.toNat + j * ticks_per_t gb < lim.toNat := hj
  have hr' : q.lag.synced.toNat + j * ticks_per_t gb < 2 ^ 59 - 2 ^ 18 := hr
  have quiet := h j hj' hr'
  have hs' : ((Cpu.clock gb.cpu 0xFF { pending := gb.ie &&& gb.iflag &&& 0x1F }).phase == .stopped) =
      ((base q.lag gb c).cpu.phase == .stopped) := by
    show _ = (gb.cpu.phase == .stopped)
    simp only [Cpu.clock, hph, Cpu.halted_done]
    split
    · rfl
    · rw [hph]
  have e : base q.lag { advhc gb with ppu := DmaPpu.set_halted (advhc gb).ppu (held (advhc gb)) } c =
      { Uh gb (base q.lag gb c) with
        ppu := DmaPpu.set_halted (Uh gb (base q.lag gb c)).ppu (held (advhc gb)) } := rfl
  have hidle' : Idle (Uh gb (base q.lag gb c)) :=
    law.idle_wr _ _ _ _ _ _ (law.idle_gc _ _ _ _ _ _ hidle)
  have hrun : run_t j (Uh gb (base q.lag gb c)) = Uh gb (run_t j (base q.lag gb c)) := by
    unfold Uh
    rw [Commute.run_t_Wr, Behind.run_t_Gc j _ _ _ _ _ _ hs']
  rw [e, law.halt_flag j _ _ hidle' hen, hrun]
  exact quiet

theorem vr_halted {Good : Gb P A → Prop} (vl : Stop.VramLaws Good) (gb : Gb P A) (b : ByteArray) :
    Stop.vr { advhc gb with ppu := DmaPpu.set_halted (advhc gb).ppu (held (advhc gb)) } b =
      { advhc (Stop.vr gb b) with
        ppu := DmaPpu.set_halted (advhc (Stop.vr gb b)).ppu (held (advhc (Stop.vr gb b))) } := by
  unfold Stop.vr
  dsimp only
  rw [← vl.halted]
  rfl

/-- **`halted_cycle` keeps the cases.** -/
theorem case_halted (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) (input : Input)
    (stop : Lib.Stop) (f0 : UInt64) (s0 : Nat) (l : Final.L P A) (g : Gb P A) (inv : Inv Good l)
    (hs : should_stop l.2.1 l.2.2 stop f0 s0 = false)
    -- `StepKind.halted`
    (hi : input.power = true) (hpw : l.2.1.powered = true) (hpl : plain l.2.1 input = true)
    (hstall : ¬ l.2.1.stall > 0) (hph : l.2.1.cpu.phase = .halted)
    (hk : halted_cycle l.2.1 = some g)
    -- the extra facts
    (hidu : l.2.1.cpu.idu_addr = none) (hack : l.2.1.cpu.irq_ack = none)
    (howe : l.1.lag.apu_owed.toNat < 2 ^ 59 - 2 ^ 18)
    (hlt : l.2.1.counters.ticks.toNat < l.1.next_event.toNat)
    (hfar : l.1.next_event.toNat ≤ 2 ^ 59 - 2 ^ 18 - 16 ∨ stop.ticks.toNat ≤ 2 ^ 59 - 2 ^ 18 - 16)
    (hidle : ∀ c, Idle (base l.1.lag l.2.1 c))
    (vl : Stop.VramLaws Good) (hiv : ∀ c b, Idle (base l.1.lag (Stop.vr l.2.1 b) c))
    (hen : DmaPpu.hdma_enabled (flushed chunk l.1.lag l.2.1).ppu = false)
    (hrq : DmaPpu.take_hdma_request (real chunk l.1.lag l.2.1).ppu =
      ((real chunk l.1.lag l.2.1).ppu, false)) :
    CaseOk chunk input stop f0 s0 (Inv Good) l (l.1, g, l.2.2) := by
  obtain ⟨q, gb, out⟩ := l
  obtain ⟨⟨n, w⟩, iquiet, imap, _, ihold, ivq, iifc⟩ := inv
  dsimp only at w iquiet imap ihold ivq iifc hs hpw hpl hstall hph hk hidu hack howe hlt hfar hidle hiv hen hrq ⊢
  have p := plain_facts hpl
  have hst : gb.stall = 0 := stall_zero hstall
  have hts := (not_stopped hs).1
  have htot : gb.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18 := by rcases hfar with h | h <;> omega
  have m : 4 ≤ 4 * ticks_per_t gb ∧ 4 * ticks_per_t gb ≤ 8 := by
    unfold ticks_per_t; split <;> exact ⟨by omega, by omega⟩
  have howed : q.lag.apu_owed.toNat + hits gb.tick_phase.toNat ((n + 4) * ticks_per_t gb) 2 < 2 ^ 64 :=
    owed_ok w howe gb.tick_phase.toNat 0 (by omega)
  have hpend : gb.ie &&& (flushed chunk q.lag gb).iflag &&& 0x1F = gb.ie &&& gb.iflag &&& 0x1F := by
    have v := view_advhN chunk law (q := q) (gb := gb) (n := n) (j := 0) iquiet w (by
      show q.lag.synced.toNat + n * ticks_per_t gb < _
      have := w.len; have := w.sync; have := w.cart
      omega)
    exact v.1
  have step := halted_cycle_step_w chunk law w out (by omega) howed p.lines p.jheld p.stop hph hidu hack
    p.copy hst p.req p.pre p.dma p.pause hpend hen p.en hrq gb.cart (hidle _) g hk
  have w' := lagw_halted_cycle law w (by omega) howed hph g hk
  have rr := rest_real_w chunk law w
  have eg := halted_cycle_some gb g hk hph
  refine ⟨1, Nat.one_pos, ?_, ?_, ?_⟩
  · show (real chunk q.lag g, out) = Final.ref input (real chunk q.lag gb, out)
    show _ = Ratboy.Gb.cycle m_cycle (real chunk q.lag gb) input out
    rw [whole_m_cycle _ input out (by rw [rr.powered]; exact hpw) hi (by rw [rr.joypad]; exact p.buttons),
      step]
  · intro j hj0 hj1
    omega
  · refine { lag := ⟨_, w'⟩, quiet := ?_, map := ?_, room := ?_, hold := ?_, vq := ?_, ifc := ?_ }
    · intro c j hj hr
      dsimp only at hj hr ⊢
      subst eg
      have hj' : q.lag.synced.toNat + j * ticks_per_t gb < q.next_event.toNat := hj
      have hr' : q.lag.synced.toNat + j * ticks_per_t gb < 2 ^ 59 - 2 ^ 18 := hr
      have quiet := iquiet c j hj' hr'
      have hs' : ((Cpu.clock gb.cpu 0xFF { pending := gb.ie &&& gb.iflag &&& 0x1F }).phase == .stopped) =
          ((base q.lag gb c).cpu.phase == .stopped) := by
        show _ = (gb.cpu.phase == .stopped)
        simp only [Cpu.clock, hph, Cpu.halted_done]
        split
        · rfl
        · rw [hph]
      have e : base q.lag { advhc gb with ppu := DmaPpu.set_halted (advhc gb).ppu (held (advhc gb)) } c =
          { Uh gb (base q.lag gb c) with
            ppu := DmaPpu.set_halted (Uh gb (base q.lag gb c)).ppu (held (advhc gb)) } := rfl
      have hidle' : Idle (Uh gb (base q.lag gb c)) :=
        law.idle_wr _ _ _ _ _ _ (law.idle_gc _ _ _ _ _ _ (hidle c))
      have hrun : run_t j (Uh gb (base q.lag gb c)) = Uh gb (run_t j (base q.lag gb c)) := by
        unfold Uh
        rw [Commute.run_t_Wr, Behind.run_t_Gc j _ _ _ _ _ _ hs']
      rw [e, law.halt_flag j _ _ hidle' p.en, hrun]
      exact quiet
    · dsimp only
      subst eg
      exact imap
    · show g.counters.ticks.toNat < 2 ^ 59 - 2 ^ 18
      have t : g.counters.ticks = gb.counters.ticks + UInt64.ofNat (4 * ticks_per_t gb) := by
        rw [eg]; rfl
      rw [t, UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := 4 * ticks_per_t gb) (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    · intro c j hj hr
      dsimp only at hj hr ⊢
      subst eg
      have hj' : q.lag.synced.toNat + j * ticks_per_t gb < q.next_event.toNat := hj
      have hr' : q.lag.synced.toNat + j * ticks_per_t gb < 2 ^ 59 - 2 ^ 18 := hr
      have quiet := ihold c j hj' hr'
      have hs' : ((Cpu.clock gb.cpu 0xFF { pending := gb.ie &&& gb.iflag &&& 0x1F }).phase == .stopped) =
          ((base q.lag gb c).cpu.phase == .stopped) := by
        show _ = (gb.cpu.phase == .stopped)
        simp only [Cpu.clock, hph, Cpu.halted_done]
        split
        · rfl
        · rw [hph]
      have e : base q.lag { advhc gb with ppu := DmaPpu.set_halted (advhc gb).ppu (held (advhc gb)) } c =
          { Uh gb (base q.lag gb c) with
            ppu := DmaPpu.set_halted (Uh gb (base q.lag gb c)).ppu (held (advhc gb)) } := rfl
      have hidle' : Idle (Uh gb (base q.lag gb c)) :=
        law.idle_wr _ _ _ _ _ _ (law.idle_gc _ _ _ _ _ _ (hidle c))
      have hrun : run_t j (Uh gb (base q.lag gb c)) = Uh gb (run_t j (base q.lag gb c)) := by
        unfold Uh
        rw [Commute.run_t_Wr, Behind.run_t_Gc j _ _ _ _ _ _ hs']
      rw [e, law.halt_flag j _ _ hidle' p.en, hrun]
      exact quiet
    · intro c b
      dsimp only
      subst eg
      rw [vr_halted vl]
      exact win_halted law hph (hiv c b) (by show DmaPpu.hdma_enabled (PpuPort.set_vram gb.ppu b) = false; rw [vl.en]; exact p.en) (ivq c b)
    · intro hv c b
      dsimp only
      subst eg
      rw [vr_halted vl]
      exact win_halted law hph (hiv c b) (by show DmaPpu.hdma_enabled (PpuPort.set_vram gb.ppu b) = false; rw [vl.en]; exact p.en) (iifc hv c b)

end Ratboy.Quick.CaseHalt
