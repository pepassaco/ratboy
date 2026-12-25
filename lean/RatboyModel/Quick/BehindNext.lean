/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.BehindEq
/-! `next_event_for` is sound: in no T-cycle that ends before the tick it names does a bit of IF
that `ie` enables get set, and no frame ends. So until then the CPU sees the same `IE & IF` from
the parts left behind as from parts caught up. -/

namespace Ratboy.Quick.Behind

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Timer

variable {P A : Type} [QuickPpu P] [QuickApu A]

theorem earlier_le (a b : UInt64) : (earlier a b).toNat ≤ a.toNat ∧ (earlier a b).toNat ≤ b.toNat := by
  unfold earlier
  split
  · rename_i h
    rw [UInt64.lt_iff_toNat_lt] at h
    exact ⟨Nat.le_refl _, Nat.le_of_lt h⟩
  · rename_i h
    rw [UInt64.lt_iff_toNat_lt] at h
    exact ⟨Nat.le_of_not_lt h, Nat.le_refl _⟩

theorem or_bit_masked (f b ie : UInt8) (h : ie &&& b = 0) : (f ||| b) &&& ie = f &&& ie := by
  have h' : ie.toNat &&& b.toNat = 0 := by rw [← UInt8.toNat_and, h]; rfl
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_and, UInt8.toNat_and, UInt8.toNat_or]
  apply Nat.eq_of_testBit_eq
  intro i
  have hi := congrArg (fun n => n.testBit i) h'
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hi ⊢
  cases hb : b.toNat.testBit i
  · simp
  · rw [hb, Bool.and_true] at hi
    simp [hi]

/-! ## The timer -/

theorem timer_quiet (gb : Gb P A) (now : UInt64) (ie : UInt8) (j : Nat) (hn : now.toNat < 2 ^ 62)
    (hie : ie &&& 0x04 ≠ 0)
    (h : now.toNat + j * ticks_per_t gb < (next_timer gb now ie).toNat) :
    (Quick.Timer.ticked gb.timer j).2 = false := by
  have tpt : ticks_per_t gb = 1 ∨ ticks_per_t gb = 2 := by
    unfold ticks_per_t; split <;> simp
  have tptu : (if gb.double_speed then (1 : UInt64) else 2).toNat = ticks_per_t gb := by
    unfold ticks_per_t; split <;> rfl
  have one : (now + 1).toNat = now.toNat + 1 := by
    rw [UInt64.toNat_add]; simp only [UInt64.toNat_one, Nat.reducePow]; omega
  unfold next_timer at h
  dsimp only at h
  have hie' : (ie &&& 0x04 != 0) = true := by simpa using hie
  by_cases hr : gb.timer.reload = .Idle
  case neg =>
    have hr' : (gb.timer.reload != .Idle) = true := by simpa using hr
    rw [if_pos hr'] at h
    have le1 := (earlier_le (now + 1)
      (if (ie &&& 0x04 != 0 && gb.timer.tac &&& 4 != 0) = true then
        match Quick.Timer.until_overflow gb.timer with
        | some n => now + UInt64.ofNat n * if gb.double_speed then 1 else 2
        | none => now + 1
      else DISABLED)).1
    have j0 : j = 0 := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · exact h0
      · have : 1 ≤ j * ticks_per_t gb := by
          rcases tpt with t | t <;> rw [t] <;> omega
        have hh := Nat.lt_of_lt_of_le h le1
        rw [one] at hh
        omega
    subst j0; rfl
  have hr' : (gb.timer.reload != .Idle) = false := by simp [hr]
  rw [if_neg (by rw [hr']; exact Bool.false_ne_true), hie', Bool.true_and] at h
  by_cases ht : (gb.timer.tac &&& 4 != 0) = true
  case neg =>
    have ht' : (gb.timer.tac &&& 4 != 0) = false := by simpa using ht
    rw [Quick.Timer.ticked_off gb.timer hr ht']
  rw [if_pos ht] at h
  have some_ : ∃ m, Quick.Timer.until_overflow gb.timer = some m := by
    unfold Quick.Timer.until_overflow
    have a : (gb.timer.tac &&& 4 == 0) = false := by
      simpa [bne] using ht
    rw [a, hr']
    exact ⟨_, rfl⟩
  obtain ⟨m, hm⟩ := some_
  rw [hm] at h
  have mb : m ≤ 263000 := by
    unfold Quick.Timer.until_overflow at hm
    split at hm
    · cases hm
    · simp only [Quick.Timer.mod2_period] at hm
      injection hm with hm
      have := Quick.Timer.period_cases gb.timer.tac
      have ht : gb.timer.tima.toNat < 256 := gb.timer.tima.toNat_lt
      rcases this with p | p | p | p <;> rw [p] at hm <;> omega
  have val : (now + UInt64.ofNat m * if gb.double_speed then 1 else 2).toNat =
      now.toNat + m * ticks_per_t gb := by
    have : m * ticks_per_t gb ≤ 526000 := by
      rcases tpt with t | t <;> rw [t] <;> omega
    rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat', tptu,
      Nat.mod_eq_of_lt (show m < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show m * ticks_per_t gb < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show now.toNat + m * ticks_per_t gb < 2 ^ 64 by omega)]
  have h' : now.toNat + j * ticks_per_t gb < now.toNat + m * ticks_per_t gb := by
    rw [← val]; exact h
  have jm : j < m := by
    rcases tpt with t | t <;> rw [t] at h' <;> omega
  exact ((Quick.Timer.until_overflow_spec gb.timer m hm).2.1 j jm).1

/-! ## The serial port -/

theorem shift_to_keeps (target : UInt8) (fuel : Nat) (s : Serial) :
    (Serial.shift_to target fuel s).left = s.left ∧
      (Serial.shift_to target fuel s).active = s.active := by
  induction fuel generalizing s with
  | zero => exact ⟨rfl, rfl⟩
  | succ fuel ih =>
    unfold Serial.shift_to
    split
    · exact ih _
    · exact ⟨rfl, rfl⟩

theorem serial_step (s : Serial) (h : s.active = true) (hl : 2 ≤ s.left.toNat) :
    s.tick.2 = false ∧ s.tick.1.active = true ∧ s.tick.1.left.toNat = s.left.toNat - 1 := by
  have lt : s.left.toNat < 4294967296 := s.left.toNat_lt
  have sub : (s.left - 1).toNat = s.left.toNat - 1 := by
    rw [UInt32.toNat_sub]; simp only [UInt32.toNat_one, Nat.reducePow]; omega
  have nz : ((Serial.shift_to (({ s with left := s.left - 1 } : Serial).cnt_for (s.left - 1)) 256
      { s with left := s.left - 1 }).left == 0) = false := by
    rw [(shift_to_keeps _ _ _).1, beq_eq_false_iff_ne]
    intro e
    have := congrArg UInt32.toNat e
    rw [sub, UInt32.toNat_zero] at this
    omega
  unfold Serial.tick
  rw [h]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i c
    rw [(shift_to_keeps _ _ _).1, beq_iff_eq] at c
    have z := congrArg UInt32.toNat c
    rw [UInt32.toNat_zero] at z
    change (s.left - 1).toNat = 0 at z
    omega
  refine ⟨rfl, ?_, ?_⟩
  · rw [(shift_to_keeps _ _ _).2]
  · rw [(shift_to_keeps _ _ _).1]
    exact sub

theorem S1_quiet (j : Nat) (gb : Gb P A) (h : gb.serial.active = true) (hj : j < gb.serial.left.toNat) :
    (iter S1 j gb).iflag = gb.iflag := by
  induction j generalizing gb with
  | zero => rfl
  | succ j ih =>
    have st := serial_step gb.serial h (by omega)
    have f : (S1 gb).iflag = gb.iflag := by
      show gb.iflag ||| (if gb.serial.tick.2 then 0x08 else 0) = gb.iflag
      rw [st.1]
      exact UInt8.or_zero
    show (iter S1 j (S1 gb)).iflag = gb.iflag
    rw [ih (S1 gb) st.2.1 (by show j < gb.serial.tick.1.left.toNat; omega), f]

theorem S1_masked (j : Nat) (gb : Gb P A) (ie : UInt8) (h : ie &&& 0x08 = 0) :
    (iter S1 j gb).iflag &&& ie = gb.iflag &&& ie := by
  induction j generalizing gb with
  | zero => rfl
  | succ j ih =>
    show (iter S1 j (S1 gb)).iflag &&& ie = _
    rw [ih]
    show (gb.iflag ||| (if gb.serial.tick.2 then 0x08 else 0)) &&& ie = _
    split
    · exact or_bit_masked _ _ _ h
    · rw [UInt8.or_zero]

theorem S1_frames (j : Nat) (gb : Gb P A) : (iter S1 j gb).counters = gb.counters := by
  induction j generalizing gb with
  | zero => rfl
  | succ j ih => exact ih (S1 gb)

/-! ## The counters' side together -/

theorem C_quiet (gb : Gb P A) (now : UInt64) (ie : UInt8) (j : Nat) (hn : now.toNat < 2 ^ 62)
    (ht : now.toNat + j * ticks_per_t gb < (next_timer gb now ie).toNat)
    (hs : now.toNat + j * ticks_per_t gb < (next_serial gb now ie).toNat) :
    (iter C j gb).iflag &&& ie = gb.iflag &&& ie ∧ (iter C j gb).counters = gb.counters := by
  rw [C_iter]
  unfold counters_sync
  split
  case isFalse => exact ⟨rfl, rfl⟩
  dsimp only
  rw [serial_eq, Quick.Timer.run_eq_ticks]
  generalize hx : ({ gb with timer := (Quick.Timer.ticked gb.timer j).1, iflag := if (Quick.Timer.ticked gb.timer j).2 = true then gb.iflag ||| 0x04 else gb.iflag } : Gb P A) = x
  have xf : x.iflag &&& ie = gb.iflag &&& ie := by
    rw [← hx]
    show (if (Quick.Timer.ticked gb.timer j).2 = true then gb.iflag ||| 0x04 else gb.iflag) &&& ie = _
    by_cases hie : ie &&& 0x04 = 0
    · split
      · exact or_bit_masked _ _ _ hie
      · rfl
    · rw [timer_quiet gb now ie j hn hie ht, if_neg Bool.false_ne_true]
  have xs : x.serial = gb.serial := by rw [← hx]
  have xc : x.counters = gb.counters := by rw [← hx]
  refine ⟨?_, by rw [S1_frames, xc]⟩
  rw [← xf]
  by_cases hie : ie &&& 0x08 = 0
  · exact S1_masked j x ie hie
  by_cases ha : gb.serial.active = true
  case neg =>
    have ha' : x.serial.active = false := by rw [xs]; simpa using ha
    have : ∀ m, iter S1 m x = x := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => show iter S1 m (S1 x) = x; rw [S1_inactive x ha', ih]
    rw [this]
  have jl : j < gb.serial.left.toNat := by
    have hie' : (ie &&& 0x08 != 0) = true := by simpa using hie
    have lt : gb.serial.left.toNat < 4294967296 := gb.serial.left.toNat_lt
    have tpt : ticks_per_t gb = 1 ∨ ticks_per_t gb = 2 := by
      unfold ticks_per_t; split <;> simp
    have tptu : (if gb.double_speed then (1 : UInt64) else 2).toNat = ticks_per_t gb := by
      unfold ticks_per_t; split <;> rfl
    unfold next_serial at hs
    dsimp only at hs
    rw [hie', ha] at hs
    simp only [Bool.and_self, ↓reduceIte] at hs
    have : gb.serial.left.toNat * ticks_per_t gb ≤ 8589934592 := by
      rcases tpt with t | t <;> rw [t] <;> omega
    rw [UInt64.toNat_add, UInt64.toNat_mul, UInt32.toNat_toUInt64, tptu,
      Nat.mod_eq_of_lt (show gb.serial.left.toNat * ticks_per_t gb < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt
        (show now.toNat + gb.serial.left.toNat * ticks_per_t gb < 2 ^ 64 by omega)] at hs
    rcases tpt with t | t <;> rw [t] at hs <;> omega
  rw [S1_quiet j x (by rw [xs]; exact ha) (by rw [xs]; exact jl)]

/-! ## The whole -/

theorem dots_before (p len : Nat) (now k : UInt64) (hk : 1 ≤ k.toNat)
    (hb : now.toNat + 2 * k.toNat < 2 ^ 63)
    (h : now.toNat + len < (dot_tick now p k).toNat) : hits p len 2 < k.toNat := by
  have sub : (k - 1).toNat = k.toNat - 1 := by
    have : k.toNat < 18446744073709551616 := k.toNat_lt
    rw [UInt64.toNat_sub]; simp only [UInt64.toNat_one, Nat.reducePow]; omega
  have val : (dot_tick now p k).toNat =
      now.toNat + (if p % 2 = 0 then 2 else 1) + 2 * (k.toNat - 1) := by
    unfold dot_tick
    have f : (if (p % 2 == 0) = true then (2 : UInt64) else 1).toNat = if p % 2 = 0 then 2 else 1 := by
      by_cases e : p % 2 = 0
      · rw [if_pos (beq_iff_eq.mpr e), if_pos e]; rfl
      · rw [if_neg (fun h => e (beq_iff_eq.mp h)), if_neg e]; rfl
    rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, f, sub,
      show (2 : UInt64).toNat = 2 from rfl]
    split <;> omega
  rw [val] at h
  unfold hits
  dsimp only
  split at h <;> split <;> omega

/-- **`next_event_for` is sound.** `j` T-cycles that end before the tick it names, from the state at
`synced`, set no bit of IF that `ie` enables and end no frame. -/
theorem next_event_sound (Good : Gb P A → Prop) (quiet : QuietPpu Good) (gb : Gb P A) (q : Lag)
    (ie : UInt8) (j : Nat) (hg : Good gb) (hn : q.synced.toNat < 2 ^ 62)
    (hroom : (DmaPpu.cc gb.ppu).toNat + 2 * (j * ticks_per_t gb) < ROOM)
    (hk : ∀ k, next_ppu_dot gb ie = some k → 1 ≤ k.toNat ∧ q.synced.toNat + 2 * k.toNat < 2 ^ 63)
    (h : q.synced.toNat + j * ticks_per_t gb < (next_event_for gb q ie).toNat) :
    let g0 : Gb P A := { gb with counters := { gb.counters with ticks := q.synced } }
    (run_t j g0).iflag &&& ie = gb.iflag &&& ie ∧ (run_t j g0).counters.frames = gb.counters.frames := by
  intro g0
  unfold next_event_for at h
  dsimp only at h
  have e1 := earlier_le
    (earlier (match next_ppu_dot gb ie with
      | some k => dot_tick q.synced gb.tick_phase.toNat k
      | none => DISABLED) (next_timer gb q.synced ie)) (next_serial gb q.synced ie)
  have e2 := earlier_le (match next_ppu_dot gb ie with
      | some k => dot_tick q.synced gb.tick_phase.toNat k
      | none => DISABLED) (next_timer gb q.synced ie)
  generalize hlen : j * ticks_per_t gb = len at h
  -- the dots that pass are before the PPU's event
  have dots : ∀ k, next_ppu_dot gb ie = some k → hits gb.tick_phase.toNat len 2 < k.toNat := by
    intro k e
    have a := hk k e
    refine dots_before _ _ q.synced k a.1 a.2 ?_
    have : (next_ppu_dot gb ie) = some k := e
    rw [this] at h e1 e2
    dsimp only at h e1 e2
    omega
  have hle : hits gb.tick_phase.toNat len 2 ≤ len := by
    unfold hits; dsimp only; split <;> omega
  have ppu := quiet gb ie (hits gb.tick_phase.toNat len 2) hg (by rw [hlen] at hroom; omega) dots
  have tpt0 : ticks_per_t g0 = ticks_per_t gb := rfl
  have ph0 : g0.tick_phase = gb.tick_phase := rfl
  rw [run_t_eq, tpt0, hlen, ticks_parts]
  unfold parts
  dsimp only
  rw [ph0]
  generalize hd : hits gb.tick_phase.toNat len 2 = d at ppu
  generalize hits gb.tick_phase.toNat len 256 = k
  generalize hy : iter Kt k (iter Ap d (iter ppu_dot d (Ht len g0))) = y
  -- `y`: the state after the ticks, before the counters
  have ydot : (iter ppu_dot d (Ht len g0)).iflag = (iter ppu_dot d gb).iflag ∧
      (iter ppu_dot d (Ht len g0)).counters.frames = (iter ppu_dot d gb).counters.frames ∧
      (iter ppu_dot d (Ht len g0)).timer = gb.timer ∧
      (iter ppu_dot d (Ht len g0)).serial = gb.serial ∧
      (iter ppu_dot d (Ht len g0)).double_speed = gb.double_speed := by
    have same : iter ppu_dot d (Ht len g0) =
        { iter ppu_dot d gb with
          tick_phase := gb.tick_phase + UInt8.ofNat len,
          counters := { (iter ppu_dot d gb).counters with ticks := q.synced + UInt64.ofNat len } } := by
      refine iter_comm ppu_dot (fun y => { y with
        tick_phase := gb.tick_phase + UInt8.ofNat len,
        counters := { y.counters with ticks := q.synced + UInt64.ofNat len } }) ?_ d gb
      intro y
      refine (ppu_dot_set y y.apu y.cart (gb.tick_phase + UInt8.ofNat len)
        (q.synced + UInt64.ofNat len)).trans ?_
      rw [← (ppu_dot_keeps y).apu, ← (ppu_dot_keeps y).cart]
    have keeps : ∀ (m : Nat) (x : Gb P A), (iter ppu_dot m x).timer = x.timer ∧
        (iter ppu_dot m x).serial = x.serial ∧ (iter ppu_dot m x).double_speed = x.double_speed := by
      intro m
      induction m with
      | zero => intro x; exact ⟨rfl, rfl, rfl⟩
      | succ m ih =>
        intro x
        have k := ppu_dot_keeps x
        have i := ih (ppu_dot x)
        exact ⟨i.1.trans k.timer, i.2.1.trans k.serial, i.2.2.trans k.ds⟩
    rw [same]
    exact ⟨rfl, rfl, (keeps d gb).1, (keeps d gb).2.1, (keeps d gb).2.2⟩
  have yk : y.iflag = (iter ppu_dot d gb).iflag ∧
      y.counters.frames = (iter ppu_dot d gb).counters.frames ∧ y.timer = gb.timer ∧
      y.serial = gb.serial ∧ y.double_speed = gb.double_speed := by
    rw [← hy, Kt_iter, Ap_iter]
    exact ydot
  have nt : next_timer y q.synced ie = next_timer gb q.synced ie := by
    unfold next_timer
    rw [yk.2.2.1, yk.2.2.2.2]
  have ns : next_serial y q.synced ie = next_serial gb q.synced ie := by
    unfold next_serial
    rw [yk.2.2.2.1, yk.2.2.2.2]
  have yt : ticks_per_t y = ticks_per_t gb := by
    unfold ticks_per_t; rw [yk.2.2.2.2]
  have hT : q.synced.toNat + len < (next_timer gb q.synced ie).toNat :=
    Nat.lt_of_lt_of_le h (Nat.le_trans e1.1 e2.2)
  have hS : q.synced.toNat + len < (next_serial gb q.synced ie).toNat := Nat.lt_of_lt_of_le h e1.2
  have c := C_quiet y q.synced ie j hn (by rw [nt, yt, hlen]; exact hT) (by rw [ns, yt, hlen]; exact hS)
  exact ⟨c.1.trans (by rw [yk.1]; exact ppu.1), by rw [c.2, yk.2.1]; exact ppu.2⟩

/-! ## The PPU's held requests -/

theorem C_hold (gb : Gb P A) : (C gb).ppu_irq_hold = gb.ppu_irq_hold := by
  unfold C S1 Tn Fr
  split <;> rfl

theorem iter_C_hold (n : Nat) (gb : Gb P A) : (iter C n gb).ppu_irq_hold = gb.ppu_irq_hold := by
  induction n generalizing gb with
  | zero => rfl
  | succ n ih => exact (ih (C gb)).trans (C_hold gb)

/-- **`next_event_for` is sound for the held requests too** (`QuietHold`): `j` T-cycles that end
before the tick it names put no request `ie` enables on hold. -/
theorem next_event_hold (Good : Gb P A → Prop) (qh : QuietHold Good) (gb : Gb P A) (q : Lag)
    (ie : UInt8) (j : Nat) (hg : Good gb)
    (hroom : (DmaPpu.cc gb.ppu).toNat + 2 * (j * ticks_per_t gb) < ROOM)
    (hk : ∀ k, next_ppu_dot gb ie = some k → 1 ≤ k.toNat ∧ q.synced.toNat + 2 * k.toNat < 2 ^ 63)
    (h : q.synced.toNat + j * ticks_per_t gb < (next_event_for gb q ie).toNat) :
    let g0 : Gb P A := { gb with counters := { gb.counters with ticks := q.synced } }
    (run_t j g0).ppu_irq_hold &&& ie = gb.ppu_irq_hold &&& ie := by
  intro g0
  unfold next_event_for at h
  dsimp only at h
  have e1 := earlier_le
    (earlier (match next_ppu_dot gb ie with
      | some k => dot_tick q.synced gb.tick_phase.toNat k
      | none => DISABLED) (next_timer gb q.synced ie)) (next_serial gb q.synced ie)
  have e2 := earlier_le (match next_ppu_dot gb ie with
      | some k => dot_tick q.synced gb.tick_phase.toNat k
      | none => DISABLED) (next_timer gb q.synced ie)
  generalize hlen : j * ticks_per_t gb = len at h
  have dots : ∀ k, next_ppu_dot gb ie = some k → hits gb.tick_phase.toNat len 2 < k.toNat := by
    intro k e
    have a := hk k e
    refine dots_before _ _ q.synced k a.1 a.2 ?_
    have : (next_ppu_dot gb ie) = some k := e
    rw [this] at h e1 e2
    dsimp only at h e1 e2
    omega
  have hle : hits gb.tick_phase.toNat len 2 ≤ len := by
    unfold hits; dsimp only; split <;> omega
  have ppu := qh gb ie (hits gb.tick_phase.toNat len 2) hg (by rw [hlen] at hroom; omega) dots
  have tpt0 : ticks_per_t g0 = ticks_per_t gb := rfl
  have ph0 : g0.tick_phase = gb.tick_phase := rfl
  rw [run_t_eq, tpt0, hlen, ticks_parts]
  unfold parts
  dsimp only
  rw [ph0, iter_C_hold, Kt_iter, Ap_iter]
  dsimp only
  generalize hits gb.tick_phase.toNat len 2 = d at ppu
  have same : iter ppu_dot d (Ht len g0) =
      { iter ppu_dot d gb with
        tick_phase := gb.tick_phase + UInt8.ofNat len,
        counters := { (iter ppu_dot d gb).counters with ticks := q.synced + UInt64.ofNat len } } := by
    refine iter_comm ppu_dot (fun y => { y with
      tick_phase := gb.tick_phase + UInt8.ofNat len,
      counters := { y.counters with ticks := q.synced + UInt64.ofNat len } }) ?_ d gb
    intro y
    refine (ppu_dot_set y y.apu y.cart (gb.tick_phase + UInt8.ofNat len)
      (q.synced + UInt64.ofNat len)).trans ?_
    rw [← (ppu_dot_keeps y).apu, ← (ppu_dot_keeps y).cart]
  rw [same]
  exact ppu

end Ratboy.Quick.Behind
