/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.Sound
import RatboyModel.Quick.BehindNext
import RatboyModel.Quick.Whole
import RatboyModel.Quick.AssemblyW
/-! # quick = cycle: the loop head and fresh events

* `quiet_fresh`: a `next_event` just computed by `Behind.next_event` gives `Stop.Quiet`;
* `obs_inv`, `obs_lt`: the loop head (`Final.obs`) keeps `Sound.Inv` and leaves
  `ticks < next_event`;
* `whole_inv`: `Sound.Inv` after lib.rt's slow path (`settle`, whole `Gb::cycle`, `resynced`). -/

namespace Ratboy.Quick.Behind

open Ratboy.Gb Ratboy.Gb.Clock

variable {P A : Type} [QuickPpu P] [QuickApu A]

theorem BulkApu.iter_wf (ap : BulkApu A) :
    ∀ (n : Nat) (a : A), QuickApu.wf a → QuickApu.wf (iter ClockApu.tick n a)
  | 0, _, h => h
  | n + 1, a, h => BulkApu.iter_wf ap n (ClockApu.tick a) (ap.tick a h)

/-- `apu_flush` keeps the sound unit well formed. -/
theorem BulkApu.flush_wf (ap : BulkApu A) (q : Lag) (gb : Gb P A)
    (hw : QuickApu.wf gb.apu) : QuickApu.wf (apu_flush q gb).2.apu := by
  unfold apu_flush
  dsimp only
  split
  · show QuickApu.wf (QuickApu.run gb.apu q.apu_owed)
    rw [ap.run _ _ hw]; exact ap.iter_wf _ _ hw
  · exact hw


end Ratboy.Quick.Behind

namespace Ratboy.Quick.CaseObs

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Quick.Behind Ratboy.Quick.Lib Ratboy.Quick.Loop
  Ratboy.Quick.Assembly Ratboy.Quick.Frame Ratboy.Quick.CaseCart

variable {P A : Type} [LibPpu P] [QuickApu A]

/-- What the loop head needs of the PPU beyond `Assembly.Laws`. -/
structure ObsLaws (Good : Gb P A → Prop) : Prop where
  /-- `Good` does not depend on the tick phase. -/
  good_phase : ∀ (gb : Gb P A) ph, Good gb → Good { gb with tick_phase := ph }
  /-- Nor on the APU. -/
  good_apu : ∀ (gb : Gb P A) a, Good gb → Good { gb with apu := a }
  /-- While the clock has room, the PPU's next event is not absurdly far off. -/
  horizon : ∀ (gb : Gb P A) ie k, Good gb → (DmaPpu.cc gb.ppu).toNat < ROOM →
    next_ppu_dot gb ie = some k → k.toNat < 2 ^ 60

/-- The PPU's quiet laws: before its next event no dot sets an enabled IF bit, ends a frame or puts
an enabled request on hold. -/
structure Quiets (Good : Gb P A → Prop) : Prop where
  ppu : QuietPpu Good
  hold : QuietHold Good
  /-- What a VRAM store leaves alone. -/
  vram : Stop.VramLaws Good

/-- A running serial transfer has bits left. -/
def SerialOk (gb : Gb P A) : Prop := gb.serial.active = true → 0 < gb.serial.left.toNat

/-! ## The APU does not show in IF nor in the frame counter -/

def Sa (a : A) (gb : Gb P A) : Gb P A := { gb with apu := a }

theorem run_t_Sa (n : Nat) (x : Gb P A) (a : A) :
    (run_t n (Sa a x)).iflag = (run_t n x).iflag ∧
      (run_t n (Sa a x)).counters = (run_t n x).counters ∧
      (run_t n (Sa a x)).ppu_irq_hold = (run_t n x).ppu_irq_hold := by
  have e : run_t n x = run_t n (Sc x.cart x) := rfl
  have e' : run_t n (Sa a x) = run_t n (Sc x.cart (Sa a x)) := rfl
  have dot : ∀ y : Gb P A, ppu_dot (Sa a y) = Sa a (ppu_dot y) := by
    intro y
    have h := ppu_dot_set y a y.cart y.tick_phase y.counters.ticks
    have kp := ppu_dot_keeps y
    refine Eq.trans h ?_
    rw [← kp.cart, ← kp.phase, ← D_ticks y]
    rfl
  have CS : ∀ y : Gb P A, C (Sa a y) = Sa a (C y) := by
    intro y; unfold C
    rw [show (Sa a y).stop_mode = y.stop_mode from rfl]
    split <;> rfl
  have key : ∀ (m d : Nat) (y : Gb P A), ∃ b,
      iter C m (iter Ap d (Sa a y)) = Sa b (iter C m (iter Ap d y)) := by
    intro m d y
    refine ⟨if y.stop_mode then a else iter ClockApu.tick d a, ?_⟩
    have h : iter Ap d (Sa a y) =
        Sa (if y.stop_mode then a else iter ClockApu.tick d a) (iter Ap d y) := by
      rw [Ap_iter, Ap_iter]; rfl
    rw [h]
    have CS' : ∀ (b : A) (z : Gb P A), C (Sa b z) = Sa b (C z) := by
      intro b z; unfold C
      rw [show (Sa b z).stop_mode = z.stop_mode from rfl]
      split <;> rfl
    exact iter_comm C (Sa _) (CS' _) m _
  rw [e, e', run_t_split, run_t_split]
  rw [show ticks_per_t (Sa a x) = ticks_per_t x from rfl,
    show (Sa a x).tick_phase = x.tick_phase from rfl,
    show ∀ m, Ht m (Sa a x) = Sa a (Ht m x) from fun _ => rfl,
    iter_comm ppu_dot (Sa a) dot]
  obtain ⟨b, hb⟩ := key n (hits x.tick_phase.toNat (n * ticks_per_t x) 2)
    (iter ppu_dot (hits x.tick_phase.toNat (n * ticks_per_t x) 2) (Ht (n * ticks_per_t x) x))
  rw [hb]
  exact ⟨rfl, rfl, rfl⟩

/-! ## The PPU's next dot -/

theorem next_ppu_dot_pos (gb : Gb P A) (ie : UInt8) (k : UInt64) (h : next_ppu_dot gb ie = some k) :
    1 ≤ k.toNat := by
  unfold next_ppu_dot at h
  split at h
  · injection h with h; subst h; exact Nat.le_refl _
  dsimp only at h
  split at h
  case isFalse => cases h
  rename_i hne
  injection h with h
  subst h
  split
  · exact Nat.le_refl _
  rename_i hle
  generalize hev : next_ppu_ev gb ie = ev at hne hle ⊢
  have h1 : (DmaPpu.cc gb.ppu).toNat < ev.toNat := by
    rw [UInt64.le_iff_toNat_le] at hle; omega
  have h2 : ev.toNat < 18446744073709551615 := by
    have lt : ev.toNat < 18446744073709551616 := ev.toNat_lt
    have : ev.toNat ≠ 18446744073709551615 := by
      intro e
      have : ev = DISABLED := UInt64.toNat_inj.mp (by rw [e]; rfl)
      rw [this] at hne
      exact absurd hne (by decide)
    omega
  have clt : (DmaPpu.cc gb.ppu).toNat < 18446744073709551616 := (DmaPpu.cc gb.ppu).toNat_lt
  cases QuickPpu.ds gb.ppu
  · simp only [Bool.false_eq_true, if_false]
    rw [UInt64.toNat_div, UInt64.toNat_sub, UInt64.toNat_add, UInt64.toNat_sub]
    simp only [UInt64.toNat_one, Nat.reducePow]
    omega
  · simp only [if_true]
    rw [UInt64.toNat_div, UInt64.toNat_sub, UInt64.toNat_add, UInt64.toNat_sub]
    simp only [UInt64.toNat_one, show (2 : UInt64).toNat = 2 from rfl, Nat.reducePow]
    omega

/-! ## A fresh `next_event` is quiet -/

/-- **A `next_event` just computed (`Behind.next_event`, as lib.rt does) is quiet**: nothing behind
can set an enabled IF bit or end a frame before it. No lag invariant is needed. -/
theorem quiet_fresh {Good : Gb P A → Prop} (quiet : Quiets Good) (law : ObsLaws Good)
    (q : Quick) (gb : Gb P A) (hg : Good gb) (hn : q.lag.synced.toNat < 2 ^ 59 - 2 ^ 18)
    (hclock : (DmaPpu.cc gb.ppu).toNat ≤ 2 * q.lag.synced.toNat + 2 ^ 19)
    (hq : q.next_event = Behind.next_event gb q.lag) : ∀ c, Stop.Quiet q gb c := by
  intro c j hj hr
  rw [hq] at hj
  unfold Behind.next_event at hj
  have room : (DmaPpu.cc gb.ppu).toNat + 2 * (j * ticks_per_t gb) < ROOM := by
    show _ < 2 ^ 60
    omega
  have snd := next_event_sound Good quiet.ppu gb q.lag gb.ie j hg (by omega) room (fun k hk => by
    have a := next_ppu_dot_pos gb gb.ie k hk
    have b := law.horizon gb gb.ie k hg (by show _ < 2 ^ 60; omega) hk
    exact ⟨a, by omega⟩) hj
  dsimp only at snd
  have e : run_t j (base q.lag gb c) = run_t j (Sc c (Sa (iter ClockApu.tick q.lag.apu_owed.toNat gb.apu)
      ({ gb with counters := { gb.counters with ticks := q.lag.synced } } : Gb P A))) := rfl
  rw [e, run_t_Sc]
  have s := run_t_Sa j ({ gb with counters := { gb.counters with ticks := q.lag.synced } } : Gb P A)
    (iter ClockApu.tick q.lag.apu_owed.toNat gb.apu)
  refine ⟨?_, ?_⟩
  · show (run_t j (Sa _ _)).iflag &&& gb.ie &&& 0x1F = _
    rw [s.1, snd.1]
  · show (run_t j (Sa _ _)).counters.frames = _
    rw [s.2.1, snd.2]

/-- **Nor does it put an enabled request on hold.** -/
theorem hold_fresh {Good : Gb P A → Prop} (quiet : Quiets Good) (law : ObsLaws Good)
    (q : Quick) (gb : Gb P A) (hg : Good gb) (hn : q.lag.synced.toNat < 2 ^ 59 - 2 ^ 18)
    (hclock : (DmaPpu.cc gb.ppu).toNat ≤ 2 * q.lag.synced.toNat + 2 ^ 19)
    (hq : q.next_event = Behind.next_event gb q.lag) : ∀ c, Stop.QuietH q gb c := by
  intro c j hj hr
  rw [hq] at hj
  unfold Behind.next_event at hj
  have room : (DmaPpu.cc gb.ppu).toNat + 2 * (j * ticks_per_t gb) < ROOM := by
    show _ < 2 ^ 60
    omega
  have snd := next_event_hold Good quiet.hold gb q.lag gb.ie j hg room (fun k hk => by
    have a := next_ppu_dot_pos gb gb.ie k hk
    have b := law.horizon gb gb.ie k hg (by show _ < 2 ^ 60; omega) hk
    exact ⟨a, by omega⟩) hj
  dsimp only at snd
  have e : run_t j (base q.lag gb c) = run_t j (Sc c (Sa (iter ClockApu.tick q.lag.apu_owed.toNat gb.apu)
      ({ gb with counters := { gb.counters with ticks := q.lag.synced } } : Gb P A))) := rfl
  rw [e, run_t_Sc]
  have s := run_t_Sa j ({ gb with counters := { gb.counters with ticks := q.lag.synced } } : Gb P A)
    (iter ClockApu.tick q.lag.apu_owed.toNat gb.apu)
  show (run_t j (Sa _ _)).ppu_irq_hold &&& gb.ie = _
  rw [s.2.2, snd]

/-- **The window of `next_event_for` at any IE mask**, from the console at `synced`. -/
theorem win_fresh {Good : Gb P A → Prop} (quiet : Quiets Good) (law : ObsLaws Good)
    (q : Quick) (gb : Gb P A) (ie : UInt8) (hg : Good gb) (hn : q.lag.synced.toNat < 2 ^ 59 - 2 ^ 18)
    (hclock : (DmaPpu.cc gb.ppu).toNat ≤ 2 * q.lag.synced.toNat + 2 ^ 19) :
    ∀ c, Stop.Win (next_event_for gb q.lag ie) ie q gb c := by
  intro c j hj hr
  have room : (DmaPpu.cc gb.ppu).toNat + 2 * (j * ticks_per_t gb) < ROOM := by
    show _ < 2 ^ 60
    omega
  have hk : ∀ k, next_ppu_dot gb ie = some k → 1 ≤ k.toNat ∧ q.lag.synced.toNat + 2 * k.toNat < 2 ^ 63 :=
    fun k hk => by
      have a := next_ppu_dot_pos gb ie k hk
      have b := law.horizon gb ie k hg (by show _ < 2 ^ 60; omega) hk
      exact ⟨a, by omega⟩
  have snd := next_event_sound Good quiet.ppu gb q.lag ie j hg (by omega) room hk hj
  have hld := next_event_hold Good quiet.hold gb q.lag ie j hg room hk hj
  dsimp only at snd hld
  have e : run_t j (base q.lag gb c) = run_t j (Sc c (Sa (iter ClockApu.tick q.lag.apu_owed.toNat gb.apu)
      ({ gb with counters := { gb.counters with ticks := q.lag.synced } } : Gb P A))) := rfl
  rw [e, run_t_Sc]
  have s := run_t_Sa j ({ gb with counters := { gb.counters with ticks := q.lag.synced } } : Gb P A)
    (iter ClockApu.tick q.lag.apu_owed.toNat gb.apu)
  refine ⟨?_, ?_, ?_⟩
  · show (run_t j (Sa _ _)).iflag &&& ie = _
    rw [s.1, snd.1]
  · show (run_t j (Sa _ _)).ppu_irq_hold &&& ie = _
    rw [s.2.2, hld]
  · show (run_t j (Sa _ _)).counters.frames = _
    rw [s.2.1, snd.2]

/-- `next_event_for` does not see the VRAM. -/
theorem next_event_vr {Good : Gb P A → Prop} (vl : Stop.VramLaws Good) (gb : Gb P A) (q : Lag)
    (ie : UInt8) (b : ByteArray) : next_event_for (Stop.vr gb b) q ie = next_event_for gb q ie := by
  unfold next_event_for
  rw [vl.dot]
  rfl

/-- **A fresh `next_event` is quiet for every VRAM content.** -/
theorem vq_fresh {Good : Gb P A → Prop} (quiet : Quiets Good) (law : ObsLaws Good)
    (q : Quick) (gb : Gb P A) (hg : Good gb) (hn : q.lag.synced.toNat < 2 ^ 59 - 2 ^ 18)
    (hclock : (DmaPpu.cc gb.ppu).toNat ≤ 2 * q.lag.synced.toNat + 2 ^ 19)
    (hq : q.next_event = Behind.next_event gb q.lag) :
    ∀ c b, Stop.Win q.next_event gb.ie q (Stop.vr gb b) c := by
  intro c b
  have e : q.next_event = next_event_for (Stop.vr gb b) q.lag (Stop.vr gb b).ie := by
    rw [hq, next_event_vr quiet.vram]; rfl
  rw [e]
  exact win_fresh quiet law q (Stop.vr gb b) _ (quiet.vram.good gb b hg) hn
    (by show (DmaPpu.cc (PpuPort.set_vram gb.ppu b)).toNat ≤ _; rw [quiet.vram.cc]; exact hclock) c

/-! ## Catching up keeps `Good` and `SerialOk` -/

theorem counters_sync_frame (n : Nat) (x : Gb P A) :
    ∃ t s f, counters_sync n x = { x with timer := t, serial := s, iflag := f } := by
  rw [← C_iter]
  have : ∀ (m : Nat) (t : _) (s : _) (f : UInt8), ∃ t' s' f',
      iter C m ({ x with timer := t, serial := s, iflag := f } : Gb P A) =
        { x with timer := t', serial := s', iflag := f' } := by
    intro m
    induction m with
    | zero => intro t s f; exact ⟨t, s, f, rfl⟩
    | succ m ih =>
      intro t s f
      show ∃ t' s' f', iter C m (C _) = _
      unfold C
      split
      · exact ih t s f
      · exact ih _ _ _
  exact this n x.timer x.serial x.iflag

theorem serialOk_tick (s : Ratboy.Gb.Serial) (h : s.active = true → 0 < s.left.toNat) :
    s.tick.1.active = true → 0 < s.tick.1.left.toNat := by
  unfold Ratboy.Gb.Serial.tick
  split
  · exact h
  dsimp only
  split
  · intro c; cases c
  · rename_i hz
    intro _
    refine Nat.pos_of_ne_zero (fun e => hz (beq_iff_eq.mpr ?_))
    exact UInt32.toNat_inj.mp (by rw [e]; rfl)

theorem serialOk_C (n : Nat) (x : Gb P A) (h : SerialOk x) : SerialOk (iter C n x) := by
  induction n generalizing x with
  | zero => exact h
  | succ n ih =>
    refine ih (C x) ?_
    unfold C
    split
    · exact h
    · exact serialOk_tick x.serial h

theorem serial_dots (n : Nat) (x : Gb P A) : (iter ppu_dot n x).serial = x.serial := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact (ih (ppu_dot x)).trans (ppu_dot_keeps x).serial

theorem sync_keeps (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle)
    (ol : ObsLaws Good) (q : Lag) (gb : Gb P A) (hg : Good gb)
    (hroom : (DmaPpu.cc gb.ppu).toNat + 2 * (gb.counters.ticks - q.synced).toNat < ROOM) :
    Good (sync chunk q gb).2 ∧ (SerialOk gb → SerialOk (sync chunk q gb).2) ∧
      (DmaPpu.cc (sync chunk q gb).2.ppu).toNat ≤
        (DmaPpu.cc gb.ppu).toNat + 2 * (gb.counters.ticks - q.synced).toNat := by
  unfold sync
  dsimp only
  split
  · exact ⟨hg, id, Nat.le_add_right _ _⟩
  have g1 : Good (cart_sync q gb).2 := by
    rw [cart_sync_eq]; exact good_Sc law gb _ hg
  have s1 : SerialOk gb → SerialOk (cart_sync q gb).2 := by
    rw [cart_sync_eq]; exact id
  have p1 : (cart_sync q gb).2.ppu = gb.ppu := by rw [cart_sync_eq]; rfl
  generalize (cart_sync q gb).2 = x at g1 s1 p1 ⊢
  generalize (gb.counters.ticks - q.synced).toNat = L at hroom ⊢
  generalize L / ticks_per_t x = nt
  have hd : hits x.tick_phase.toNat L 2 ≤ L := by unfold hits; dsimp only; split <;> omega
  generalize hits x.tick_phase.toNat L 2 = d at hd ⊢
  have g2 : Good (counters_sync nt x) := by
    obtain ⟨t, s, f, e⟩ := counters_sync_frame nt x
    rw [e]; exact law.bulk.frame x t s f x.cart g1
  have p2 : (counters_sync nt x).ppu = x.ppu := by
    obtain ⟨t, s, f, e⟩ := counters_sync_frame nt x
    rw [e]
  have s2 : SerialOk gb → SerialOk (counters_sync nt x) := by
    intro h; rw [← C_iter]; exact serialOk_C _ _ (s1 h)
  generalize counters_sync nt x = y at g2 s2 p2 ⊢
  have r : (DmaPpu.cc y.ppu).toNat + 2 * d < ROOM := by rw [p2, p1]; omega
  have gi := good_iter law.bulk d y g2 r
  unfold ppu_dots
  rw [ppu_dots_loop_eq chunk Good law.bulk _ _ _ g2 r (Nat.le_refl _)]
  refine ⟨ol.good_phase _ _ gi.1, fun h => ?_, ?_⟩
  · show (iter ppu_dot d y).serial.active = true → 0 < (iter ppu_dot d y).serial.left.toNat
    rw [serial_dots]
    exact s2 h
  · show (DmaPpu.cc (iter ppu_dot d y).ppu).toNat ≤ _
    have := gi.2
    rw [p2, p1] at this
    omega

/-! ## The next event is ahead of the catch-up -/

theorem lt_earlier (n : Nat) (a b : UInt64) (ha : n < a.toNat) (hb : n < b.toNat) :
    n < (earlier a b).toNat := by
  unfold earlier; split <;> assumption

theorem next_event_ahead (gb : Gb P A) (q : Lag) (ie : UInt8) (hn : q.synced.toNat < 2 ^ 59 - 2 ^ 18)
    (hk : ∀ k, next_ppu_dot gb ie = some k → k.toNat < 2 ^ 60) (hs : SerialOk gb) :
    q.synced.toNat < (next_event_for gb q ie).toNat := by
  have dis : q.synced.toNat < DISABLED.toNat := by
    rw [show DISABLED.toNat = 18446744073709551615 from rfl]; omega
  have one : (q.synced + 1).toNat = q.synced.toNat + 1 := by
    rw [UInt64.toNat_add]; simp only [UInt64.toNat_one, Nat.reducePow]; omega
  have tptu : (if gb.double_speed then (1 : UInt64) else 2).toNat = ticks_per_t gb := by
    unfold ticks_per_t; split <;> rfl
  have tpt : ticks_per_t gb = 1 ∨ ticks_per_t gb = 2 := by
    unfold ticks_per_t; split <;> simp
  unfold next_event_for
  dsimp only
  refine lt_earlier _ _ _ (lt_earlier _ _ _ ?_ ?_) ?_
  · -- the PPU
    split
    case h_2 => exact dis
    rename_i k e
    have a := next_ppu_dot_pos gb ie k e
    have b := hk k e
    have sub : (k - 1).toNat = k.toNat - 1 := by
      have : k.toNat < 18446744073709551616 := k.toNat_lt
      rw [UInt64.toNat_sub]; simp only [UInt64.toNat_one, Nat.reducePow]; omega
    have f : (if (gb.tick_phase.toNat % 2 == 0) = true then (2 : UInt64) else 1).toNat =
        if gb.tick_phase.toNat % 2 = 0 then 2 else 1 := by
      by_cases e : gb.tick_phase.toNat % 2 = 0
      · rw [if_pos (beq_iff_eq.mpr e), if_pos e]; rfl
      · rw [if_neg (fun h => e (beq_iff_eq.mp h)), if_neg e]; rfl
    unfold dot_tick
    rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, f, sub,
      show (2 : UInt64).toNat = 2 from rfl]
    split <;> omega
  · -- the timer
    unfold next_timer
    dsimp only
    have t : q.synced.toNat < (if (ie &&& 0x04 != 0 && gb.timer.tac &&& 4 != 0) = true then
        match Quick.Timer.until_overflow gb.timer with
        | some n => q.synced + UInt64.ofNat n * (if gb.double_speed then 1 else 2)
        | none => q.synced + 1
      else DISABLED).toNat := by
      split
      case isFalse => exact dis
      split
      case h_2 => omega
      rename_i m hm
      have m0 := (Quick.Timer.until_overflow_spec gb.timer m hm).1
      have mb : m ≤ 263000 := by
        unfold Quick.Timer.until_overflow at hm
        split at hm
        · cases hm
        · simp only [Quick.Timer.mod2_period] at hm
          injection hm with hm
          have := Quick.Timer.period_cases gb.timer.tac
          have ht : gb.timer.tima.toNat < 256 := gb.timer.tima.toNat_lt
          rcases this with p | p | p | p <;> rw [p] at hm <;> omega
      have mt : m * ticks_per_t gb ≤ 526000 ∧ 0 < m * ticks_per_t gb := by
        rcases tpt with t | t <;> rw [t] <;> exact ⟨by omega, by omega⟩
      rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat', tptu,
        Nat.mod_eq_of_lt (show m < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show m * ticks_per_t gb < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show q.synced.toNat + m * ticks_per_t gb < 2 ^ 64 by omega)]
      omega
    split
    · exact lt_earlier _ _ _ (by rw [one]; omega) t
    · exact t
  · -- the serial port
    unfold next_serial
    dsimp only
    split
    case isFalse => exact dis
    rename_i c
    rw [Bool.and_eq_true] at c
    have l := hs c.2
    have lt : gb.serial.left.toNat < 4294967296 := gb.serial.left.toNat_lt
    have mt : gb.serial.left.toNat * ticks_per_t gb ≤ 8589934592 ∧
        0 < gb.serial.left.toNat * ticks_per_t gb := by
      rcases tpt with t | t <;> rw [t] <;> exact ⟨by omega, by omega⟩
    rw [UInt64.toNat_add, UInt64.toNat_mul, UInt32.toNat_toUInt64, tptu,
      Nat.mod_eq_of_lt (show gb.serial.left.toNat * ticks_per_t gb < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt
        (show q.synced.toNat + gb.serial.left.toNat * ticks_per_t gb < 2 ^ 64 by omega)]
    omega

/-! ## The loop head -/

/-- `apu_flush` changes nothing but the APU. -/
theorem apu_flush_snd (q : Lag) (g : Gb P A) : ∃ a, (apu_flush q g).2 = { g with apu := a } := by
  unfold apu_flush
  dsimp only
  split
  · exact ⟨_, rfl⟩
  · exact ⟨g.apu, rfl⟩

/-- The invariant at a console with nothing behind but the APU and a fresh `next_event`. -/
theorem inv_fresh {Good : Gb P A → Prop} (quiet : Quiets Good) (ol : ObsLaws Good)
    (q : Quick) (g : Gb P A) (out : Output) (hg : Good g)
    (hs : q.lag.synced = g.counters.ticks) (hc : q.lag.cart_at = g.counters.ticks)
    (hn : q.next_event = Behind.next_event g q.lag)
    (hmap : q.boot = g.boot_mapped ∧ q.rom_lo = g.cart.rom_offset 0 ∧
      q.rom_hi = g.cart.rom_offset 0x4000 ∧ q.wram_hi = wram_index g 0xD000)
    (hroom : g.counters.ticks.toNat < 2 ^ 59 - 2 ^ 18)
    (hclock : (DmaPpu.cc g.ppu).toNat ≤ 2 * g.counters.ticks.toNat + 2 ^ 19)
    (hif : q.if_valid = false) (hw : QuickApu.wf g.apu) : Sound.Inv Good (q, g, out) := by
  refine { lag := ⟨0, ?_⟩, quiet := ?_, map := hmap, room := hroom, hold := ?_, vq := ?_, ifc := ?_ }
  · refine { good := hg, sync := ?_, cart := ?_, len := ?_, owed := ?_, tick := hroom, clock := ?_,
             apu := hw }
    · show q.lag.synced.toNat ≤ q.lag.cart_at.toNat
      rw [hs, hc]; exact Nat.le_refl _
    · show q.lag.cart_at.toNat ≤ g.counters.ticks.toNat
      rw [hc]; exact Nat.le_refl _
    · show g.counters.ticks.toNat - q.lag.synced.toNat = 0 * ticks_per_t g
      rw [hs, Nat.zero_mul, Nat.sub_self]
    · show q.lag.apu_owed.toNat + hits g.tick_phase.toNat (0 * ticks_per_t g) 2 < 2 ^ 64
      rw [Nat.zero_mul, hits_zero _ _ (by omega)]
      exact q.lag.apu_owed.toNat_lt
    · show (DmaPpu.cc g.ppu).toNat ≤ 2 * q.lag.synced.toNat + 2 ^ 19
      rw [hs]; exact hclock
  · exact quiet_fresh quiet ol q g hg (by rw [hs]; exact hroom) (by rw [hs]; exact hclock) hn
  · exact hold_fresh quiet ol q g hg (by rw [hs]; exact hroom) (by rw [hs]; exact hclock) hn
  · exact vq_fresh quiet ol q g hg (by rw [hs]; exact hroom) (by rw [hs]; exact hclock) hn
  · intro h
    rw [hif] at h
    cases h

/-- What `catch_up` leaves. -/
structure Caught (Good : Gb P A → Prop) (q : Quick) (g : Gb P A) (out : Output) : Prop where
  inv : Sound.Inv Good (q, g, out)
  synced : q.lag.synced = g.counters.ticks
  cart_at : q.lag.cart_at = g.counters.ticks
  ifv : q.if_valid = false
  fresh : q.next_event = Behind.next_event g q.lag

theorem catch_up_inv (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle)
    (quiet : Quiets Good) (ol : ObsLaws Good) (q : Quick) (gb : Gb P A) (out : Output)
    (h : Sound.Inv Good (q, gb, out)) :
    Caught Good (catch_up chunk q gb).1 (catch_up chunk q gb).2 out ∧
      (catch_up chunk q gb).2.counters.ticks = gb.counters.ticks ∧
      (SerialOk gb → SerialOk (catch_up chunk q gb).2) := by
  obtain ⟨n, w⟩ := h.lag
  have w : LagW Good q.lag gb n := w
  have b := Final.sync_bounds chunk q.lag gb (Sound.bounds h)
  have t := (Final.sync_ticks chunk q.lag gb).1
  have hL : (gb.counters.ticks - q.lag.synced).toNat = gb.counters.ticks.toNat - q.lag.synced.toNat :=
    UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; have := w.sync; have := w.cart; omega)
  have k := sync_keeps chunk law ol q.lag gb w.good (by
    rw [hL]; show _ < 2 ^ 60; have := w.clock; have := w.tick; have := w.sync; have := w.cart; omega)
  refine ⟨?_, t, k.2.1⟩
  have room : (sync chunk q.lag gb).2.counters.ticks.toNat < 2 ^ 59 - 2 ^ 18 := by rw [t]; exact h.room
  -- the map
  have rr := AssemblyW.rest_real_w chunk law w
  have rom := AssemblyW.rom_real_w chunk law w
  have fl : ∃ a, flushed chunk q.lag gb = { (sync chunk q.lag gb).2 with apu := a } :=
    apu_flush_snd _ _
  obtain ⟨a, fa⟩ := fl
  have hb : (sync chunk q.lag gb).2.boot_mapped = gb.boot_mapped := by
    have := rr.boot_mapped
    unfold real tail at this
    rw [fa] at this
    exact this
  have hcart : CartRom.SameRom gb.cart (sync chunk q.lag gb).2.cart := by
    unfold real tail at rom
    rw [fa] at rom
    exact rom
  have hw : wram_index (sync chunk q.lag gb).2 0xD000 = wram_index gb 0xD000 := by
    have e1 := rr.cgb_mode
    have e2 := rr.svbk
    have e3 := rr.wram
    unfold real tail at e1 e2 e3
    rw [fa] at e1 e2 e3
    dsimp only at e1 e2 e3
    unfold wram_index
    rw [e1, e2, e3]
  have hmap : q.boot = (sync chunk q.lag gb).2.boot_mapped ∧
      q.rom_lo = (sync chunk q.lag gb).2.cart.rom_offset 0 ∧
      q.rom_hi = (sync chunk q.lag gb).2.cart.rom_offset 0x4000 ∧
      q.wram_hi = wram_index (sync chunk q.lag gb).2 0xD000 := by
    have m := h.map
    exact ⟨m.1.trans hb.symm, m.2.1.trans (hcart.2 0).symm, m.2.2.1.trans (hcart.2 0x4000).symm,
      m.2.2.2.trans hw.symm⟩
  refine { inv := ?_, synced := b.1, cart_at := b.2, fresh := rfl, ifv := rfl }
  exact inv_fresh quiet ol _ _ out k.1 b.1 b.2 rfl hmap room (by
    show (DmaPpu.cc (sync chunk q.lag gb).2.ppu).toNat ≤ 2 * (sync chunk q.lag gb).2.counters.ticks.toNat + 2 ^ 19
    rw [t]; have := k.2.2; rw [hL] at this; have := w.clock; have := w.sync; have := w.cart; omega) rfl
    (by show QuickApu.wf (sync chunk q.lag gb).2.apu; rw [sync_apu]; exact w.apu)

/-- The second half of the loop head: `cart_sync` and `apu_flush` right after a `catch_up`. -/
theorem peek_inv {Good : Gb P A → Prop} (quiet : Quiets Good) (ol : ObsLaws Good) (ap : BulkApu A)
    {q : Quick} {g : Gb P A} {out : Output} (c : Caught Good q g out) :
    Sound.Inv Good
        ({ q with lag := (apu_flush (cart_sync q.lag g).1 (cart_sync q.lag g).2).1 },
          (apu_flush (cart_sync q.lag g).1 (cart_sync q.lag g).2).2, out) ∧
      (apu_flush (cart_sync q.lag g).1 (cart_sync q.lag g).2).2.counters.ticks = g.counters.ticks ∧
      (SerialOk g → SerialOk (apu_flush (cart_sync q.lag g).1 (cart_sync q.lag g).2).2) := by
  have cs : cart_sync q.lag g = (q.lag, g) := cart_sync_synced _ _ c.cart_at
  rw [cs]
  dsimp only
  have l : (apu_flush q.lag g).1 = { q.lag with apu_owed := 0 } := rfl
  obtain ⟨n, w⟩ := c.inv.lag
  have w : LagW Good q.lag g n := w
  have fw := ap.flush_wf q.lag g w.apu
  obtain ⟨a, e⟩ := apu_flush_snd q.lag g
  rw [e] at fw
  rw [l, e]
  refine ⟨?_, rfl, id⟩
  refine inv_fresh quiet ol _ _ out (ol.good_apu g a w.good) c.synced c.cart_at ?_ c.inv.map c.inv.room ?_ c.ifv fw
  · show q.next_event = _
    rw [c.fresh]
    rfl
  · show (DmaPpu.cc g.ppu).toNat ≤ _
    rw [← c.synced]; exact w.clock

/-- **The loop head keeps the invariant.** -/
theorem obs_inv (chunk : Bool) (stop : Lib.Stop) {Good Idle : Gb P A → Prop} (law : Laws Good Idle)
    (quiet : Quiets Good) (ol : ObsLaws Good) (l : Final.L P A) (h : Sound.Inv Good l) :
    Sound.Inv Good (Final.obs chunk stop l) := by
  obtain ⟨q, gb, out⟩ := l
  unfold Final.obs
  dsimp only
  have first : ∃ q1 gb1, (if decide (gb.counters.ticks ≥ q.next_event) then catch_up chunk q gb
      else (q, gb)) = (q1, gb1) ∧ Sound.Inv Good (q1, gb1, out) := by
    split
    · exact ⟨_, _, rfl, (catch_up_inv chunk law quiet ol q gb out h).1.inv⟩
    · exact ⟨q, gb, rfl, h⟩
  obtain ⟨q1, gb1, e1, i1⟩ := first
  rw [e1]
  dsimp only
  split
  · exact (peek_inv quiet ol law.apu (catch_up_inv chunk law quiet ol q1 gb1 out i1).1).1
  · exact i1

theorem caught_lt {Good : Gb P A → Prop} (ol : ObsLaws Good) {q : Quick} {g : Gb P A} {out : Output}
    (c : Caught Good q g out) (hs : SerialOk g) :
    g.counters.ticks.toNat < q.next_event.toNat := by
  obtain ⟨n, w⟩ := c.inv.lag
  have w : LagW Good q.lag g n := w
  have a := next_event_ahead g q.lag g.ie (by rw [c.synced]; exact c.inv.room)
    (fun k hk => ol.horizon g g.ie k w.good (by
      show _ < 2 ^ 60; have := w.clock; have := w.tick; have := w.sync; have := w.cart; omega) hk) hs
  rw [c.fresh]
  unfold Behind.next_event
  rwa [c.synced] at a

/-- **After the loop head the next event is ahead**, and `SerialOk` is kept. -/
theorem obs_lt (chunk : Bool) (stop : Lib.Stop) {Good Idle : Gb P A → Prop} (law : Laws Good Idle)
    (quiet : Quiets Good) (ol : ObsLaws Good) (l : Final.L P A) (h : Sound.Inv Good l)
    (hs : SerialOk l.2.1) :
    (Final.obs chunk stop l).2.1.counters.ticks.toNat < (Final.obs chunk stop l).1.next_event.toNat ∧
      SerialOk (Final.obs chunk stop l).2.1 := by
  obtain ⟨q, gb, out⟩ := l
  have hs : SerialOk gb := hs
  unfold Final.obs
  dsimp only
  have first : ∃ q1 gb1, (if decide (gb.counters.ticks ≥ q.next_event) then catch_up chunk q gb
      else (q, gb)) = (q1, gb1) ∧ Sound.Inv Good (q1, gb1, out) ∧ SerialOk gb1 ∧
        gb1.counters.ticks.toNat < q1.next_event.toNat := by
    split
    · have c := catch_up_inv chunk law quiet ol q gb out h
      refine ⟨_, _, rfl, c.1.inv, c.2.2 hs, ?_⟩
      exact caught_lt ol c.1 (c.2.2 hs)
    · rename_i hn
      refine ⟨q, gb, rfl, h, hs, ?_⟩
      have : ¬ (q.next_event.toNat ≤ gb.counters.ticks.toNat) := by
        intro h; apply hn; simp only [decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le]; exact h
      omega
  obtain ⟨q1, gb1, e1, i1, s1, lt1⟩ := first
  rw [e1]
  dsimp only
  split
  · have c := catch_up_inv chunk law quiet ol q1 gb1 out i1
    have p := peek_inv quiet ol law.apu c.1
    have lt := caught_lt ol c.1 (c.2.2 s1)
    refine ⟨?_, p.2.2 (c.2.2 s1)⟩
    show (apu_flush (cart_sync (catch_up chunk q1 gb1).1.lag (catch_up chunk q1 gb1).2).1
      (cart_sync (catch_up chunk q1 gb1).1.lag (catch_up chunk q1 gb1).2).2).2.counters.ticks.toNat <
      (catch_up chunk q1 gb1).1.next_event.toNat
    rw [p.2.1]
    exact lt
  · exact ⟨lt1, s1⟩

/-! ## The slow path -/

/-- The invariant right after `resynced` (nothing behind). -/
theorem resynced_inv {Good : Gb P A → Prop} (quiet : Quiets Good) (ol : ObsLaws Good)
    (q : Quick) (g : Gb P A) (out : Output) (hg : Good g)
    (hroom : g.counters.ticks.toNat < 2 ^ 59 - 2 ^ 18)
    (hclock : (DmaPpu.cc g.ppu).toNat ≤ 2 * g.counters.ticks.toNat + 2 ^ 19) (hw : QuickApu.wf g.apu) :
    Sound.Inv Good (resynced q g, g, out) :=
  inv_fresh quiet ol _ _ out hg rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ hroom hclock rfl hw

/-- **The invariant after lib.rt's slow path** (`StepKind.whole`). -/
theorem whole_inv (chunk : Bool) {Good : Gb P A → Prop} (quiet : Quiets Good) (ol : ObsLaws Good)
    (q : Quick) (gb : Gb P A) (input : Input) (out : Output)
    (hg : Good (whole input (Loop.settle chunk q gb).2 out).1)
    (hroom : (whole input (Loop.settle chunk q gb).2 out).1.counters.ticks.toNat < 2 ^ 59 - 2 ^ 18)
    (hclock : (DmaPpu.cc (whole input (Loop.settle chunk q gb).2 out).1.ppu).toNat ≤
      2 * (whole input (Loop.settle chunk q gb).2 out).1.counters.ticks.toNat + 2 ^ 19)
    (hw : QuickApu.wf (whole input (Loop.settle chunk q gb).2 out).1.apu) :
    Sound.Inv Good
      (resynced (Loop.settle chunk q gb).1 (whole input (Loop.settle chunk q gb).2 out).1,
        (whole input (Loop.settle chunk q gb).2 out).1,
        (whole input (Loop.settle chunk q gb).2 out).2) :=
  resynced_inv quiet ol _ _ _ hg hroom hclock hw

end Ratboy.Quick.CaseObs
