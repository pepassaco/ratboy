/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Gb.HdmaTheorems
import RatboyModel.Ppu.Port
import RatboyModel.Ppu.LoopEnds
import RatboyModel.Ppu.GoodRead
import RatboyModel.Ppu.GoodLy
import RatboyModel.Ppu.QuickObs
/-! What an M-cycle's T-cycles do to the display unit: the clock moves by at least one for every two
ticks, and the grade of the LY event (`GoodLy.G`) drops by two for each dot. -/

namespace Ratboy.Machine.ReachG

open Ratboy.Gb Ratboy.Ppu Ratboy.Ppu.GoodPpu Ratboy.Ppu.GoodLy
open Ratboy.Quick.Behind (ROOM)

/-- `v` follows `u` by at least `d` dots and at most `d` dots' worth of clock. -/
def Steps (d : Nat) (u v : Ppu.Unit) : Prop :=
  Good u → u.ppu.cc.toNat + 2 * d < ROOM →
    Good v ∧ (∀ k, G k u → G (k - 2 * d) v) ∧
      u.ppu.cc.toNat + d ≤ v.ppu.cc.toNat ∧ v.ppu.cc.toNat ≤ u.ppu.cc.toNat + 2 * d

theorem Steps.refl (u : Ppu.Unit) : Steps 0 u u := fun g _ =>
  ⟨g, fun _ h => h, Nat.le_refl _, Nat.le_refl _⟩

theorem Steps.trans {a b : Nat} {u v w : Ppu.Unit} (x : Steps a u v) (y : Steps b v w) :
    Steps (a + b) u w := by
  intro g room
  obtain ⟨g1, k1, l1, r1⟩ := x g (by omega)
  obtain ⟨g2, k2, l2, r2⟩ := y g1 (by omega)
  refine ⟨g2, fun k h => (k2 _ (k1 k h)).mono (by omega), by omega, by omega⟩

/-- An operation that keeps `Good`, the grade and the clock. -/
theorem Steps.then_exact {d : Nat} {u v w : Ppu.Unit} (x : Steps d u v) (g : Good v → Good w)
    (k : ∀ k, G k v → G k w) (c : w.ppu.cc = v.ppu.cc) : Steps d u w := by
  intro gu room
  obtain ⟨g1, k1, l1, r1⟩ := x gu room
  exact ⟨g g1, fun n h => k (n - 2 * d) (k1 n h), by rw [c]; exact l1, by rw [c]; exact r1⟩

/-- A dot with its interrupt requests taken. -/
theorem dot_steps (u : Ppu.Unit) : Steps 1 u (Ratboy.Ppu.afterDot u) := by
  intro g room
  have hR : ROOM = 2 ^ 60 := rfl
  have hc : (DmaPpu.dot u).ppu.cc = u.ppu.cc + (if u.ppu.ds then 2 else 1) := by
    show (DmaPpu.dot u).ppu.toCore.cc = _
    have hT : (DmaPpu.dot u).ppu.toCore = (Ppu.dot_core u.ppu.toCore u.video).1 :=
      dot_toCore u.ppu u.video
    rw [hT]; exact (dot_core_cc u.ppu.toCore u.video).1
  have n : (DmaPpu.dot u).ppu.cc.toNat = u.ppu.cc.toNat + (if u.ppu.ds then 2 else 1) := by
    rw [hc]
    cases u.ppu.ds <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
      (rw [UInt64.toNat_add]; show (_ + _) % _ = _; simp; omega)
  have b : 1 ≤ (if u.ppu.ds then 2 else 1 : Nat) ∧ (if u.ppu.ds then 2 else 1 : Nat) ≤ 2 := by
    cases u.ppu.ds <;> decide
  have c : (Ratboy.Ppu.afterDot u).ppu.cc = (DmaPpu.dot u).ppu.cc := rfl
  refine ⟨(LoopEnds.good_afterDot' u g (by omega)).1,
    fun k h => G_irq_lines _ (G_dot u g (by omega) h), by rw [c]; omega, by rw [c]; omega⟩

variable {A : Type} [ClockApu A]

theorem take_ppu (g : Gb Ppu.Unit A) : (Clock.take_ppu_irqs g).ppu = (DmaPpu.irq_lines g.ppu).1 := by
  unfold Clock.take_ppu_irqs
  dsimp only
  repeat' split
  all_goals rfl

theorem frame_steps {d : Nat} {u : Ppu.Unit} (g : Gb Ppu.Unit A) (x : Steps d u g.ppu) :
    Steps d u (Clock.count_frame g).ppu := by
  have p : Steps d u (Clock.paint_blank g).ppu := by
    unfold Clock.paint_blank
    dsimp only
    split
    · exact x.then_exact (good_paint _ _) (fun _ h => G_paint _ _ h) rfl
    · exact x
  have b : Steps d u (Clock.blit g).ppu := by
    unfold Clock.blit
    dsimp only
    split
    · exact p
    · exact x
  unfold Clock.count_frame
  dsimp only
  split <;> exact b

theorem gb_dot_steps (g : Gb Ppu.Unit A) : Steps 1 g.ppu (Clock.dot g).ppu := by
  have t : Steps 1 g.ppu (Clock.take_ppu_irqs { g with ppu := DmaPpu.dot g.ppu }).ppu := by
    rw [take_ppu]; exact dot_steps g.ppu
  unfold Clock.dot
  dsimp only
  generalize Clock.take_ppu_irqs { g with ppu := DmaPpu.dot g.ppu } = k at t ⊢
  have f : Steps 1 g.ppu (if DmaPpu.vblank_started k.ppu then Clock.count_frame k else k).ppu := by
    split
    · exact frame_steps k t
    · exact t
  generalize (if DmaPpu.vblank_started k.ppu then Clock.count_frame k else k) = m at f ⊢
  split <;> exact f

theorem gb_dot_phase (g : Gb Ppu.Unit A) : (Clock.dot g).tick_phase = g.tick_phase := by
  have t : ∀ x : Gb Ppu.Unit A, (Clock.take_ppu_irqs x).tick_phase = x.tick_phase := fun x => by
    unfold Clock.take_ppu_irqs; dsimp only; repeat' split
    all_goals rfl
  have c : ∀ x : Gb Ppu.Unit A, (Clock.count_frame x).tick_phase = x.tick_phase := fun x => by
    unfold Clock.count_frame Clock.blit Clock.paint_blank; dsimp only; repeat' split
    all_goals rfl
  unfold Clock.dot
  dsimp only
  have a := t { g with ppu := DmaPpu.dot g.ppu }
  generalize Clock.take_ppu_irqs { g with ppu := DmaPpu.dot g.ppu } = k at a ⊢
  have f : (if DmaPpu.vblank_started k.ppu then Clock.count_frame k else k).tick_phase
      = g.tick_phase := by
    split
    · exact (c k).trans a
    · exact a
  generalize (if DmaPpu.vblank_started k.ppu then Clock.count_frame k else k) = m at f ⊢
  split <;> exact f

theorem parity (p : UInt8) : ((p + 1) &&& 1 == 0) = !((p + 1 + 1) &&& 1 == 0) := by
  have all : ∀ i : Fin 256, ((UInt8.ofNat i.val + 1) &&& 1 == 0)
      = !((UInt8.ofNat i.val + 1 + 1) &&& 1 == 0) := by decide +kernel
  have h := all ⟨p.toNat, p.toNat_lt⟩
  simp only [UInt8.ofNat_toNat] at h
  exact h

theorem tick_parts (g : Gb Ppu.Unit A) :
    (Clock.tick g).tick_phase = g.tick_phase + 1 ∧
      Steps (if (g.tick_phase + 1) &&& 1 == 0 then 1 else 0) g.ppu (Clock.tick g).ppu := by
  let x : Gb Ppu.Unit A := { g with tick_phase := g.tick_phase + 1,
                                    counters := { g.counters with ticks := g.counters.ticks + 1 } }
  let y := if x.tick_phase &&& 1 == 0 then Clock.dot x else x
  have e : Clock.tick g = (if y.tick_phase == 0 then { y with cart := y.cart.tick } else y) := rfl
  have c : (Clock.tick g).tick_phase = y.tick_phase ∧ (Clock.tick g).ppu = y.ppu := by
    rw [e]; split <;> exact ⟨rfl, rfl⟩
  rw [c.1, c.2]
  show (if x.tick_phase &&& 1 == 0 then Clock.dot x else x).tick_phase = _ ∧
    Steps _ g.ppu (if x.tick_phase &&& 1 == 0 then Clock.dot x else x).ppu
  show _ ∧ Steps (if x.tick_phase &&& 1 == 0 then 1 else 0) g.ppu _
  cases x.tick_phase &&& 1 == 0
  · exact ⟨rfl, Steps.refl _⟩
  · exact ⟨gb_dot_phase x, gb_dot_steps x⟩

/-- `h` is a tick from a state with `g`'s display unit and tick phase. -/
def Tick (g h : Gb Ppu.Unit A) : Prop :=
  ∃ x : Gb Ppu.Unit A, x.ppu = g.ppu ∧ x.tick_phase = g.tick_phase ∧ h = Clock.tick x

theorem two_ticks {g h k : Gb Ppu.Unit A} (a : Tick g h) (b : Tick h k) : Steps 1 g.ppu k.ppu := by
  obtain ⟨x, xp, xf, rfl⟩ := a
  obtain ⟨y, yp, yf, rfl⟩ := b
  have s := tick_parts x
  have t := tick_parts y
  have p : y.tick_phase = g.tick_phase + 1 := by rw [yf, s.1, xf]
  have q := parity g.tick_phase
  rw [xf, xp] at s
  rw [p, yp] at t
  have u := s.2.trans t.2
  have one : (if (g.tick_phase + 1) &&& 1 == 0 then 1 else 0)
      + (if (g.tick_phase + 1 + 1) &&& 1 == 0 then 1 else 0) = 1 := by
    rw [q]; cases (g.tick_phase + 1 + 1) &&& 1 == 0 <;> rfl
  rw [one] at u
  exact u

theorem counter_keeps (g : Gb Ppu.Unit A) :
    (Clock.counter_t g).ppu = g.ppu ∧ (Clock.counter_t g).tick_phase = g.tick_phase := by
  unfold Clock.counter_t Clock.apply_edges
  dsimp only
  repeat' split
  all_goals exact ⟨rfl, rfl⟩

theorem single (g : Gb Ppu.Unit A) (s : g.double_speed = false) :
    Steps 1 g.ppu (Clock.t_cycle g).ppu := by
  have d : (Clock.counter_t g).double_speed = false := (Clock.ticked_counter_t g).double_speed.trans s
  have e : Clock.t_cycle g = Clock.tick (Clock.tick (Clock.counter_t g)) := by
    show Clock.ticks_n (Clock.ticks_per_t (Clock.counter_t g)) (Clock.counter_t g) = _
    unfold Clock.ticks_per_t
    rw [d]
    rfl
  rw [e]
  have c := counter_keeps g
  exact two_ticks ⟨_, c.1, c.2, rfl⟩ ⟨_, rfl, rfl, rfl⟩

theorem double_tick (g : Gb Ppu.Unit A) (s : g.double_speed = true) :
    Tick g (Clock.t_cycle g) := by
  have d : (Clock.counter_t g).double_speed = true := (Clock.ticked_counter_t g).double_speed.trans s
  have e : Clock.t_cycle g = Clock.tick (Clock.counter_t g) := by
    show Clock.ticks_n (Clock.ticks_per_t (Clock.counter_t g)) (Clock.counter_t g) = _
    unfold Clock.ticks_per_t
    rw [d]
    rfl
  have c := counter_keeps g
  exact ⟨_, c.1, c.2, e⟩

theorem t_speed (g : Gb Ppu.Unit A) : (Clock.t_cycle g).double_speed = g.double_speed :=
  (Clock.ticked_t_cycle g).double_speed

/-- Two T-cycles: at least one dot (two at normal speed). -/
theorem run2 (g : Gb Ppu.Unit A) :
    Steps (if g.double_speed then 1 else 2) g.ppu (Clock.run_t 2 g).ppu := by
  have e : Clock.run_t 2 g = Clock.t_cycle (Clock.t_cycle g) := rfl
  rw [e]
  cases s : g.double_speed
  · have s' : (Clock.t_cycle g).double_speed = false := (t_speed g).trans s
    exact (single g s).trans (single _ s')
  · have s' : (Clock.t_cycle g).double_speed = true := (t_speed g).trans s
    exact two_ticks (double_tick g s) (double_tick _ s')

/-- An M-cycle's four T-cycles: two dots at double speed, four at normal speed. -/
theorem run4 (g : Gb Ppu.Unit A) :
    Steps (if g.double_speed then 2 else 4) g.ppu (Clock.run_t 4 g).ppu := by
  have e : Clock.run_t 4 g = Clock.run_t 2 (Clock.run_t 2 g) := rfl
  rw [e]
  have d : (Clock.run_t 2 g).double_speed = g.double_speed := (Clock.ticked_run_t 2 g).double_speed
  have a := run2 g
  have b := run2 (Clock.run_t 2 g)
  rw [d] at b
  have c := a.trans b
  cases s : g.double_speed <;> rw [s] at c <;> exact c

/-- What `run4` gives at either speed: the grade drops by four, the clock moves by 2 to 8. -/
theorem run_low (g : Gb Ppu.Unit A) (good : Good g.ppu) (room : g.ppu.ppu.cc.toNat + 8 < ROOM) :
    Good (Clock.run_t 4 g).ppu ∧ (∀ k, G k g.ppu → G (k - 4) (Clock.run_t 4 g).ppu) ∧
      g.ppu.ppu.cc.toNat + 2 ≤ (Clock.run_t 4 g).ppu.ppu.cc.toNat ∧
      (Clock.run_t 4 g).ppu.ppu.cc.toNat ≤ g.ppu.ppu.cc.toNat + 8 := by
  have c := run4 g
  cases s : g.double_speed <;> rw [s] at c
  · simp only [Bool.false_eq_true, if_false] at c
    obtain ⟨a, b, l, r⟩ := c good (by omega)
    exact ⟨a, fun k h => (b k h).mono (by omega), by omega, by omega⟩
  · simp only [if_true] at c
    obtain ⟨a, b, l, r⟩ := c good (by omega)
    exact ⟨a, fun k h => (b k h).mono (by omega), by omega, by omega⟩

#print axioms run_low

end Ratboy.Machine.ReachG
