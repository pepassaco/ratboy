/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.Final
/-! # quick = cycle: the whole-cycle step

lib.rt's slow path (`settle`, a whole `Gb::cycle`, `resynced`) moves the real state by exactly one
reference cycle. The only fact needed of the PPU is that telling it twice whether the CPU is held
keeps the second answer (`Assembly.Laws.halted_twice`). -/

namespace Ratboy.Quick.Whole

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Quick.Behind Ratboy.Quick.Lib Ratboy.Quick.Loop

variable {P A : Type} [LibPpu P] [QuickApu A]

/-- The PPU has been told, last, whether the CPU is held. -/
def Flagged (g : Gb P A) : Prop := ∃ p, g.ppu = DmaPpu.set_halted p (held g)

theorem tail_flagged (twice : ∀ (p : P) (a b : Bool), DmaPpu.set_halted (DmaPpu.set_halted p a) b =
    DmaPpu.set_halted p b) (g : Gb P A) (h : Flagged g) : Assembly.tail g = g := by
  obtain ⟨p, hp⟩ := h
  unfold Assembly.tail
  rw [hp, twice]
  rw [← hp]

theorem flagged_tail (g : Gb P A) : Flagged (Assembly.tail g) := ⟨g.ppu, rfl⟩

theorem flagged_m_cycle_tail (g : Gb P A) : Flagged (m_cycle_tail g) := ⟨g.ppu, rfl⟩

theorem flagged_m_cycle (g : Gb P A) (out : Output) : Flagged (m_cycle g out).1 := by
  unfold m_cycle
  exact flagged_m_cycle_tail _

/-- Changes that touch neither the PPU nor what `held` reads keep `Flagged`. -/
theorem flagged_same (g g' : Gb P A) (h : Flagged g) (hp : g'.ppu = g.ppu) (hc : g'.cpu = g.cpu)
    (hs : g'.switch_pause = g.switch_pause) (hm : g'.stop_mode = g.stop_mode) : Flagged g' := by
  obtain ⟨p, e⟩ := h
  refine ⟨p, ?_⟩
  rw [hp, e]
  unfold held
  rw [hc, hs, hm]

theorem off_ticks_same (n : Nat) (g : Gb P A) :
    (Ratboy.Gb.off_ticks n g).ppu = g.ppu ∧ (Ratboy.Gb.off_ticks n g).cpu = g.cpu ∧
      (Ratboy.Gb.off_ticks n g).switch_pause = g.switch_pause ∧
      (Ratboy.Gb.off_ticks n g).stop_mode = g.stop_mode := by
  induction n generalizing g with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ n ih => exact ih (Ratboy.Gb.off_tick g)

theorem off_cycle_same (g : Gb P A) :
    (Ratboy.Gb.off_cycle g).ppu = (Ratboy.Gb.off_ticks 8 g).ppu ∧
      (Ratboy.Gb.off_cycle g).cpu = (Ratboy.Gb.off_ticks 8 g).cpu ∧
      (Ratboy.Gb.off_cycle g).switch_pause = (Ratboy.Gb.off_ticks 8 g).switch_pause ∧
      (Ratboy.Gb.off_cycle g).stop_mode = (Ratboy.Gb.off_ticks 8 g).stop_mode := by
  unfold Ratboy.Gb.off_cycle
  generalize Ratboy.Gb.off_ticks 8 g = x
  dsimp only
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem flagged_off_cycle (g : Gb P A) (h : Flagged g) : Flagged (Ratboy.Gb.off_cycle g) := by
  obtain ⟨e1, e2, e3, e4⟩ := off_ticks_same 8 g
  obtain ⟨f1, f2, f3, f4⟩ := off_cycle_same g
  exact flagged_same g _ h (f1.trans e1) (f2.trans e2) (f3.trans e3) (f4.trans e4)

/-- A whole `Gb::cycle` leaves the PPU told whether the CPU is held, from a state where it was. -/
theorem flagged_whole (input : Input) (g : Gb P A) (out : Output) (h : Flagged g) :
    Flagged (whole input g out).1 := by
  unfold whole Ratboy.Gb.cycle
  dsimp only
  have hj : Flagged { g with joypad := { g.joypad with buttons := input.buttons } } :=
    flagged_same g _ h rfl rfl rfl rfl
  generalize ({ g with joypad := { g.joypad with buttons := input.buttons } } : Gb P A) = g1 at hj
  have hs : ∀ b, (Ratboy.Gb.settle g1 b).2 = false → Flagged (Ratboy.Gb.settle g1 b).1 := by
    intro b hb
    cases hp : g1.powered <;> cases b
    all_goals simp only [Ratboy.Gb.settle, hp, Bool.false_eq_true, if_false, if_true, Bool.not_false,
      Bool.not_true] at hb ⊢
    · exact hj
    · cases hb
    · exact flagged_same g1 _ hj rfl rfl rfl rfl
    · cases hb
  cases e : (Ratboy.Gb.settle g1 input.power).2 with
  | true => rw [if_pos rfl]; exact flagged_m_cycle _ _
  | false => rw [if_neg Bool.false_ne_true]; exact flagged_off_cycle _ (hs _ e)

/-- **The whole-cycle step.** lib.rt's slow path moves the real state by one reference cycle, and
leaves nothing behind. -/
theorem whole_step (chunk : Bool) (twice : ∀ (p : P) (a b : Bool),
    DmaPpu.set_halted (DmaPpu.set_halted p a) b = DmaPpu.set_halted p b)
    (q : Quick) (gb : Gb P A) (input : Input) (out : Output)
    (hc : q.lag.synced.toNat ≤ q.lag.cart_at.toNat ∧ q.lag.cart_at.toNat ≤ gb.counters.ticks.toNat) :
    let s := Loop.settle chunk q gb
    let w := whole input s.2 out
    (Assembly.real chunk (resynced s.1 w.1).lag w.1, w.2) =
      Final.ref input (Assembly.real chunk q.lag gb, out) := by
  dsimp only
  rw [Final.settle_real chunk q gb hc]
  have hf := flagged_whole input (Assembly.real chunk q.lag gb) out (flagged_tail _)
  rw [Final.real_resynced chunk _ _ (tail_flagged twice _ hf)]
  rfl

end Ratboy.Quick.Whole
