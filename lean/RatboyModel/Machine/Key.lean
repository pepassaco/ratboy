/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.Run
/-! # Key soundness

`Machine.key` (`Gb::key`, `key.rt`) is the state without the host counters. Search prunes states
by their keys, which is sound only if equal keys behave identically: **for every input sequence,
the future outputs and keys are equal** (`key_sound`). It rests on one property of the step
function, `Blind`: `cycle` never reads `counters` except to update them. -/

namespace Ratboy.Machine

open Ratboy.Gb

variable {P A : Type} [MachinePpu P] [MachineApu A]
set_option linter.unusedSectionVars false

/-- `cycle` does not read the host counters: changing them changes neither the next key nor the
output. -/
def Blind (P A : Type) [MachinePpu P] [MachineApu A] : Prop :=
  ∀ (x : Gb P A) (c : Counters) (i : Input),
    key (cycle { x with counters := c } i).1 = key (cycle x i).1 ∧
      (cycle { x with counters := c } i).2 = (cycle x i).2

/-- Equal keys: one state is the other with other counters. -/
theorem eq_of_key {s t : Gb P A} (h : key s = key t) : t = { s with counters := t.counters } := by
  cases s; cases t
  simp only [key, Gb.mk.injEq] at h ⊢
  simp_all

theorem key_cycle (hb : Blind P A) {s t : Gb P A} (h : key s = key t) (i : Input) :
    key (cycle s i).1 = key (cycle t i).1 ∧ (cycle s i).2 = (cycle t i).2 := by
  rw [eq_of_key h]
  exact ⟨(hb s _ i).1.symm, (hb s _ i).2.symm⟩

/-- **Key soundness.** Two states with equal keys give, under every input sequence, the same
outputs and states with equal keys. -/
theorem key_sound (hb : Blind P A) {s t : Gb P A} (h : key s = key t) (is : List Input) :
    outputs s is = outputs t is ∧ key (run s is) = key (run t is) := by
  induction is generalizing s t with
  | nil => exact ⟨rfl, h⟩
  | cons i is ih =>
    obtain ⟨k, o⟩ := key_cycle hb h i
    obtain ⟨o', k'⟩ := ih k
    exact ⟨by simp only [outputs, o, o'], k'⟩

/-- The same for `steps` and `trace`. -/
theorem key_sound_steps (hb : Blind P A) {s t : Gb P A} (h : key s = key t) (f : Nat → Input)
    (n : Nat) : trace f n s = trace f n t ∧ key (steps f n s) = key (steps f n t) := by
  induction n generalizing f s t with
  | zero => exact ⟨rfl, h⟩
  | succ n ih =>
    obtain ⟨k, o⟩ := key_cycle hb h (f 0)
    obtain ⟨o', k'⟩ := ih k (fun k => f (k + 1))
    exact ⟨by simp only [trace, o, o'], k'⟩

end Ratboy.Machine
