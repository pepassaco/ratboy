/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.StateTheorems
import RatboyModel.Ppu.GoodPpu
/-! **Save states and `Good`.** `load_state` checks much less than `Good`, so loading an arbitrary
save state is outside the invariant. What holds: loading a state saved from a `Good` display unit
gives back that unit's display (so `Good` again), and an accepted load has some of `Good`'s fields. -/

namespace Ratboy.Ppu.GoodPpu
open Ratboy.Gb Ratboy.Ppu Ratboy.Ppu.State

/-- If the state saved from a `Good` unit loads, into any display unit, the result is `Good`. -/
theorem good_load_save (u : Unit) (g : Good u) (wf : WellFormed u.ppu) (p q : Ppu) (n : Nat)
    (h : Ppu.load_state p (Ppu.save_state u.ppu .empty) 0 = some (q, n)) :
    Good { u with ppu := q } := by
  have e : Ppu.save_state u.ppu .empty = ⟨(encPpu u.ppu).toArray⟩ := by
    rw [save_state_eq, empty_append]
  have r := get_reads u.ppu p wf [] []
  simp only [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add] at r
  rw [e] at h
  unfold Ppu.load_state at h
  rw [r] at h
  dsimp only at h
  split at h
  · cases h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    exact good_ppu rfl g

/-- The fields of `Good` that `load_state` itself guarantees. -/
theorem load_good_fields (p : Ppu) (bytes : ByteArray) (at_ : Nat) (q : Ppu) (n : Nat)
    (h : Ppu.load_state p bytes at_ = some (q, n)) :
    q.r717_pixels = false ∧ q.ly.toNat < 154 ∧ (∀ i < 144, (q.sprite_num.get! i &&& 0x7F).toNat ≤ 10) ∧
      ((q.lcdc &&& 0x80 == 0) = false → q.ev_ly = q.ly_time) := by
  have k := load_accepts p bytes at_ q n h
  have hb := k.2.2.1
  have ht := k.2.2.2
  simp only [Ppu.in_bounds, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hb
  refine ⟨k.1, hb.1.1.1.1, fun i hi => hb.1.2 i hi, fun hl => ?_⟩
  · unfold Ppu.times_ok at ht
    split at ht
    · cases ht
    split at ht
    · cases ht
    rw [if_neg (by simp [hl])] at ht
    simp only [Bool.and_eq_true, Ppu.ly_close, beq_iff_eq] at ht
    exact ht.1.1.1.1.1.2.1

end Ratboy.Ppu.GoodPpu
