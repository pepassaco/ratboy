/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.Types
import RatboyModel.Spec.PpuVideo
/-! The Lean twin of `crates/ppu/specs/PpuVideoAbs.antt`: the model's picture as the
specification's record, and `Video::put` = `video_put`. -/

namespace Ratboy.Ppu.PortLink

open RatboyModel.Spec
open Ratboy.Ppu

def absVideo (v : Video) : PpuVideo.PpuVideo :=
  { frame := v.frame.toList.map UInt16.toNat, pixels := v.pixels.toNat }

theorem video_put_link (v : Video) (x y : UInt32) (c : UInt16) :
    absVideo (v.put x y c) = PpuVideo.video_put (absVideo v) x.toNat y.toNat c.toNat := by
  have hx : Nat.blt x.toNat 160 = decide (x.toNat < 160) := by
    rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_iff]
  have hy : Nat.blt y.toNat 144 = decide (y.toNat < 144) := by
    rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_iff]
  have set_map : (v.frame.set! (y.toNat * WIDTH + x.toNat) c).toList.map UInt16.toNat
      = (v.frame.toList.map UInt16.toNat).set (y.toNat * 160 + x.toNat) c.toNat := by
    rw [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, List.map_set]; rfl
  have px : (v.pixels + 1).toNat = (v.pixels.toNat + 1) % 18446744073709551616 := by
    rw [UInt64.toNat_add]; rfl
  simp only [Video.put, PpuVideo.video_put, hx, hy]
  by_cases h : x.toNat < WIDTH ∧ y.toNat < HEIGHT
  · have e : (decide (x.toNat < 160) && decide (y.toNat < 144)) = true := by
      rw [decide_eq_true (p := x.toNat < 160) h.1, decide_eq_true (p := y.toNat < 144) h.2]; rfl
    rw [if_pos h, e]
    simp only [absVideo, set_map, px]
  · have e : (decide (x.toNat < 160) && decide (y.toNat < 144)) = false := by
      apply Bool.eq_false_iff.mpr
      intro hb
      rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at hb
      exact h hb
    rw [if_neg h, e]

end Ratboy.Ppu.PortLink
