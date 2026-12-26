/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.ReachDmaFlag
/-! A transfer that is under way with the PPU's OAM-DMA flag off has not started yet
(`PendOk`): the walk of `ReachDmaFlag`, for this invariant. -/

namespace Ratboy.Machine.Reach.Pend

open Ratboy.Gb Ratboy.Machine.Link

open Ratboy.Machine.Reach.DmaFlag (FlagLaws)
open Ratboy.Machine.Reach.Walk (Walk cycle_keeps)

variable {P A : Type} [MachinePpu P] [MachineApu A] {obs : P → Bool}

/-- With the flag on, a transfer is under way. -/
def PendOk (obs : P → Bool) (g : Gb P A) : Prop :=
  g.dma.running = true → obs g.ppu = false → g.dma.start_pos ≠ 0 ∨ g.dma.pos ≥ 0xFE

private theorem pend_write (p : UInt8) : p + 2 ≠ 0 ∨ p ≥ 0xFE := by
  by_cases h : p + 2 = 0
  · right
    have e : p = 254 := by
      rw [← UInt8.add_sub_cancel p 2, h]; rfl
    rw [e]; decide
  · exact .inl h

private instance : Walk obs (FlagLaws obs) (PendOk (P := P) (A := A) obs) where
  base L := L.toBaseLaws
  flag g g' e r k h f := by
    injection r with r1 r2
    injection r2 with r2 r3
    rw [r2, r3]
    exact k (r1 ▸ h) (e.symm.trans f)
  start _ _ _ _ _ := pend_write _
  finish g _ _ := by
    unfold Dma.finish_dma PendOk
    dsimp only
    split
    · intro r; cases r
    · rename_i h
      intro _ _
      exact .inl (fun e => h (by rw [e]; rfl))
  advance g L _ k := by
    unfold Dma.advance PendOk
    dsimp only
    split
    · intro _ f
      rw [show obs (DmaPpu.set_oam_dma g.ppu true) = true from L.set_oam_dma _ _] at f
      cases f
    · rename_i ne
      intro r f
      rcases k r f with h | h
      · exact .inl h
      · by_cases z : g.dma.start_pos = 0
        · right
          have ne' : g.dma.pos + 1 ≠ 0 := by
            intro e; apply ne; show (g.dma.pos + 1 == g.dma.start_pos) = true; rw [e, z]; rfl
          have h1 : 254 ≤ g.dma.pos.toNat := UInt8.le_iff_toNat_le.mp h
          have h2 : (g.dma.pos + 1).toNat ≠ 0 := fun e => ne' (UInt8.toNat.inj (by simpa using e))
          apply UInt8.le_iff_toNat_le.mpr
          show 254 ≤ (g.dma.pos + 1).toNat
          have h3 := g.dma.pos.toNat_lt
          rw [UInt8.toNat_add] at h2 ⊢
          have one : (1 : UInt8).toNat = 1 := rfl
          omega
        · exact .inl z

theorem cycle_pendok (L : FlagLaws obs) (g : Gb P A) (i : Input) (out : Gb.Output)
    (up : ∀ h : Gb P A, PendOk obs (power_up h)) (ok : PendOk obs g) :
    PendOk obs (Gb.cycle Clock.m_cycle g i out).1 :=
  cycle_keeps L g i out up ok

#print axioms cycle_pendok

end Ratboy.Machine.Reach.Pend
