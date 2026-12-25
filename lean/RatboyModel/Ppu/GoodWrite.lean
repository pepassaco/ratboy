/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.GoodWMine
import RatboyModel.Ppu.GoodWLyc
import RatboyModel.Ppu.GoodWLcdc
import RatboyModel.Ppu.GoodIrqW
/-! **`Good` through the CPU's write to the display unit** (`PpuPort.write`): the LCD core step by
address, then the event cache refresh and the FF40–FF4B pipeline push. -/

namespace Ratboy.Ppu.GoodPpu
open Ratboy.Gb Ratboy.Ppu Ratboy.Ppu.CatchUp Ratboy.Ppu.GoodDot Ratboy.Quick.Behind

set_option maxRecDepth 4000

/-- The register writes, by address, given the three that need their own proofs (LCDC, STAT, LYC). -/
theorem kw_write_reg_of (q : Core) (a : UInt16) (v : UInt8)
    (hL : Kw q.cc q (Lcd.write_lcdc q v q.cc)) (hS : Kw q.cc q (Lcd.write_stat q v q.cc))
    (hY : Kw q.cc q { Lcd.lyc_change q v q.cc with io_lyc := v }) :
    Kw q.cc q (Lcd.write_reg q a v q.cc) := by
  by_cases h40 : a = 0xFF40
  · subst h40; exact hL
  by_cases h41 : a = 0xFF41
  · subst h41; exact hS
  by_cases h43 : a = 0xFF43
  · subst h43; exact Kw.of_kc (kc_scx q v)
  by_cases h45 : a = 0xFF45
  · subst h45; exact hY
  by_cases h4A : a = 0xFF4A
  · subst h4A; exact Kw.of_kc (kc_wy q v)
  by_cases h4B : a = 0xFF4B
  · subst h4B; exact Kw.of_kc (kc_wx q v)
  by_cases hs : a = 0xFF46 ∨ a = 0xFF4F ∨ a = 0xFF68 ∨ a = 0xFF6A ∨ a = 0xFF6C ∨ a = 0xFF42 ∨ a = 0xFF47 ∨ a = 0xFF48 ∨ a = 0xFF49 ∨ a = 0xFF69 ∨ a = 0xFF6B
  · exact Kw.of_kc (kc_write_reg_simple q a v hs)
  refine Kw.of_kc (kc_write_reg_other q a v (fun hm => ?_))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact h40 h
  · exact h41 h
  · exact hs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact h43 h
  · exact h45 h
  · exact hs (Or.inl h)
  · exact hs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact hs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
  · exact hs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
  · exact h4A h
  · exact h4B h
  · exact hs (Or.inr (Or.inl h))
  · exact hs (Or.inr (Or.inr (Or.inl h)))
  · exact hs (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact hs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
  · exact hs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h)))))))))))
  · exact hs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))

/-- **The LCD core step of a CPU write**, given the LCDC, STAT and LYC writers. -/
theorem kw_cpu_write_of (q : Core) (a : UInt16) (v : UInt8)
    (hL : ∀ v, Kw q.cc q (Lcd.write_lcdc q v q.cc)) (hS : ∀ v, Kw q.cc q (Lcd.write_stat q v q.cc))
    (hY : ∀ v, Kw q.cc q { Lcd.lyc_change q v q.cc with io_lyc := v }) :
    Kw q.cc q (Lcd.cpu_write q a v) := by
  by_cases hv : (a ≥ 0x8000 && a ≤ 0x9FFF) = true
  · exact Kw.of_kc (kc_cpu_write_vram q a v hv)
  by_cases ho : (a ≥ 0xFE00 && a ≤ 0xFEFF) = true
  · have K := kc_cpu_write_oam q a v
    unfold Lcd.cpu_write
    dsimp only at K ⊢
    rw [if_neg hv, if_pos ho]
    exact Kw.of_kc K
  · unfold Lcd.cpu_write
    dsimp only
    rw [if_neg hv, if_neg ho]
    exact kw_write_reg_of q a v (hL v) (hS v) (hY v)

/-! ## `Good` after the write -/

/-- The LY lag `Lag` of a `Good` unit: from `Tm.soon1` at single speed, from `G 4` at double speed. -/
theorem lag_of_good (u : Unit) (g : Good u) (room : u.ppu.cc.toNat < ROOM) (hG : GoodLy.G 4 u) :
    Lag u.ppu.toCore := by
  intro lc
  cases hd : u.ppu.ds
  · have h := ((g.2 room).tm lc).soon1 hd
    have hs : stepN u.ppu.toCore = 1 := by unfold stepN; rw [show u.ppu.toCore.ds = false from hd]; rfl
    rw [hs]; simp only [Bool.false_eq_true, if_false]; omega
  · have h := hG hd lc
    have hs : stepN u.ppu.toCore = 2 := by unfold stepN; rw [show u.ppu.toCore.ds = true from hd]; rfl
    rw [hs]; simp only [if_true]; omega

/-- **`Good` after a write**, from the core facts of the unit before it (no `Refreshed` needed) and the
core step. -/
theorem good_write_core (u : Unit) (a : UInt16) (v : UInt8) (G0 : GC u.ppu.toCore)
    (hi : GoodIrq.IrqOk u.ppu.toCore)
    (pipe : ∀ n, u.ppu.cc.toNat + n * (FifoSplit.stepOf u.ppu).toNat < 2 ^ 62 → FifoSplit.PipeOk u.ppu n)
    (fal : FifoSplit.Fal u.ppu) (room : u.ppu.cc.toNat + 8 < ROOM) (h2 : u.ppu.ds = true → 2 ≤ u.ppu.cc.toNat)
    (hlag : Lag u.ppu.toCore) (K : Kw u.ppu.cc u.ppu.toCore (Lcd.cpu_write u.ppu.toCore a v)) :
    Good (PpuPort.write u a v) := by
  have hR : ROOM ≤ 2 ^ 60 := Nat.le_refl _
  obtain ⟨G1, e1, d1⟩ := K rfl (by omega) h2 G0 hlag
  have hi1 := GoodIrq.ik_cpu_write hi a v
  have hW := GoodLy.write_core u.ppu a v
  have hd : (Ppu.write u.ppu a v).ds = u.ppu.ds := by
    show (Ppu.write u.ppu a v).toCore.ds = _; rw [hW, refresh_eq]; exact d1
  obtain ⟨hp, hf⟩ := FifoSplit.pipe_write u.ppu a v hd pipe fal
  have hc : (Ppu.write u.ppu a v).cc = u.ppu.cc := FifoSplit.write_cc u.ppu a v
  generalize Lcd.cpu_write u.ppu.toCore a v = x at G1 e1 d1 hi1 hW
  obtain ⟨G2, e2, l2, d2⟩ := kc_refresh u.ppu.cc x e1 (by omega) (fun a' _ => h2 (d1 ▸ a')) G1
  have rf := refreshed_refresh x
  have hi2 := GoodIrq.ik_refresh_ev_next hi1
  generalize Ppu.refresh_ev_next x = y at G2 e2 l2 d2 rf hi2 hW
  show Good { u with ppu := Ppu.write u.ppu a v }
  generalize Ppu.write u.ppu a v = W at hW hd hp hf hc
  have ec : W.toCore.cc = u.ppu.cc := hc
  rw [← hW] at G2 rf hi2
  refine ⟨⟨G2.r717, G2.pend, G2.ly, fun l => (G2.on l).evly, rf, G2.bnd, hi2⟩, fun _ =>
    ⟨fun l => (G2.on l).tm, fun l => (G2.on l).m1, hp, fun dd _ => ?_, hf⟩⟩
  show 2 ≤ W.toCore.cc.toNat
  rw [ec]; exact h2 (hd ▸ dd)

/-- **`Good` is kept by a CPU write**, given the LCDC, STAT and LYC core steps. -/
theorem good_write_of (u : Unit) (a : UInt16) (v : UInt8) (g : Good u) (room : u.ppu.cc.toNat + 8 < ROOM)
    (h2 : u.ppu.ds = true → 2 ≤ u.ppu.cc.toNat) (hG : GoodLy.G 4 u)
    (hL : ∀ q v, Kw q.cc q (Lcd.write_lcdc q v q.cc)) (hS : ∀ q v, Kw q.cc q (Lcd.write_stat q v q.cc))
    (hY : ∀ q v, Kw q.cc q { Lcd.lyc_change q v q.cc with io_lyc := v }) :
    Good (PpuPort.write u a v) := by
  have hR : ROOM ≤ 2 ^ 60 := Nat.le_refl _
  have C := g.2 (by omega)
  exact good_write_core u a v (gc_of_good u g (by omega)) g.1.irq C.pipe C.fal room h2
    (lag_of_good u g (by omega) hG) (kw_cpu_write_of _ a v (hL _) (hS _) (hY _))

/-- **`Good` is kept by a CPU write to a unit whose event cache is stale** (power-up), given `Good` of
the refreshed unit. -/
theorem good_write_nr_of (u : Unit) (a : UInt16) (v : UInt8)
    (g : Good { u with ppu := { u.ppu with toCore := Ppu.refresh_ev_next u.ppu.toCore } })
    (room : u.ppu.cc.toNat + 8 < ROOM) (h2 : u.ppu.ds = true → 2 ≤ u.ppu.cc.toNat)
    (hG : GoodLy.G 4 { u with ppu := { u.ppu with toCore := Ppu.refresh_ev_next u.ppu.toCore } })
    (hL : ∀ q v, Kw q.cc q (Lcd.write_lcdc q v q.cc)) (hS : ∀ q v, Kw q.cc q (Lcd.write_stat q v q.cc))
    (hY : ∀ q v, Kw q.cc q { Lcd.lyc_change q v q.cc with io_lyc := v }) :
    Good (PpuPort.write u a v) := by
  have hR : ROOM ≤ 2 ^ 60 := Nat.le_refl _
  generalize hu' : ({ u with ppu := { u.ppu with toCore := Ppu.refresh_ev_next u.ppu.toCore } } : Unit) = u' at g hG
  have e' : u'.ppu.toCore = { u.ppu.toCore with ev_next := evmin u.ppu.toCore } := by rw [← hu']; rfl
  have er : u'.ppu.render = u.ppu.render := by rw [← hu']
  have ef : u'.ppu.fifo = u.ppu.fifo := by rw [← hu']
  have ecc : u'.ppu.cc = u.ppu.cc := by show u'.ppu.toCore.cc = _; rw [e']
  have eds : u'.ppu.ds = u.ppu.ds := by show u'.ppu.toCore.ds = _; rw [e']
  have C := g.2 (by rw [ecc]; omega)
  have G' := gc_of_good u' g (by rw [ecc]; omega)
  rw [e'] at G'
  have G0 : GC u.ppu.toCore :=
    (Kc.fields (q := { u.ppu.toCore with ev_next := evmin u.ppu.toCore }) (q' := u.ppu.toCore)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun h => h.congr rfl rfl rfl rfl rfl rfl rfl)
      rfl (show u.ppu.cc.toNat + 8 < 2 ^ 60 by omega) (fun a' _ => h2 a') G').1
  have hi : GoodIrq.IrqOk u.ppu.toCore := by
    have h := g.1.irq
    have e1 : u'.ppu.toCore.irq = u.ppu.toCore.irq := by rw [e']
    have e2 : u'.ppu.toCore.irq_time = u.ppu.toCore.irq_time := by rw [e']
    exact fun h0 => e2 ▸ h (e1 ▸ h0)
  have hlag : Lag u.ppu.toCore := by
    have L := lag_of_good u' g (by rw [ecc]; omega) hG
    intro lc
    have e1 : u'.ppu.toCore.lcdc = u.ppu.toCore.lcdc := by rw [e']
    have e2 : u'.ppu.toCore.ly_time = u.ppu.toCore.ly_time := by rw [e']
    have e3 : u'.ppu.toCore.cc = u.ppu.toCore.cc := by rw [e']
    have e4 : u'.ppu.toCore.ds = u.ppu.toCore.ds := by rw [e']
    have hs : stepN u'.ppu.toCore = stepN u.ppu.toCore := by unfold stepN; rw [e4]
    have h := L (by rw [e1]; exact lc)
    rw [e2, e3, e4, hs] at h; exact h
  have hp : ∀ n, u.ppu.cc.toNat + n * (FifoSplit.stepOf u.ppu).toNat < 2 ^ 62 → FifoSplit.PipeOk u.ppu n :=
    PipeOk.congr (p := u'.ppu) (q := u.ppu) C.pipe er.symm ef.symm ecc.symm eds.symm
  have hf : FifoSplit.Fal u.ppu := Fal.congr (p := u'.ppu) (q := u.ppu) C.fal er.symm ef.symm ecc.symm eds.symm
  have K : Kw u.ppu.toCore.cc u.ppu.toCore (Lcd.cpu_write u.ppu.toCore a v) :=
    kw_cpu_write_of u.ppu.toCore a v (hL _) (hS _) (hY _)
  exact good_write_core u a v G0 hi hp hf room h2 hlag K

/-! ## The closures -/

/-- **`Good` is kept by a CPU write to the display unit.** -/
theorem good_write (u : Unit) (a : UInt16) (v : UInt8) (g : Good u) (room : u.ppu.cc.toNat + 8 < ROOM)
    (h2 : u.ppu.ds = true → 2 ≤ u.ppu.cc.toNat) (hG : GoodLy.G 4 u) : Good (PpuPort.write u a v) :=
  good_write_of u a v g room h2 hG kw_write_lcdc kw_write_stat kw_lyc

/-- **`Good` is kept by a CPU write to a unit whose event cache is stale** (power-up), from `Good` of
the refreshed unit. -/
theorem good_write_nr (u : Unit) (a : UInt16) (v : UInt8)
    (g : Good { u with ppu := { u.ppu with toCore := Ppu.refresh_ev_next u.ppu.toCore } })
    (room : u.ppu.cc.toNat + 8 < ROOM) (h2 : u.ppu.ds = true → 2 ≤ u.ppu.cc.toNat)
    (hG : GoodLy.G 4 { u with ppu := { u.ppu with toCore := Ppu.refresh_ev_next u.ppu.toCore } }) :
    Good (PpuPort.write u a v) :=
  good_write_nr_of u a v g room h2 hG kw_write_lcdc kw_write_stat kw_lyc

end Ratboy.Ppu.GoodPpu
