/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.QuickInert
/-! # Dots before the next PPU event are inert for the console, LCD off

With the LCD off, a dot only advances the clock and the off-period counter, and sets the frame
edge when the counter reaches a frame. Before that edge, a dot raises nothing and runs no event,
so `iter ppu_dot j` is `j` dots of the PPU alone. -/

namespace Ratboy.Ppu

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Quick Ratboy.Quick.Behind Ratboy.Quick.Lib

/-- The frame length, as a number, at either speed. -/
theorem frame_toNat (ds : Bool) :
    (if ds then FRAME_CYCLES * 2 else FRAME_CYCLES).toNat = if ds then 140448 else 70224 := by
  cases ds <;> rfl

/-- **A dot with the LCD off, before the frame edge.** -/
theorem dot_core_off_fields (p : Core) (v : Video) (lcd : (p.lcdc &&& 0x80 == 0) = true)
    (hlt : p.off_cycles.toNat + (if p.ds then 2 else 1) <
      (if p.ds then FRAME_CYCLES * 2 else FRAME_CYCLES).toNat) :
    (Ppu.dot_core p v).1.irq = p.irq ∧ (Ppu.dot_core p v).1.irq_time = p.irq_time ∧
    (Ppu.dot_core p v).1.vblank_edge = false ∧ (Ppu.dot_core p v).1.lcdc = p.lcdc ∧
    (Ppu.dot_core p v).1.ds = p.ds ∧ (Ppu.dot_core p v).1.cc = p.cc + (if p.ds then 2 else 1) ∧
    (Ppu.dot_core p v).1.off_cycles = p.off_cycles + (if p.ds then 2 else 1) := by
  unfold Ppu.dot_core
  dsimp only
  rw [if_pos lcd]
  generalize hst : (if p.ds then (2 : UInt64) else 1) = st
  have hst' : st.toNat = (if p.ds then 2 else 1) := by rw [← hst]; split <;> rfl
  generalize hF : (if p.ds then (FRAME_CYCLES * 2 : UInt64) else FRAME_CYCLES) = F at hlt ⊢
  have hFt : F.toNat = if p.ds then 140448 else 70224 := by rw [← hF]; exact frame_toNat p.ds
  have hn : ¬ (p.off_cycles + st ≥ F) := by
    rw [UInt64.not_le, UInt64.lt_iff_toNat_lt, UInt64.toNat_add, hst']
    have h1 : p.off_cycles.toNat + (if p.ds then 2 else 1) < 2 ^ 64 := by
      have := F.toNat_lt; omega
    rw [Nat.mod_eq_of_lt h1]
    omega
  rw [if_neg hn]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

variable {A : Type} [QuickApu A]

/-- The step of a dot, as a number (`step_toNat` for the `Core`). -/
theorem step_toNat' (p : Core) : (if p.ds then (2 : UInt64) else 1).toNat = (if p.ds then 2 else 1) := by
  split <;> rfl

/-- **Inert dots, LCD off.** With no interrupt pending, the frame edge after the `j`-th dot, and
the held request (if any) due after it, `j` console dots are `j` dots of the PPU. -/
theorem inert_off : ∀ (j : Nat) (gb : Gb Unit A),
    (gb.ppu.ppu.lcdc &&& 0x80 == 0) = true →
    gb.ppu.ppu.irq = 0 → gb.ppu.ppu.irq_time = DISABLED →
    gb.ppu.ppu.off_cycles.toNat + j * (if gb.ppu.ppu.ds then 2 else 1) <
      (if gb.ppu.ppu.ds then FRAME_CYCLES * 2 else FRAME_CYCLES).toNat →
    gb.ppu.ppu.cc.toNat + 2 * j < 2 ^ 63 → gb.ppu.ppu.off_cycles.toNat + 2 * j < 2 ^ 63 →
    (gb.ppu_irq_hold = 0 ∨ gb.ppu.ppu.cc.toNat + j * (if gb.ppu.ppu.ds then 2 else 1) < gb.ppu_irq_due.toNat) →
    iter ppu_dot j gb = withDots j gb := by
  intro j
  induction j with
  | zero => intro gb _ _ _ _ _ _ _; rfl
  | succ k ih =>
    intro gb lcd hi ht hoff hcc hof hold
    have hst := step_toNat' gb.ppu.ppu.toCore
    have hs2 : (if gb.ppu.ppu.ds then 2 else 1) ≤ 2 := by split <;> omega
    have hs1 : 1 ≤ (if gb.ppu.ppu.ds then 2 else 1) := by split <;> omega
    rw [Nat.succ_mul] at hoff hcc hof hold
    have hlt1 : gb.ppu.ppu.off_cycles.toNat + (if gb.ppu.ppu.ds then 2 else 1) <
        (if gb.ppu.ppu.toCore.ds then FRAME_CYCLES * 2 else FRAME_CYCLES).toNat := by
      show gb.ppu.ppu.off_cycles.toNat + (if gb.ppu.ppu.ds then 2 else 1) < _
      omega
    obtain ⟨hirq', hirt', hvb', hlc', hds', hcc', hoc'⟩ :=
      dot_core_off_fields gb.ppu.ppu.toCore gb.ppu.video lcd hlt1
    have ed : (DmaPpu.dot gb.ppu).ppu.toCore = (Ppu.dot_core gb.ppu.ppu.toCore gb.ppu.video).1 :=
      Ppu.dot_toCore gb.ppu.ppu gb.ppu.video
    have hcc1 : (gb.ppu.ppu.cc + (if gb.ppu.ppu.ds then 2 else 1)).toNat =
        gb.ppu.ppu.cc.toNat + (if gb.ppu.ppu.ds then 2 else 1) := by
      rw [UInt64.toNat_add, hst]
      have : (if gb.ppu.ppu.ds then 2 else 1) = (if gb.ppu.ppu.ds then 2 else 1) := rfl
      omega
    have hoc1 : (gb.ppu.ppu.off_cycles + (if gb.ppu.ppu.ds then 2 else 1)).toNat =
        gb.ppu.ppu.off_cycles.toNat + (if gb.ppu.ppu.ds then 2 else 1) := by
      rw [UInt64.toNat_add, hst, Nat.mod_eq_of_lt (by omega)]
    have e1 : ppu_dot gb = { gb with ppu := DmaPpu.dot gb.ppu } := by
      apply ppu_dot_calm
      · show (DmaPpu.dot gb.ppu).ppu.toCore.irq = 0
        rw [ed]; exact hirq'.trans hi
      · show (DmaPpu.dot gb.ppu).ppu.toCore.irq_time = DISABLED
        rw [ed]; exact hirt'.trans ht
      · show (DmaPpu.dot gb.ppu).ppu.toCore.vblank_edge = false
        rw [ed]; exact hvb'
      · rcases hold with h0 | h1
        · exact Or.inl h0
        · right
          show (DmaPpu.dot gb.ppu).ppu.toCore.cc < gb.ppu_irq_due
          rw [ed, hcc', UInt64.lt_iff_toNat_lt]
          exact hcc1 ▸ (by omega)
    show iter ppu_dot k (ppu_dot gb) = _
    rw [e1]
    have eds : (DmaPpu.dot gb.ppu).ppu.ds = gb.ppu.ppu.ds := by
      show (DmaPpu.dot gb.ppu).ppu.toCore.ds = _
      rw [ed]; exact hds'
    have ecc' : (DmaPpu.dot gb.ppu).ppu.cc.toNat = gb.ppu.ppu.cc.toNat + (if gb.ppu.ppu.ds then 2 else 1) := by
      show (DmaPpu.dot gb.ppu).ppu.toCore.cc.toNat = _
      rw [ed, hcc']; exact hcc1
    have eoff : (DmaPpu.dot gb.ppu).ppu.off_cycles.toNat =
        gb.ppu.ppu.off_cycles.toNat + (if gb.ppu.ppu.ds then 2 else 1) := by
      show (DmaPpu.dot gb.ppu).ppu.toCore.off_cycles.toNat = _
      rw [ed, hoc']; exact hoc1
    have elc : (DmaPpu.dot gb.ppu).ppu.lcdc = gb.ppu.ppu.lcdc := by
      show (DmaPpu.dot gb.ppu).ppu.toCore.lcdc = _
      rw [ed]; exact hlc'
    have r := ih { gb with ppu := DmaPpu.dot gb.ppu }
      (by show ((DmaPpu.dot gb.ppu).ppu.lcdc &&& 0x80 == 0) = true; rw [elc]; exact lcd)
      (by show (DmaPpu.dot gb.ppu).ppu.toCore.irq = 0; rw [ed]; exact hirq'.trans hi)
      (by show (DmaPpu.dot gb.ppu).ppu.toCore.irq_time = DISABLED; rw [ed]; exact hirt'.trans ht)
      (by show (DmaPpu.dot gb.ppu).ppu.off_cycles.toNat + k * (if (DmaPpu.dot gb.ppu).ppu.ds then 2 else 1) <
            (if (DmaPpu.dot gb.ppu).ppu.ds then FRAME_CYCLES * 2 else FRAME_CYCLES).toNat
          rw [eoff, eds]; omega)
      (by show (DmaPpu.dot gb.ppu).ppu.cc.toNat + 2 * k < 2 ^ 63
          rw [ecc']; omega)
      (by show (DmaPpu.dot gb.ppu).ppu.off_cycles.toNat + 2 * k < 2 ^ 63
          rw [eoff]; omega)
      (by rcases hold with h0 | h1
          · exact Or.inl h0
          · right
            show (DmaPpu.dot gb.ppu).ppu.cc.toNat + k * (if (DmaPpu.dot gb.ppu).ppu.ds then 2 else 1) < gb.ppu_irq_due.toNat
            rw [ecc', eds]; omega)
    rw [r]
    rfl

/-! ## What `dots_to_event` gives, LCD off -/

omit [QuickApu A] in
/-- **The window, LCD off.** `j + 1 ≤ dots_to_event` with the LCD off (and `0 < j`): no interrupt
is pending, the frame edge is after the clock of the `j`-th dot, and so is the held request. -/
theorem window_off (gb : Gb Unit A) (j : Nat) (lcd : (gb.ppu.ppu.lcdc &&& 0x80 == 0) = true)
    (hj : j + 1 ≤ dots_to_event gb) (hroom : gb.ppu.ppu.cc.toNat + 2 * (j + 1) < 2 ^ 63) (hj1 : 0 < j) :
    gb.ppu.ppu.irq = 0 ∧
    gb.ppu.ppu.off_cycles.toNat + j * (if gb.ppu.ppu.ds then 2 else 1) <
      (if gb.ppu.ppu.ds then FRAME_CYCLES * 2 else FRAME_CYCLES).toNat ∧
    (gb.ppu_irq_hold = 0 ∨
      gb.ppu.ppu.cc.toNat + j * (if gb.ppu.ppu.ds then 2 else 1) < gb.ppu_irq_due.toNat) := by
  unfold dots_to_event at hj
  have hs2 : (if gb.ppu.ppu.ds then 2 else 1) ≤ 2 := by split <;> omega
  have hs1 : 1 ≤ (if gb.ppu.ppu.ds then 2 else 1) := by split <;> omega
  by_cases hirq : QuickPpu.irq gb.ppu != 0
  · rw [if_pos hirq] at hj; omega
  rw [if_neg hirq] at hj
  have irq0 : gb.ppu.ppu.irq = 0 := by simpa only [bne_iff_ne, ne_eq, Decidable.not_not] using hirq
  refine ⟨irq0, ?_⟩
  dsimp only at hj
  have lcd' : (QuickPpu.lcdc gb.ppu &&& 0x80 == 0) = true := lcd
  rw [if_pos lcd'] at hj
  have st : (if QuickPpu.ds gb.ppu = true then (2 : UInt64) else 1).toNat = (if gb.ppu.ppu.ds then 2 else 1) :=
    step_toNat' gb.ppu.ppu.toCore
  have hds : QuickPpu.ds gb.ppu = gb.ppu.ppu.ds := rfl
  have hFt : (if QuickPpu.ds gb.ppu = true then Quick.Behind.FRAME_CYCLES * 2 else Quick.Behind.FRAME_CYCLES).toNat
      = (if gb.ppu.ppu.ds then 140448 else 70224) := by
    rw [hds]; cases gb.ppu.ppu.ds <;> rfl
  have hFr' : (if gb.ppu.ppu.ds then FRAME_CYCLES * 2 else FRAME_CYCLES).toNat
      = (if gb.ppu.ppu.ds then 140448 else 70224) := frame_toNat gb.ppu.ppu.ds
  have hdn := dis_toNat
  have cc_eq : DmaPpu.cc gb.ppu = gb.ppu.ppu.cc := rfl
  have hoffv : QuickPpu.off_cycles gb.ppu = gb.ppu.ppu.off_cycles := rfl
  generalize (if QuickPpu.ds gb.ppu = true then (2 : UInt64) else 1) = stp at st hj
  generalize hFr : (if QuickPpu.ds gb.ppu = true then Quick.Behind.FRAME_CYCLES * 2 else Quick.Behind.FRAME_CYCLES) = Fr at hFt hj
  rw [cc_eq, hoffv] at hj
  -- the offset term of `best`
  obtain ⟨X, hX⟩ : ∃ X : UInt64, X = (if Fr ≤ gb.ppu.ppu.off_cycles then 0 else Fr - gb.ppu.ppu.off_cycles) :=
    ⟨_, rfl⟩
  rw [← hX] at hj
  have hXn : (X.toNat = 0 ∧ Fr ≤ gb.ppu.ppu.off_cycles) ∨
      (X.toNat = Fr.toNat - gb.ppu.ppu.off_cycles.toNat ∧ gb.ppu.ppu.off_cycles < Fr) := by
    rw [hX]
    by_cases h : Fr ≤ gb.ppu.ppu.off_cycles
    · rw [if_pos h]; exact Or.inl ⟨rfl, h⟩
    · rw [if_neg h]; right
      exact ⟨UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; have := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp h); omega), UInt64.not_le.mp h⟩
  have hFb : Fr.toNat ≤ 140448 := by rw [hFt]; split <;> omega
  have hXb : X.toNat ≤ 140448 := by rcases hXn with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  have hBn : (gb.ppu.ppu.cc + X).toNat = gb.ppu.ppu.cc.toNat + X.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  generalize hB : gb.ppu.ppu.cc + X = B at hj hBn
  -- the chosen event, given it is no later than `B`
  have fin : ∀ best : UInt64, best.toNat ≤ B.toNat →
      (gb.ppu_irq_hold = 0 ∨ best.toNat ≤ gb.ppu_irq_due.toNat) →
      j + 1 ≤ (if best == DISABLED then DISABLED.toNat
        else if best ≤ gb.ppu.ppu.cc then 1
        else (best - gb.ppu.ppu.cc + stp - 1).toNat / stp.toNat) →
      gb.ppu.ppu.off_cycles.toNat + j * (if gb.ppu.ppu.ds then 2 else 1) < Fr.toNat ∧
      (gb.ppu_irq_hold = 0 ∨ gb.ppu.ppu.cc.toNat + j * (if gb.ppu.ppu.ds then 2 else 1) < gb.ppu_irq_due.toNat) := by
    intro best hbB hbh hk
    by_cases hdis : best == DISABLED
    · exfalso
      have e := beq_iff_eq.mp hdis
      rw [e, hdn] at hbB
      omega
    · rw [if_neg hdis] at hk
      by_cases hle : best ≤ gb.ppu.ppu.cc
      · rw [if_pos hle] at hk; exfalso; omega
      · rw [if_neg hle] at hk
        have hle' : gb.ppu.ppu.cc ≤ best := by rw [UInt64.le_iff_toNat_le]; have := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hle); omega
        have hsub : (best - gb.ppu.ppu.cc).toNat = best.toNat - gb.ppu.ppu.cc.toNat :=
          UInt64.toNat_sub_of_le _ _ hle'
        have hstp : 0 < stp.toNat := by rw [st]; split <;> omega
        have hsum : (best - gb.ppu.ppu.cc + stp).toNat = best.toNat - gb.ppu.ppu.cc.toNat + stp.toNat := by
          rw [UInt64.toNat_add, hsub, Nat.mod_eq_of_lt (show best.toNat - gb.ppu.ppu.cc.toNat + stp.toNat < 2 ^ 64 by omega)]
        have hle1 : (1 : UInt64) ≤ best - gb.ppu.ppu.cc + stp := by
          have one : (1 : UInt64).toNat = 1 := rfl
          have hcl := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hle)
          rw [UInt64.le_iff_toNat_le, hsum, one]; omega
        have hadd : (best - gb.ppu.ppu.cc + stp - 1).toNat = best.toNat - gb.ppu.ppu.cc.toNat + stp.toNat - 1 := by
          rw [UInt64.toNat_sub_of_le _ _ hle1, hsum]; rfl
        rw [hadd] at hk
        have hd := (Nat.le_div_iff_mul_le hstp).mp hk
        rw [Nat.succ_mul, st] at hd
        have hlt : gb.ppu.ppu.cc.toNat + j * (if gb.ppu.ppu.ds then 2 else 1) < best.toNat := by omega
        have hBle := hbB
        rw [hBn] at hBle
        refine ⟨?_, ?_⟩
        · rcases hXn with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · omega
          · omega
        · rcases hbh with h0 | h1
          · exact Or.inl h0
          · right; omega
  by_cases hd : (gb.ppu_irq_hold != 0 && decide (gb.ppu_irq_due < B)) = true
  · rw [if_pos hd] at hj
    have hdB : gb.ppu_irq_due < B := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hd; exact hd.2
    obtain ⟨h1, h2⟩ := fin gb.ppu_irq_due (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hdB)) (Or.inr (Nat.le_refl _)) hj
    exact ⟨by omega, h2⟩
  · rw [if_neg hd] at hj
    have hh : gb.ppu_irq_hold = 0 ∨ B.toNat ≤ gb.ppu_irq_due.toNat := by
      by_cases h0 : gb.ppu_irq_hold = 0
      · exact Or.inl h0
      · right
        have hne : (gb.ppu_irq_hold != 0) = true := bne_iff_ne.mpr h0
        have hnl : ¬ (gb.ppu_irq_due < B) := fun c => hd (by rw [hne, decide_eq_true c]; rfl)
        exact UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hnl)
    obtain ⟨h1, h2⟩ := fin B (Nat.le_refl _) hh hj
    exact ⟨by omega, h2⟩

end Ratboy.Ppu
