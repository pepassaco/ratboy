/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.LinkLemmas
import RatboyModel.Load.Common
import RatboyModel.Ppu.GoodPpu
import RatboyModel.Ppu.QuickAssembly
import RatboyModel.Ppu.LinkCore
import RatboyModel.Ppu.Link
import RatboyModel.Ppu.LinkStateLoad
import RatboyModel.Ppu.LinkLcd
import RatboyModel.Ppu.AbsFifo
/-! **The display unit's check of a loaded state is exactly its invariant**: crates/ppu/specs/
PpuLoad.antt `good_ok` (what `ppu::reach::good_ok` computes, by its contract) on the
specification's state of a display unit holds exactly when the unit is `Good`, has the LY event near
(`GoodLy.G 4`) and is caught up (`Caught`). -/

namespace Ratboy.Load
open RatboyModel.Spec Ratboy.Ppu Ratboy.Ppu.PortLink Ratboy.Ppu.CatchUp Ratboy.Ppu.GoodDot

private theorem orNot (a b : Bool) : (!a || b) = true ↔ (a = true → b = true) := by
  cases a <;> cases b <;> decide

private theorem lcdOr (p : Core) (b : Bool) :
    (!(PpuPort.ppu_lcd_on (absCore p)) || b) = true ↔ ((p.lcdc &&& 0x80 == 0) = false → b = true) := by
  rw [lcd_on_abs, orNot, Bool.not_eq_true']

private theorem u64_beq (a b : UInt64) : Nat.beq a.toNat b.toNat = true ↔ a = b := by
  rw [Nat.beq_eq]; exact UInt64.toNat_inj

private theorem at_eq (b : ByteArray) (i : Nat) :
    PpuPalette.«at» (PortLink.bytes b) i = (b.get! i).toNat := LinkPalette.at_bytes b i

-- unfolding the two event minima over the whole state does not finish
attribute [local irreducible] PpuPort.ev_min_upto Ppu.refresh_ev_next_go in
private theorem refreshed_iff (p : Core) :
    PpuLoad.refreshed (absCore p) = true ↔ Refreshed p := by
  have h : (Ppu.refresh_ev_next_go p NUM_EVENTS 0 p.ev_ly).toNat = PpuPort.ev_min_upto 8 (absCore p) :=
    congrArg PpuState.PpuCore.ev_next (refresh_ev_next_link p)
  show Nat.beq (PpuPort.ev_min_upto 8 (absCore p)) p.ev_next.toNat = true ↔ _
  rw [← h]
  exact u64_beq _ _

/-! ## The pipeline shape -/

private def SentS (p : Core) (n : Nat) : Prop := n ≤ 10 ∧ p.sp_x.get! n = 0xFF ∧ p.next_sprite.toNat ≤ n

private theorem sent_at_iff (p : Core) (n : Nat) :
    PpuLoad.sent_at (absCore p) n = true ↔ p.sp_x.get! n = 0xFF ∧ p.next_sprite.toNat ≤ n := by
  show (Nat.beq (PpuPalette.«at» (PortLink.bytes p.sp_x) n) 255 && Nat.ble p.next_sprite.toNat n) = true ↔ _
  rw [Bool.and_eq_true, at_eq, Nat.beq_eq, Nat.ble_eq]
  have : (p.sp_x.get! n).toNat = 255 ↔ p.sp_x.get! n = 0xFF := by
    rw [← UInt8.toNat_inj]; exact Iff.rfl
  rw [this]

private theorem upto10 (f : Nat → Bool) :
    (f 0 || f 1 || f 2 || f 3 || f 4 || f 5 || f 6 || f 7 || f 8 || f 9 || f 10) = true ↔
      ∃ n, n ≤ 10 ∧ f n = true := by
  constructor
  · intro h
    simp only [Bool.or_eq_true] at h
    rcases h with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h <;>
      exact ⟨_, by decide, h⟩
  · rintro ⟨n, hn, h⟩
    have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by
      omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [h, Bool.or_true, Bool.true_or]

private theorem sent_iff (p : Core) (num : ∀ i, (p.sprite_num.get! i &&& 0x7F).toNat ≤ 10)
    (sz : 10 < p.sp_x.size) : PpuLoad.sent (absCore p) = true ↔ RunBounds.Sent p := by
  show (PpuLoad.sent_at (absCore p) 0 || PpuLoad.sent_at (absCore p) 1 || PpuLoad.sent_at (absCore p) 2 ||
    PpuLoad.sent_at (absCore p) 3 || PpuLoad.sent_at (absCore p) 4 || PpuLoad.sent_at (absCore p) 5 ||
    PpuLoad.sent_at (absCore p) 6 || PpuLoad.sent_at (absCore p) 7 || PpuLoad.sent_at (absCore p) 8 ||
    PpuLoad.sent_at (absCore p) 9 || PpuLoad.sent_at (absCore p) 10) = true ↔ _
  rw [upto10]
  constructor
  · rintro ⟨n, hn, h⟩
    rw [sent_at_iff] at h
    exact ⟨n, { num := num, sz := sz, le := hn, sent := h.1, ns := h.2 }⟩
  · rintro ⟨n, h⟩
    exact ⟨n, h.le, (sent_at_iff p n).mpr ⟨h.sent, h.ns⟩⟩

private theorem ld_at_iff (p : Core) (n : Nat) :
    PpuLoad.ld_at (absCore p) n = true ↔
      (p.sp_x.get! n = 0xFF ∧ p.next_sprite.toNat ≤ n) ∧ p.current_sprite.toNat < n := by
  show (PpuLoad.sent_at (absCore p) n && Nat.blt p.current_sprite.toNat n) = true ↔ _
  rw [Bool.and_eq_true, sent_at_iff, Nat.blt_eq]

private theorem ld_sent_iff (p : Core) (num : ∀ i, (p.sprite_num.get! i &&& 0x7F).toNat ≤ 10)
    (sz : 10 < p.sp_x.size) :
    PpuLoad.ld_sent (absCore p) = true ↔ ∃ n, RunBounds.F n p ∧ p.current_sprite.toNat < n := by
  show (PpuLoad.ld_at (absCore p) 0 || PpuLoad.ld_at (absCore p) 1 || PpuLoad.ld_at (absCore p) 2 ||
    PpuLoad.ld_at (absCore p) 3 || PpuLoad.ld_at (absCore p) 4 || PpuLoad.ld_at (absCore p) 5 ||
    PpuLoad.ld_at (absCore p) 6 || PpuLoad.ld_at (absCore p) 7 || PpuLoad.ld_at (absCore p) 8 ||
    PpuLoad.ld_at (absCore p) 9 || PpuLoad.ld_at (absCore p) 10) = true ↔ _
  rw [upto10]
  constructor
  · rintro ⟨n, hn, h⟩
    rw [ld_at_iff] at h
    exact ⟨n, { num := num, sz := sz, le := hn, sent := h.1.1, ns := h.1.2 }, h.2⟩
  · rintro ⟨n, h, hc⟩
    exact ⟨n, h.le, (ld_at_iff p n).mpr ⟨⟨h.sent, h.ns⟩, hc⟩⟩

private theorem mid_iff (p : Core) : PpuLoad.mid (absCore p) = true ↔ RunBounds.Mid p := by
  show (Nat.blt p.xpos.toNat p.endx.toNat && Nat.ble p.endx.toNat 168 &&
    Nat.ble p.endx.toNat (p.xpos.toNat + 8)) = true ↔ _
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.ble_eq]
  exact and_assoc

private theorem pre_iff (p : Core) : PpuLoad.pre (absCore p) = true ↔ RunBounds.Pre p := by
  show (Nat.blt p.xpos.toNat 168 && Nat.ble p.xpos.toNat p.endx.toNat && Nat.ble p.endx.toNat 168 &&
    Nat.ble p.endx.toNat (p.xpos.toNat + 8)) = true ↔ _
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.ble_eq,
    Nat.ble_eq, and_assoc, and_assoc]
  exact Iff.rfl

private theorem tl_iff (p : Core) (num : ∀ i, (p.sprite_num.get! i &&& 0x7F).toNat ≤ 10)
    (sz : 10 < p.sp_x.size) (k : Nat) :
    PpuLoad.tl (absCore p) k = true ↔ RunBounds.Tl k p := by
  show (PpuLoad.mid (absCore p) && (Nat.beq p.endx.toNat 168 ||
    Nat.ble (p.xpos.toNat + (6 - k)) p.endx.toNat) && PpuLoad.sent (absCore p)) = true ↔ _
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, mid_iff, sent_iff p num sz, Nat.beq_eq,
    Nat.ble_eq, and_assoc]
  exact Iff.rfl

private theorem shape_iff (p : Core) (num : ∀ i, (p.sprite_num.get! i &&& 0x7F).toNat ≤ 10)
    (sz : 10 < p.sp_x.size) (s : PState) :
    PpuLoad.shape (absCore p) (absPState s) = true ↔ RunBounds.Shape p s := by
  have pr : (PpuLoad.pre (absCore p) && PpuLoad.sent (absCore p)) = true ↔
      RunBounds.Pre p ∧ RunBounds.Sent p := by rw [Bool.and_eq_true, pre_iff, sent_iff p num sz]
  have ms : (PpuLoad.mid (absCore p) && PpuLoad.sent (absCore p)) = true ↔
      RunBounds.Mid p ∧ RunBounds.Sent p := by rw [Bool.and_eq_true, mid_iff, sent_iff p num sz]
  have ld : (PpuLoad.mid (absCore p) && PpuLoad.ld_sent (absCore p)) = true ↔
      RunBounds.Ld p := by rw [Bool.and_eq_true, mid_iff, ld_sent_iff p num sz]; exact Iff.rfl
  cases s
  case M2Ly0 => exact ⟨fun _ => trivial, fun _ => rfl⟩
  case M2LyNon0F0 => exact ⟨fun _ => trivial, fun _ => rfl⟩
  case M2LyNon0F1 => exact ⟨fun _ => trivial, fun _ => rfl⟩
  case M3StartF0 => exact ⟨fun _ => trivial, fun _ => rfl⟩
  case M3StartF1 => exact ⟨fun _ => trivial, fun _ => rfl⟩
  case Tile0 => exact pr
  case Win0 => exact pr
  case Tile1 => exact tl_iff p num sz 1
  case Tile2 => exact tl_iff p num sz 2
  case Tile3 => exact tl_iff p num sz 3
  case Tile4 => exact tl_iff p num sz 4
  case Tile5 => exact ms
  case Win1 => exact ms
  case Win2 => exact ms
  case Win3 => exact ms
  case Win4 => exact ms
  case Win5 => exact ms
  case Load0 => exact ld
  case Load1 => exact ld
  case Load2 => exact ld
  case Load3 => exact ld
  case Load4 => exact ld
  case Load5 => exact ld

private theorem nums_iff (l : List Nat) (n : Nat) :
    PpuStateIo.nums_ok l n = true ↔ ∀ i, i < n → Nat.land (PpuPalette.«at» l i) 127 ≤ 10 := by
  induction n with
  | zero => exact ⟨fun _ i hi => absurd hi (Nat.not_lt_zero i), fun _ => rfl⟩
  | succ n ih =>
    show (PpuStateIo.nums_ok l n && Nat.ble (Nat.land (PpuPalette.«at» l n) 127) 10) = true ↔ _
    rw [Bool.and_eq_true, ih, Nat.ble_eq]
    constructor
    · rintro ⟨a, b⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · exact a i h
      · rw [h]; exact b
    · exact fun a => ⟨fun i hi => a i (Nat.lt_succ_of_lt hi), a n (Nat.lt_succ_self n)⟩

private theorem bytes_length (b : ByteArray) : (PortLink.bytes b).length = b.size := by
  unfold PortLink.bytes; rw [List.length_map, Array.length_toList]; rfl

private theorem get_out (b : ByteArray) (i : Nat) (h : b.size ≤ i) : b.get! i = 0 := by
  cases b with
  | mk d =>
    show d[i]! = 0
    have e : d[i]? = none := Array.getElem?_eq_none h
    rw [getElem!_def, e]
    rfl

private theorem and127 (x : UInt8) : Nat.land x.toNat 127 = (x &&& 0x7F).toNat := by
  rw [UInt8.toNat_and]; rfl

private theorem num_iff (b : ByteArray) :
    PpuStateIo.nums_ok (PortLink.bytes b) (PortLink.bytes b).length = true ↔ ∀ i, (b.get! i &&& 0x7F).toNat ≤ 10 := by
  rw [nums_iff, bytes_length]
  constructor
  · intro h i
    cases Nat.lt_or_ge i b.size with
    | inl hi =>
      have k := h i hi
      rw [at_eq, and127] at k; exact k
    | inr hi => rw [get_out b i hi]; decide
  · intro h i _
    rw [at_eq, and127]; exact h i

private theorem bnd_iff (p : Core) : PpuLoad.bnd (absCore p) = true ↔ RunBounds.Bnd p := by
  show (PpuStateIo.nums_ok (PortLink.bytes p.sprite_num) (PortLink.bytes p.sprite_num).length &&
    Nat.blt 10 (PortLink.bytes p.sp_x).length && Nat.ble p.xpos.toNat 168 && Nat.ble p.next_sprite.toNat 10 &&
    PpuLoad.shape (absCore p) (absPState p.state)) = true ↔ _
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, num_iff, bytes_length,
    Nat.blt_eq, Nat.ble_eq, Nat.ble_eq]
  constructor
  · rintro ⟨⟨⟨⟨num, sz⟩, x⟩, ns⟩, sh⟩
    exact { num := num, sz := sz, x := x, ns := ns, shape := (shape_iff p num sz _).mp sh }
  · intro h
    exact ⟨⟨⟨⟨h.num, h.sz⟩, h.x⟩, h.ns⟩, (shape_iff p h.num h.sz _).mpr h.shape⟩

private theorem good_u_iff (p : Ppu) : PpuLoad.good_u (absCore p.toCore) = true ↔ GoodPpu.GoodU p := by
  show (!p.r717_pixels && Nat.beq p.pend_n.toNat 0 && Nat.blt p.ly.toNat 154 &&
    (!(PpuPort.ppu_lcd_on (absCore p.toCore)) || Nat.beq p.ev_ly.toNat p.ly_time.toNat) &&
    PpuLoad.refreshed (absCore p.toCore) && PpuLoad.bnd (absCore p.toCore) &&
    (!(Nat.beq p.irq.toNat 0) || Nat.beq p.irq_time.toNat PpuPort.ppu_disabled)) = true ↔ _
  have d : DISABLED.toNat = PpuPort.ppu_disabled := by unfold DISABLED; rfl
  have r : (!p.r717_pixels) = true ↔ p.r717_pixels = false := by rw [Bool.not_eq_true']
  have pe : Nat.beq p.pend_n.toNat 0 = true ↔ p.pend_n = 0 := by
    rw [Nat.beq_eq]
    exact ⟨fun h => UInt8.toNat_inj.mp h, fun h => by rw [h]; rfl⟩
  have ly : Nat.blt p.ly.toNat 154 = true ↔ p.ly.toNat < 154 := by rw [Nat.blt_eq]
  have ev : (!(PpuPort.ppu_lcd_on (absCore p.toCore)) || Nat.beq p.ev_ly.toNat p.ly_time.toNat) = true ↔
      ((p.lcdc &&& 0x80 == 0) = false → EvLy p.toCore) := by
    rw [lcdOr, u64_beq]; exact Iff.rfl
  have irq : (!(Nat.beq p.irq.toNat 0) || Nat.beq p.irq_time.toNat PpuPort.ppu_disabled) = true ↔
      (p.irq = 0 → p.irq_time = DISABLED) := by
    rw [orNot, ← d, u64_beq, Nat.beq_eq]
    have : p.irq.toNat = 0 ↔ p.irq = 0 := by
      exact ⟨fun h => UInt8.toNat_inj.mp h, fun h => by rw [h]; rfl⟩
    rw [this]
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true, r, pe, ly, ev, refreshed_iff, bnd_iff, irq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, e⟩, f⟩, g⟩, h⟩
    exact { r717 := a, pend := b, ly := c, evly := e, refreshed := f, bnd := g, irq := h }
  · intro h
    exact ⟨⟨⟨⟨⟨⟨h.r717, h.pend⟩, h.ly⟩, h.evly⟩, h.refreshed⟩, h.bnd⟩, h.irq⟩

/-! ## The timing part -/

private theorem mul_ofNat (m : Nat) (b : Int) :
    RatboyModel.Prelude.intMul (Int.ofNat m) b = (m : Int) * b := by
  cases b with
  | ofNat n => rfl
  | negSucc n =>
    show RatboyModel.Prelude.intNegative (m * Nat.succ n) = _
    have h : ∀ k : Nat, RatboyModel.Prelude.intNegative k = -(k : Int) := by
      intro k; cases k <;> rfl
    rw [h, Int.natCast_mul, Int.negSucc_eq, Int.mul_neg]
    rfl

private theorem stepn_eq (p : Core) : PpuLoad.stepn (absCore p) = stepN p := by
  show (match p.ds with | true => 2 | false => 1) = _
  unfold stepN
  cases p.ds <;> rfl

private theorem ahead_eq (p : Core) :
    PpuLoad.ahead (absCore p) = (p.now.toNat : Int) - (stepN p : Int) * p.cycles.toInt := by
  show RatboyModel.Prelude.intSub (Int.ofNat p.now.toNat)
    (RatboyModel.Prelude.intMul (Int.ofNat (PpuLoad.stepn (absCore p))) p.cycles.toInt) = _
  rw [stepn_eq, mul_ofNat, Ratboy.intSub_eq]
  rfl

private theorem ds_or (d b : Bool) : (!d || b) = true ↔ (d = true → b = true) := orNot d b

private theorem evs_iff (p : Core) :
    PpuLoad.evs_after (absCore p) = true ↔ ∀ i < NUM_EVENTS, p.now.toNat ≤ (p.evAt i).toNat := by
  show (Nat.ble p.now.toNat (PpuIrqs.ev_at (absCore p) 0) && Nat.ble p.now.toNat (PpuIrqs.ev_at (absCore p) 1) &&
    Nat.ble p.now.toNat (PpuIrqs.ev_at (absCore p) 2) && Nat.ble p.now.toNat (PpuIrqs.ev_at (absCore p) 3) &&
    Nat.ble p.now.toNat (PpuIrqs.ev_at (absCore p) 4) && Nat.ble p.now.toNat (PpuIrqs.ev_at (absCore p) 5) &&
    Nat.ble p.now.toNat (PpuIrqs.ev_at (absCore p) 6) && Nat.ble p.now.toNat (PpuIrqs.ev_at (absCore p) 7)) = true ↔ _
  simp only [LinkLcd.ev_abs, Bool.and_eq_true, Nat.ble_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨a0, a1⟩, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩ i hi
    have hi' : i < 8 := hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro h
    exact ⟨⟨⟨⟨⟨⟨⟨h 0 (by decide), h 1 (by decide)⟩, h 2 (by decide)⟩, h 3 (by decide)⟩, h 4 (by decide)⟩,
      h 5 (by decide)⟩, h 6 (by decide)⟩, h 7 (by decide)⟩

private theorem tm_iff (p : Core) : PpuLoad.tm (absCore p) = true ↔ Tm p := by
  have neg : RatboyModel.Prelude.intLtb p.cycles.toInt (Int.ofNat 0) = true ↔ p.cycles.toInt < 0 := by
    rw [Ratboy.intLtb_eq, decide_eq_true_iff]; exact Iff.rfl
  have lo : RatboyModel.Prelude.intLeb (PpuLoad.ahead (absCore p)) (Int.ofNat (p.cc.toNat + 1048576)) = true ↔
      (p.now.toNat : Int) - stepN p * p.cycles.toInt ≤ p.cc.toNat + 2 ^ 20 := by
    rw [Ratboy.intLeb_eq, decide_eq_true_iff, ahead_eq]; exact Iff.rfl
  have cyc : RatboyModel.Prelude.intLeb (PpuLoad.ahead (absCore p))
        (Int.ofNat (p.cc.toNat + 262144 * stepN p)) = true ↔
      (p.now.toNat : Int) - stepN p * p.cycles.toInt ≤ p.cc.toNat + 2 ^ 18 * stepN p := by
    rw [Ratboy.intLeb_eq, decide_eq_true_iff, ahead_eq]
    have : (Int.ofNat (p.cc.toNat + 262144 * stepN p)) = (p.cc.toNat : Int) + 2 ^ 18 * (stepN p : Int) := by
      show ((p.cc.toNat + 262144 * stepN p : Nat) : Int) = _
      rw [Int.natCast_add, Int.natCast_mul]; rfl
    rw [this]
  have par : (!p.ds || Nat.beq (p.now.toNat % 2) (p.ly_time.toNat % 2)) = true ↔
      (p.ds = true → p.now.toNat % 2 = p.ly_time.toNat % 2) := by rw [ds_or, Nat.beq_eq]
  have dsl : (!p.ds || Nat.ble p.now.toNat (p.cc.toNat + 8)) = true ↔
      (p.ds = true → p.now.toNat ≤ p.cc.toNat + 8) := by rw [ds_or, Nat.ble_eq]
  have cpar : (!p.ds || Nat.beq (p.cc.toNat % 2) (p.ly_time.toNat % 2)) = true ↔
      (p.ds = true → p.cc.toNat % 2 = p.ly_time.toNat % 2) := by rw [ds_or, Nat.beq_eq]
  have lyc : Nat.beq (PpuIrqs.ev_at (absCore p) 3) p.lyc_time.toNat = true ↔ p.evAt 3 = p.lyc_time := by
    rw [LinkLcd.ev_abs, u64_beq]
  have sz : Nat.beq (p.ev.toList.map UInt64.toNat).length 8 = true ↔ p.ev.size = 8 := by
    rw [Nat.beq_eq, List.length_map, Array.length_toList]
  have lyev : Nat.ble p.ly_time.toNat (PpuIrqs.ev_at (absCore p) 3 + 456 * stepN p) = true ↔
      p.ly_time.toNat ≤ (p.evAt 3).toNat + 456 * stepN p := by rw [LinkLcd.ev_abs, Nat.ble_eq]
  have soon1 : (p.ds || Nat.ble p.ly_time.toNat (p.cc.toNat + 458)) = true ↔
      (p.ds = false → p.ly_time.toNat ≤ p.cc.toNat + 456 + 2) := by
    cases p.ds
    · rw [Bool.false_or, Nat.ble_eq]
      exact ⟨fun h _ => h, fun h => h rfl⟩
    · exact ⟨fun _ h => Bool.noConfusion h, fun _ => rfl⟩
  show (RatboyModel.Prelude.intLtb p.cycles.toInt (Int.ofNat 0) &&
    RatboyModel.Prelude.intLeb (PpuLoad.ahead (absCore p)) (Int.ofNat (p.cc.toNat + 1048576)) &&
    Nat.ble p.now.toNat (p.cc.toNat + 8) &&
    Nat.ble p.cc.toNat (p.now.toNat + 2) &&
    Nat.ble p.cc.toNat p.ly_time.toNat &&
    Nat.blt p.now.toNat p.ly_time.toNat &&
    Nat.ble p.ly_time.toNat (p.cc.toNat + 456 * PpuLoad.stepn (absCore p) + 8) &&
    Nat.ble (6 * PpuLoad.stepn (absCore p)) p.ly_time.toNat &&
    (!p.ds || Nat.beq (p.now.toNat % 2) (p.ly_time.toNat % 2)) &&
    PpuLoad.evs_after (absCore p) &&
    (!p.ds || Nat.ble p.now.toNat (p.cc.toNat + 8)) &&
    Nat.beq (PpuIrqs.ev_at (absCore p) 3) p.lyc_time.toNat &&
    Nat.beq (p.ev.toList.map UInt64.toNat).length 8 &&
    Nat.ble p.ly_time.toNat (PpuIrqs.ev_at (absCore p) 3 + 456 * PpuLoad.stepn (absCore p)) &&
    (p.ds || Nat.ble p.ly_time.toNat (p.cc.toNat + 458)) &&
    RatboyModel.Prelude.intLeb (PpuLoad.ahead (absCore p)) (Int.ofNat (p.cc.toNat + 262144 * PpuLoad.stepn (absCore p))) &&
    (!p.ds || Nat.beq (p.cc.toNat % 2) (p.ly_time.toNat % 2))) = true ↔ _
  rw [stepn_eq]
  simp only [Bool.and_eq_true _ _]
  rw [neg, lo, cyc, par, dsl, cpar, lyc, sz, lyev, soon1, evs_iff]
  simp only [Nat.ble_eq, Nat.blt_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩
    exact { neg := h1, lo := h2, lag := h3, lead := h4, ahead := h5, nowly := h6, soon := h7, big := h8,
            par := h9, evs := h10, dsl := h11, lyc := h12, sz := h13, lyev := h14, soon1 := h15,
            cyc := h16, cpar := h17 }
  · intro h
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h.neg, h.lo⟩, h.lag⟩, h.lead⟩, h.ahead⟩, h.nowly⟩, h.soon⟩, h.big⟩, h.par⟩,
      h.evs⟩, h.dsl⟩, h.lyc⟩, h.sz⟩, h.lyev⟩, h.soon1⟩, h.cyc⟩, h.cpar⟩

/-! ## The pipeline -/

/-- The pipeline is on the dot grid of every target exactly when it has the clock's parity or is past
all targets. -/
private theorem grid (c f : Nat) (hc : c < 2 ^ 60) :
    (∀ n, c + n * 2 < 2 ^ 62 → (c + n * 2 - 4 - f) % 2 = 0) ↔
      f % 2 = c % 2 ∨ PpuLoad.max_target c ≤ f := by
  have m : PpuLoad.max_target c = if c % 2 = 1 then 4611686018427387899 else 4611686018427387898 := by
    show (match Nat.beq (c % 2) 1 with | true => (4611686018427387899 : Nat) | false => 4611686018427387898) = _
    by_cases h : c % 2 = 1
    · rw [if_pos h, h]
    · have h0 : c % 2 = 0 := by omega
      rw [if_neg h, h0]
  rw [m]
  constructor
  · intro h
    by_cases hp : f % 2 = c % 2
    · exact Or.inl hp
    · refine Or.inr ?_
      have k := h ((4611686018427387903 - c) / 2) (by omega)
      split <;> omega
  · intro h n hn
    rcases h with h | h
    · omega
    · split at h <;> omega

private theorem pipe_iff (p : Ppu) (hc : p.cc.toNat < 2 ^ 60) :
    PpuLoad.pipe (absCore p.toCore) p.render (absFifo p.fifo) = true ↔
      (∀ n, p.cc.toNat + n * (FifoSplit.stepOf p).toNat < 2 ^ 62 → FifoSplit.PipeOk p n) ∧
        FifoSplit.Fal p := by
  have es : PpuLoad.stepn (absCore p.toCore) = (FifoSplit.stepOf p).toNat := by
    rw [FifoSplit.stepOf_toNat]; show (match p.ds with | true => 2 | false => 1) = _
    cases p.ds <;> rfl
  show ((!p.render || Nat.blt (p.fifo.cc.toNat + PpuLoad.stepn (absCore p.toCore)) 18446744073709551616) &&
    (!(p.render && p.ds) || Nat.beq (p.fifo.cc.toNat % 2) (p.cc.toNat % 2) ||
      Nat.ble (PpuLoad.max_target p.cc.toNat) p.fifo.cc.toNat)) = true ↔ _
  have a : (!p.render || Nat.blt (p.fifo.cc.toNat + PpuLoad.stepn (absCore p.toCore)) 18446744073709551616) = true ↔
      (p.render = true → FifoSplit.Fits (FifoSplit.stepOf p) p.fifo) := by
    rw [ds_or, Nat.blt_eq, es]; exact Iff.rfl
  have b : (!(p.render && p.ds) || Nat.beq (p.fifo.cc.toNat % 2) (p.cc.toNat % 2) ||
      Nat.ble (PpuLoad.max_target p.cc.toNat) p.fifo.cc.toNat) = true ↔
      (p.render = true → p.ds = true →
        p.fifo.cc.toNat % 2 = p.cc.toNat % 2 ∨ PpuLoad.max_target p.cc.toNat ≤ p.fifo.cc.toNat) := by
    rw [Bool.or_assoc, ds_or, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq]
    exact ⟨fun h r d => h ⟨r, d⟩, fun h k => h k.1 k.2⟩
  rw [Bool.and_eq_true, a, b]
  have s2 : p.ds = true → (FifoSplit.stepOf p).toNat = 2 := fun d => by
    rw [FifoSplit.stepOf_toNat, d]; rfl
  have al : p.ds = true → ∀ n, p.cc.toNat + n * 2 < 2 ^ 62 →
      (FifoSplit.Aligned (FifoSplit.target p n) 2 p.fifo ↔ (p.cc.toNat + n * 2 - 4 - p.fifo.cc.toNat) % 2 = 0) := by
    intro d n hn
    have t := FifoSplit.target_toNat p n (by rw [s2 d]; omega)
    rw [s2 d] at t
    unfold FifoSplit.Aligned
    rw [t]
    exact Iff.rfl
  have fal : FifoSplit.Fal p ↔ (p.render = true → p.ds = true →
      p.fifo.cc.toNat % 2 = p.cc.toNat % 2 ∨ PpuLoad.max_target p.cc.toNat ≤ p.fifo.cc.toNat) := by
    constructor
    · intro h r d
      refine (grid _ _ hc).mp fun n hn => ?_
      exact (al d n hn).mp (h r d n (by rw [s2 d]; exact hn))
    · intro h r d n hn
      rw [s2 d] at hn
      exact (al d n hn).mpr ((grid _ _ hc).mpr (h r d) n hn)
  rw [← fal]
  constructor
  · rintro ⟨fits, f⟩
    refine ⟨fun n hn r => ⟨fits r, Or.inr (Or.inl ?_)⟩, f⟩
    cases d : p.ds
    · have : FifoSplit.stepOf p = 1 := by unfold FifoSplit.stepOf; rw [d]; rfl
      rw [this]; exact FifoSplit.aligned_single _ _
    · have : FifoSplit.stepOf p = 2 := by unfold FifoSplit.stepOf; rw [d]; rfl
      rw [this]; exact f r d n hn
  · rintro ⟨pk, f⟩
    refine ⟨fun r => (pk 0 ?_ r).1, f⟩
    rw [Nat.zero_mul]; omega

private theorem good_c_iff (p : Ppu) (hc : p.cc.toNat < 2 ^ 60) :
    PpuLoad.good_c (absCore p.toCore) p.render (absFifo p.fifo) = true ↔ GoodPpu.GoodC p := by
  show ((!(PpuPort.ppu_lcd_on (absCore p.toCore)) || PpuLoad.tm (absCore p.toCore)) &&
    (!(PpuPort.ppu_lcd_on (absCore p.toCore)) ||
      Nat.ble (PpuIrqs.ev_at (absCore p.toCore) 2) (p.cc.toNat + 210672)) &&
    PpuLoad.pipe (absCore p.toCore) p.render (absFifo p.fifo) &&
    (!(p.ds && PpuPort.ppu_lcd_on (absCore p.toCore)) || Nat.ble 2 p.cc.toNat)) = true ↔ _
  have a : (!(PpuPort.ppu_lcd_on (absCore p.toCore)) || PpuLoad.tm (absCore p.toCore)) = true ↔
      ((p.lcdc &&& 0x80 == 0) = false → Tm p.toCore) := by rw [lcdOr, tm_iff]
  have b : (!(PpuPort.ppu_lcd_on (absCore p.toCore)) ||
      Nat.ble (PpuIrqs.ev_at (absCore p.toCore) 2) (p.cc.toNat + 210672)) = true ↔ M1Near p.toCore := by
    rw [lcdOr, Nat.ble_eq, LinkLcd.ev_abs]; exact Iff.rfl
  have d : (!(p.ds && PpuPort.ppu_lcd_on (absCore p.toCore)) || Nat.ble 2 p.cc.toNat) = true ↔
      (p.ds = true → (p.lcdc &&& 0x80 == 0) = false → 2 ≤ p.cc.toNat) := by
    rw [orNot, Bool.and_eq_true, lcd_on_abs, Bool.not_eq_true', Nat.ble_eq]
    exact ⟨fun h x y => h ⟨x, y⟩, fun h k => h k.1 k.2⟩
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, a, b, pipe_iff p hc, d]
  constructor
  · rintro ⟨⟨⟨tm, m1⟩, pi, fal⟩, dsc⟩
    exact { tm := tm, m1 := m1, pipe := pi, dsc := dsc, fal := fal }
  · intro h
    exact ⟨⟨⟨h.tm, h.m1⟩, h.pipe, h.fal⟩, h.dsc⟩

/-! ## Caught up -/

private theorem caught_iff (u : Ppu.Unit)
    (nz : u.ppu.ds = true → (u.ppu.lcdc &&& 0x80 == 0) = false → u.ppu.cc.toNat ≠ 0) :
    PpuLoad.caught (absCore u.ppu.toCore) = true ↔ Caught u := by
  show (PpuLoad.refreshed (absCore u.ppu.toCore) && (!(PpuPort.ppu_lcd_on (absCore u.ppu.toCore)) ||
    (Nat.blt u.ppu.cc.toNat u.ppu.ev_next.toNat &&
      RatboyModel.Prelude.intLtb u.ppu.cycles.toInt (Int.ofNat 0) &&
      (Nat.beq u.ppu.now.toNat u.ppu.cc.toNat ||
        (u.ppu.ds && Nat.beq (u.ppu.now.toNat + 1) u.ppu.cc.toNat))))) = true ↔ _
  have S : (u.ppu.lcdc &&& 0x80 == 0) = false →
      ((Nat.blt u.ppu.cc.toNat u.ppu.ev_next.toNat &&
        RatboyModel.Prelude.intLtb u.ppu.cycles.toInt (Int.ofNat 0) &&
        (Nat.beq u.ppu.now.toNat u.ppu.cc.toNat ||
          (u.ppu.ds && Nat.beq (u.ppu.now.toNat + 1) u.ppu.cc.toNat))) = true ↔ Settled u.ppu.toCore) := by
    intro hl
    have a : Nat.blt u.ppu.cc.toNat u.ppu.ev_next.toNat = true ↔ u.ppu.cc < u.ppu.ev_next := by
      rw [Nat.blt_eq, UInt64.lt_iff_toNat_lt]
    have b : RatboyModel.Prelude.intLtb u.ppu.cycles.toInt (Int.ofNat 0) = true ↔ u.ppu.cycles < 0 := by
      rw [Ratboy.intLtb_eq, decide_eq_true_iff, show (Int.ofNat 0) = Int64.toInt 0 from rfl]
      exact Int64.lt_iff_toInt_lt.symm
    have c : Nat.beq u.ppu.now.toNat u.ppu.cc.toNat = true ↔ u.ppu.now = u.ppu.cc := u64_beq _ _
    have d : u.ppu.ds = true →
        (Nat.beq (u.ppu.now.toNat + 1) u.ppu.cc.toNat = true ↔ u.ppu.now + 1 = u.ppu.cc) := by
      intro hd
      have z := nz hd hl
      have h1 := u.ppu.now.toNat_lt
      have h2 := u.ppu.cc.toNat_lt
      have e : (u.ppu.now + 1).toNat = (u.ppu.now.toNat + 1) % 2 ^ 64 := by
        rw [UInt64.toNat_add]; rfl
      rw [Nat.beq_eq, ← UInt64.toNat_inj, e]
      constructor
      · intro h; omega
      · intro h; omega
    have dd : (u.ppu.ds && Nat.beq (u.ppu.now.toNat + 1) u.ppu.cc.toNat) = true ↔
        (u.ppu.ds = true ∧ u.ppu.now + 1 = u.ppu.cc) := by
      rw [Bool.and_eq_true]
      exact ⟨fun h => ⟨h.1, (d h.1).mp h.2⟩, fun h => ⟨h.1, (d h.1).mpr h.2⟩⟩
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, a, b, c, dd]
    constructor
    · rintro ⟨⟨x, y⟩, z⟩
      exact { ahead := x, spent := y, now := z }
    · intro h
      exact ⟨⟨h.ahead, h.spent⟩, h.now⟩
  rw [Bool.and_eq_true, refreshed_iff, lcdOr]
  constructor
  · rintro ⟨r, s⟩
    exact { refreshed := r, settled := fun hl => (S hl).mp (s hl) }
  · intro h
    exact ⟨h.refreshed, fun hl => (S hl).mpr (h.settled hl)⟩

theorem good_ok_iff (u : Ppu.Unit) :
    PpuLoad.good_ok { core := absCore u.ppu.toCore, render := u.ppu.render, fifo := absFifo u.ppu.fifo } = true ↔
      GoodPpu.Good u ∧ GoodLy.G 4 u ∧ Caught u := by
  show (PpuLoad.good_u (absCore u.ppu.toCore) &&
    (Nat.ble 1152921504606846976 u.ppu.cc.toNat ||
      PpuLoad.good_c (absCore u.ppu.toCore) u.ppu.render (absFifo u.ppu.fifo)) &&
    PpuLoad.ly_near (absCore u.ppu.toCore) 4 && PpuLoad.caught (absCore u.ppu.toCore)) = true ↔ _
  have room : Quick.Behind.ROOM = 1152921504606846976 := rfl
  have pw : (2 : Nat) ^ 60 = 1152921504606846976 := rfl
  have c : (Nat.ble 1152921504606846976 u.ppu.cc.toNat ||
        PpuLoad.good_c (absCore u.ppu.toCore) u.ppu.render (absFifo u.ppu.fifo)) = true ↔
      (u.ppu.cc.toNat < Quick.Behind.ROOM → GoodPpu.GoodC u.ppu) := by
    rw [Bool.or_eq_true, Nat.ble_eq, room]
    constructor
    · intro h hc
      rcases h with h | h
      · exact absurd h (Nat.not_le_of_gt hc)
      · exact (good_c_iff u.ppu (pw ▸ hc)).mp h
    · intro h
      cases Nat.lt_or_ge u.ppu.cc.toNat 1152921504606846976 with
      | inl hc => exact Or.inr ((good_c_iff u.ppu (pw ▸ hc)).mpr (h hc))
      | inr hc => exact Or.inl hc
  have nz : (u.ppu.cc.toNat < Quick.Behind.ROOM → GoodPpu.GoodC u.ppu) →
      u.ppu.ds = true → (u.ppu.lcdc &&& 0x80 == 0) = false → u.ppu.cc.toNat ≠ 0 := by
    intro h d l z
    have k := (h (by rw [z, room]; decide)).dsc d l
    rw [z] at k
    exact absurd k (by decide)
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, good_u_iff, c, ly_near_iff]
  unfold GoodPpu.Good
  constructor
  · rintro ⟨⟨⟨gu, gc⟩, ly⟩, ca⟩
    exact ⟨⟨gu, gc⟩, ly, (caught_iff u (nz gc)).mp ca⟩
  · rintro ⟨⟨gu, gc⟩, ly, ca⟩
    exact ⟨⟨⟨gu, gc⟩, ly⟩, (caught_iff u (nz gc)).mpr ca⟩

end Ratboy.Load

#print axioms Ratboy.Load.good_ok_iff
