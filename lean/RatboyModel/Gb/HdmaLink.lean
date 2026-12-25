/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Gb.Clock
import RatboyModel.Gb.DmaLink
import RatboyModel.Timer.Link
import RatboyModel.Spec.GbHdma
/-! The model's HDMA, OAM DMA position and speed switch are the specification. `crates/gb` proves
the helpers of `hdma.rt`, `dma.rt`, `speed.rt` and `clock.rt` that touch only the console's own
state equal to `specs/GbHdma.antt` (exported to `RatboyModel.Spec.GbHdma`); the theorems here prove
the same of the model. What the PPU answers is an argument on both sides, so these hold for every
PPU. `absHdma` is the Lean twin of `specs/GbHdmaAbs.antt`. -/

namespace Ratboy.Gb.Hdma

open Ratboy.Gb RatboyModel.Spec

variable {P A : Type} [DmaPpu P] [ClockApu A]

def absReq : Request → GbHdma.GbReq
  | .None => .RqNone | .Hblank => .RqHblank | .General => .RqGeneral

def absHdma (h : Ratboy.Gb.Hdma) : GbHdma.GbHdmaCore :=
  { src := h.src.toNat, dst := h.dst.toNat, ff55 := h.ff55.toNat, request := absReq h.request,
    copying := h.copying, bytes_left := h.bytes_left.toNat, after_len := h.after_len.toNat,
    tail := h.tail, resume := h.resume, fetched := h.fetched.toNat, was_halted := h.was_halted,
    halt_state := h.halt_state.toNat, halt_snapshot := h.halt_snapshot.toNat, short := h.short,
    no_irq := h.no_irq, halt_opcode := h.halt_opcode.toNat, prefetched := h.prefetched,
    off_active := h.off_active }

theorem waits (r : Request) : GbHdma.waits_hblank (absReq r) = (r == .Hblank) := by
  cases r <;> rfl

theorem beq8_nat (a b : UInt8) : Nat.beq a.toNat b.toNat = (a == b) := by
  by_cases h : a = b
  · subst h; rw [Nat.beq_refl]; exact (decide_eq_true rfl).symm
  · have n : a.toNat ≠ b.toNat := fun c => h (UInt8.toNat_inj.mp c)
    have l : Nat.beq a.toNat b.toNat = false := by
      cases e : Nat.beq a.toNat b.toNat
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true e) n
    rw [l, beq_false_of_ne h]

/-! ## $FF51-$FF54 -/

theorem address_eq (g : Gb P A) (addr : UInt16) (v : UInt8)
    (h : addr = 0xFF51 ∨ addr = 0xFF52 ∨ addr = 0xFF53 ∨ addr = 0xFF54) :
    absHdma (write g addr v).hdma = GbHdma.address (absHdma g.hdma) addr.toNat v.toNat := by
  have hi : ∀ w : UInt8, (w.toUInt16 <<< 8).toNat = w.toNat * 256 := by
    intro w
    have := w.toNat_lt
    simp [UInt16.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  rcases h with h | h | h | h <;> subst h
  · show absHdma { g.hdma with src := (v.toUInt16 <<< 8) ||| (g.hdma.src &&& 0x00FF) }
      = { absHdma g.hdma with src := Nat.lor (v.toNat * 256) (Nat.land g.hdma.src.toNat 255) }
    simp only [absHdma, UInt16.toNat_or, UInt16.toNat_and, hi]; rfl
  · show absHdma { g.hdma with src := (g.hdma.src &&& 0xFF00) ||| (v &&& 0xF0).toUInt16 }
      = { absHdma g.hdma with src := Nat.lor (Nat.land g.hdma.src.toNat 65280) (Nat.land v.toNat 240) }
    simp only [absHdma, UInt16.toNat_or, UInt16.toNat_and, UInt8.toNat_toUInt16, UInt8.toNat_and]; rfl
  · show absHdma { g.hdma with dst := (v.toUInt16 <<< 8) ||| (g.hdma.dst &&& 0x00FF) }
      = { absHdma g.hdma with dst := Nat.lor (v.toNat * 256) (Nat.land g.hdma.dst.toNat 255) }
    simp only [absHdma, UInt16.toNat_or, UInt16.toNat_and, hi]; rfl
  · show absHdma { g.hdma with dst := (g.hdma.dst &&& 0xFF00) ||| (v &&& 0xF0).toUInt16 }
      = { absHdma g.hdma with dst := Nat.lor (Nat.land g.hdma.dst.toNat 65280) (Nat.land v.toNat 240) }
    simp only [absHdma, UInt16.toNat_or, UInt16.toNat_and, UInt8.toNat_toUInt16, UInt8.toNat_and]; rfl

/-! ## Requests, HALT and the speed switch -/

theorem flagged_eq (g : Gb P A) (r : (take_request g).2 = true) :
    absHdma (poll g).hdma = GbHdma.flagged (absHdma g.hdma) (held g) := by
  have h : held (take_request g).1 = held g := rfl
  have k : (take_request g).1.hdma = g.hdma := rfl
  unfold poll GbHdma.flagged
  dsimp only
  rw [r, h, k]
  cases held g <;> cases e : g.hdma.was_halted <;> simp [absHdma, absReq, e, k]

theorem enter_halt_eq (g : Gb P A) :
    absHdma (halt_entry g).hdma = GbHdma.enter_halt (absHdma g.hdma) := by
  unfold halt_entry GbHdma.enter_halt absHdma
  simp only [waits]
  cases g.hdma.request <;> rfl

/-- The HALT wake-up's update, as `Hdma::leave_halt`. -/
theorem leave_halt_eq (g : Gb P A) :
    let ask := DmaPpu.hdma_enabled g.ppu && g.hdma.halt_state == 0
    let period := ask && (hdma_period g).2
    absHdma (halt_exit g).hdma = GbHdma.leave_halt (absHdma g.hdma) period := by
  intro ask period
  have k : (if ask = true then (hdma_period g).1 else g).hdma = g.hdma := by
    split <;> rfl
  have b : Nat.beq (absHdma g.hdma).halt_state 2 = (g.hdma.halt_state == 2) :=
    beq8_nat g.hdma.halt_state 2
  have r : GbHdma.leave_halt (absHdma g.hdma) period
      = (match period || (g.hdma.halt_state == 2) with
        | true => { absHdma g.hdma with
                    request := .RqHblank, short := g.hdma.halt_state == 2, halt_state := 0 }
        | false => { absHdma g.hdma with halt_state := 0 }) := by
    simp only [GbHdma.leave_halt, b]
    rfl
  rw [r]
  unfold halt_exit
  dsimp only
  change absHdma { (if (period || (if ask = true then (hdma_period g).1 else g).hdma.halt_state == 2) = true
      then ({ (if ask = true then (hdma_period g).1 else g) with
        hdma := { (if ask = true then (hdma_period g).1 else g).hdma with
          request := .Hblank,
          short := (if ask = true then (hdma_period g).1 else g).hdma.halt_state == 2 } } : Gb P A)
      else (if ask = true then (hdma_period g).1 else g)).hdma with halt_state := 0 } = _
  generalize (if ask = true then (hdma_period g).1 else g) = y at k ⊢
  rw [k]
  cases h : (period || g.hdma.halt_state == 2)
  · simp only [Bool.false_eq_true, if_false, k]; rfl
  · simp only [if_true]; rfl

theorem checked_eq (g : Gb P A) :
    let high := g.hdma.request != .Hblank && (enabled_in_period g).2
    absHdma (halt_check g).hdma = GbHdma.checked (absHdma g.hdma) high := by
  intro high
  have k : (enabled_in_period g).1.hdma = g.hdma := by
    unfold enabled_in_period hdma_period
    split <;> rfl
  unfold halt_check GbHdma.checked
  cases r : g.hdma.request
  case Hblank => simp [absHdma, absReq, r, GbHdma.waits_hblank]
  all_goals
    simp only [high, r]
    have n : (Request.None == Request.Hblank) = false := rfl
    have m : (Request.General == Request.Hblank) = false := rfl
    simp only [n, m, Bool.false_eq_true, if_false, bne, Bool.not_false, Bool.true_and]
    generalize enabled_in_period g = q at k ⊢
    obtain ⟨y, hi⟩ := q
    dsimp only at k ⊢
    cases hi <;> simp [absHdma, k, r, absReq, GbHdma.waits_hblank]

theorem stopped_by_eq (g : Gb P A) (v : UInt8) :
    absHdma (write5_stop g v).hdma = GbHdma.stopped_by (absHdma g.hdma) v.toNat := by
  have c : Nat.beq (Nat.land v.toNat 128) 0 = (v &&& 0x80 == 0) := by
    rw [← beq8_nat]; rfl
  unfold write5_stop GbHdma.stopped_by
  cases h : (v &&& 0x80 == 0)
  · rw [h] at c
    change _ = (match Nat.beq (Nat.land v.toNat 128) 0 with | true => _ | false => absHdma g.hdma)
    rw [c]; rfl
  · rw [h] at c
    change _ = (match Nat.beq (Nat.land v.toNat 128) 0 with
      | true => { absHdma g.hdma with ff55 := Nat.lor (absHdma g.hdma).ff55 128, off_active := false }
      | false => _)
    rw [c]
    simp only [if_true]
    split <;> rfl

/-! ## A service -/

theorem source_taken_eq (g : Gb P A) (h : 0 < g.hdma.bytes_left.toNat) :
    let h' : Ratboy.Gb.Hdma := { g.hdma with src := g.hdma.src + 1, bytes_left := g.hdma.bytes_left - 1 }
    absHdma h' = GbHdma.source_taken (absHdma g.hdma) := by
  intro h'
  have sub : (g.hdma.bytes_left - 1).toNat = g.hdma.bytes_left.toNat - 1 := by
    rw [UInt16.toNat_sub_of_le]
    · rfl
    · rw [UInt16.le_iff_toNat_le]; exact h
  simp only [h', absHdma, GbHdma.source_taken, sub, UInt16.toNat_add]
  rfl

theorem dest_eq (h : Ratboy.Gb.Hdma) :
    (0x8000 ||| (h.dst &&& 0x1FFF) : UInt16).toNat = GbHdma.dest_address (absHdma h) ∧
      absHdma { h with dst := h.dst + 1 } = GbHdma.dest_taken (absHdma h) := by
  constructor
  · simp only [GbHdma.dest_address, absHdma, UInt16.toNat_or, UInt16.toNat_and]; rfl
  · simp only [absHdma, GbHdma.dest_taken, UInt16.toNat_add]
    rfl

theorem blocks_after_eq (a : UInt16) :
    ((a / 16).toUInt8 - 1).toNat = (a.toNat / 16 % 256 + 255) % 256 := by
  simp [UInt8.toNat_sub, UInt16.toNat_div]
  omega

theorem final_ff55_eq (g : Gb P A) :
    (finish_ff55 g).toNat = (GbHdma.final_ff55 (absHdma g.hdma) (held g)).ff55 := by
  unfold finish_ff55 GbHdma.final_ff55
  cases held g
  · simp only [Bool.false_eq_true, if_false, absHdma, GbHdma.blocks_after, UInt8.toNat_or,
      UInt8.toNat_and, blocks_after_eq]
    rfl
  · simp only [if_true, absHdma, UInt8.toNat_or]; rfl

/-- `begin_service`: the length of a service, what is left after it, and FF55. -/
theorem begun_eq (g : Gb P A) (op : UInt8) :
    absHdma (start g op).hdma
      = GbHdma.begun (absHdma g.hdma) op.toNat (DmaPpu.lcd_on g.ppu) := by
  have small : (g.hdma.ff55 &&& 0x7F).toNat ≤ 127 := by
    rw [UInt8.toNat_and]; exact Nat.and_le_right
  have total : GbHdma.blocks_total (absHdma g.hdma) = ((g.hdma.ff55 &&& 0x7F).toNat + 1) * 16 := by
    show (Nat.land g.hdma.ff55.toNat 127 + 1) * 16 = _
    rw [UInt8.toNat_and]; rfl
  have asked : GbHdma.asked (absHdma g.hdma)
      = if g.hdma.request == .Hblank then 16 else ((g.hdma.ff55 &&& 0x7F).toNat + 1) * 16 := by
    have h : GbHdma.asked (absHdma g.hdma)
        = (match GbHdma.waits_hblank (absReq g.hdma.request) with
          | true => 16 | false => GbHdma.blocks_total (absHdma g.hdma)) := rfl
    rw [h, waits, total]
    cases g.hdma.request == .Hblank <;> rfl
  have le : GbHdma.asked (absHdma g.hdma) ≤ 2048 := by
    rw [asked]; split <;> omega
  have dst : g.hdma.dst.toNat < 65536 := g.hdma.dst.toNat_lt
  have cut : GbHdma.cut (absHdma g.hdma)
      = decide (g.hdma.dst.toNat + GbHdma.asked (absHdma g.hdma) ≥ 65536) := by
    have h : GbHdma.cut (absHdma g.hdma)
        = Nat.ble 65536 (g.hdma.dst.toNat + GbHdma.asked (absHdma g.hdma)) := rfl
    rw [h]
    by_cases c : 65536 ≤ g.hdma.dst.toNat + GbHdma.asked (absHdma g.hdma)
    · rw [Nat.ble_eq_true_of_le c]; exact (decide_eq_true c).symm
    · have f : Nat.ble 65536 (g.hdma.dst.toNat + GbHdma.asked (absHdma g.hdma)) = false := by
        cases e : Nat.ble 65536 (g.hdma.dst.toNat + GbHdma.asked (absHdma g.hdma))
        · rfl
        · exact absurd (Nat.le_of_ble_eq_true e) c
      rw [f]; exact (decide_eq_false c).symm
  have len : (lengths g.hdma).1 = GbHdma.length_now (absHdma g.hdma) := by
    have h : GbHdma.length_now (absHdma g.hdma)
        = (match GbHdma.cut (absHdma g.hdma) with
          | true => 65536 - g.hdma.dst.toNat | false => GbHdma.asked (absHdma g.hdma)) := rfl
    rw [h, cut, asked]
    unfold lengths
    dsimp only
    cases decide (g.hdma.dst.toNat + (if (g.hdma.request == .Hblank) = true then 16
        else ((g.hdma.ff55 &&& 0x7F).toNat + 1) * 16) ≥ 65536) <;> rfl
  have len_le : GbHdma.length_now (absHdma g.hdma) ≤ 2048 := by
    have h : GbHdma.length_now (absHdma g.hdma)
        = (match GbHdma.cut (absHdma g.hdma) with
          | true => 65536 - g.hdma.dst.toNat | false => GbHdma.asked (absHdma g.hdma)) := rfl
    rw [h, cut]
    by_cases c : g.hdma.dst.toNat + GbHdma.asked (absHdma g.hdma) ≥ 65536
    · rw [decide_eq_true c]; show 65536 - g.hdma.dst.toNat ≤ 2048; omega
    · rw [decide_eq_false c]; exact le
  have after : (lengths g.hdma).2.1
      = GbHdma.blocks_total (absHdma g.hdma) - GbHdma.length_now (absHdma g.hdma) := by
    rw [total, ← len]; rfl
  have ff : (lengths g.hdma).2.2.toNat
      = (match GbHdma.cut (absHdma g.hdma) with
        | true => Nat.lor g.hdma.ff55.toNat 128 | false => g.hdma.ff55.toNat) := by
    rw [cut, asked]
    unfold lengths
    dsimp only
    cases decide (g.hdma.dst.toNat + (if (g.hdma.request == .Hblank) = true then 16
        else ((g.hdma.ff55 &&& 0x7F).toNat + 1) * 16) ≥ 65536)
    · rfl
    · show (g.hdma.ff55 ||| 128).toNat = _
      rw [UInt8.toNat_or]; rfl
  have n16 : ∀ n : Nat, n ≤ 2048 → (n.toUInt16).toNat = n := by
    intro n h
    show (UInt16.ofNat n).toNat = n
    rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have spec : GbHdma.begun (absHdma g.hdma) op.toNat (DmaPpu.lcd_on g.ppu)
      = { absHdma g.hdma with
          ff55 := (match GbHdma.cut (absHdma g.hdma) with
            | true => Nat.lor g.hdma.ff55.toNat 128 | false => g.hdma.ff55.toNat),
          bytes_left := GbHdma.length_now (absHdma g.hdma),
          after_len := (match (!DmaPpu.lcd_on g.ppu && !g.hdma.off_active) with
            | true => 0
            | false => GbHdma.blocks_total (absHdma g.hdma) - GbHdma.length_now (absHdma g.hdma)),
          fetched := op.toNat, copying := true } := rfl
  have after' : (lengths g.hdma).2.1
      = GbHdma.blocks_total (absHdma g.hdma) - (lengths g.hdma).1 := by rw [len]; exact after
  rw [spec, ← ff, ← len, ← after']
  have after_le : (if (!DmaPpu.lcd_on g.ppu && !g.hdma.off_active) = true then 0
      else (lengths g.hdma).2.1) ≤ 2048 := by
    split
    · omega
    · rw [after, total]; omega
  have la : ((lengths g.hdma).1.toUInt16).toNat = (lengths g.hdma).1 := by
    apply n16; rw [len]; exact len_le
  have aa := n16 _ after_le
  have pick : (match (!DmaPpu.lcd_on g.ppu && !g.hdma.off_active) with
      | true => 0 | false => (lengths g.hdma).2.1)
      = (if (!DmaPpu.lcd_on g.ppu && !g.hdma.off_active) = true then 0
          else (lengths g.hdma).2.1) := by
    cases (!DmaPpu.lcd_on g.ppu && !g.hdma.off_active) <;> rfl
  rw [pick, ← aa, ← la]
  rfl

/-- `read_source` of VRAM's range. -/
theorem open_source_eq (g : Gb P A) (src : UInt16) (h : GbHdma.open_source src.toNat = true) :
    read_source g src = 0xFF := by
  have c : (src &&& 0xE000 == 0x8000) = true := by
    have e : (src &&& 0xE000).toNat = 32768 := by
      rw [UInt16.toNat_and]
      exact Nat.eq_of_beq_eq_true h
    have : src &&& 0xE000 = 0x8000 := UInt16.toNat_inj.mp e
    rw [this]; rfl
  unfold read_source
  rw [if_pos c]

theorem ended_eq (h : Ratboy.Gb.Hdma) :
    absHdma { h with copying := false, tail := false, short := false, request := .None }
      = GbHdma.ended (absHdma h) := rfl

/-! ## OAM DMA position -/

theorem advanced_dma_eq (g : Gb P A) :
    Dma.absDma (Dma.advance g).dma = GbHdma.advanced_dma (Dma.absDma g.dma) := by
  have s : GbHdma.starts_now (Dma.absDma g.dma) = (g.dma.pos + 1 == g.dma.start_pos) := by
    rw [← beq8_nat]
    unfold GbHdma.starts_now Dma.absDma
    simp [UInt8.toNat_add]
  simp only [Dma.advance, GbHdma.advanced_dma, s]
  cases g.dma.pos + 1 == g.dma.start_pos
  · simp [Dma.absDma, UInt8.toNat_add]
  · simp [Dma.absDma]

theorem ended_dma_eq (g : Gb P A) :
    Dma.absDma (Dma.finish_dma g).dma = GbHdma.ended_dma (Dma.absDma g.dma) := by
  have s : Nat.beq (Dma.absDma g.dma).start_pos 0 = (g.dma.start_pos == 0) :=
    beq8_nat g.dma.start_pos 0
  simp only [Dma.finish_dma, GbHdma.ended_dma, s]
  cases g.dma.start_pos == 0
  · rfl
  · simp [Dma.absDma, Dma.absSrc]

end Ratboy.Gb.Hdma
