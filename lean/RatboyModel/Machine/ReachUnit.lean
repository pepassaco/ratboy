/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.ReachCc
import RatboyModel.Machine.ReachClock
import RatboyModel.Ppu.Port
/-! `CcLaws` for the concrete PPU, the boot's bound, and so `cc ≤ 2·ticks + 2^18` for every
console with it. -/

namespace Ratboy.Machine.Reach

open Ratboy.Gb Ratboy.Ppu Ratboy.Machine.Link

private theorem flush_cc (p : Core) (v : Video) : (Ppu.flush p v).1.cc = p.cc := by
  have go : ∀ (n i : Nat) (q : Core) (w : Video), (Ppu.flush_go n i q w).1.cc = q.cc := by
    intro n
    induction n with
    | zero => intro i q w; rfl
    | succ n ih =>
      intro i q w
      unfold Ppu.flush_go
      split
      · rw [ih]
      · rfl
  show (Ppu.flush_go 256 0 p v).1.cc = p.cc
  exact go _ _ _ _

theorem p_write (p : Ppu) (a : UInt16) (v : UInt8) : (Ppu.write p a v).cc = p.cc := by
  have k : (Ppu.refresh_ev_next (Lcd.cpu_write p.toCore a v)).cc = p.cc := by
    rw [refresh_ev_next_cc, Lcd.cpu_write_cc]
  unfold Ppu.write
  dsimp only
  split <;> exact k

theorem p_sync (p : Ppu) (n : UInt8) (v : Video) : (Ppu.sync_ahead p n v).1.cc = p.cc := by
  show (Ppu.flush (Ppu.refresh_ev_next (Lcd.update p.toCore (p.cc + n.toUInt64))) v).1.cc = p.cc
  rw [flush_cc, refresh_ev_next_cc, Lcd.update_cc]

theorem p_set_oam_dma (p : Ppu) (on : Bool) : (Ppu.set_oam_dma p on).cc = p.cc := by
  unfold Ppu.set_oam_dma
  dsimp only
  split
  · rfl
  · rw [refresh_ev_next_cc]
    split <;> simp

theorem p_double (p : Ppu) (on : Bool) : (Ppu.set_double_speed p on).cc = p.cc := by
  unfold Ppu.set_double_speed
  split
  · rfl
  · dsimp only
    rw [refresh_ev_next_cc, Lcd.speed_change_cc]

theorem p_load_go (bg obj : ByteArray) (n i : Nat) (p : Ppu) :
    (Ppu.load_palettes_go bg obj n i p).cc = p.cc := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Ppu.load_palettes_go
    dsimp only
    rw [ih]
    repeat' split
    all_goals rfl

private theorem refreshed (q : Ppu) (p : Core) (h : q.cc = p.cc) :
    (Palette.refresh_palettes q.toCore).cc = p.cc := by
  rw [Palette.refresh_palettes_cc]; exact h

theorem p_load_palettes (p : Ppu) (bg obj : ByteArray) : (Ppu.load_palettes p bg obj).cc = p.cc := by
  unfold Ppu.load_palettes
  have k := p_load_go bg obj 64 0 p
  generalize Ppu.load_palettes_go bg obj 64 0 p = q at k ⊢
  exact refreshed q p.toCore k

theorem p_set_compat (p : Ppu) (on : Bool) : (Ppu.set_compat p on).cc = p.cc := by
  unfold Ppu.set_compat
  have k := Palette.copy_cgb_palettes_to_dmg_cc p.toCore
  generalize Palette.copy_cgb_palettes_to_dmg p.toCore = q at k ⊢
  split
  · exact k
  · rfl

theorem p_load_extra (p : Ppu) (b : ByteArray) : (Ppu.load_extra_oam p b).cc = p.cc := by
  unfold Ppu.load_extra_oam
  have go : ∀ (n i : Nat) (q : Ppu), (Ppu.load_extra_oam_go b n i q).cc = q.cc := by
    intro n
    induction n with
    | zero => intro i q; rfl
    | succ n ih =>
      intro i q
      unfold Ppu.load_extra_oam_go
      split
      · exact ih _ _
      · rfl
  exact go _ _ _

/-- A dot moves the clock by one, or two at double speed, and keeps the speed. -/
theorem p_dot (p : Ppu) (v : Video) : (Ppu.dot p v).1.cc = p.cc + (if p.ds then 2 else 1) ∧
    (Ppu.dot p v).1.ds = p.ds := by
  have k := dot_core_cc p.toCore v
  have e : (Ppu.dot p v).1.toCore = (Ppu.dot_core p.toCore v).1 := Ppu.dot_toCore p v
  exact ⟨by rw [show (Ppu.dot p v).1.cc = (Ppu.dot p v).1.toCore.cc from rfl, e, k.1],
    by rw [show (Ppu.dot p v).1.ds = (Ppu.dot p v).1.toCore.ds from rfl, e, k.2.2]⟩

theorem p_dots (n : Nat) (p : Ppu) (v : Video) (h : p.ds = false) :
    (Ppu.Unit.dots n p v).cc = p.cc + n.toUInt64 ∧ (Ppu.Unit.dots n p v).ds = false := by
  induction n generalizing p v with
  | zero => exact ⟨by simp [Ppu.Unit.dots], h⟩
  | succ n ih =>
    have d := p_dot p v
    rw [h] at d
    have r := ih (Ppu.dot p v).1 (Ppu.dot p v).2 (d.2)
    refine ⟨?_, r.2⟩
    show (Ppu.Unit.dots n (Ppu.dot p v).1 (Ppu.dot p v).2).cc = _
    rw [r.1, d.1]
    have a : (n + 1).toUInt64 = 1 + n.toUInt64 := by
      show UInt64.ofNat (n + 1) = 1 + UInt64.ofNat n
      rw [UInt64.ofNat_add, UInt64.add_comm]; rfl
    rw [a, ← UInt64.add_assoc]
    rfl

/-- **`CcLaws` for the concrete PPU.** -/
theorem unit_cc : CcLaws Ppu.Unit where
  dot u := by
    have k := (p_dot u.ppu u.video).1
    refine ⟨if u.ppu.ds then 2 else 1, by split <;> omega, ?_⟩
    show (Ppu.dot u.ppu u.video).1.cc = u.ppu.cc + _
    rw [k]
    split <;> rfl
  set_halted _ _ := rfl
  set_stopped _ _ := rfl
  set_hdma_in_progress _ _ := rfl
  irq_lines _ := rfl
  take_hdma _ := rfl
  dma_write u i v := by
    show (Ppu.dma_write u.ppu i v).cc = u.ppu.cc
    unfold Ppu.dma_write; split <;> rfl
  set_oam _ _ := rfl
  set_vram _ _ := rfl
  load_extra_oam u b := p_load_extra u.ppu b
  load_palettes u a b := p_load_palettes u.ppu a b
  set_compat u b := p_set_compat u.ppu b
  read u a := by
    show (Ppu.refresh_ev_next (Lcd.cpu_read u.ppu.toCore a).1).cc = u.ppu.cc
    rw [refresh_ev_next_cc, Lcd.cpu_read_cc]
  write u a v := p_write u.ppu a v
  oam_read_blocked u := by
    show (Ppu.refresh_ev_next (Lcd.oam_readable u.ppu.toCore u.ppu.cc).1).cc = u.ppu.cc
    rw [refresh_ev_next_cc, Lcd.oam_readable_cc]
  oam_write_blocked u := by
    show (Ppu.refresh_ev_next (Lcd.oam_writable u.ppu.toCore u.ppu.cc).1).cc = u.ppu.cc
    rw [refresh_ev_next_cc, Lcd.oam_writable_cc]
  sync_ahead u n := p_sync u.ppu n u.video
  hdma_period u := by
    show (Ppu.refresh_ev_next (Lcd.is_hdma_period u.ppu.toCore u.ppu.cc).1).cc = u.ppu.cc
    rw [refresh_ev_next_cc, Lcd.is_hdma_period_cc]
  enable_hdma u := by
    show (Ppu.refresh_ev_next (Lcd.enable_hdma u.ppu.toCore)).cc = u.ppu.cc
    rw [refresh_ev_next_cc, Lcd.enable_hdma_cc]
  disable_hdma u := by
    show (Ppu.refresh_ev_next (Lcd.set_ev u.ppu.toCore EV_HDMA DISABLED)).cc = u.ppu.cc
    rw [refresh_ev_next_cc, Lcd.set_ev_cc]
  set_oam_dma u b := p_set_oam_dma u.ppu b
  set_double_speed u b := p_double u.ppu b
  oam_bug u a k := by
    show (Ppu.refresh_ev_next (OamBug.trigger u.ppu.toCore a k)).cc = u.ppu.cc
    rw [refresh_ev_next_cc, OamBug.trigger_cc]
  paint _ _ := rfl

end Ratboy.Machine.Reach
