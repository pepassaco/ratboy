/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.Ppu
import RatboyModel.Ppu.AbsCore
import RatboyModel.Ppu.AbsVideo
import RatboyModel.Ppu.LinkCore
import RatboyModel.Ppu.LinkPalette
import RatboyModel.Spec.PpuPort
/-! The PPU model's local port methods are the specification. `crates/ppu/src/lib.rt` is proved
equal to `crates/ppu/specs/PpuPort.antt` (exported to `RatboyModel.Spec.PpuPort`); the theorems
here prove the model equal to the same. `absCore` (AbsCore.lean) is the Lean twin of `specs/PpuAbs.antt`.

The methods that run the timing core (catch-up) are not covered. -/

namespace Ratboy.Ppu.PortLink

open RatboyModel RatboyModel.Prelude RatboyModel.Spec
open Ratboy.Ppu

/-- The port's fields are functions of the core alone: the pipeline and the render switch are
kept, which the Rattle contracts state as `record (ppu old) { core = .. }`. -/
abbrev port (p : Ppu.Ppu) : PpuState.PpuCore := absCore p.toCore

theorem is_cgb_abs (p : Ppu) : Ppu.is_cgb p = (port p).cgb := rfl
theorem cc_abs (p : Ppu) : p.cc.toNat = (port p).cc := rfl
theorem irq_cc_abs (p : Ppu) : (Ppu.irq_cc p).toNat = (port p).irq_time := rfl
theorem vblank_started_abs (p : Ppu) : Ppu.vblank_started p = (port p).vblank_edge := rfl
theorem hblank_started_abs (p : Ppu) :
    Ppu.hblank_started p = PpuPort.ppu_hblank_started (port p) := rfl

theorem irq_lines_abs (p : Ppu) :
    (Ppu.irq_lines p).2.toNat = (port p).irq ∧
    port (Ppu.irq_lines p).1 = PpuPort.ppu_irq_lines (port p) := ⟨rfl, rfl⟩

theorem take_hdma_request_abs (p : Ppu) :
    (Ppu.take_hdma_request p).2 = (port p).hdma_request ∧
    port (Ppu.take_hdma_request p).1 = PpuPort.ppu_take_hdma (port p) := ⟨rfl, rfl⟩

theorem set_halted_abs (p : Ppu) (on : Bool) :
    port (Ppu.set_halted p on) = PpuPort.ppu_set_halted (port p) on := rfl
theorem set_stopped_eq (p : Ppu) (on : Bool) : Ppu.set_stopped p on = p := rfl
theorem set_hdma_in_progress_eq (p : Ppu) (on : Bool) : Ppu.set_hdma_in_progress p on = p := rfl

theorem lcd_on_abs (p : Ppu) : Ppu.lcd_on p = PpuPort.ppu_lcd_on (port p) := by
  show (!(p.lcdc &&& 0x80 == 0)) = !(Nat.beq (Nat.land p.lcdc.toNat 128) 0)
  have h : (p.lcdc &&& 0x80).toNat = Nat.land p.lcdc.toNat 128 := by
    rw [UInt8.toNat_and]; rfl
  have e : (p.lcdc &&& 0x80 == 0) = Nat.beq (Nat.land p.lcdc.toNat 128) 0 := by
    rw [Bool.eq_iff_iff, Nat.beq_eq, beq_iff_eq, ← h, ← UInt8.toNat_inj]; rfl
  rw [e]

private theorem opt_getD (l : List UInt64) (i : Nat) :
    PpuPort.ppu_opt ((l.map UInt64.toNat)[i]?) = (l[i]?.getD DISABLED).toNat := by
  rw [List.getElem?_map]
  cases l[i]? with
  | none => show PpuPort.ppu_disabled = DISABLED.toNat; unfold DISABLED; rfl
  | some v => rfl

theorem hdma_enabled_abs (p : Ppu) : Ppu.hdma_enabled p = PpuPort.ppu_hdma_enabled (port p) := by
  have h : PpuPort.ppu_opt (listGetElem? (p.ev.toList.map UInt64.toNat) 5) = (p.evAt 5).toNat := by
    have e : listGetElem? (p.ev.toList.map UInt64.toNat) 5 = (p.ev.toList.map UInt64.toNat)[5]? := by
      have g : ∀ (l : List Nat) (i : Nat), listGetElem? l i = l[i]? := by
        intro l
        induction l with
        | nil => intro i; rfl
        | cons a l ih => intro i; cases i with
          | zero => rfl
          | succ i => exact ih i
      exact g _ 5
    rw [e, opt_getD]
    simp [Core.evAt, Array.getD_eq_getD_getElem?]
  show (!(p.evAt 5 == DISABLED)) = !(Nat.beq (PpuPort.ppu_opt _) PpuPort.ppu_disabled)
  show _ = !(Nat.beq (PpuPort.ppu_opt (listGetElem? (p.ev.toList.map UInt64.toNat) 5))
    PpuPort.ppu_disabled)
  rw [h]
  have d : PpuPort.ppu_disabled = DISABLED.toNat := by unfold DISABLED; rfl
  have e : (p.evAt 5 == DISABLED) = Nat.beq (p.evAt 5).toNat DISABLED.toNat := by
    rw [Bool.eq_iff_iff, Nat.beq_eq, beq_iff_eq, UInt64.toNat_inj]
  rw [d, e]

private theorem bytes_set (b : ByteArray) (i : Nat) (v : UInt8) :
    bytes (b.set! i v) = (bytes b).set i v.toNat := by
  cases b with
  | mk d => simp [bytes, ByteArray.set!, List.map_set]

theorem dma_write_abs (p : Ppu) (index v : UInt8) :
    port (Ppu.dma_write p index v) = PpuPort.ppu_dma_write (port p) index.toNat v.toNat := by
  unfold Ppu.dma_write PpuPort.ppu_dma_write
  by_cases h : index.toNat < 160
  · have hb : Nat.blt index.toNat 160 = true := by simp [Nat.blt_eq, h]
    rw [if_pos h]
    simp only [hb, port, absCore, bytes_set]
  · have hb : Nat.blt index.toNat 160 = false := by
      rw [← Bool.not_eq_true, Nat.blt_eq]; exact h
    rw [if_neg h]
    simp only [hb]

theorem vram_dma_write_abs (p : Ppu) (offset : UInt16) (v : UInt8) :
    port (Ppu.vram_dma_write p offset v)
      = PpuPort.ppu_vram_write (port p) offset.toNat v.toNat := by
  have off : (offset &&& 0x1FFF).toNat = Nat.land offset.toNat 8191 := by
    rw [UInt16.toNat_and]; rfl
  have len : (bytes p.vram).length = p.vram.size := by
    simp [bytes, ByteArray.size]
  have bank : (p.vram_bank != 0) = !(Nat.beq p.vram_bank.toNat 0) := by
    have e : (p.vram_bank == 0) = Nat.beq p.vram_bank.toNat 0 := by
      rw [Bool.eq_iff_iff, Nat.beq_eq, beq_iff_eq, ← UInt8.toNat_inj]; rfl
    show (!(p.vram_bank == 0)) = _
    rw [e]
  have two : decide (p.vram.size > 0x2000) = Nat.blt 8192 (bytes p.vram).length := by
    rw [len, Bool.eq_iff_iff, decide_eq_true_iff, Nat.blt_eq]
  have idx : (if p.vram_bank != 0 && p.vram.size > 0x2000 then 0x2000 else 0)
        + (offset &&& 0x1FFF).toNat
      = PpuPort.ppu_vram_index (port p) offset.toNat := by
    show _ = (match (!(Nat.beq p.vram_bank.toNat 0)) && Nat.blt 8192 (bytes p.vram).length with
      | true => 8192 + Nat.land offset.toNat 8191
      | false => Nat.land offset.toNat 8191)
    rw [bank, two, off]
    cases (!(Nat.beq p.vram_bank.toNat 0)) && Nat.blt 8192 (bytes p.vram).length with
    | true => simp
    | false => simp
  show port _ = { port p with
    vram := (bytes p.vram).set (PpuPort.ppu_vram_index (port p) offset.toNat) v.toNat }
  rw [← idx]
  unfold Ppu.vram_dma_write
  simp only [port, absCore, bytes_set]

/-! ## Updates of one field -/

private theorem ac_ev_next (p : Core) (x : UInt64) :
    absCore { p with ev_next := x } = { absCore p with ev_next := x.toNat } := rfl
private theorem ac_ev (p : Core) (a : Array UInt64) :
    absCore { p with ev := a } = { absCore p with ev := a.toList.map UInt64.toNat } := rfl
private theorem ac_dmg (p : Core) (a : Array UInt16) :
    absCore { p with dmg_colors := a }
      = { absCore p with dmg_colors := a.toList.map UInt16.toNat } := rfl
private theorem ac_extra (p : Core) (a : ByteArray) :
    absCore { p with extra_oam := a } = { absCore p with extra_oam := bytes a } := rfl
private theorem ac_pend (p : Core) (a : Array UInt64) :
    absCore { p with pend_px := a } = { absCore p with pend_px := a.toList.map UInt64.toNat } := rfl

/-! ## The event cache -/

private theorem u64_lt (a b : UInt64) : Nat.blt a.toNat b.toNat = decide (a < b) := by
  rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_iff, UInt64.lt_iff_toNat_lt]

set_option maxHeartbeats 1000000

private theorem refresh_go (p : Core) : ∀ (n i : Nat) (m : UInt64),
    m.toNat = PpuPort.ev_min_upto i (absCore p) →
    (Ppu.refresh_ev_next_go p n i m).toNat = PpuPort.ev_min_upto (i + n) (absCore p)
  | 0, i, m, h => h
  | n + 1, i, m, h => by
    have e := refresh_go p n (i + 1) (if p.evAt i < m then p.evAt i else m) (by
      show _ = (match Nat.blt (PpuIrqs.ev_at (absCore p) i) (PpuPort.ev_min_upto i (absCore p)) with
        | true => PpuIrqs.ev_at (absCore p) i
        | false => PpuPort.ev_min_upto i (absCore p))
      rw [← LinkCore.evAt_link, ← h, u64_lt]
      by_cases c : p.evAt i < m
      · simp [c]
      · simp [c])
    rw [show i + (n + 1) = (i + 1) + n by omega]
    exact e

theorem refresh_ev_next_link (p : Core) :
    absCore (Ppu.refresh_ev_next p) = PpuPort.refresh_ev_next (absCore p) := by
  have h := refresh_go p 8 0 p.ev_ly rfl
  unfold Ppu.refresh_ev_next
  rw [ac_ev_next]
  show { absCore p with ev_next := (Ppu.refresh_ev_next_go p 8 0 p.ev_ly).toNat } = _
  rw [h]
  rfl

theorem disable_hdma_link (p : Ppu) :
    absCore (Ppu.disable_hdma p).toCore = PpuPort.disable_hdma (absCore p.toCore) := by
  show absCore (Ppu.refresh_ev_next (Lcd.set_ev p.toCore EV_HDMA DISABLED)) = _
  rw [refresh_ev_next_link]
  have d : DISABLED.toNat = PpuPort.ppu_disabled := by unfold DISABLED; rfl
  have e : absCore (Lcd.set_ev p.toCore EV_HDMA DISABLED)
      = { absCore p.toCore with ev := (absCore p.toCore).ev.set 5 PpuPort.ppu_disabled } := by
    unfold Lcd.set_ev
    rw [ac_ev, LinkPalette.map_set!, d]
    rfl
  rw [e]
  rfl

/-! ## DMG compatibility -/

private theorem word_link (b : ByteArray) (i : Nat) :
    ((b.get! (2 * i)).toUInt16 ||| ((b.get! (2 * i + 1)).toUInt16 <<< 8)).toNat
      = PpuPalette.word_at (bytes b) i := by
  have lo : PpuPalette.at (bytes b) (2 * i) = (b.get! (2 * i)).toNat := LinkPalette.at_bytes b _
  have hi : PpuPalette.at (bytes b) (2 * i + 1) = (b.get! (2 * i + 1)).toNat :=
    LinkPalette.at_bytes b _
  show _ = Nat.lor (PpuPalette.at (bytes b) (2 * i))
    (PpuPalette.at (bytes b) (2 * i + 1) * 256 % 65536)
  rw [lo, hi, UInt16.toNat_or, UInt16.toNat_shiftLeft, Nat.shiftLeft_eq]
  simp only [UInt8.toNat_toUInt16]
  rfl

private def pal_word (b : ByteArray) (i : Nat) : UInt16 :=
  (b.get! (2 * i)).toUInt16 ||| ((b.get! (2 * i + 1)).toUInt16 <<< 8)

private def bg_step (i : Nat) (p : Core) : Core :=
  let c := pal_word p.bg_pal i
  { p with dmg_colors := p.dmg_colors.set! i c }

private def obj_step (k : Nat) (p : Core) : Core :=
  let c := pal_word p.obj_pal k
  { p with dmg_colors := p.dmg_colors.set! (k + 4) c }

private theorem bg_succ (n : Nat) (q : PpuState.PpuCore) :
    PpuPalette.copy_bg_upto (n + 1) q =
      (fun r : PpuState.PpuCore =>
        { r with dmg_colors := r.dmg_colors.set n (PpuPalette.word_at r.bg_pal n) })
        (PpuPalette.copy_bg_upto n q) := rfl

private theorem obj_succ (n : Nat) (q : PpuState.PpuCore) :
    PpuPalette.copy_obj_upto (n + 1) q =
      (fun r : PpuState.PpuCore =>
        { r with dmg_colors := r.dmg_colors.set (n + 4) (PpuPalette.word_at r.obj_pal n) })
        (PpuPalette.copy_obj_upto n q) := rfl

private theorem bg_step_link (i : Nat) (p : Core) :
    absCore (bg_step i p) = { absCore p with
      dmg_colors := (absCore p).dmg_colors.set i (PpuPalette.word_at (absCore p).bg_pal i) } := by
  unfold bg_step pal_word
  dsimp only
  rw [ac_dmg, LinkPalette.map_set!, word_link]
  rfl

private theorem obj_step_link (k : Nat) (p : Core) :
    absCore (obj_step k p) = { absCore p with
      dmg_colors := (absCore p).dmg_colors.set (k + 4)
        (PpuPalette.word_at (absCore p).obj_pal k) } := by
  unfold obj_step pal_word
  dsimp only
  rw [ac_dmg, LinkPalette.map_set!, word_link]
  rfl

theorem copy_cgb_palettes_to_dmg_link (p : Core) :
    absCore (Palette.copy_cgb_palettes_to_dmg p)
      = PpuPalette.copy_cgb_palettes_to_dmg (absCore p) := by
  have m : Palette.copy_cgb_palettes_to_dmg p =
      obj_step 7 (obj_step 6 (obj_step 5 (obj_step 4 (obj_step 3 (obj_step 2 (obj_step 1 (obj_step 0
        (bg_step 3 (bg_step 2 (bg_step 1 (bg_step 0 p))))))))))) := rfl
  show _ = PpuPalette.copy_obj_upto 8 (PpuPalette.copy_bg_upto 4 (absCore p))
  have z1 : ∀ q, PpuPalette.copy_bg_upto 0 q = q := fun _ => rfl
  have z2 : ∀ q, PpuPalette.copy_obj_upto 0 q = q := fun _ => rfl
  rw [m]
  simp only [obj_step_link, bg_step_link]
  simp only [bg_succ, obj_succ, z1, z2]

theorem set_compat_link (p : Ppu) (on : Bool) :
    absCore (Ppu.set_compat p on).toCore = PpuPort.set_compat (absCore p.toCore) on := by
  show _ = (match on && p.cgb with
    | true => { PpuPalette.copy_cgb_palettes_to_dmg (absCore p.toCore) with cgb_dmg := true }
    | false => absCore p.toCore)
  unfold Ppu.set_compat
  cases h : on && p.cgb
  · rfl
  · have u : ∀ r : Core, absCore { r with cgb_dmg := true } = { absCore r with cgb_dmg := true } :=
      fun _ => rfl
    rw [← copy_cgb_palettes_to_dmg_link]
    exact u _

/-! ## Loading -/

private theorem blt_len (i : Nat) (b : ByteArray) :
    Nat.blt i (bytes b).length = decide (i < b.size) := by
  have len : (bytes b).length = b.size := by simp [bytes, ByteArray.size]
  rw [len, Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_iff]

private def extra_count (b : ByteArray) : Nat :=
  match Nat.blt (bytes b).length 96 with | true => (bytes b).length | false => 96

private theorem extra_count_min (b : ByteArray) : extra_count b = min b.size 96 := by
  have len : (bytes b).length = b.size := by simp [bytes, ByteArray.size]
  unfold extra_count
  cases h : Nat.blt (bytes b).length 96
  · have : ¬ (bytes b).length < 96 := by rw [← Nat.blt_eq, h]; decide
    show 96 = _
    omega
  · have : (bytes b).length < 96 := by rwa [Nat.blt_eq] at h
    show (bytes b).length = _
    omega

private theorem extra_go (b : ByteArray) (q : PpuState.PpuCore) : ∀ (n i : Nat) (p : Ppu),
    i + n = 96 → i ≤ b.size →
    absCore p.toCore = PpuPort.extra_oam_upto i q (bytes b) →
    absCore (Ppu.load_extra_oam_go b n i p).toCore
      = PpuPort.extra_oam_upto (min b.size 96) q (bytes b)
  | 0, i, p, hn, hi, h => by
    rw [show min b.size 96 = i by omega]; exact h
  | n + 1, i, p, hn, hi, h => by
    unfold Ppu.load_extra_oam_go
    by_cases c : i < b.size
    · rw [if_pos c]
      apply extra_go b q n (i + 1) _ (by omega) (by omega)
      show absCore { p.toCore with extra_oam := p.extra_oam.set! i (b.get! i) } = _
      rw [ac_extra]
      have a : PpuPalette.at (bytes b) i = (b.get! i).toNat := LinkPalette.at_bytes b i
      rw [bytes_set, ← a]
      show _ = (fun r : PpuState.PpuCore =>
        { r with extra_oam := r.extra_oam.set i (PpuPalette.at (bytes b) i) })
          (PpuPort.extra_oam_upto i q (bytes b))
      rw [← h]
      rfl
    · rw [if_neg c, show min b.size 96 = i by omega]; exact h

theorem load_extra_oam_link (p : Ppu) (b : ByteArray) :
    absCore (Ppu.load_extra_oam p b).toCore
      = PpuPort.load_extra_oam (absCore p.toCore) (bytes b) := by
  show _ = PpuPort.extra_oam_upto (extra_count b) (absCore p.toCore) (bytes b)
  rw [extra_count_min]
  exact extra_go b _ 96 0 p rfl (by omega) rfl

private theorem palette_byte_link (ram src : ByteArray) (i : Nat) :
    bytes (if i < src.size then ram.set! i (src.get! i) else ram)
      = PpuPort.palette_byte (bytes ram) (bytes src) i := by
  show _ = (match Nat.blt i (bytes src).length with
    | true => (bytes ram).set i (PpuPalette.at (bytes src) i)
    | false => bytes ram)
  have a : PpuPalette.at (bytes src) i = (src.get! i).toNat := LinkPalette.at_bytes src i
  rw [blt_len, a]
  by_cases c : i < src.size
  · rw [if_pos c, decide_eq_true c, bytes_set]
  · rw [if_neg c, decide_eq_false c]

private theorem palettes_go (bg obj : ByteArray) (q : PpuState.PpuCore) : ∀ (n i : Nat) (p : Ppu),
    absCore p.toCore = PpuPort.palettes_upto i q (bytes bg) (bytes obj) →
    absCore (Ppu.load_palettes_go bg obj n i p).toCore
      = PpuPort.palettes_upto (i + n) q (bytes bg) (bytes obj)
  | 0, _, _, h => h
  | n + 1, i, p, h => by
    rw [show i + (n + 1) = (i + 1) + n by omega]
    unfold Ppu.load_palettes_go
    apply palettes_go bg obj q n (i + 1)
    show _ = (fun r : PpuState.PpuCore =>
      { r with bg_pal := PpuPort.palette_byte r.bg_pal (bytes bg) i
               obj_pal := PpuPort.palette_byte r.obj_pal (bytes obj) i })
        (PpuPort.palettes_upto i q (bytes bg) (bytes obj))
    rw [← h]
    show _ = { absCore p.toCore with
      bg_pal := PpuPort.palette_byte (bytes p.bg_pal) (bytes bg) i
      obj_pal := PpuPort.palette_byte (bytes p.obj_pal) (bytes obj) i }
    rw [← palette_byte_link, ← palette_byte_link]
    by_cases c : i < bg.size <;> by_cases d : i < obj.size <;>
      simp only [c, d, ↓reduceIte] <;> rfl

theorem load_palettes_link (p : Ppu) (bg obj : ByteArray) :
    absCore (Ppu.load_palettes p bg obj).toCore
      = PpuPort.load_palettes (absCore p.toCore) (bytes bg) (bytes obj) := by
  show absCore (Palette.refresh_palettes (Ppu.load_palettes_go bg obj 64 0 p).toCore) = _
  rw [LinkPalette.refresh_palettes_link, palettes_go bg obj (absCore p.toCore) 64 0 p rfl]
  rfl

/-! ## Picture output -/

private theorem u32_u64 (x : UInt32) : x.toUInt64.toNat = x.toNat := UInt32.toNat_toUInt64 x

theorem push_pixel_link (p : Core) (x y : UInt32) (c : UInt16) :
    absCore (p.push_pixel x y c) = PpuPort.push_pixel (absCore p) x.toNat y.toNat c.toNat := by
  have w : (x.toUInt64 ||| (y.toUInt64 <<< 8) ||| (c.toUInt64 <<< 16)).toNat
      = PpuPort.pixel_word x.toNat y.toNat c.toNat := by
    have hx := UInt32.toNat_lt x
    have hy := UInt32.toNat_lt y
    have hc := UInt16.toNat_lt c
    show _ = Nat.lor (Nat.lor x.toNat (y.toNat * 256)) (c.toNat * 65536)
    rw [UInt64.toNat_or, UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_shiftLeft]
    simp only [UInt32.toNat_toUInt64, UInt16.toNat_toUInt64, UInt64.toNat_ofNat,
      Nat.shiftLeft_eq]
    have e1 : y.toNat * 2 ^ (8 % 2 ^ 64 % 64) % 2 ^ 64 = y.toNat * 256 := by
      show y.toNat * 256 % 2 ^ 64 = _
      exact Nat.mod_eq_of_lt (by omega)
    have e2 : c.toNat * 2 ^ (16 % 2 ^ 64 % 64) % 2 ^ 64 = c.toNat * 65536 := by
      show c.toNat * 65536 % 2 ^ 64 = _
      exact Nat.mod_eq_of_lt (by omega)
    rw [e1, e2]
    rfl
  have n : p.pend_n.toNat < 32 → (p.pend_n + 1).toNat = p.pend_n.toNat + 1 := by
    intro h
    rw [UInt8.toNat_add]
    show (p.pend_n.toNat + 1) % 256 = _
    omega
  show _ = (match Nat.blt p.pend_n.toNat 32 with
    | true => { absCore p with
        pend_px := (absCore p).pend_px.set p.pend_n.toNat
          (PpuPort.pixel_word x.toNat y.toNat c.toNat)
        pend_n := p.pend_n.toNat + 1 }
    | false => absCore p)
  unfold Core.push_pixel
  by_cases h : p.pend_n.toNat < 32
  · have b : Nat.blt p.pend_n.toNat 32 = true := by rw [Nat.blt_eq]; exact h
    rw [if_pos h, b]
    have u : ∀ (a : Array UInt64) (k : UInt8), absCore { p with pend_px := a, pend_n := k }
        = { absCore p with pend_px := a.toList.map UInt64.toNat, pend_n := k.toNat } :=
      fun _ _ => rfl
    rw [u, LinkPalette.map_set!, w, n h]
    rfl
  · have b : Nat.blt p.pend_n.toNat 32 = false := by
      rw [← Bool.not_eq_true, Nat.blt_eq]; exact h
    rw [if_neg h, b]

private theorem put_word_link (v : Video) (w : UInt64) :
    absVideo (v.put (w &&& 0xFF).toUInt32 ((w >>> 8) &&& 0xFF).toUInt32
        ((w >>> 16) &&& 0xFFFF).toUInt16)
      = PpuPort.put_word (absVideo v) w.toNat := by
  have a : (w &&& 0xFF).toUInt32.toNat = Nat.land w.toNat 255 := by
    rw [UInt64.toNat_toUInt32, UInt64.toNat_and]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))
  have b : ((w >>> 8) &&& 0xFF).toUInt32.toNat = Nat.land (w.toNat / 256) 255 := by
    rw [UInt64.toNat_toUInt32, UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))
  have c : ((w >>> 16) &&& 0xFFFF).toUInt16.toNat = Nat.land (w.toNat / 65536) 65535 := by
    rw [UInt64.toNat_toUInt16, UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))
  rw [Ratboy.Ppu.PortLink.video_put_link, a, b, c]
  rfl

private theorem flush_succ (k : Nat) (q : PpuState.PpuCore) (v : PpuVideo.PpuVideo) :
    PpuPort.flush_queue_upto (k + 1) q = { PpuPort.flush_queue_upto k q with
        pend_px := (PpuPort.flush_queue_upto k q).pend_px.set k 0 } ∧
    PpuPort.flush_video_upto (k + 1) q v
      = PpuPort.put_word (PpuPort.flush_video_upto k q v) (PpuPalette.at q.pend_px k) :=
  ⟨rfl, rfl⟩

private theorem at_queue (q : PpuState.PpuCore) (i : Nat) :
    ∀ k, k ≤ i → PpuPalette.at (PpuPort.flush_queue_upto k q).pend_px i
      = PpuPalette.at q.pend_px i
  | 0, _ => rfl
  | k + 1, h => by
    rw [(flush_succ k q ⟨[], 0⟩).1]
    show PpuPalette.at ((PpuPort.flush_queue_upto k q).pend_px.set k 0) i = _
    rw [← at_queue q i k (by omega), LinkPalette.at_eq, LinkPalette.at_eq,
      LinkPalette.listGetElem?_eq, LinkPalette.listGetElem?_eq, List.getElem?_set_ne (by omega)]

private theorem queue_pend_n (q : PpuState.PpuCore) :
    ∀ k, (PpuPort.flush_queue_upto k q).pend_n = q.pend_n
  | 0 => rfl
  | k + 1 => by rw [(flush_succ k q ⟨[], 0⟩).1]; exact queue_pend_n q k

private theorem flush_go_link (q : PpuState.PpuCore) (v0 : PpuVideo.PpuVideo) :
    ∀ (n i : Nat) (p : Core) (v : Video), i + n = 256 → i ≤ q.pend_n → q.pend_n ≤ 255 →
      absCore p = PpuPort.flush_queue_upto i q → absVideo v = PpuPort.flush_video_upto i q v0 →
      absCore (Ppu.flush_go n i p v).1 = PpuPort.flush_queue_upto q.pend_n q ∧
      absVideo (Ppu.flush_go n i p v).2 = PpuPort.flush_video_upto q.pend_n q v0
  | 0, i, p, v, hn, hi, hq, h, hv => False.elim (by omega)
  | n + 1, i, p, v, hn, hi, hq, h, hv => by
    have pn : p.pend_n.toNat = q.pend_n := by
      have := congrArg PpuState.PpuCore.pend_n h
      rwa [queue_pend_n] at this
    unfold Ppu.flush_go
    by_cases c : i < p.pend_n.toNat
    · rw [if_pos c]
      have at_i : PpuPalette.at q.pend_px i = (p.pend_px.getD i 0).toNat := by
        have e := congrArg PpuState.PpuCore.pend_px h
        rw [← at_queue q i i (Nat.le_refl i), ← e]
        show PpuPalette.at (p.pend_px.toList.map UInt64.toNat) i = _
        rw [LinkPalette.at_map UInt64.toNat rfl]
        congr 1
      apply flush_go_link q v0 n (i + 1) _ _ (by omega) (by omega) hq
      · rw [ac_pend, LinkPalette.map_set!, (flush_succ i q v0).1, ← h]
        rfl
      · rw [(flush_succ i q v0).2, at_i, ← hv]
        exact put_word_link v _
    · rw [if_neg c]
      have e : i = q.pend_n := by omega
      subst e
      exact ⟨h, hv⟩

theorem flush_link (p : Core) (v : Video) :
    absCore (Ppu.flush p v).1 = PpuPort.flush (absCore p) ∧
    absVideo (Ppu.flush p v).2 = PpuPort.flush_result (absCore p) (absVideo v) := by
  have bound : p.pend_n.toNat ≤ 255 := by
    have := UInt8.toNat_lt p.pend_n
    omega
  have h := flush_go_link (absCore p) (absVideo v) 256 0 p v rfl (Nat.zero_le _) bound rfl rfl
  refine ⟨?_, h.2⟩
  show { absCore (Ppu.flush_go 256 0 p v).1 with pend_n := 0 } = _
  rw [h.1]
  rfl

end Ratboy.Ppu.PortLink
