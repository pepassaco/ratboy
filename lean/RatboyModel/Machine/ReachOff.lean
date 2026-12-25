/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine
import RatboyModel.Ppu.Port
import RatboyModel.Ppu.Frame
import RatboyModel.Ppu.GoodOps
/-! As power comes up with a boot ROM, the LCD is off and the display unit has no HBlank DMA request
pending: `apply_io` writes no register that could set one. -/

namespace Ratboy.Machine.Reach

open Ratboy.Gb Ratboy.Ppu

/-- LCD off, no HBlank DMA request. -/
def Off (u : Ppu.Unit) : Prop := (u.ppu.lcdc &&& 0x80 == 0) = true ∧ u.ppu.hdma_request = false

/-- The two fields `Off` reads are the same. -/
def OK (p q : Core) : Prop := q.lcdc = p.lcdc ∧ q.hdma_request = p.hdma_request

theorem OK.refl (p : Core) : OK p p := ⟨rfl, rfl⟩
theorem OK.trans {a b c : Core} (x : OK a b) (y : OK b c) : OK a c :=
  ⟨y.1.trans x.1, y.2.trans x.2⟩

macro "ok_keeps " f:ident : tactic =>
  `(tactic| (unfold $f:ident; (try dsimp only); all_goals ((repeat' split) <;> exact ⟨rfl, rfl⟩)))

theorem off_update (p : Core) (cc : UInt64) (h : (p.lcdc &&& 0x80 == 0) = true) :
    Lcd.update p cc = p := by
  unfold Lcd.update; rw [if_pos h]

theorem mode3_ok (q : Core) : OK q (Lcd.mode3_cycles_change q) := by
  have pr : ∀ (q : Core) (x : UInt32), OK q (Predict.predicted_next_xpos_time q x).1 := fun q x =>
  ⟨congrArg LcdView.lcdc (Predict.predicted_next_xpos_time_lcdView q x),
    congrArg LcdView.hdma_request (Predict.predicted_next_xpos_time_lcdView q x)⟩
  unfold Lcd.mode3_cycles_change
  dsimp only
  have first : ∀ r : Core, OK q r → OK q (if r.evAt EV_HDMA != DISABLED && r.evAt EV_HDMA > r.last_m0_time then
      Lcd.set_ev { (Predict.predicted_next_xpos_time r 167).1 with
        next_m0_time := (Predict.predicted_next_xpos_time r 167).2 } EV_HDMA
          (Predict.predicted_next_xpos_time r 167).2
      else r) := fun r k => by
    split
    · exact k.trans ((pr r 167).trans ⟨rfl, rfl⟩)
    · exact k
  apply first
  split
  · refine OK.trans (b := { q with next_m0_time := 0 }) ⟨rfl, rfl⟩ ?_
    exact (pr _ 166).trans ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

attribute [local irreducible] Lcd.mode3_cycles_change

theorem write_off (p : Core) (a : UInt16) (v : UInt8) (h : (p.lcdc &&& 0x80 == 0) = true)
    (m : a ∈ ppu_regs) : OK p (Lcd.cpu_write p a v) := by
  have n : (p.lcdc &&& 0x80 != 0) = false := by
    show (!(p.lcdc &&& 0x80 == 0)) = false
    rw [h]; rfl
  have m3 := mode3_ok
  have up : ∀ c, Lcd.update p c = p := fun c => off_update p c h
  have up2 : ∀ (q : Core), q.lcdc = p.lcdc → ∀ c, Lcd.update q c = q := fun q e c =>
    off_update q c (e ▸ h)
  have scy : OK p (Lcd.scy_change p v p.cc) := by
    unfold Lcd.scy_change; rw [up]; exact ⟨rfl, rfl⟩
  have scx : OK p (Lcd.scx_change p v p.cc) := by
    unfold Lcd.scx_change
    rw [up]
    exact OK.trans (b := { p with scx := v }) ⟨rfl, rfl⟩ (m3 _)
  have wx : OK p (Lcd.wx_change p v p.cc) := by
    unfold Lcd.wx_change
    rw [up]
    exact OK.trans (b := { p with wx := v }) ⟨rfl, rfl⟩ (m3 _)
  have wy : OK p (Lcd.wy_change p v p.cc) := by
    unfold Lcd.wy_change
    rw [up]
    dsimp only
    rw [n, Bool.and_false]
    simp only [Bool.false_eq_true, if_false]
    rw [up2 { p with wy := v } rfl]
    exact OK.trans (b := { p with wy := v, wy2 := v }) ⟨rfl, rfl⟩ (m3 _)
  have dmg : ∀ w, OK p (Lcd.write_dmg_palette p w v p.cc) := fun w => by
    have pal : ∀ q : Core, OK q (Palette.dmg_palette_change q w v) := fun q => by
      have sd : ∀ (r : Core) (i x : UInt8), OK r (Palette.set_dmg r i x) := fun r i x => by
        have e := GoodPpu.set_dmg_erase r i x
        have l := congrArg Core.lcdc e
        have q := congrArg Core.hdma_request e
        exact ⟨l, q⟩
      unfold Palette.dmg_palette_change
      dsimp only
      refine OK.trans ?_ (sd _ _ _)
      split <;> exact ⟨rfl, rfl⟩
    have k : OK p (if !p.cgb || p.cgb_dmg then Palette.dmg_palette_change (Lcd.update p p.cc) w v else p) := by
      split
      · simp only [Lcd.update, h, if_true]; exact pal p
      · exact OK.refl _
    unfold Lcd.write_dmg_palette
    dsimp only
    generalize (if !p.cgb || p.cgb_dmg then Palette.dmg_palette_change (Lcd.update p p.cc) w v else p) = q at k ⊢
    split <;> exact k.trans ⟨rfl, rfl⟩
  have lyc : OK p (Lcd.lyc_change p v p.cc) := by
    have a : ∀ q : Core, OK q (Irqs.lyc_lyc_change q v p.cc) := fun q => by
      unfold Irqs.lyc_lyc_change Irqs.lyc_reg_change
      (try dsimp only)
      all_goals ((repeat' split) <;> exact ⟨rfl, rfl⟩)
    have b : ∀ q : Core, OK q (Irqs.ms_lyc_change q v p.cc) := fun q => by
      ok_keeps Irqs.ms_lyc_change
    unfold Lcd.lyc_change
    dsimp only
    split
    · exact OK.refl _
    rw [off_update _ _ h]
    have k := (a p).trans (b _)
    generalize Irqs.ms_lyc_change (Irqs.lyc_lyc_change p v p.cc) v p.cc = q at k ⊢
    rw [k.1, n]
    exact k
  have e : Lcd.cpu_write p a v = Lcd.write_reg p a v p.cc := by
    simp only [ppu_regs, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [e]
  simp only [ppu_regs, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact scy.trans ⟨rfl, rfl⟩
  · exact scx.trans ⟨rfl, rfl⟩
  · exact lyc.trans ⟨rfl, rfl⟩
  · exact dmg 0
  · exact dmg 1
  · exact dmg 2
  · exact wy.trans ⟨rfl, rfl⟩
  · exact wx.trans ⟨rfl, rfl⟩

theorem write_core' (p : Ppu) (a : UInt16) (v : UInt8) :
    (Ppu.write p a v).toCore = Ppu.refresh_ev_next (Lcd.cpu_write p.toCore a v) := by
  unfold Ppu.write; dsimp only; split <;> rfl

theorem off_core {p q : Ppu} (e : OK p.toCore q.toCore)
    (h : (p.lcdc &&& 0x80 == 0) = true ∧ p.hdma_request = false) :
    (q.lcdc &&& 0x80 == 0) = true ∧ q.hdma_request = false := by
  have l : q.lcdc = p.lcdc := e.1
  have r : q.hdma_request = p.hdma_request := e.2
  exact ⟨by rw [l]; exact h.1, by rw [r]; exact h.2⟩

theorem off_write' {p q : Core} (k : OK p q) : OK p (Ppu.refresh_ev_next q) :=
  k.trans ⟨by simp only [Ppu.refresh_ev_next], by simp only [Ppu.refresh_ev_next]⟩

theorem off_write (u : Ppu.Unit) (a : UInt16) (v : UInt8) (h : Off u) (m : a ∈ ppu_regs) :
    Off (PpuPort.write u a v) := by
  have e0 : (PpuPort.write u a v).ppu = Ppu.write u.ppu a v := rfl
  unfold Off
  rw [e0]
  refine off_core ?_ h
  rw [write_core']
  exact off_write' (write_off u.ppu.toCore a v h.1 m)

theorem go_ok (bg obj : ByteArray) : ∀ (n i : Nat) (p : Ppu),
    OK p.toCore (Ppu.load_palettes_go bg obj n i p).toCore := by
  intro n
  induction n with
  | zero => intro i p; exact OK.refl _
  | succ n ih =>
    intro i p
    unfold Ppu.load_palettes_go
    dsimp only
    refine OK.trans ?_ (ih _ _)
    repeat' split
    all_goals exact ⟨rfl, rfl⟩

theorem off_palettes (u : Ppu.Unit) (bg obj : ByteArray) (h : Off u) :
    Off (PpuPort.load_palettes u bg obj) := by
  have e : (PpuPort.load_palettes u bg obj).ppu = Ppu.load_palettes u.ppu bg obj := rfl
  unfold Off
  rw [e]
  refine off_core ?_ h
  refine (go_ok bg obj 64 0 u.ppu).trans ?_
  have k : ∀ x : Core, OK x (Palette.refresh_palettes x) := fun x => by
    have r := GoodPpu.refresh_palettes_erase x
    have l := congrArg Core.lcdc r
    have q := congrArg Core.hdma_request r
    exact ⟨l, q⟩
  exact k _

theorem off_vram (u : Ppu.Unit) (b : ByteArray) (h : Off u) : Off (PpuPort.set_vram u b) := h
theorem off_oam (u : Ppu.Unit) (b : ByteArray) (h : Off u) : Off (PpuPort.set_oam u b) := h
theorem extra_ok (b : ByteArray) : ∀ (n i : Nat) (p : Ppu),
    OK p.toCore (Ppu.load_extra_oam_go b n i p).toCore := by
  intro n
  induction n with
  | zero => intro i p; exact OK.refl _
  | succ n ih =>
    intro i p
    unfold Ppu.load_extra_oam_go
    split
    · exact OK.trans ⟨rfl, rfl⟩ (ih _ _)
    · exact OK.refl _

theorem off_extra (u : Ppu.Unit) (b : ByteArray) (h : Off u) : Off (PpuPort.load_extra_oam u b) := by
  have e : (PpuPort.load_extra_oam u b).ppu = Ppu.load_extra_oam u.ppu b := rfl
  unfold Off
  rw [e]
  refine off_core ?_ h
  exact extra_ok b 96 0 u.ppu

theorem off_power (cgb : Bool) : Off (PpuPort.power_on cgb : Ppu.Unit) := by
  cases cgb <;> exact ⟨rfl, rfl⟩

variable {A : Type} [MachineApu A]

theorem off_apply_io (g : Gb Ppu.Unit A) (init : InitData) (h : Off g.ppu) :
    Off (apply_io_ppu g init).ppu := by
  have w : ∀ (l : List UInt16), (∀ a ∈ l, a ∈ ppu_regs) → ∀ p : Ppu.Unit, Off p →
      Off (l.foldl (fun p a => PpuPort.write p a (init.io.get! (a &&& 0xFF).toNat)) p) := by
    intro l
    induction l with
    | nil => intro _ p hp; exact hp
    | cons a l ih =>
      intro m p hp
      rw [List.foldl_cons]
      exact ih (fun b x => m b (List.mem_cons_of_mem _ x)) _
        (off_write p a _ hp (m a (List.mem_cons_self ..)))
  have k := w ppu_regs (fun _ x => x) g.ppu h
  unfold apply_io_ppu
  dsimp only
  generalize ppu_regs.foldl _ g.ppu = q at k ⊢
  split
  · exact off_palettes q _ _ k
  · exact k

theorem off_fresh (cgb : Bool) (init : InitData) : Off (fresh_ppu cgb init : Ppu.Unit) := by
  unfold fresh_ppu
  dsimp only
  exact off_extra _ _ (off_oam _ _ (off_vram _ _ (off_power cgb)))

end Ratboy.Machine.Reach
