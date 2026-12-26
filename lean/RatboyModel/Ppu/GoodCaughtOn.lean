/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.GoodIo
import RatboyModel.Ppu.GoodWriteLaw
/-! **`Caught` at power-on**, with rendering on or off. With a boot ROM the LCD is still off after
`apply_io`; without one `post_boot` ends in `boot_lcd`, which runs at least one dot after switching
the LCD on, and the last dot leaves the PPU `Caught`. -/

namespace Ratboy.Ppu.GoodPpu
open Ratboy.Gb Ratboy.Ppu Ratboy.Ppu.CatchUp Ratboy.Ppu.GoodDot Ratboy.Quick Ratboy.Quick.Behind

/-- `set_render` keeps `Caught`. -/
theorem caught_set_render (u : Unit) (r : Bool) (c : Caught u) :
    Caught { u with ppu := Ppu.set_render u.ppu r } :=
  caught_core (set_render_toCore u.ppu r) c.refreshed c.settled

theorem caught_set_compat (u : Unit) (on : Bool) (c : Caught u) : Caught (PpuPort.set_compat u on) := by
  have h := (set_compat_same u.ppu on).1
  exact caught_of_fields (u' := PpuPort.set_compat u on) c (congrArg Core.ev h :) (congrArg Core.ev_ly h :)
    (congrArg Core.ev_next h :) (congrArg Core.lcdc h :) (congrArg Core.cc h :) (congrArg Core.cycles h :)
    (congrArg Core.now h :) (congrArg Core.ds h :)

/-! ## The post-boot path -/

theorem caught_dots : ∀ (m : Nat) (p : Ppu) (v : Video), Good (Unit.ofPpu p) → p.ds = false →
    p.cc.toNat + m + 3 < ROOM → Caught (Unit.ofPpu (Unit.dots (m + 1) p v)) := by
  intro m
  induction m with
  | zero =>
    intro p v g _ room
    have k := (caught_afterDot { ppu := p, video := v } (good_ppu rfl g) (by show p.cc.toNat + 2 < ROOM; omega)).2.1
    exact caught_of_fields (u' := Unit.ofPpu (Unit.dots 1 p v)) (u := afterDot { ppu := p, video := v }) k
      rfl rfl rfl rfl rfl rfl rfl rfl
  | succ m ih =>
    intro p v g hd room
    have g1 : Good (DmaPpu.dot ({ ppu := p, video := v } : Unit)) :=
      good_dot { ppu := p, video := v } (good_ppu rfl g) (by show p.cc.toNat + 2 < ROOM; omega)
    obtain ⟨c1, d1⟩ := dot_cc1 p v hd
    have hc1 : (Ppu.dot p v).1.cc.toNat = p.cc.toNat + 1 := by
      rw [c1, UInt64.toNat_add]; unfold ROOM at room; show (_ + 1) % 2 ^ 64 = _; omega
    exact ih (Ppu.dot p v).1 (Ppu.dot p v).2 (good_ppu rfl g1) d1 (by rw [hc1]; omega)

theorem caught_boot_lcd (u : Unit) (n : Nat) (g : Good u) (hd : u.ppu.ds = false) (hn : 0 < n)
    (room : u.ppu.cc.toNat + n + 10 < ROOM) : Caught (PpuPort.boot_lcd u n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have g1 := good_set_render u false g
  obtain ⟨g2, d2, c2⟩ := write_keep write_law { u with ppu := Ppu.set_render u.ppu false } 0xFF40 0x91
    (goodR_of_good g1) ((set_render_ds u.ppu false).trans hd)
    (by show (Ppu.set_render u.ppu false).cc.toNat + 8 < ROOM; rw [set_render_cc]; omega)
  have hc2 : (Ppu.write (Ppu.set_render u.ppu false) 0xFF40 0x91).cc = u.ppu.cc :=
    c2.trans (set_render_cc u.ppu false)
  have k := caught_dots m (Ppu.write (Ppu.set_render u.ppu false) 0xFF40 0x91) Video.new
    (good_ppu rfl g2) d2 (by rw [hc2]; omega)
  have e : (PpuPort.boot_lcd u (m + 1)).ppu = Ppu.set_render (Ppu.take_hdma_request (Ppu.irq_lines
      (Unit.dots (m + 1) (Ppu.write (Ppu.set_render u.ppu false) 0xFF40 0x91) Video.new)).1).1 true := rfl
  generalize Unit.dots (m + 1) (Ppu.write (Ppu.set_render u.ppu false) 0xFF40 0x91) Video.new = p3 at k e
  have k1 := caught_irq_lines _ k
  have k2 := caught_take_hdma_request _ k1
  have k3 := caught_set_render _ true k2
  exact caught_ppu (u' := PpuPort.boot_lcd u (m + 1)) e.symm k3

theorem row_lcd_dots : ∀ x ∈ (0 : UInt32) :: ROW_LCD.toList, ∀ plain ∈ [(65828 : UInt32), 70164],
    ∀ compat ∈ [(0 : UInt32), 2012], ∀ t ∈ [(0 : UInt32), 4], plain + 70224 + compat + x + t ≠ 0 := by
  decide

theorem row_lcd_mem (i : Nat) : ROW_LCD[i]! ∈ (0 : UInt32) :: ROW_LCD.toList := by
  rw [getElem!_def]
  cases h : ROW_LCD[i]? with
  | none => exact List.mem_cons_self
  | some x => exact List.mem_cons_of_mem _ (Array.mem_toList_iff.mpr (Array.mem_of_getElem? h))

theorem lcd_dots_pos (sum letter old new0 new1 : UInt8) (cgb dmg : Bool) (a : Bool) :
    0 < ((boot_choice sum letter old new0 new1 cgb dmg).lcd_dots + agb_t a).toNat := by
  refine Nat.pos_of_ne_zero (fun h => ?_)
  have h0 : (boot_choice sum letter old new0 new1 cgb dmg).lcd_dots + agb_t a = 0 :=
    UInt32.toNat_inj.mp h
  unfold boot_choice at h0
  dsimp only at h0
  refine row_lcd_dots _ ?_ _ ?_ _ ?_ _ ?_ h0
  · split
    · exact row_lcd_mem _
    · exact List.mem_cons_self
  · cases cgb <;> simp
  · cases dmg <;> simp
  · cases a <;> simp [agb_t]

section Gb
variable {A : Type} [ApuPort A]
set_option linter.unusedSectionVars false

theorem caught_boot_ppu (gb : Gb Unit A) (c : BootChoice) (dmg : Bool) (h : Pre1 gb.ppu)
    (hn : 0 < (c.lcd_dots + agb_t gb.config.is_agb).toNat) : Caught (boot_ppu gb c dmg).ppu := by
  have W := write_law
  unfold boot_ppu
  dsimp only
  have hp : Pre1 (if dmg then
      PpuPort.write (PpuPort.write (write_palette (write_palette (write_palette
        (PpuPort.write (PpuPort.write gb.ppu 0xFF47 0xFC) 0xFF6C 0x01) 0xFF68 0 c.bg) 0xFF6A 0 c.obj0)
        0xFF6A 1 c.obj1) 0xFF68 0x88) 0xFF6A 0x90
      else PpuPort.write gb.ppu 0xFF47 0xFC) := by
    have h1 := pre1_write W gb.ppu 0xFF47 0xFC h.pre0
    split
    · exact pre1_write W _ _ _ (pre1_write W _ _ _ (pre1_palette W _ _ _ _ (pre1_palette W _ _ _ _
        (pre1_palette W _ _ _ _ (pre1_write W _ _ _ h1.pre0)))).pre0).pre0
    · exact h1
  generalize (if dmg then _ else _) = p at hp
  have := (c.lcd_dots + agb_t gb.config.is_agb).toNat_lt
  exact caught_boot_lcd p _ hp.good hp.ds hn (by rw [hp.cc]; unfold ROOM; simp only [UInt64.toNat_zero]; omega)

set_option maxRecDepth 100000 in
theorem caught_post_boot (gb : Gb Unit A) (h : Pre1 gb.ppu) : Caught (post_boot gb).ppu := by
  unfold post_boot
  dsimp only
  generalize hd : (gb.config.is_cgb && Cart_header_byte gb.cart 0x0143 &&& 0x80 == 0) = dmg
  have hn := lcd_dots_pos (header_sum gb.cart) (Cart_header_byte gb.cart 0x0137)
    (Cart_header_byte gb.cart 0x014B) (Cart_header_byte gb.cart 0x0144)
    (Cart_header_byte gb.cart 0x0145) gb.config.is_cgb dmg
  generalize boot_choice _ _ _ _ _ _ dmg = c at hn ⊢
  have h1 : Pre1 (boot_start gb dmg c).ppu := by
    have k : (boot_start gb dmg c).ppu = gb.ppu := by
      unfold boot_start; dsimp only; repeat' split
      all_goals rfl
    rw [k]; exact h
  have h2 : Pre1 (if gb.config.is_cgb then boot_clear (boot_start gb dmg c) else boot_start gb dmg c).ppu := by
    split
    · unfold boot_clear; dsimp only
      exact pre1_load_palettes _ _ _ (pre1_set_oam _ _ h1)
    · exact h1
  generalize (if gb.config.is_cgb then boot_clear (boot_start gb dmg c) else boot_start gb dmg c) = g2 at h2
  have h3 : Pre1 (boot_memory g2 dmg c.title_b).ppu := by
    unfold boot_memory; dsimp only; exact pre1_set_vram _ _ h2
  have g4 := caught_boot_ppu (boot_memory g2 dmg c.title_b) c dmg h3 (hn _)
  generalize boot_ppu (boot_memory g2 dmg c.title_b) c dmg = g4' at g4
  have k : (boot_finish g4' dmg c).ppu =
      PpuPort.set_compat g4'.ppu (g4'.config.is_cgb && g4'.key0 &&& 0x04 != 0) := by
    unfold boot_finish; dsimp only; repeat' split
    all_goals rfl
  rw [k]
  exact caught_set_compat _ _ g4

/-! ## With a boot ROM: the LCD stays off -/

/-- `apply_io`'s registers do not switch the LCD on. -/
theorem write_off (u : Unit) (a : UInt16) (v : UInt8) (ha : a ∈ ppu_regs)
    (off : u.ppu.lcdc = 0) : (PpuPort.write u a v).ppu.lcdc = 0 := by
  have e : (PpuPort.write u a v).ppu.lcdc = (Lcd.cpu_write u.ppu.toCore a v).lcdc := by
    show (Ppu.write u.ppu a v).toCore.lcdc = _
    have : (Ppu.write u.ppu a v).toCore = Ppu.refresh_ev_next (Lcd.cpu_write u.ppu.toCore a v) := by
      unfold Ppu.write; dsimp only; split <;> rfl
    rw [this, refresh_ev_next_lcdc]
  rw [e]
  have off' : u.ppu.toCore.lcdc = 0 := off
  generalize u.ppu.toCore = q at off'
  have u0 : ∀ (p : Core) (c : UInt64), p.lcdc = 0 → Lcd.update p c = p := fun p c h =>
    Ratboy.Ppu.update_off p c (by rw [h]; rfl)
  have up : ∀ (p : Core) (c : UInt64), p.lcdc = 0 → (Lcd.update p c).lcdc = 0 := fun p c h => by
    rw [u0 p c h]; exact h
  have m3 : ∀ p : Core, p.lcdc = 0 → (Lcd.mode3_cycles_change p).lcdc = 0 := fun p h => by
    unfold Lcd.mode3_cycles_change
    dsimp only
    repeat' split
    all_goals simpa [Lcd.set_ev] using h
  have dm : ∀ w : UInt8, (Lcd.write_dmg_palette q w v q.cc).lcdc = 0 := fun w => by
    unfold Lcd.write_dmg_palette
    dsimp only
    repeat' split
    all_goals simp [Palette.dmg_palette_change, u0 q q.cc off', off']
    all_goals (repeat' split)
    all_goals simp [off']
  have red : ∀ b : UInt16, (b ≥ 0x8000 && b ≤ 0x9FFF) = false → (b ≥ 0xFE00 && b ≤ 0xFEFF) = false →
      Lcd.cpu_write q b v = Lcd.write_reg q b v q.cc := fun b h1 h2 => by
    unfold Lcd.cpu_write; simp only [h1, h2, Bool.false_eq_true, if_false]
  simp only [ppu_regs, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rw [red _ (by decide) (by decide)]
  · have e : Lcd.write_reg q 0xFF42 v q.cc = { Lcd.scy_change q v q.cc with io_scy := v } := rfl
    rw [e]; exact up q _ off'
  · have e : Lcd.write_reg q 0xFF43 v q.cc = { Lcd.scx_change q v q.cc with io_scx := v } := rfl
    rw [e]; unfold Lcd.scx_change; dsimp only
    generalize q.cc + 2 * Lcd.cgbu q = c
    have h := up q c off'
    generalize Lcd.update q c = x at h ⊢
    exact m3 { x with scx := v } h
  · have e : Lcd.write_reg q 0xFF45 v q.cc = { Lcd.lyc_change q v q.cc with io_lyc := v } := rfl
    rw [e]
    show (Lcd.lyc_change q v q.cc).lcdc = 0
    unfold Lcd.lyc_change
    dsimp only
    split
    · exact off'
    · repeat' split
      all_goals simp [Lcd.set_ev, Lcd.flag_irq, u0 q q.cc off', off']
  · have e : Lcd.write_reg q 0xFF47 v q.cc = Lcd.write_dmg_palette q 0 v q.cc := rfl
    rw [e]; exact dm 0
  · have e : Lcd.write_reg q 0xFF48 v q.cc = Lcd.write_dmg_palette q 1 v q.cc := rfl
    rw [e]; exact dm 1
  · have e : Lcd.write_reg q 0xFF49 v q.cc = Lcd.write_dmg_palette q 2 v q.cc := rfl
    rw [e]; exact dm 2
  · have e : Lcd.write_reg q 0xFF4A v q.cc = { Lcd.wy_change q v q.cc with io_wy := v } := rfl
    rw [e]
    show (Lcd.wy_change q v q.cc).lcdc = 0
    unfold Lcd.wy_change
    dsimp only
    split
    · exact up q _ off'
    · exact m3 _ (up _ _ (up q _ off'))
  · have e : Lcd.write_reg q 0xFF4B v q.cc = { Lcd.wx_change q v q.cc with io_wx := v } := rfl
    rw [e]; unfold Lcd.wx_change; dsimp only
    generalize q.cc + 1 + Lcd.cgbu q = c
    have h := up q c off'
    generalize Lcd.update q c = x at h ⊢
    exact m3 { x with wx := v } h

theorem caught_apply_io (gb : Gb Unit A) (init : InitData) (h : Pre0 gb.ppu) (off : gb.ppu.ppu.lcdc = 0) :
    Caught (apply_io gb init).ppu := by
  have g := (pre1_apply_io write_law gb init h).good
  refine caught_of_off _ g ?_
  have io : ∀ g : Gb Unit A, g.ppu.ppu.lcdc = 0 → (apply_io_ppu g init).ppu.ppu.lcdc = 0 := by
    intro g hg
    have f : ∀ (l : List UInt16) (p : Unit), (∀ a ∈ l, a ∈ ppu_regs) → p.ppu.lcdc = 0 →
        (l.foldl (fun p a => PpuPort.write p a (init.io.get! (a &&& 0xFF).toNat)) p).ppu.lcdc = 0 := by
      intro l
      induction l with
      | nil => intro p _ h; exact h
      | cons a l ih =>
        intro p hl hp
        rw [List.foldl_cons]
        exact ih _ (fun b hb => hl b (List.mem_cons_of_mem _ hb))
          (write_off p a _ (hl a List.mem_cons_self) hp)
    have f' := f ppu_regs g.ppu (fun _ h => h) hg
    have lp : ∀ (u : Unit) (bg obj : ByteArray), (PpuPort.load_palettes u bg obj).ppu.lcdc = u.ppu.lcdc :=
      fun u bg obj => (congrArg Core.lcdc (load_palettes_same u.ppu bg obj).1 :)
    unfold apply_io_ppu
    dsimp only
    generalize ppu_regs.foldl (fun p a => PpuPort.write p a (init.io.get! (a &&& 0xFF).toNat)) g.ppu = w at f' ⊢
    split
    · rw [lp]; exact f'
    · exact f'
  have : (apply_io gb init).ppu.ppu.lcdc = 0 := by
    unfold apply_io
    dsimp only
    exact io _ off
  rw [this]; rfl

theorem fresh_ppu_off (cgb : Bool) (init : InitData) : (fresh_ppu cgb init : Unit).ppu.lcdc = 0 := by
  have k : (PpuPort.power_on cgb : Unit).ppu.lcdc = 0 := by
    have k : (Ppu.with_chip (if cgb then .CgbC else .DmgB)).lcdc = 0 := by
      unfold Ppu.with_chip
      refine (congrArg Core.lcdc (power_on_palettes_erase _) :).trans ?_
      rfl
    exact k
  have s : ∀ u : Unit, ∀ b : ByteArray, (PpuPort.set_vram u b).ppu.lcdc = u.ppu.lcdc := fun u b =>
    (congrArg Core.lcdc (set_vram_same u.ppu b).1 :)
  have o : ∀ u : Unit, ∀ b : ByteArray, (PpuPort.set_oam u b).ppu.lcdc = u.ppu.lcdc := fun u b =>
    (congrArg Core.lcdc (set_oam_same u.ppu b).1 :)
  have x : ∀ u : Unit, ∀ b : ByteArray, (PpuPort.load_extra_oam u b).ppu.lcdc = u.ppu.lcdc := fun u b =>
    (congrArg Core.lcdc (load_extra_oam_go_same b 96 0 u.ppu).1 :)
  unfold fresh_ppu
  dsimp only
  rw [x, o, s]
  exact k

set_option maxRecDepth 100000 in
theorem caught_fresh (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn)
    (counters : Counters) : Caught (fresh cart boot init config counters : Gb Unit A).ppu := by
  unfold fresh
  dsimp only
  have k := pre0_fresh_ppu config.is_cgb init
  have off := fresh_ppu_off config.is_cgb init
  generalize (fresh_ppu config.is_cgb init : Unit) = p0 at k off ⊢
  generalize decide (boot.size > 0) = has
  cases has
  · exact caught_post_boot _ (pre1_apply_io write_law _ init k)
  · exact caught_apply_io _ init k off

/-- **The PPU is `Caught` after `Gb::power_on`.** -/
theorem caught_power_on (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn) :
    Caught (Ratboy.Gb.power_on cart boot init config : Gb Unit A).ppu :=
  caught_fresh _ _ _ _ _

/-- The start state of a run, rendering or headless (`r`). -/
theorem caught_start (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn) (r : Bool) :
    Caught ({ (Ratboy.Gb.power_on cart boot init config : Gb Unit A).ppu with
      ppu := Ppu.set_render (Ratboy.Gb.power_on cart boot init config : Gb Unit A).ppu.ppu r } : Unit) :=
  caught_set_render _ r (caught_power_on cart boot init config)

end Gb

end Ratboy.Ppu.GoodPpu
