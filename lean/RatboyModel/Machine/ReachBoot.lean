/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.ReachUnit
/-! The boot state's PPU clock: a power-up without a boot ROM runs the PPU through the boot ROM's
dots while the tick count stands still. So `cc ≤ 2·ticks` fails there, and the bound that holds is
`cc ≤ 2·ticks + BOOT`. -/

namespace Ratboy.Machine.Reach

open Ratboy.Gb Ratboy.Ppu Ratboy.Machine.Link

/-- Above twice the dots of the longest boot path. -/
def BOOT : Nat := 300000

variable {A : Type} [MachineApu A]

set_option maxRecDepth 20000 in
/-- The dots of every boot path (the Game Boy Advance family's four more included). -/
theorem lcd_dots_le (sum letter old new0 new1 : UInt8) (cgb dmg a : Bool) :
    ((boot_choice sum letter old new0 new1 cgb dmg).lcd_dots + agb_t a).toNat ≤ 143700 := by
  have rows : ∀ i : Fin ROW_SUM.size, ∀ c d a : Bool,
      ((if c then 65828 else 70164 : UInt32) + 70224 + (if d then 2012 else 0) + ROW_LCD[i.val]!
        + agb_t a).toNat ≤ 143700 := by
    decide +kernel
  have none : ∀ c d a : Bool,
      ((if c then 65828 else 70164 : UInt32) + 70224 + (if d then 2012 else 0) + 0 + agb_t a).toNat
        ≤ 143700 := by
    decide
  unfold boot_choice
  dsimp only
  generalize hf : (dmg && (old == 1 || old == 51 && new0 == 48 && new1 == 49) &&
    decide (title_row sum letter < ROW_SUM.size)) = f
  cases f
  · exact none cgb dmg a
  · have r : title_row sum letter < ROW_SUM.size := by
      rw [Bool.and_eq_true] at hf
      exact of_decide_eq_true hf.2
    exact rows ⟨_, r⟩ cgb dmg a

private theorem cc_write (u : Ppu.Unit) (a : UInt16) (v : UInt8) :
    DmaPpu.cc (PpuPort.write u a v) = DmaPpu.cc u := unit_cc.write u a v

private theorem cc_palette (u : Ppu.Unit) (spec : UInt16) (index : UInt8) (colours : List UInt16) :
    DmaPpu.cc (write_palette u spec index colours) = DmaPpu.cc u := by
  unfold write_palette
  dsimp only
  generalize colours.zipIdx = l
  induction l generalizing u with
  | nil => rfl
  | cons c l ih =>
    rw [List.foldl_cons, ih, cc_write, cc_write, cc_write, cc_write]

private theorem cc_boot_lcd (u : Ppu.Unit) (n : Nat) (h : n < 2 ^ 32) :
    (DmaPpu.cc (PpuPort.boot_lcd u n)).toNat ≤ (DmaPpu.cc u).toNat + 2 * n := by
  have dots : ∀ (m : Nat) (p : Ppu) (v : Video), ∃ d : Nat, d ≤ 2 * m ∧
      (Ppu.Unit.dots m p v).cc = p.cc + d.toUInt64 := by
    intro m
    induction m with
    | zero => intro p v; exact ⟨0, Nat.le_refl _, by simp [Ppu.Unit.dots]⟩
    | succ m ih =>
      intro p v
      obtain ⟨d, hd, e⟩ := ih (Ppu.dot p v).1 (Ppu.dot p v).2
      have one := (p_dot p v).1
      have two : ∃ s : Nat, s ≤ 2 ∧ (Ppu.dot p v).1.cc = p.cc + s.toUInt64 := by
        rw [one]
        cases p.ds
        · exact ⟨1, by omega, rfl⟩
        · exact ⟨2, by omega, rfl⟩
      obtain ⟨s, hs, es⟩ := two
      refine ⟨s + d, by omega, ?_⟩
      show (Ppu.Unit.dots m (Ppu.dot p v).1 (Ppu.dot p v).2).cc = _
      rw [e, es, UInt64.add_assoc]
      congr 1
      exact (UInt64.ofNat_add s d).symm
  let q := Ppu.write (Ppu.set_render u.ppu false) 0xFF40 0x91
  have q0 : q.cc = u.ppu.cc := p_write _ _ _
  obtain ⟨d, hd, e⟩ := dots n q Video.new
  have sr : ∀ x : Ppu, (Ppu.set_render x true).cc = x.cc := fun x => by
    unfold Ppu.set_render
    dsimp only
    split <;> rfl
  have r : DmaPpu.cc (PpuPort.boot_lcd u n) = (Ppu.Unit.dots n q Video.new).cc := sr _
  rw [r, e, q0]
  show (u.ppu.cc + d.toUInt64).toNat ≤ u.ppu.cc.toNat + 2 * n
  have t : d.toUInt64.toNat = d := by
    show (UInt64.ofNat d).toNat = d
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [UInt64.toNat_add, t]
  exact Nat.le_trans (Nat.mod_le _ _) (by omega)

private theorem cc_boot_ppu (g : Gb Ppu.Unit A) (c : BootChoice) (dmg : Bool) :
    (DmaPpu.cc (boot_ppu g c dmg).ppu).toNat
      ≤ (DmaPpu.cc g.ppu).toNat + 2 * (c.lcd_dots + agb_t g.config.is_agb).toNat := by
  unfold boot_ppu
  dsimp only
  refine Nat.le_trans (cc_boot_lcd _ _ (c.lcd_dots + agb_t g.config.is_agb).toNat_lt) (Nat.add_le_add_right (Nat.le_of_eq ?_) _)
  refine congrArg UInt64.toNat ?_
  split
  · rw [cc_write, cc_write, cc_palette, cc_palette, cc_palette, cc_write]
    exact cc_write _ _ _
  · exact cc_write _ _ _

private theorem cc_boot_start (g : Gb Ppu.Unit A) (dmg : Bool) (c : BootChoice) :
    (boot_start g dmg c).ppu = g.ppu := by
  unfold boot_start; dsimp only; repeat' split
  all_goals rfl

private theorem cc_boot_clear (g : Gb Ppu.Unit A) : DmaPpu.cc (boot_clear g).ppu = DmaPpu.cc g.ppu := by
  unfold boot_clear
  dsimp only
  exact (unit_cc.load_palettes _ _ _).trans (unit_cc.set_oam _ _)

private theorem cc_boot_memory (g : Gb Ppu.Unit A) (dmg : Bool) (t : UInt8) :
    DmaPpu.cc (boot_memory g dmg t).ppu = DmaPpu.cc g.ppu := by
  unfold boot_memory
  dsimp only
  exact unit_cc.set_vram _ _

private theorem cc_boot_finish (g : Gb Ppu.Unit A) (dmg : Bool) (c : BootChoice) :
    DmaPpu.cc (boot_finish g dmg c).ppu = DmaPpu.cc g.ppu := by
  have k : (boot_finish g dmg c).ppu =
      PpuPort.set_compat g.ppu (g.config.is_cgb && g.key0 &&& 0x04 != 0) := by
    unfold boot_finish; dsimp only; repeat' split
    all_goals rfl
  rw [k]
  exact unit_cc.set_compat _ _

private theorem cc_post_boot (g : Gb Ppu.Unit A) :
    (DmaPpu.cc (post_boot g).ppu).toNat ≤ (DmaPpu.cc g.ppu).toNat + 2 * 143700 := by
  unfold post_boot
  dsimp only
  rw [cc_boot_finish]
  refine Nat.le_trans (cc_boot_ppu _ _ _) (Nat.add_le_add (Nat.le_of_eq ?_) ?_)
  · refine congrArg UInt64.toNat ?_
    rw [cc_boot_memory]
    split
    · rw [cc_boot_clear, cc_boot_start]
    · rw [cc_boot_start]
  · exact Nat.mul_le_mul_left 2 (lcd_dots_le _ _ _ _ _ _ _ _)

private theorem cc_apply_io (g : Gb Ppu.Unit A) (init : InitData) :
    DmaPpu.cc (apply_io g init).ppu = DmaPpu.cc g.ppu := by
  have f : ∀ (l : List UInt16) (p : Ppu.Unit),
      DmaPpu.cc (l.foldl (fun p a => PpuPort.write p a (init.io.get! (a &&& 0xFF).toNat)) p) =
        DmaPpu.cc p := by
    intro l
    induction l with
    | nil => intro p; rfl
    | cons a l ih => intro p; rw [List.foldl_cons, ih, cc_write]
  have io : ∀ h : Gb Ppu.Unit A, DmaPpu.cc (apply_io_ppu h init).ppu = DmaPpu.cc h.ppu := by
    intro h
    unfold apply_io_ppu
    dsimp only
    split
    · exact (unit_cc.load_palettes _ _ _).trans (f _ _)
    · exact f _ _
  unfold apply_io
  dsimp only
  exact io _

private theorem cc_fresh_ppu (cgb : Bool) (init : InitData) :
    DmaPpu.cc (fresh_ppu cgb init : Ppu.Unit) = 0 := by
  unfold fresh_ppu
  dsimp only
  rw [unit_cc.load_extra_oam, unit_cc.set_oam, unit_cc.set_vram]
  exact Palette.power_on_palettes_cc _

private theorem started_cc (g : Gb Ppu.Unit A) (init : InitData) (has : Bool)
    (h : DmaPpu.cc g.ppu = 0) :
    (DmaPpu.cc (if !has then post_boot (apply_io g init) else apply_io g init).ppu).toNat ≤ BOOT := by
  have z : (DmaPpu.cc (apply_io g init).ppu).toNat = 0 := by
    rw [cc_apply_io, h]
    rfl
  cases has
  · refine Nat.le_trans (cc_post_boot (apply_io g init)) ?_
    rw [z]
    unfold BOOT
    omega
  · show (DmaPpu.cc (apply_io g init).ppu).toNat ≤ BOOT
    rw [z]
    exact Nat.zero_le _

set_option maxRecDepth 100000 in
theorem fresh_cc (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn)
    (counters : Counters) :
    (DmaPpu.cc (fresh cart boot init config counters : Gb Ppu.Unit A).ppu).toNat ≤ BOOT := by
  unfold fresh
  dsimp only
  refine started_cc _ init _ ?_
  have k := cc_fresh_ppu config.is_cgb init
  generalize (fresh_ppu config.is_cgb init : Ppu.Unit) = p0 at k ⊢
  exact k

theorem power_up_cc (g : Gb Ppu.Unit A) : (DmaPpu.cc (power_up g).ppu).toNat ≤ BOOT := by
  have k := fresh_cc (A := A) g.cart.power_cycle g.boot g.init g.config
    { g.counters with resets := g.counters.resets + 1 }
  exact k

theorem power_on_cc (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn) :
    (DmaPpu.cc (Gb.power_on cart boot init config : Gb Ppu.Unit A).ppu).toNat ≤ BOOT :=
  fresh_cc _ _ _ _ _

end Ratboy.Machine.Reach
