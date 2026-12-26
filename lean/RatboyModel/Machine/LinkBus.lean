/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Spec.GbBusMachine
import RatboyModel.Machine.MachineLinkClock
import RatboyModel.Machine.LinkDmaOps
/-! The model's bus (`bus.rt`), joypad lines, OAM DMA conflicts and HDMA register writes are the
specification over the whole console (`crates/gb/specs/GbBusMachine.antt`), through `absG`, for
every PPU and APU. -/

namespace Ratboy.Machine.Link

open Ratboy.Gb RatboyModel.Spec

variable {P A : Type} [MachinePpu P] [MachineApu A]

theorem a16 (a : UInt16) : UInt16.ofNat a.toNat = a := by
  apply UInt16.toNat_inj.mp
  simp [UInt16.toNat_ofNat', Nat.mod_eq_of_lt a.toNat_lt]

theorem a8 (v : UInt8) : UInt8.ofNat v.toNat = v := Dma.ofNat_toNat v

theorem joypad_update_link (g : Gb P A) :
    absG (joypad_update g) = GbBusMachine.joypad_update (absG g) := by
  have k := joypad_update_eq g
  have n : (g.joypad.lines_now != 0x0F) =
      !Nat.beq (GbConsole.lines_now (absJoypad g.joypad)) 15 := by
    show (!(g.joypad.lines_now == 0x0F)) = _
    rw [← Gb.Hdma.beq8_nat, lines_now_eq]; rfl
  have c : Cpu.abs (joypad_update g).cpu =
      { Cpu.abs g.cpu with joypad_held := !Nat.beq (GbConsole.lines_now (absJoypad g.joypad)) 15 } := by
    rw [← n]; rfl
  have shape : joypad_update g =
      { g with
        iflag := (joypad_update g).iflag
        joypad := (joypad_update g).joypad
        cpu := (joypad_update g).cpu } := rfl
  rw [shape]
  show { absG g with
      iflag := (joypad_update g).iflag.toNat
      joypad := absJoypad (joypad_update g).joypad
      cpu := Cpu.abs (joypad_update g).cpu } = _
  rw [k.1, k.2, c]
  rfl

theorem joypad_write_link (g : Gb P A) (v : UInt8) :
    absG (joypad_write g v) = GbBusMachine.joypad_write (absG g) v.toNat := by
  unfold joypad_write GbBusMachine.joypad_write
  rw [joypad_update_link]
  have e : absJoypad { g.joypad with select := v &&& 0x30 } =
      GbConsole.joypad_selected (absJoypad g.joypad) v.toNat := by
    unfold absJoypad GbConsole.joypad_selected
    dsimp only
    rw [UInt8.toNat_and]; rfl
  show GbBusMachine.joypad_update { absG g with joypad := absJoypad { g.joypad with select := v &&& 0x30 } } = _
  rw [e]; rfl


/-! ## Reads -/

theorem unusable_link (a : UInt16) : unusable_index a = GbConsole.unusable_index a.toNat := by
  unfold unusable_index GbConsole.unusable_index
  rw [UInt16.toNat_and]; rfl

theorem byte_get (b : ByteArray) (i : Nat) :
    GbConsole.byte_at (Cart.bytes b) i = (b.get! i).toNat := by
  have e : ∀ l : List Nat, GbConsole.byte_at l i = CartHuc3.byte_at l i := by
    intro l
    unfold GbConsole.byte_at CartHuc3.byte_at
    dsimp only
    cases RatboyModel.Prelude.listGetElem? l i <;> rfl
  rw [e]
  exact Cart.byte_at_bytes b i

theorem cart_byte_link (g : Gb P A) (a : UInt16) :
    GbDmaMachine.cart_byte (absG g) a.toNat = (g.cart.read a).toNat :=
  (Cart.read_abs g.cart a).symm

private theorem decide_lt16 (a b : UInt16) : decide (a < b) = Nat.blt a.toNat b.toNat := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.blt_eq]
  exact UInt16.lt_iff_toNat_lt

private theorem decide_le16 (a b : UInt16) : decide (a ≤ b) = Nat.ble a.toNat b.toNat := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.ble_eq]
  exact UInt16.le_iff_toNat_le

theorem beq16 (a b : UInt16) : Nat.beq a.toNat b.toNat = (a == b) := by
  by_cases h : a = b
  · subst h; rw [Nat.beq_refl]; exact (decide_eq_true rfl).symm
  · have n : a.toNat ≠ b.toNat := fun c => h (UInt16.toNat_inj.mp c)
    have l : Nat.beq a.toNat b.toNat = false := by
      cases e : Nat.beq a.toNat b.toNat
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true e) n
    rw [l, beq_false_of_ne h]

private theorem decide_lt_nat (a b : Nat) : decide (a < b) = Nat.blt a b := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.blt_eq]

private theorem decide_le_nat (a b : Nat) : decide (a ≤ b) = Nat.ble a b := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.ble_eq]

theorem rom_byte_link (g : Gb P A) (a : UInt16) :
    GbBusMachine.rom_byte (absG g) a.toNat =
      (match boot_read g a with | some v => v | none => g.cart.read a).toNat := by
  have c := cart_byte_link g a
  have len : (absG g).boot.length = g.boot.size := Cart.bytes_length _
  have m : GbBusMachine.boot_mapped_at (absG g) a.toNat =
      (if g.boot.size > 0x100 then
        decide (a.toNat < 0x100) || (decide (a.toNat ≥ 0x200) && decide (a.toNat < g.boot.size))
      else decide (a.toNat < g.boot.size)) := by
    have u : GbBusMachine.boot_mapped_at (absG g) a.toNat =
        (match Nat.blt 256 (absG g).boot.length with
          | true => Nat.blt a.toNat 256 || (Nat.ble 512 a.toNat && Nat.blt a.toNat (absG g).boot.length)
          | false => Nat.blt a.toNat (absG g).boot.length) := rfl
    rw [u, len]
    simp only [ge_iff_le, decide_lt_nat, decide_le_nat, gt_iff_lt]
    cases h : Nat.blt 256 g.boot.size
    · have : ¬ (0x100 < g.boot.size) := by
        intro k
        have := Nat.blt_eq.mpr k
        rw [h] at this; exact Bool.false_ne_true this
      simp only [if_neg this]
    · have : 0x100 < g.boot.size := Nat.blt_eq.mp h
      simp only [if_pos this]
  have e : GbBusMachine.rom_byte (absG g) a.toNat =
      (match (g.boot_mapped && GbBusMachine.boot_mapped_at (absG g) a.toNat) with
        | true => GbConsole.byte_at (absG g).boot a.toNat
        | false => GbDmaMachine.cart_byte (absG g) a.toNat) := rfl
  rw [e, m, c]
  unfold boot_read
  have b : GbConsole.byte_at (absG g).boot a.toNat = (g.boot.get! a.toNat).toNat := byte_get _ _
  rw [b]
  dsimp only
  cases g.boot_mapped
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, if_false, Bool.true_and]
    generalize (if g.boot.size > 0x100 then
        decide (a.toNat < 0x100) || (decide (a.toNat ≥ 0x200) && decide (a.toNat < g.boot.size))
      else decide (a.toNat < g.boot.size)) = mapped
    cases mapped <;> rfl

theorem read_io_link (g : Gb P A) (a : UInt16) (lo : 65280 ≤ a.toNat) (hi : a.toNat < 65408) :
    GbConsole.read_io (GbBusMachine.io_of (apuOf A) (absG g) a.toNat) a.toNat =
      (read_io g a).toNat := by
  rw [read_io_eq g a lo hi]
  have s : GbBusMachine.io_of (apuOf A) (absG g) a.toNat =
      { absIo g a with
        irq_reg := (GbIrq.register_read (Timer.absTimer g.timer) g.iflag.toNat g.ie.toNat a.toNat) } := by
    unfold GbBusMachine.io_of absIo
    have j : GbConsole.joypad_read (absJoypad g.joypad) = g.joypad.read.toNat :=
      (joypad_read_eq g.joypad).symm
    have sc : GbConsole.read_sc (absSerial g.serial) g.cgb_mode = (g.serial.read_sc g.cgb_mode).toNat :=
      (read_sc_eq g.serial g.cgb_mode).symm
    have k1 : GbDma.read_key1 (g.config.model == .Cgb) g.double_speed g.speed_armed
        = (read_key1 g).toNat := (Dma.read_key1_eq g).symm
    show ({ cgb_hw := g.config.is_cgb, cgb_mode := g.cgb_mode,
            joyp := GbConsole.joypad_read (absJoypad g.joypad), sb := g.serial.sb.toNat,
            sc := GbConsole.read_sc (absSerial g.serial) g.cgb_mode,
            irq_reg := GbIrq.register_read (Timer.absTimer g.timer) g.iflag.toNat g.ie.toNat a.toNat,
            dma_reg := g.dma.reg.toNat, key0 := g.key0.toNat,
            key1 := GbDma.read_key1 (g.config.model == .Cgb) g.double_speed g.speed_armed,
            hdma5 := g.hdma.ff55.toNat, rp := g.rp.toNat, svbk := g.svbk.toNat, ff72 := g.ff72.toNat,
            ff73 := g.ff73.toNat, ff74 := g.ff74.toNat, ff75 := g.ff75.toNat,
            pcm12 := (ApuPort.pcm12 g.apu).toNat,
            pcm34 := (ApuPort.pcm34 g.apu).toNat } : GbConsole.GbIoCore) = _
    rw [j, sc, k1]
  rw [s]
  unfold GbConsole.read_io
  cases h : GbConsole.irq_address a.toNat
  · simp only [h]
    rfl
  · have r : GbIrq.register_read (Timer.absTimer g.timer) g.iflag.toNat g.ie.toNat a.toNat
        = (absIo g a).irq_reg := by
      have m : a = 0xFF04 ∨ a = 0xFF05 ∨ a = 0xFF06 ∨ a = 0xFF07 ∨ a = 0xFF0F := by
        have e : a.toNat = 65284 ∨ a.toNat = 65285 ∨ a.toNat = 65286 ∨ a.toNat = 65287 ∨
            a.toNat = 65295 := by
          simp only [GbConsole.irq_address, Bool.or_eq_true] at h
          rcases h with (((h | h) | h) | h) | h <;>
            first
              | exact Or.inl (Nat.eq_of_beq_eq_true h)
              | exact Or.inr (Or.inl (Nat.eq_of_beq_eq_true h))
              | exact Or.inr (Or.inr (Or.inl (Nat.eq_of_beq_eq_true h)))
              | exact Or.inr (Or.inr (Or.inr (Or.inl (Nat.eq_of_beq_eq_true h))))
              | exact Or.inr (Or.inr (Or.inr (Or.inr (Nat.eq_of_beq_eq_true h))))
        rcases e with e | e | e | e | e
        · exact Or.inl (UInt16.toNat_inj.mp e)
        · exact Or.inr (Or.inl (UInt16.toNat_inj.mp e))
        · exact Or.inr (Or.inr (Or.inl (UInt16.toNat_inj.mp e)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (UInt16.toNat_inj.mp e))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (UInt16.toNat_inj.mp e))))
      rcases m with rfl | rfl | rfl | rfl | rfl
      · exact (Ratboy.Timer.div_abs g.timer).symm
      · rfl
      · rfl
      · exact (Ratboy.Timer.read_tac_abs g.timer).symm
      · show Nat.lor 224 g.iflag.toNat = (0xE0 ||| g.iflag).toNat
        rw [UInt8.toNat_or]; rfl
    rw [r]

theorem read_high_link (g : Gb P A) (a : UInt16) (lo : 65280 ≤ a.toNat) :
    GbBusMachine.read_high (apuOf A) (absG g) a.toNat = (read_high g a).toNat := by
  have h1 : Nat.ble 65408 a.toNat = decide (a ≥ 0xFF80) := (decide_le16 0xFF80 a).symm
  have h2 : Nat.blt a.toNat 65535 = decide (a < 0xFFFF) := (decide_lt16 a 0xFFFF).symm
  have h3 : Nat.beq a.toNat 65535 = (a == 0xFFFF) := beq16 a 0xFFFF
  have h4 : Nat.ble 65296 a.toNat = decide (a ≥ 0xFF10) := (decide_le16 0xFF10 a).symm
  have h5 : Nat.blt a.toNat 65344 = decide (a < 0xFF40) := (decide_lt16 a 0xFF40).symm
  have e : GbBusMachine.read_high (apuOf A) (absG g) a.toNat =
      (match (Nat.ble 65408 a.toNat && Nat.blt a.toNat 65535) with
        | true => GbConsole.byte_at (absG g).hram (a.toNat - 65408)
        | false => match Nat.beq a.toNat 65535 with
          | true => (absG g).ie
          | false => match (Nat.ble 65296 a.toNat && Nat.blt a.toNat 65344) with
            | true => (apuOf A).read (absG g).apu a.toNat
            | false => GbConsole.read_io (GbBusMachine.io_of (apuOf A) (absG g) a.toNat) a.toNat) := rfl
  rw [e, h1, h2, h3, h4, h5]
  unfold read_high
  cases c1 : (decide (a ≥ 0xFF80) && decide (a < 0xFFFF))
  · simp only [Bool.false_eq_true, if_false]
    cases c2 : (a == 0xFFFF)
    · simp only [Bool.false_eq_true, if_false]
      cases c3 : (decide (a ≥ 0xFF10) && decide (a < 0xFF40))
      · simp only [Bool.false_eq_true, if_false]
        have hi : a.toNat < 65408 := by
          have n2 : ¬ (a = 0xFFFF) := by
            intro k; rw [k] at c2; exact absurd c2 (by decide)
          have nb : a.toNat ≠ 65535 := fun k => n2 (UInt16.toNat_inj.mp k)
          have := a.toNat_lt
          rcases Bool.and_eq_false_iff.mp c1 with c | c
          · have := of_decide_eq_false c
            rw [ge_iff_le, UInt16.le_iff_toNat_le] at this
            have z : (0xFF80 : UInt16).toNat = 65408 := rfl
            omega
          · have := of_decide_eq_false c
            rw [UInt16.lt_iff_toNat_lt] at this
            have z : (0xFFFF : UInt16).toNat = 65535 := rfl
            omega
        exact read_io_link g a lo hi
      · simp only [if_true]
        show (ApuPort.read g.apu (UInt16.ofNat a.toNat)).toNat = _
        rw [a16]
    · simp only [if_true]; rfl
  · simp only [if_true]
    have s : a.toNat - 65408 = (a - 0xFF80).toNat := by
      have le : (0xFF80 : UInt16) ≤ a := of_decide_eq_true (Bool.and_eq_true _ _ ▸ c1).1
      rw [UInt16.toNat_sub_of_le _ _ le]; rfl
    show GbConsole.byte_at (absG g).hram (a.toNat - 65408) = _
    rw [s]
    exact byte_get _ _

theorem unusable_echo_eq (a : UInt16) :
    (unusable_echo a).toNat = GbBusMachine.unusable_echo a.toNat := by
  unfold unusable_echo GbBusMachine.unusable_echo
  dsimp only
  have f : (4 : UInt8).toNat % 8 = 4 := rfl
  rw [UInt8.toNat_or, UInt8.toNat_shiftRight, UInt8.toNat_and, UInt16.toNat_toUInt8, f,
    Nat.shiftRight_eq_div_pow]
  rfl

theorem read_other_link (g : Gb P A) (a : UInt16) :
    GbBusMachine.read_other (apuOf A) (absG g) a.toNat = (read_other g a).toNat := by
  have e : GbBusMachine.read_other (apuOf A) (absG g) a.toNat =
      (match Nat.blt a.toNat 32768 with
        | true => GbBusMachine.rom_byte (absG g) a.toNat
        | false => match Nat.blt a.toNat 49152 with
          | true => GbDmaMachine.cart_byte (absG g) a.toNat
          | false => match Nat.blt a.toNat 65024 with
            | true => GbConsole.byte_at (absG g).wram (GbConsole.wram_index a.toNat (absG g).cgb_mode
                (absG g).svbk (List.length (absG g).wram))
            | false => match Nat.blt a.toNat 65280 with
              | true => GbBusMachine.read_unusable (absG g) a.toNat
              | false => GbBusMachine.read_high (apuOf A) (absG g) a.toNat) := rfl
  have h1 : Nat.blt a.toNat 32768 = decide (a < 0x8000) := (decide_lt16 a 0x8000).symm
  have h2 : Nat.blt a.toNat 49152 = decide (a < 0xC000) := (decide_lt16 a 0xC000).symm
  have h3 : Nat.blt a.toNat 65024 = decide (a < 0xFE00) := (decide_lt16 a 0xFE00).symm
  have h4 : Nat.blt a.toNat 65280 = decide (a < 0xFF00) := (decide_lt16 a 0xFF00).symm
  rw [e, h1, h2, h3, h4]
  unfold read_other
  by_cases c1 : a < 0x8000
  · rw [decide_eq_true c1, if_pos c1]; exact rom_byte_link g a
  rw [decide_eq_false c1, if_neg c1]; dsimp only
  by_cases c2 : a < 0xC000
  · rw [decide_eq_true c2, if_pos c2]; exact cart_byte_link g a
  rw [decide_eq_false c2, if_neg c2]; dsimp only
  by_cases c3 : a < 0xFE00
  · rw [decide_eq_true c3, if_pos c3]
    have l : List.length (absG g).wram = g.wram.size := Cart.bytes_length _
    show GbConsole.byte_at (Cart.bytes g.wram) (GbConsole.wram_index a.toNat g.cgb_mode g.svbk.toNat
      (List.length (absG g).wram)) = _
    rw [l, ← wram_index_eq]
    exact byte_get _ _
  rw [decide_eq_false c3, if_neg c3]; dsimp only
  by_cases c4 : a < 0xFF00
  · rw [decide_eq_true c4, if_pos c4]
    unfold read_unusable GbBusMachine.read_unusable
    dsimp only
    have rv : ¬ (g.config.revision ≥ 5) := by
      unfold PowerOn.revision; split <;> decide
    have ag : (absG g).config.agb = g.config.is_agb := rfl
    cases m : g.config.model
    · have : (absG g).config.cgb = false := by
        show (g.config.model == Model.Cgb) = false
        rw [m]; rfl
      rw [this]; rfl
    · have : (absG g).config.cgb = true := by
        show (g.config.model == Model.Cgb) = true
        rw [m]; rfl
      rw [this, ag]
      dsimp only
      cases g.config.is_agb
      · rw [if_neg Bool.false_ne_true, if_neg rv]
        have ui := unusable_link a
        rw [ui]
        exact byte_get _ _
      · rw [if_pos rfl]
        exact (unusable_echo_eq a).symm
  · rw [decide_eq_false c4, if_neg c4]; dsimp only
    refine read_high_link g a ?_
    rw [UInt16.lt_iff_toNat_lt] at c4
    have z : (0xFF00 : UInt16).toNat = 65280 := rfl
    omega


/-! ## A read with no conflict -/

theorem hidden_link (g : Gb P A) (a : UInt16) :
    GbBusMachine.hidden (absG g) a.toNat = compat_hidden g a := (compat_hidden_eq g a).symm

private theorem unusable_range_link (a : UInt16) :
    GbBusMachine.unusable_range a.toNat = (a ≥ 0xFEA0 && a < 0xFF00) := by
  have h1 : Nat.ble 65184 a.toNat = decide (a ≥ 0xFEA0) := (decide_le16 0xFEA0 a).symm
  have h2 : Nat.blt a.toNat 65280 = decide (a < 0xFF00) := (decide_lt16 a 0xFF00).symm
  show (Nat.ble 65184 a.toNat && Nat.blt a.toNat 65280) = _
  rw [h1, h2]

theorem read_plain_link (g : Gb P A) (a : UInt16) :
    absG (read_plain g a).1 = GbBusMachine.read_plain (coreOf P) (absG g) a.toNat := by
  have e : GbBusMachine.read_plain (coreOf P) (absG g) a.toNat =
      (match GbBusMachine.hidden (absG g) a.toNat with
        | true => absG g
        | false => match GbConsole.ppu_owned a.toNat with
          | true => GbBusMachine.ppu_read (coreOf P) (absG g) a.toNat
          | false => match GbBusMachine.unusable_range a.toNat with
            | true => GbBusMachine.oam_read_asked (coreOf P) (absG g)
            | false => absG g) := rfl
  rw [e, hidden_link, ← ppu_owned_eq, unusable_range_link]
  unfold read_plain
  cases compat_hidden g a
  · simp only [Bool.false_eq_true, if_false]
    cases ppu_owned a
    · simp only [Bool.false_eq_true, if_false]
      cases (a ≥ 0xFEA0 && a < 0xFF00)
      · simp only [Bool.false_eq_true, if_false]
      · simp only [if_true]
        cases (PpuPort.oam_read_blocked g.ppu).2 <;> rfl
    · simp only [if_true]
      show _ = { absG g with ppu := (PpuPort.read g.ppu (UInt16.ofNat a.toNat)).1 }
      rw [a16]; rfl
  · rfl

/-- `Gb::peek`'s specification is the model's `peek_plain`. -/
theorem peek_plain_link (g : Gb P A) (a : UInt16) :
    GbBusMachine.peek_plain (coreOf P) (apuOf A) (absG g) a.toNat = (peek_plain g a).toNat := by
  have e : GbBusMachine.peek_plain (coreOf P) (apuOf A) (absG g) a.toNat =
      (match GbBusMachine.hidden (absG g) a.toNat with
        | true => 255
        | false => match GbConsole.ppu_owned a.toNat with
          | true => (coreOf P).peek (absG g).ppu a.toNat
          | false => GbBusMachine.read_other (apuOf A) (absG g) a.toNat) := rfl
  rw [e, hidden_link, ← ppu_owned_eq, read_other_link]
  unfold peek_plain
  cases compat_hidden g a
  · simp only [Bool.false_eq_true, if_false]
    cases ppu_owned a
    · simp only [Bool.false_eq_true, if_false]
    · simp only [if_true]
      show (PpuPort.peek g.ppu (UInt16.ofNat a.toNat)).toNat = _
      rw [a16]
  · rfl

theorem read_plain_result_link (g : Gb P A) (a : UInt16) :
    GbBusMachine.read_plain_result (coreOf P) (apuOf A) (absG g) a.toNat =
      (read_plain g a).2.toNat := by
  have e : GbBusMachine.read_plain_result (coreOf P) (apuOf A) (absG g) a.toNat =
      (match GbBusMachine.hidden (absG g) a.toNat with
        | true => 255
        | false => match GbConsole.ppu_owned a.toNat with
          | true => (coreOf P).read_result (absG g).ppu a.toNat
          | false => match (GbBusMachine.unusable_range a.toNat &&
              (coreOf P).oam_read_blocked_result (absG g).ppu) with
            | true => 255
            | false => GbBusMachine.read_other (apuOf A)
                (GbBusMachine.read_plain (coreOf P) (absG g) a.toNat) a.toNat) := rfl
  rw [e, hidden_link, ← ppu_owned_eq, unusable_range_link, ← read_plain_link, read_other_link]
  unfold read_plain
  cases compat_hidden g a
  · simp only [Bool.false_eq_true, if_false]
    cases ppu_owned a
    · simp only [Bool.false_eq_true, if_false]
      cases (a ≥ 0xFEA0 && a < 0xFF00)
      · simp only [Bool.false_and, Bool.false_eq_true, if_false]
      · simp only [Bool.true_and, if_true]
        show (match (PpuPort.oam_read_blocked g.ppu).2 with | true => 255 | false => _) = _
        cases (PpuPort.oam_read_blocked g.ppu).2 <;> rfl
    · simp only [if_true]
      show (PpuPort.read g.ppu (UInt16.ofNat a.toNat)).2.toNat = _
      rw [a16]
  · rfl

/-- The bus reads the DMA copy makes agree with the model's. -/
theorem bus_agrees : BusAgrees P A (GbBusMachine.reads (coreOf P) (apuOf A)) :=
  { other := read_other_link
    plain := fun g a => (read_plain_link g a).symm
    result := read_plain_result_link }

/-! ## OAM DMA conflicts -/

theorem toBytes_bytes (b : ByteArray) : toBytes (Cart.bytes b) = b := by
  unfold toBytes Cart.bytes
  cases b with
  | mk d =>
    congr 1
    rw [List.map_map]
    have : (Nat.toUInt8 ∘ UInt8.toNat) = id := by
      funext x; exact Dma.ofNat_toNat x
    rw [this, List.map_id, Array.toArray_toList]

theorem set_oam_at_link (g : Gb P A) (i : Nat) (v : UInt8) :
    absG (Dma.set_oam_at g i v) = GbBusMachine.set_oam_at (portOf P) (absG g) i v.toNat := by
  have e : toBytes (List.set (Cart.bytes (PpuPort.oam g.ppu)) i v.toNat)
      = (PpuPort.oam g.ppu).set! i v := by
    rw [← Cart.bytes_set, toBytes_bytes]
  show _ = { absG g with
    ppu := PpuPort.set_oam g.ppu (toBytes (List.set (Cart.bytes (PpuPort.oam g.ppu)) i v.toNat)) }
  rw [e]; rfl

private theorem is_wram_link (s : DmaSrc) : GbBusMachine.is_wram_src (Dma.absSrc s) = (s == .Wram) := by
  cases s <;> rfl

private theorem is_vram_link (s : DmaSrc) : GbBusMachine.is_vram_src (Dma.absSrc s) = (s == .Vram) := by
  cases s <;> rfl

theorem conflict_wram_link (g : Gb P A) (a : UInt16) :
    GbBusMachine.conflict_wram (absG g) a.toNat = Dma.cgb_conflict_wram g a := by
  have l : List.length (absG g).wram = g.wram.size := Cart.bytes_length _
  have bit : Nat.beq (Nat.land (g.dma.reg.toNat / 16) 1) 0 = !((g.dma.reg >>> 4) &&& 1 != 0) := by
    have e : ((g.dma.reg >>> 4) &&& 1).toNat = Nat.land (g.dma.reg.toNat / 16) 1 := by
      rw [UInt8.toNat_and, UInt8.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
    rw [← e]
    show _ = !(!(((g.dma.reg >>> 4) &&& 1) == 0))
    rw [Bool.not_not, ← Gb.Hdma.beq8_nat]; rfl
  unfold GbBusMachine.conflict_wram Dma.cgb_conflict_wram
  dsimp only
  show GbConsole.wram_index (Nat.lor (match Nat.beq (Nat.land (g.dma.reg.toNat / 16) 1) 0 with
      | true => 49152 | false => 53248) (Nat.land a.toNat 4095)) g.cgb_mode g.svbk.toNat
      (List.length (absG g).wram) = _
  rw [bit, l]
  have q : ∀ c : Bool, Nat.lor (match !c with | true => 49152 | false => 53248) (Nat.land a.toNat 4095)
      = (((if c then 0xD000 else 0xC000) : UInt16) ||| (a &&& 0x0FFF)).toNat := by
    intro c
    cases c <;> (rw [UInt16.toNat_or, UInt16.toNat_and]; rfl)
  rw [q, ← wram_index_eq]

private theorem ge_C000 (a : UInt16) : Nat.ble 49152 a.toNat = decide (a ≥ 0xC000) :=
  (decide_le16 0xC000 a).symm

theorem conflict_read_link (g : Gb P A) (a : UInt16) :
    absG (Dma.conflict_read g a).1 = GbBusMachine.conflict_read (portOf P) (absG g) a.toNat ∧
      (Dma.conflict_read g a).2.toNat =
        GbBusMachine.conflict_read_result (portOf P) (absG g) a.toNat := by
  have c : GbBusMachine.conflict_from_wram (absG g) a.toNat =
      (g.config.is_cgb && g.dma.src != .Wram && decide (a ≥ 0xC000)) := by
    show (g.config.is_cgb && !(GbBusMachine.is_wram_src (Dma.absSrc g.dma.src)) &&
      Nat.ble 49152 a.toNat) = _
    rw [is_wram_link, ge_C000]; rfl
  have v : (g.config.is_cgb && GbBusMachine.is_vram_src (absG g).dma.src) =
      (g.config.is_cgb && g.dma.src == .Vram) := by
    show (g.config.is_cgb && GbBusMachine.is_vram_src (Dma.absSrc g.dma.src)) = _
    rw [is_vram_link]
  have e1 : GbBusMachine.conflict_read (portOf P) (absG g) a.toNat =
      (match GbBusMachine.conflict_from_wram (absG g) a.toNat with
        | true => absG g
        | false => match (g.config.is_cgb && GbBusMachine.is_vram_src (absG g).dma.src) with
          | true => GbBusMachine.set_oam_at (portOf P) (absG g) g.dma.pos.toNat 0
          | false => absG g) := rfl
  have e2 : GbBusMachine.conflict_read_result (portOf P) (absG g) a.toNat =
      (match GbBusMachine.conflict_from_wram (absG g) a.toNat with
        | true => GbConsole.byte_at (absG g).wram (GbBusMachine.conflict_wram (absG g) a.toNat)
        | false => GbConsole.byte_at (Cart.bytes (PpuPort.oam g.ppu)) g.dma.pos.toNat) := rfl
  rw [e1, e2, c, v, conflict_wram_link]
  unfold Dma.conflict_read
  dsimp only
  cases (g.config.is_cgb && g.dma.src != .Wram && decide (a ≥ 0xC000))
  · simp only [Bool.false_eq_true, if_false]
    cases (g.config.is_cgb && g.dma.src == .Vram)
    · simp only [Bool.false_eq_true, if_false]
      exact ⟨trivial, (byte_get _ _).symm⟩
    · simp only [if_true]
      exact ⟨set_oam_at_link g _ 0, (byte_get _ _).symm⟩
  · simp only [if_true]
    exact ⟨trivial, (byte_get _ _).symm⟩


theorem conflict_write_link (g : Gb P A) (a : UInt16) (v : UInt8) :
    absG (Dma.conflict_write g a v) =
      GbBusMachine.conflict_write (portOf P) (absG g) a.toNat v.toNat := by
  have low : Nat.blt a.toNat 49152 = decide (a < 0xC000) := (decide_lt16 a 0xC000).symm
  have e : GbBusMachine.conflict_write (portOf P) (absG g) a.toNat v.toNat =
      (match g.config.is_cgb with
      | true => match Nat.blt a.toNat 49152 with
        | true => GbBusMachine.set_oam_at (portOf P) (absG g) g.dma.pos.toNat
            (match GbBusMachine.is_vram_src (Dma.absSrc g.dma.src) with
              | true => 0 | false => v.toNat)
        | false => match GbBusMachine.is_wram_src (Dma.absSrc g.dma.src) with
          | true => absG g
          | false => { absG g with wram :=
              (GbConsole.put_at (absG g).wram (GbBusMachine.conflict_wram (absG g) a.toNat) v.toNat) }
      | false => GbBusMachine.set_oam_at (portOf P) (absG g) g.dma.pos.toNat
          (match GbBusMachine.is_wram_src (Dma.absSrc g.dma.src) with
            | true => Nat.land
                (GbConsole.byte_at (Cart.bytes (PpuPort.oam g.ppu)) g.dma.pos.toNat) v.toNat
            | false => v.toNat)) := rfl
  rw [e, low, is_vram_link, is_wram_link, conflict_wram_link]
  unfold Dma.conflict_write
  dsimp only
  cases g.config.is_cgb
  · simp only [Bool.false_eq_true, if_false]
    cases (g.dma.src == .Wram)
    · simp only [Bool.false_eq_true, if_false]
      exact set_oam_at_link g _ _
    · simp only [if_true]
      rw [set_oam_at_link, byte_get, UInt8.toNat_and]; rfl
  · simp only [if_true]
    by_cases c : a < 0xC000
    · rw [decide_eq_true c, if_pos c]
      dsimp only
      cases h : (g.dma.src == .Vram)
      · simp only [bne, h, Bool.not_false, if_true, Bool.false_eq_true, if_false]
        exact set_oam_at_link g _ v
      · simp only [bne, h, Bool.not_true, Bool.false_eq_true, if_false, if_true]
        exact set_oam_at_link g _ 0
    · rw [decide_eq_false c, if_neg c]
      dsimp only
      cases h : (g.dma.src == .Wram)
      · simp only [bne, h, Bool.not_false, if_true]
        have put : Cart.bytes (g.wram.set! (Dma.cgb_conflict_wram g a) v) =
            GbConsole.put_at (absG g).wram (Dma.cgb_conflict_wram g a) v.toNat := by
          rw [Cart.bytes_set]; rfl
        show { absG g with wram := Cart.bytes (g.wram.set! (Dma.cgb_conflict_wram g a) v) } = _
        rw [put]
      · simp only [bne, h, Bool.not_true, Bool.false_eq_true, if_false]

/-! ## HDMA's registers and the LCD switching on -/

private theorem write5_stop_link (g : Gb P A) (v : UInt8) :
    absG (Gb.Hdma.write5_stop g v) = GbBusMachine.write5_stop (portOf P) (absG g) v.toNat := by
  have h := Gb.Hdma.stopped_by_eq g v
  have c : Nat.beq (Nat.land v.toNat 128) 0 = (v &&& 0x80 == 0) := by
    rw [← Gb.Hdma.beq8_nat]; rfl
  have e : GbBusMachine.write5_stop (portOf P) (absG g) v.toNat =
      (match Nat.beq (Nat.land v.toNat 128) 0 with
        | true => match DmaPpu.hdma_enabled g.ppu with
          | true => { absG g with
              hdma := GbHdma.stopped_by (Gb.Hdma.absHdma g.hdma) v.toNat
              ppu := DmaPpu.disable_hdma g.ppu }
          | false => { absG g with hdma := GbHdma.stopped_by (Gb.Hdma.absHdma g.hdma) v.toNat }
        | false => { absG g with hdma := GbHdma.stopped_by (Gb.Hdma.absHdma g.hdma) v.toNat }) := rfl
  rw [e, ← h, c]
  unfold Gb.Hdma.write5_stop
  cases (v &&& 0x80 == 0)
  · simp only [Bool.false_eq_true, if_false]; rfl
  · simp only [if_true]
    cases DmaPpu.hdma_enabled g.ppu <;> rfl

private theorem write5_new_link (g : Gb P A) (v : UInt8) :
    absG (Gb.Hdma.write5_new g v) =
      GbBusMachine.write5_new (portOf P) (coreOf P) (absG g) v.toNat := by
  have c : Nat.beq (Nat.land v.toNat 128) 0 = !(v &&& 0x80 != 0) := by
    rw [← show (v &&& 0x80 == 0) = Nat.beq (Nat.land v.toNat 128) 0 from by
      rw [← Gb.Hdma.beq8_nat]; rfl]
    show _ = !(!(v &&& 0x80 == 0))
    rw [Bool.not_not]
  have e : GbBusMachine.write5_new (portOf P) (coreOf P) (absG g) v.toNat =
      (match Nat.beq (Nat.land v.toNat 128) 0 with
        | true => GbBusMachine.general_asked (absG g)
        | false => match DmaPpu.lcd_on g.ppu with
          | true => GbBusMachine.hblank_on (portOf P) (coreOf P) (absG g)
          | false => GbBusMachine.off_started (absG g)) := rfl
  rw [e, c]
  unfold Gb.Hdma.write5_new
  cases (v &&& 0x80 != 0)
  · simp only [Bool.false_eq_true, if_false, Bool.not_false]; rfl
  · simp only [if_true, Bool.not_true]
    cases DmaPpu.lcd_on g.ppu
    · simp only [Bool.false_eq_true, if_false]; rfl
    · simp only [if_true]
      exact poll_link _

theorem write5_link (g : Gb P A) (v : UInt8) :
    absG (Gb.Hdma.write5 g v) = GbBusMachine.write5 (portOf P) (coreOf P) (absG g) v.toNat := by
  have f : (v &&& 0x7F).toNat = Nat.land v.toNat 127 := by rw [UInt8.toNat_and]; rfl
  have t : GbBusMachine.ff55_taken (absG g) v.toNat =
      absG { g with hdma := { g.hdma with ff55 := v &&& 0x7F } } := by
    show _ = { absG g with hdma := Gb.Hdma.absHdma { g.hdma with ff55 := v &&& 0x7F } }
    unfold Gb.Hdma.absHdma
    dsimp only
    rw [f]; rfl
  have e : GbBusMachine.write5 (portOf P) (coreOf P) (absG g) v.toNat =
      (match (DmaPpu.hdma_enabled g.ppu || g.hdma.off_active) with
        | true => GbBusMachine.write5_stop (portOf P) (GbBusMachine.ff55_taken (absG g) v.toNat) v.toNat
        | false => GbBusMachine.write5_new (portOf P) (coreOf P)
            (GbBusMachine.ff55_taken (absG g) v.toNat) v.toNat) := rfl
  rw [e, t]
  unfold Gb.Hdma.write5
  dsimp only
  cases (DmaPpu.hdma_enabled g.ppu || g.hdma.off_active)
  · simp only [Bool.false_eq_true, if_false]; exact write5_new_link _ v
  · simp only [if_true]; exact write5_stop_link _ v

theorem hdma_write_link (g : Gb P A) (a : UInt16) (v : UInt8)
    (h : a = 0xFF51 ∨ a = 0xFF52 ∨ a = 0xFF53 ∨ a = 0xFF54 ∨ a = 0xFF55) :
    absG (Gb.Hdma.write g a v) =
      GbBusMachine.hdma_write (portOf P) (coreOf P) (absG g) a.toNat v.toNat := by
  have addr : ∀ b : UInt16, b = 0xFF51 ∨ b = 0xFF52 ∨ b = 0xFF53 ∨ b = 0xFF54 →
      absG (Gb.Hdma.write g b v) = { absG g with
        hdma := GbHdma.address (Gb.Hdma.absHdma g.hdma) b.toNat v.toNat } := by
    intro b hb
    have k := Gb.Hdma.address_eq g b v hb
    have shape : Gb.Hdma.write g b v = { g with hdma := (Gb.Hdma.write g b v).hdma } := by
      rcases hb with rfl | rfl | rfl | rfl <;> rfl
    rw [shape, ← k]
    rfl
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact addr _ (Or.inl rfl)
  · exact addr _ (Or.inr (Or.inl rfl))
  · exact addr _ (Or.inr (Or.inr (Or.inl rfl)))
  · exact addr _ (Or.inr (Or.inr (Or.inr rfl)))
  · exact write5_link g v

theorem lcd_turned_on_link (g : Gb P A) :
    absG (Gb.Hdma.lcd_turned_on g) =
      GbBusMachine.lcd_turned_on (portOf P) (coreOf P) (absG g) := by
  have e : GbBusMachine.lcd_turned_on (portOf P) (coreOf P) (absG g) =
      (match (g.hdma.off_active && DmaPpu.lcd_on g.ppu) with
        | true => GbBusMachine.hblank_on (portOf P) (coreOf P) (GbBusMachine.lcd_off_noted (absG g))
        | false => absG g) := rfl
  rw [e]
  unfold Gb.Hdma.lcd_turned_on
  cases (g.hdma.off_active && DmaPpu.lcd_on g.ppu)
  · simp only [Bool.false_eq_true, if_false]
  · simp only [if_true]
    exact poll_link _

/-! ## The register writes -/

theorem write_latch_link (g : Gb P A) (a : UInt16) (v : UInt8)
    (ha : a ∈ [0xFF4C, 0xFF4D, 0xFF56, 0xFF70, 0xFF72, 0xFF73, 0xFF74, 0xFF75]) :
    absG (write_io_high (Gb.Hdma.hooks) g a v) =
      GbBusMachine.write_latch (absG g) a.toNat v.toNat := by
  have k := write_latch_eq (Gb.Hdma.hooks) g a v ha
  have shape : write_io_high (Gb.Hdma.hooks) g a v =
      { g with
        key0 := (write_io_high (Gb.Hdma.hooks) g a v).key0
        speed_armed := (write_io_high (Gb.Hdma.hooks) g a v).speed_armed
        rp := (write_io_high (Gb.Hdma.hooks) g a v).rp
        svbk := (write_io_high (Gb.Hdma.hooks) g a v).svbk
        ff72 := (write_io_high (Gb.Hdma.hooks) g a v).ff72
        ff73 := (write_io_high (Gb.Hdma.hooks) g a v).ff73
        ff74 := (write_io_high (Gb.Hdma.hooks) g a v).ff74
        ff75 := (write_io_high (Gb.Hdma.hooks) g a v).ff75 } := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have e : write_io_high (Gb.Hdma.hooks) g 0xFF4C v = (if g.boot_mapped then { g with key0 := v } else g) := rfl
      rw [e]; split <;> rfl
    · have e : write_io_high (Gb.Hdma.hooks) g 0xFF4D v = (if g.cgb_mode then { g with speed_armed := v &&& 1 != 0 } else g) := rfl
      rw [e]; split <;> rfl
    · have e : write_io_high (Gb.Hdma.hooks) g 0xFF56 v = (if g.cgb_mode then { g with rp := v &&& 0xC1 } else g) := rfl
      rw [e]; split <;> rfl
    · have e : write_io_high (Gb.Hdma.hooks) g 0xFF70 v = (if g.cgb_mode then { g with svbk := v &&& 7 } else g) := rfl
      rw [e]; split <;> rfl
    · have e : write_io_high (Gb.Hdma.hooks) g 0xFF72 v = (if g.config.is_cgb then { g with ff72 := v } else g) := rfl
      rw [e]; split <;> rfl
    · have e : write_io_high (Gb.Hdma.hooks) g 0xFF73 v = (if g.config.is_cgb then { g with ff73 := v } else g) := rfl
      rw [e]; split <;> rfl
    · have e : write_io_high (Gb.Hdma.hooks) g 0xFF74 v = (if g.cgb_mode then { g with ff74 := v } else g) := rfl
      rw [e]; split <;> rfl
    · have e : write_io_high (Gb.Hdma.hooks) g 0xFF75 v = (if g.config.is_cgb then { g with ff75 := v &&& 0x70 } else g) := rfl
      rw [e]; split <;> rfl
  obtain ⟨k0, k1, k2, k3, k4, k5, k6, k7⟩ := k
  generalize write_io_high (Gb.Hdma.hooks) g a v = r at k0 k1 k2 k3 k4 k5 k6 k7 shape ⊢
  have m : absG { g with
        key0 := r.key0, speed_armed := r.speed_armed, rp := r.rp, svbk := r.svbk
        ff72 := r.ff72, ff73 := r.ff73, ff74 := r.ff74, ff75 := r.ff75 } =
      { absG g with
        key0 := r.key0.toNat, speed_armed := r.speed_armed, rp := r.rp.toNat, svbk := r.svbk.toNat
        ff72 := r.ff72.toNat, ff73 := r.ff73.toNat, ff74 := r.ff74.toNat, ff75 := r.ff75.toNat } := rfl
  rw [shape, m, k0, k1, k2, k3, k4, k5, k6, k7]
  rfl

theorem write_ff50_link (g : Gb P A) (v : UInt8) :
    absG (write_ff50 g v) = GbBusMachine.write_ff50 (portOf P) (absG g) v.toNat := by
  have bit : (v &&& 1 == 0) = Nat.beq (Nat.land v.toNat 1) 0 := by
    rw [← Gb.Hdma.beq8_nat, UInt8.toNat_and]; rfl
  have key : (g.key0 &&& 0x04 != 0) = !Nat.beq (Nat.land g.key0.toNat 4) 0 := by
    show (!(g.key0 &&& 0x04 == 0)) = _
    rw [← Gb.Hdma.beq8_nat, UInt8.toNat_and]; rfl
  have act : GbConsole.ff50_acts g.boot_mapped v.toNat = (g.boot_mapped && !(v &&& 1 == 0)) := by
    rw [bit]; rfl
  have e : GbBusMachine.write_ff50 (portOf P) (absG g) v.toNat =
      (match GbConsole.ff50_acts g.boot_mapped v.toNat with
        | true => GbBusMachine.unmapped (portOf P) (absG g) v.toNat
        | false => absG g) := rfl
  rw [e, act]
  unfold write_ff50
  cases hb : g.boot_mapped
  · simp
  · cases hv : (v &&& 1 == 0)
    · simp only [Bool.not_true, Bool.false_eq_true, if_false, Bool.not_false, Bool.true_and]
      have u : GbBusMachine.unmapped (portOf P) (absG g) v.toNat =
          { absG g with
            boot_mapped := false
            cgb_mode := GbConsole.ff50_mode g.boot_mapped v.toNat g.config.is_cgb g.key0.toNat g.cgb_mode
            ppu := PpuPort.set_compat g.ppu (GbConsole.ff50_compat g.config.is_cgb g.key0.toNat) } := rfl
      have compat : GbConsole.ff50_compat g.config.is_cgb g.key0.toNat
          = (g.config.is_cgb && g.key0 &&& 0x04 != 0) := by
        rw [key]; rfl
      have mode : GbConsole.ff50_mode g.boot_mapped v.toNat g.config.is_cgb g.key0.toNat g.cgb_mode
          = (g.config.is_cgb && !(g.config.is_cgb && g.key0 &&& 0x04 != 0)) := by
        dsimp only [GbConsole.ff50_mode]
        rw [act, hb, hv, key]; rfl
      rw [u, compat, mode]
      rfl
    · simp

theorem serial_write_link (g : Gb P A) (v : UInt8) :
    absG { g with serial := (g.serial.write_sc v g.cgb_mode g.timer.counter).1 } =
      GbBusMachine.serial_written (absG g) v.toNat := by
  show { absG g with serial := absSerial (g.serial.write_sc v g.cgb_mode g.timer.counter).1 } = _
  rw [write_sc_eq]
  rfl

theorem sb_write_link (g : Gb P A) (v : UInt8) :
    absG { g with serial := { g.serial with sb := v } } =
      GbBusMachine.sb_written (absG g) v.toNat := rfl

theorem dma_write_link (g : Gb P A) (v : UInt8) :
    absG (Dma.write g v) = GbBusMachine.dma_written (absG g) v.toNat := by
  have shape : Dma.write g v = { g with dma := (Dma.write g v).dma } := rfl
  rw [shape]
  show { absG g with dma := Dma.absDma (Dma.write g v).dma } = _
  rw [Dma.write_eq]
  rfl


/-! ## IF, the timer registers and IE -/

theorem latch_serial_g_link (g : Gb P A) (ahead : UInt32) :
    absG (write_if_serial g ahead) = GbClock.latch_serial_g (absG g) ahead.toNat := by
  have k := write_if_serial_abs g ahead
  have shape : write_if_serial g ahead =
      { g with serial := (write_if_serial g ahead).serial, iflag := (write_if_serial g ahead).iflag } := by
    unfold write_if_serial
    split <;> rfl
  generalize write_if_serial g ahead = r at k shape ⊢
  have m : absG { g with serial := r.serial, iflag := r.iflag } =
      { absG g with serial := absSerial r.serial, iflag := r.iflag.toNat } := rfl
  rw [shape, m, k.1, k.2.1]
  rfl

theorem write_if_timer_link (g : Gb P A) (ahead : UInt32)
    (h : (ahead + 1).toNat = GbIrq.write_if_lim g.double_speed) :
    absG (write_if_timer g ahead) =
      { absG g with timer := GbIrq.write_if_timer (absG g).timer (absG g).double_speed } := by
  have le : decide (g.timer.reload_t.toUInt32 ≤ ahead + 1) =
      decide (g.timer.reload_t.toNat ≤ GbIrq.write_if_lim g.double_speed) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, UInt32.le_iff_toNat_le, h,
      UInt8.toNat_toUInt32]
  have m := Gb.due_abs g.timer (GbIrq.write_if_lim g.double_speed)
  have e : GbIrq.write_if_timer (absG g).timer (absG g).double_speed =
      (match GbIrq.due (Timer.absTimer g.timer) (GbIrq.write_if_lim g.double_speed) with
        | true => { Timer.absTimer g.timer with irq_sent := true }
        | false => Timer.absTimer g.timer) := rfl
  rw [e, ← m, ← le]
  unfold write_if_timer
  dsimp only
  cases (g.timer.reload == .Overflowed && !g.timer.irq_sent &&
    decide (g.timer.reload_t.toUInt32 ≤ ahead + 1))
  · simp only [Bool.false_eq_true, if_false]; rfl
  · simp only [if_true]; rfl

theorem write_if_link (g : Gb P A) (v : UInt8) :
    absG (write_if (Gb.Hdma.hooks) g v) =
      GbBusMachine.write_if (portOf P) (coreOf P) (absG g) v.toNat := by
  let ahead : UInt32 := if g.double_speed then 2 else 1
  have an : ahead.toNat = GbIrq.write_if_ahead g.double_speed := by
    dsimp only [ahead]; cases g.double_speed <;> rfl
  have ab : ahead.toUInt8 = UInt8.ofNat (GbIrq.write_if_ahead g.double_speed) := by
    dsimp only [ahead]; cases g.double_speed <;> rfl
  have ds : (write_if_serial g ahead).double_speed = g.double_speed := by
    unfold write_if_serial; split <;> rfl
  have ds2 : (write_if_timer (write_if_serial g ahead) ahead).double_speed = g.double_speed := by
    unfold write_if_timer; dsimp only; split <;> exact ds
  have lim : (ahead + 1).toNat = GbIrq.write_if_lim (write_if_serial g ahead).double_speed := by
    rw [ds]; dsimp only [ahead]; cases g.double_speed <;> rfl
  have t := write_if_timer_link (write_if_serial g ahead) ahead lim
  rw [latch_serial_g_link, an] at t
  let g1 := write_if_timer (write_if_serial g ahead) ahead
  have sync : absG { g1 with ppu := PpuPort.sync_ahead g1.ppu ahead.toUInt8 } =
      GbBusMachine.if_synced (coreOf P) (absG g1) := by
    show _ = { absG g1 with ppu := (PpuPort.sync_ahead g1.ppu (UInt8.ofNat (GbIrq.write_if_ahead g1.double_speed))) }
    rw [show UInt8.ofNat (GbIrq.write_if_ahead g1.double_speed) = ahead.toUInt8 from by
      rw [ds2, ← ab]]
    rfl
  have e : GbBusMachine.write_if (portOf P) (coreOf P) (absG g) v.toNat =
      GbBusMachine.if_stored (GbClock.take_ppu_irqs (portOf P) (GbBusMachine.if_synced (coreOf P)
        (GbBusMachine.if_timed (GbClock.latch_serial_g (absG g)
          (GbIrq.write_if_ahead g.double_speed))))) v.toNat := rfl
  have t' : absG g1 = GbBusMachine.if_timed (GbClock.latch_serial_g (absG g)
      (GbIrq.write_if_ahead g.double_speed)) := t
  rw [e, ← t', ← sync, ← take_ppu_irqs_link]
  have f : (v &&& 0x1F).toNat = GbIrq.write_if_value v.toNat := by
    rw [UInt8.toNat_and]; rfl
  show { absG (Clock.take_ppu_irqs { g1 with ppu := PpuPort.sync_ahead g1.ppu ahead.toUInt8 }) with
      ppu_irq_hold := 0, iflag := (v &&& 0x1F).toNat } = _
  rw [f]
  rfl

theorem div_written_link (g : Gb P A) (v : UInt8) (out : Output) :
    absG (write_div g) = GbBusMachine.div_written (apuOf A) (absG g) := by
  have k := write_timer_regs_abs (Gb.Hdma.hooks) g v out 0xFF04 (Or.inl rfl)
  have e : (write_io_low (Gb.Hdma.hooks) g 0xFF04 v out).1 = write_div g := rfl
  rw [e] at k
  dsimp only at k
  have shape : write_div g =
      { g with
        timer := (write_div g).timer
        iflag := (write_div g).iflag
        apu := ApuPort.div_reset g.apu
        serial := g.serial.div_reset } := rfl
  have i : GbIrq.written_if g.iflag.toNat (Timer.absTimer g.timer) (0xFF04 : UInt16).toNat v.toNat =
      GbIrq.written_if g.iflag.toNat (Timer.absTimer g.timer) 65284 0 := rfl
  have t : GbIrq.written_timer (Timer.absTimer g.timer) g.double_speed g.config.is_agb
      (0xFF04 : UInt16).toNat v.toNat
      = GbTimer.write_div (Timer.absTimer g.timer) := rfl
  rw [t, i] at k
  generalize (write_div g).timer = tm at k shape
  generalize (write_div g).iflag = fl at k shape
  have m : absG { g with
        timer := tm
        iflag := fl
        apu := ApuPort.div_reset g.apu
        serial := g.serial.div_reset } =
      { absG g with
        timer := Timer.absTimer tm
        iflag := fl.toNat
        apu := ApuPort.div_reset g.apu
        serial := absSerial g.serial.div_reset } := rfl
  rw [shape, m, k.1, k.2.2.1, div_reset_eq]
  rfl

theorem timer_written_link (g : Gb P A) (v : UInt8) (out : Output) (a : UInt16)
    (ha : a = 0xFF05 ∨ a = 0xFF06 ∨ a = 0xFF07) :
    absG (write_io_low (Gb.Hdma.hooks) g a v out).1 =
      GbBusMachine.timer_written (absG g) a.toNat v.toNat := by
  have h4 : a = 0xFF04 ∨ a = 0xFF05 ∨ a = 0xFF06 ∨ a = 0xFF07 := Or.inr ha
  have k := write_timer_regs_abs (Gb.Hdma.hooks) g v out a h4
  dsimp only at k
  have shape : (write_io_low (Gb.Hdma.hooks) g a v out).1 =
      { g with
        timer := (write_io_low (Gb.Hdma.hooks) g a v out).1.timer
        iflag := (write_io_low (Gb.Hdma.hooks) g a v out).1.iflag } := by
    rcases ha with rfl | rfl | rfl <;> rfl
  have ie : GbIrq.written_ie g.ie.toNat a.toNat v.toNat = g.ie.toNat := by
    rcases ha with rfl | rfl | rfl <;> rfl
  generalize (write_io_low (Gb.Hdma.hooks) g a v out).1 = r at k shape ⊢
  have m : absG { g with timer := r.timer, iflag := r.iflag } =
      { absG g with timer := Timer.absTimer r.timer, iflag := r.iflag.toNat } := rfl
  rw [shape, m, k.1, k.2.2.1]
  unfold GbBusMachine.timer_written
  show _ = { absG g with
      timer := GbIrq.written_timer (Timer.absTimer g.timer) g.double_speed g.config.is_agb a.toNat v.toNat
      iflag := GbIrq.written_if g.iflag.toNat (Timer.absTimer g.timer) a.toNat v.toNat
      ie := GbIrq.written_ie g.ie.toNat a.toNat v.toNat }
  rw [ie]
  rfl

theorem ie_written_link (g : Gb P A) (v : UInt8) :
    absG { g with ie := v } = GbBusMachine.timer_written (absG g) 65535 v.toNat := rfl

/-! ## `write_plain` -/

theorem write_unusable_link (g : Gb P A) (a : UInt16) (v : UInt8) :
    absG (write_unusable g a v) =
      GbBusMachine.write_unusable (coreOf P) (absG g) a.toNat v.toNat := by
  have ui := unusable_link a
  have rv : g.config.revision < 5 := by
    unfold PowerOn.revision; split <;> decide
  have e : GbBusMachine.write_unusable (coreOf P) (absG g) a.toNat v.toNat =
      (match (g.config.model == Model.Cgb && !g.config.is_agb) with
        | true => match (PpuPort.oam_write_blocked g.ppu).2 with
          | true => GbBusMachine.unusable_asked (coreOf P) (absG g)
          | false => { GbBusMachine.unusable_asked (coreOf P) (absG g) with
              fea0 := GbConsole.put_at (absG g).fea0 (GbConsole.unusable_index a.toNat) v.toNat }
        | false => absG g) := rfl
  have put : Cart.bytes (g.fea0.set! (unusable_index a) v) =
      GbConsole.put_at (absG g).fea0 (GbConsole.unusable_index a.toNat) v.toNat := by
    rw [Cart.bytes_set, ui]; rfl
  rw [e, ← put]
  unfold write_unusable
  cases h : (g.config.model == Model.Cgb && !g.config.is_agb)
  · simp only [Bool.false_and, Bool.false_eq_true, if_false]
  · simp only [Bool.true_and, rv, decide_true, if_true]
    cases (PpuPort.oam_write_blocked g.ppu).2 <;> rfl

theorem wram_written_link (g : Gb P A) (a : UInt16) (v : UInt8) :
    absG { g with wram := g.wram.set! (wram_index g a) v } =
      GbBusMachine.wram_written (absG g) a.toNat v.toNat := by
  have l : List.length (absG g).wram = g.wram.size := Cart.bytes_length _
  have put : Cart.bytes (g.wram.set! (wram_index g a) v) =
      GbConsole.put_at (absG g).wram (GbConsole.wram_index a.toNat (absG g).cgb_mode (absG g).svbk
        (List.length (absG g).wram)) v.toNat := by
    rw [Cart.bytes_set, l, wram_index_eq]; rfl
  show { absG g with wram := Cart.bytes (g.wram.set! (wram_index g a) v) } = _
  rw [put]; rfl

theorem hram_written_link (g : Gb P A) (a : UInt16) (v : UInt8) (h : 0xFF80 ≤ a) :
    absG { g with hram := g.hram.set! (a - 0xFF80).toNat v } =
      GbBusMachine.hram_written (absG g) a.toNat v.toNat := by
  have s : (a - 0xFF80).toNat = a.toNat - 65408 := by
    rw [UInt16.toNat_sub_of_le _ _ h]; rfl
  have put : Cart.bytes (g.hram.set! (a - 0xFF80).toNat v) =
      GbConsole.put_at (absG g).hram (a.toNat - 65408) v.toNat := by
    rw [Cart.bytes_set, s]; rfl
  show { absG g with hram := Cart.bytes (g.hram.set! (a - 0xFF80).toNat v) } = _
  rw [put]; rfl

theorem cart_written_link (g : Gb P A) (a : UInt16) (v : UInt8) :
    absG { g with cart := g.cart.write a v } =
      GbBusMachine.cart_written (absG g) a.toNat v.toNat := by
  show { absG g with cart := Cart.absCart (g.cart.write a v) } = _
  rw [Cart.write_abs]; rfl

theorem ppu_written_link (g : Gb P A) (a : UInt16) (v : UInt8) :
    absG { g with ppu := PpuPort.write g.ppu a v } =
      GbBusMachine.ppu_written (coreOf P) (absG g) a.toNat v.toNat := by
  show _ = { absG g with ppu := PpuPort.write g.ppu (UInt16.ofNat a.toNat) (UInt8.ofNat v.toNat) }
  rw [a16, a8]; rfl

theorem apu_written_link (g : Gb P A) (a : UInt16) (v : UInt8) :
    absG { g with apu := ApuPort.write g.apu a v } =
      { absG g with apu := (apuOf A).write (absG g).apu a.toNat v.toNat } := by
  show _ = { absG g with apu := ApuPort.write g.apu (UInt16.ofNat a.toNat) (UInt8.ofNat v.toNat) }
  rw [a16, a8]; rfl


/-! ## The I/O registers, `write_plain`, `cpu_read`, `cpu_write` -/

theorem write_io_link (g : Gb P A) (a : UInt16) (v : UInt8) (out : Output)
    (lo : 65280 ≤ a.toNat) :
    absG (write_io (Gb.Hdma.hooks) g a v out).1 =
      GbBusMachine.write_io (portOf P) (coreOf P) (apuOf A) (absG g) a.toNat v.toNat := by
  by_cases h0 : a = 0xFF00
  · subst h0; exact joypad_write_link g v
  by_cases h1 : a = 0xFF01
  · subst h1; exact sb_write_link g v
  by_cases h2 : a = 0xFF02
  · subst h2; exact serial_write_link g v
  by_cases h4 : a = 0xFF04
  · subst h4; exact div_written_link g v out
  by_cases h5 : a = 0xFF05
  · subst h5; exact timer_written_link g v out 0xFF05 (Or.inl rfl)
  by_cases h6 : a = 0xFF06
  · subst h6; exact timer_written_link g v out 0xFF06 (Or.inr (Or.inl rfl))
  by_cases h7 : a = 0xFF07
  · subst h7; exact timer_written_link g v out 0xFF07 (Or.inr (Or.inr rfl))
  by_cases hf : a = 0xFF0F
  · subst hf; exact write_if_link g v
  have nl : is_low_io a = false := by
    have n : ∀ b : UInt16, a ≠ b → a.toNat ≠ b.toNat := fun b h k => h (UInt16.toNat_inj.mp k)
    unfold is_low_io
    rw [Bool.eq_false_iff]
    intro c
    rw [List.contains_iff_mem] at c
    simp only [List.mem_cons, List.not_mem_nil, or_false] at c
    rcases c with c | c | c | c | c | c | c | c
    · exact n _ h0 c
    · exact n _ h1 c
    · exact n _ h2 c
    · exact n _ h4 c
    · exact n _ h5 c
    · exact n _ h6 c
    · exact n _ h7 c
    · exact n _ hf c
  have w : (write_io (Gb.Hdma.hooks) g a v out).1 = write_io_high (Gb.Hdma.hooks) g a v := by
    unfold write_io
    rw [nl]; rfl
  rw [w]
  by_cases h46 : a = 0xFF46
  · subst h46; exact dma_write_link g v
  by_cases hl : a ∈ [0xFF4C, 0xFF4D, 0xFF56, 0xFF70, 0xFF72, 0xFF73, 0xFF74, 0xFF75]
  · rw [write_latch_link g a v hl]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  by_cases h50 : a = 0xFF50
  · subst h50; exact write_ff50_link g v
  by_cases hh : a = 0xFF51 ∨ a = 0xFF52 ∨ a = 0xFF53 ∨ a = 0xFF54 ∨ a = 0xFF55
  · have e : write_io_high (Gb.Hdma.hooks) g a v =
        (if g.cgb_mode then Gb.Hdma.write g a v else g) := by
      rcases hh with rfl | rfl | rfl | rfl | rfl <;> rfl
    have s : GbBusMachine.write_io (portOf P) (coreOf P) (apuOf A) (absG g) a.toNat v.toNat =
        (match g.cgb_mode with
          | true => GbBusMachine.hdma_write (portOf P) (coreOf P) (absG g) a.toNat v.toNat
          | false => absG g) := by
      rcases hh with rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [e, s]
    cases g.cgb_mode
    · simp only [Bool.false_eq_true, if_false]
    · simp only [if_true]; exact hdma_write_link g a v hh
  · have n : ∀ b : UInt16, a ≠ b → Nat.beq a.toNat b.toNat = false := fun b h => by
      rw [beq16]; exact beq_eq_false_iff_ne.mpr h
    have nl' : ∀ b ∈ [(0xFF4C : UInt16), 0xFF4D, 0xFF56, 0xFF70, 0xFF72, 0xFF73, 0xFF74, 0xFF75],
        a ≠ b := fun b hb k => hl (k ▸ hb)
    have nh : a ≠ 0xFF51 ∧ a ≠ 0xFF52 ∧ a ≠ 0xFF53 ∧ a ≠ 0xFF54 ∧ a ≠ 0xFF55 :=
      ⟨fun k => hh (Or.inl k), fun k => hh (Or.inr (Or.inl k)),
        fun k => hh (Or.inr (Or.inr (Or.inl k))), fun k => hh (Or.inr (Or.inr (Or.inr (Or.inl k)))),
        fun k => hh (Or.inr (Or.inr (Or.inr (Or.inr k))))⟩
    have irq : GbBusMachine.is_irq_port a.toNat = false := by
      show (Nat.beq a.toNat (0xFF04 : UInt16).toNat || Nat.beq a.toNat (0xFF05 : UInt16).toNat ||
        Nat.beq a.toNat (0xFF06 : UInt16).toNat || Nat.beq a.toNat (0xFF07 : UInt16).toNat ||
        Nat.beq a.toNat (0xFF0F : UInt16).toNat) = false
      rw [n _ h4, n _ h5, n _ h6, n _ h7, n _ hf]; rfl
    have latch : GbBusMachine.is_latch_port a.toNat = false := by
      have r : (Nat.ble 65394 a.toNat && Nat.ble a.toNat 65397) = false := by
        rw [Bool.eq_false_iff]
        intro c
        rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at c
        have d : ∀ b : UInt16, a ≠ b → a.toNat ≠ b.toNat := fun b h k => h (UInt16.toNat_inj.mp k)
        have d2 := d 0xFF72 (nl' _ (by decide))
        have d3 := d 0xFF73 (nl' _ (by decide))
        have d4 := d 0xFF74 (nl' _ (by decide))
        have d5 := d 0xFF75 (nl' _ (by decide))
        have z2 : (0xFF72 : UInt16).toNat = 65394 := rfl
        have z3 : (0xFF73 : UInt16).toNat = 65395 := rfl
        have z4 : (0xFF74 : UInt16).toNat = 65396 := rfl
        have z5 : (0xFF75 : UInt16).toNat = 65397 := rfl
        omega
      show (Nat.beq a.toNat (0xFF4C : UInt16).toNat || Nat.beq a.toNat (0xFF4D : UInt16).toNat ||
        Nat.beq a.toNat (0xFF56 : UInt16).toNat || Nat.beq a.toNat (0xFF70 : UInt16).toNat ||
        (Nat.ble 65394 a.toNat && Nat.ble a.toNat 65397)) = false
      rw [n _ (nl' _ (by decide)), n _ (nl' _ (by decide)), n _ (nl' _ (by decide)),
        n _ (nl' _ (by decide)), r]
      rfl
    have hdp : GbBusMachine.is_hdma_port a.toNat = false := by
      show (Nat.ble 65361 a.toNat && Nat.ble a.toNat 65365) = false
      rw [Bool.eq_false_iff]
      intro c
      rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at c
      have d : ∀ b : UInt16, a ≠ b → a.toNat ≠ b.toNat := fun b h k => h (UInt16.toNat_inj.mp k)
      have d1 := d _ nh.1
      have d2 := d _ nh.2.1
      have d3 := d _ nh.2.2.1
      have d4 := d _ nh.2.2.2.1
      have d5 := d _ nh.2.2.2.2
      have z1 : (0xFF51 : UInt16).toNat = 65361 := rfl
      have z2 : (0xFF52 : UInt16).toNat = 65362 := rfl
      have z3 : (0xFF53 : UInt16).toNat = 65363 := rfl
      have z4 : (0xFF54 : UInt16).toNat = 65364 := rfl
      have z5 : (0xFF55 : UInt16).toNat = 65365 := rfl
      omega
    have s : GbBusMachine.write_io (portOf P) (coreOf P) (apuOf A) (absG g) a.toNat v.toNat =
        absG g := by
      have e : GbBusMachine.write_io (portOf P) (coreOf P) (apuOf A) (absG g) a.toNat v.toNat =
          (match Nat.beq a.toNat 65280 with
          | true => GbBusMachine.joypad_write (absG g) v.toNat
          | false => match Nat.beq a.toNat 65281 with
          | true => GbBusMachine.sb_written (absG g) v.toNat
          | false => match Nat.beq a.toNat 65282 with
          | true => GbBusMachine.serial_written (absG g) v.toNat
          | false => match GbBusMachine.is_irq_port a.toNat with
          | true => GbBusMachine.write_irq_register (portOf P) (coreOf P) (apuOf A) (absG g) a.toNat v.toNat
          | false => match Nat.beq a.toNat 65350 with
          | true => GbBusMachine.dma_written (absG g) v.toNat
          | false => match GbBusMachine.is_latch_port a.toNat with
          | true => GbBusMachine.write_latch (absG g) a.toNat v.toNat
          | false => match Nat.beq a.toNat 65360 with
          | true => GbBusMachine.write_ff50 (portOf P) (absG g) v.toNat
          | false => match GbBusMachine.is_hdma_port a.toNat with
          | true => GbBusMachine.write_hdma_port (portOf P) (coreOf P) (absG g) a.toNat v.toNat
          | false => absG g) := rfl
      have a0 : Nat.beq a.toNat 65280 = false := n 0xFF00 h0
      have a1 : Nat.beq a.toNat 65281 = false := n 0xFF01 h1
      have a2 : Nat.beq a.toNat 65282 = false := n 0xFF02 h2
      have a46 : Nat.beq a.toNat 65350 = false := n 0xFF46 h46
      have a50 : Nat.beq a.toNat 65360 = false := n 0xFF50 h50
      rw [e, a0, a1, a2, irq, a46, latch, a50, hdp]
    have m : write_io_high (Gb.Hdma.hooks) g a v = g := by
      have d : ∀ b : UInt16, a ≠ b → (a - 0xFF00).toNat ≠ b.toNat - 65280 ∨ b.toNat < 65280 := by
        intro b h
        by_cases c : b.toNat < 65280
        · exact Or.inr c
        · refine Or.inl fun k => h (UInt16.toNat_inj.mp ?_)
          have le : (0xFF00 : UInt16) ≤ a := by rw [UInt16.le_iff_toNat_le]; exact lo
          rw [UInt16.toNat_sub_of_le _ _ le] at k
          have z : (0xFF00 : UInt16).toNat = 65280 := rfl
          omega
      have ne : ∀ (b : UInt16) (k : Nat), a ≠ b → b.toNat = 65280 + k → (a - 0xFF00).toNat ≠ k := by
        intro b k h hb
        rcases d b h with x | x
        · omega
        · omega
      unfold write_io_high
      dsimp only
      split
      · rename_i x; exact absurd x (ne 0xFF46 _ h46 rfl)
      · rename_i x; exact absurd x (ne 0xFF4C _ (nl' _ (by decide)) rfl)
      · rename_i x; exact absurd x (ne 0xFF4D _ (nl' _ (by decide)) rfl)
      · rename_i x; exact absurd x (ne 0xFF50 _ h50 rfl)
      · rename_i x; exact absurd x (ne 0xFF51 _ nh.1 rfl)
      · rename_i x; exact absurd x (ne 0xFF52 _ nh.2.1 rfl)
      · rename_i x; exact absurd x (ne 0xFF53 _ nh.2.2.1 rfl)
      · rename_i x; exact absurd x (ne 0xFF54 _ nh.2.2.2.1 rfl)
      · rename_i x; exact absurd x (ne 0xFF55 _ nh.2.2.2.2 rfl)
      · rename_i x; exact absurd x (ne 0xFF56 _ (nl' _ (by decide)) rfl)
      · rename_i x; exact absurd x (ne 0xFF70 _ (nl' _ (by decide)) rfl)
      · rename_i x; exact absurd x (ne 0xFF72 _ (nl' _ (by decide)) rfl)
      · rename_i x; exact absurd x (ne 0xFF73 _ (nl' _ (by decide)) rfl)
      · rename_i x; exact absurd x (ne 0xFF74 _ (nl' _ (by decide)) rfl)
      · rename_i x; exact absurd x (ne 0xFF75 _ (nl' _ (by decide)) rfl)
      · rfl
    rw [m, s]

theorem write_plain_link (g : Gb P A) (a : UInt16) (v : UInt8) (out : Output) :
    absG (write_plain (Gb.Hdma.hooks) g a v out).1 =
      GbBusMachine.write_plain (portOf P) (coreOf P) (apuOf A) (absG g) a.toNat v.toNat := by
  have e : GbBusMachine.write_plain (portOf P) (coreOf P) (apuOf A) (absG g) a.toNat v.toNat =
      (match Nat.blt a.toNat 32768 with
      | true => GbBusMachine.cart_written (absG g) a.toNat v.toNat
      | false => match Nat.blt a.toNat 40960 with
      | true => GbBusMachine.ppu_written (coreOf P) (absG g) a.toNat v.toNat
      | false => match Nat.blt a.toNat 49152 with
      | true => GbBusMachine.cart_written (absG g) a.toNat v.toNat
      | false => match Nat.blt a.toNat 65024 with
      | true => GbBusMachine.wram_written (absG g) a.toNat v.toNat
      | false => match Nat.blt a.toNat 65184 with
      | true => GbBusMachine.ppu_written (coreOf P) (absG g) a.toNat v.toNat
      | false => match Nat.blt a.toNat 65280 with
      | true => GbBusMachine.write_unusable (coreOf P) (absG g) a.toNat v.toNat
      | false => match (Nat.ble 65408 a.toNat && Nat.blt a.toNat 65535) with
      | true => GbBusMachine.hram_written (absG g) a.toNat v.toNat
      | false => match Nat.beq a.toNat 65535 with
      | true => GbBusMachine.write_irq_register (portOf P) (coreOf P) (apuOf A) (absG g) a.toNat v.toNat
      | false => match (Nat.ble 65296 a.toNat && Nat.blt a.toNat 65344) with
      | true => { absG g with apu := (apuOf A).write (absG g).apu a.toNat v.toNat }
      | false => match GbConsole.is_ppu_register a.toNat with
      | true => GbBusMachine.ppu_register_written (portOf P) (coreOf P) (absG g) a.toNat v.toNat
      | false => GbBusMachine.write_io (portOf P) (coreOf P) (apuOf A) (absG g) a.toNat v.toNat) := rfl
  have h1 : Nat.blt a.toNat 32768 = decide (a < 0x8000) := (decide_lt16 a 0x8000).symm
  have h2 : Nat.blt a.toNat 40960 = decide (a < 0xA000) := (decide_lt16 a 0xA000).symm
  have h3 : Nat.blt a.toNat 49152 = decide (a < 0xC000) := (decide_lt16 a 0xC000).symm
  have h4 : Nat.blt a.toNat 65024 = decide (a < 0xFE00) := (decide_lt16 a 0xFE00).symm
  have h5 : Nat.blt a.toNat 65184 = decide (a < 0xFEA0) := (decide_lt16 a 0xFEA0).symm
  have h6 : Nat.blt a.toNat 65280 = decide (a < 0xFF00) := (decide_lt16 a 0xFF00).symm
  have h7 : (Nat.ble 65408 a.toNat && Nat.blt a.toNat 65535) =
      (decide (a ≥ 0xFF80) && decide (a < 0xFFFF)) := by
    have x : Nat.ble 65408 a.toNat = decide (a ≥ 0xFF80) := (decide_le16 0xFF80 a).symm
    have y : Nat.blt a.toNat 65535 = decide (a < 0xFFFF) := (decide_lt16 a 0xFFFF).symm
    rw [x, y]
  have h8 : Nat.beq a.toNat 65535 = (a == 0xFFFF) := beq16 a 0xFFFF
  have h9 : (Nat.ble 65296 a.toNat && Nat.blt a.toNat 65344) =
      (decide (a ≥ 0xFF10) && decide (a < 0xFF40)) := by
    have x : Nat.ble 65296 a.toNat = decide (a ≥ 0xFF10) := (decide_le16 0xFF10 a).symm
    have y : Nat.blt a.toNat 65344 = decide (a < 0xFF40) := (decide_lt16 a 0xFF40).symm
    rw [x, y]
  rw [e, h1, h2, h3, h4, h5, h6, h7, h8, h9, ← is_ppu_register_eq]
  unfold write_plain
  by_cases c1 : a < 0x8000
  · rw [decide_eq_true c1, if_pos c1]; exact cart_written_link g a v
  rw [decide_eq_false c1, if_neg c1]; dsimp only
  by_cases c2 : a < 0xA000
  · rw [decide_eq_true c2, if_pos c2]; exact ppu_written_link g a v
  rw [decide_eq_false c2, if_neg c2]; dsimp only
  by_cases c3 : a < 0xC000
  · rw [decide_eq_true c3, if_pos c3]; exact cart_written_link g a v
  rw [decide_eq_false c3, if_neg c3]; dsimp only
  by_cases c4 : a < 0xFE00
  · rw [decide_eq_true c4, if_pos c4]; exact wram_written_link g a v
  rw [decide_eq_false c4, if_neg c4]; dsimp only
  by_cases c5 : a < 0xFEA0
  · rw [decide_eq_true c5, if_pos c5]; exact ppu_written_link g a v
  rw [decide_eq_false c5, if_neg c5]; dsimp only
  by_cases c6 : a < 0xFF00
  · rw [decide_eq_true c6, if_pos c6]; exact write_unusable_link g a v
  rw [decide_eq_false c6, if_neg c6]; dsimp only
  cases c7 : (decide (a ≥ 0xFF80) && decide (a < 0xFFFF))
  · simp only [Bool.false_eq_true, if_false]
    cases c8 : (a == 0xFFFF)
    · simp only [Bool.false_eq_true, if_false]
      cases c9 : (decide (a ≥ 0xFF10) && decide (a < 0xFF40))
      · simp only [Bool.false_eq_true, if_false]
        cases c10 : is_ppu_register a
        · simp only [Bool.false_eq_true, if_false]
          refine write_io_link g a v out ?_
          rw [UInt16.lt_iff_toNat_lt] at c6
          have z : (0xFF00 : UInt16).toNat = 65280 := rfl
          omega
        · simp only [if_true]
          have p := ppu_written_link g a v
          have k : GbBusMachine.ppu_register_written (portOf P) (coreOf P) (absG g) a.toNat v.toNat =
              (match Nat.beq a.toNat 65344 with
              | true => GbBusMachine.lcd_turned_on (portOf P) (coreOf P)
                  (GbBusMachine.ppu_written (coreOf P) (absG g) a.toNat v.toNat)
              | false => GbBusMachine.ppu_written (coreOf P) (absG g) a.toNat v.toNat) := rfl
          have q : Nat.beq a.toNat 65344 = (a == 0xFF40) := beq16 a 0xFF40
          rw [k, q, ← p]
          cases (a == 0xFF40)
          · simp only [Bool.false_eq_true, if_false]
          · simp only [if_true]; exact lcd_turned_on_link _
      · simp only [if_true]; exact apu_written_link g a v
    · simp only [if_true]
      have : a = 0xFFFF := eq_of_beq c8
      subst this
      exact ie_written_link g v
  · simp only [if_true]
    refine hram_written_link g a v ?_
    exact of_decide_eq_true (Bool.and_eq_true _ _ ▸ c7).1

private theorem hides_link (g : Gb P A) (a : UInt16) :
    GbBusMachine.dma_hides (absG g) a.toNat =
      (g.dma.busy && decide (a ≥ 0xFE00) && decide (a < 0xFF00)) := by
  have x : Nat.ble 65024 a.toNat = decide (a ≥ 0xFE00) := (decide_le16 0xFE00 a).symm
  have y : Nat.blt a.toNat 65280 = decide (a < 0xFF00) := (decide_lt16 a 0xFF00).symm
  show (GbDma.busy (Dma.absDma g.dma) && Nat.ble 65024 a.toNat && Nat.blt a.toNat 65280) = _
  rw [← Dma.busy_eq, x, y]

private theorem clashes_link (g : Gb P A) (a : UInt16) :
    GbBusMachine.dma_clashes (absG g) a.toNat =
      (g.dma.busy && Dma.in_conflict_area g.dma.src g.config.is_cgb a) := by
  show (GbDma.busy (Dma.absDma g.dma) &&
    GbDma.in_conflict_area (Dma.absSrc g.dma.src) g.config.is_cgb a.toNat) = _
  rw [← Dma.busy_eq, ← Dma.in_conflict_area_eq]

theorem cpu_read_link (g : Gb P A) (a : UInt16) :
    absG (cpu_read (Gb.Hdma.hooks) g a).1 =
        GbBusMachine.cpu_read (portOf P) (coreOf P) (absG g) a.toNat ∧
      (cpu_read (Gb.Hdma.hooks) g a).2.toNat =
        GbBusMachine.cpu_read_result (portOf P) (coreOf P) (apuOf A) (absG g) a.toNat := by
  have e1 : GbBusMachine.cpu_read (portOf P) (coreOf P) (absG g) a.toNat =
      (match GbBusMachine.dma_hides (absG g) a.toNat with
      | true => absG g
      | false => match GbBusMachine.dma_clashes (absG g) a.toNat with
        | true => GbBusMachine.conflict_read (portOf P) (absG g) a.toNat
        | false => GbBusMachine.read_plain (coreOf P) (absG g) a.toNat) := rfl
  have e2 : GbBusMachine.cpu_read_result (portOf P) (coreOf P) (apuOf A) (absG g) a.toNat =
      (match GbBusMachine.dma_hides (absG g) a.toNat with
      | true => 255
      | false => match GbBusMachine.dma_clashes (absG g) a.toNat with
        | true => GbBusMachine.conflict_read_result (portOf P) (absG g) a.toNat
        | false => GbBusMachine.read_plain_result (coreOf P) (apuOf A) (absG g) a.toNat) := rfl
  have u : cpu_read (Gb.Hdma.hooks) g a =
      (if (g.dma.busy && decide (a ≥ 0xFE00) && decide (a < 0xFF00)) then (g, 0xFF)
      else if (g.dma.busy && Dma.in_conflict_area g.dma.src g.config.is_cgb a) then
        Dma.conflict_read g a else read_plain g a) := rfl
  rw [e1, e2, hides_link, clashes_link, u]
  cases (g.dma.busy && decide (a ≥ 0xFE00) && decide (a < 0xFF00))
  · simp only [Bool.false_eq_true, if_false]
    cases (g.dma.busy && Dma.in_conflict_area g.dma.src g.config.is_cgb a)
    · simp only [Bool.false_eq_true, if_false]
      exact ⟨read_plain_link g a, (read_plain_result_link g a).symm⟩
    · simp only [if_true]
      exact conflict_read_link g a
  · simp only [if_true]
    exact ⟨trivial, rfl⟩

theorem cpu_write_link (g : Gb P A) (a : UInt16) (v : UInt8) (out : Output) :
    absG (cpu_write (Gb.Hdma.hooks) g a v out).1 =
      GbBusMachine.cpu_write (portOf P) (coreOf P) (apuOf A) (absG g) a.toNat v.toNat := by
  have e : GbBusMachine.cpu_write (portOf P) (coreOf P) (apuOf A) (absG g) a.toNat v.toNat =
      (match GbBusMachine.dma_hides (absG g) a.toNat with
      | true => absG g
      | false => match GbBusMachine.dma_clashes (absG g) a.toNat with
        | true => GbBusMachine.conflict_write (portOf P) (absG g) a.toNat v.toNat
        | false => GbBusMachine.write_plain (portOf P) (coreOf P) (apuOf A) (absG g) a.toNat v.toNat) := rfl
  have u : cpu_write (Gb.Hdma.hooks) g a v out =
      (if (g.dma.busy && decide (a ≥ 0xFE00) && decide (a < 0xFF00)) then (g, out)
      else if (g.dma.busy && Dma.in_conflict_area g.dma.src g.config.is_cgb a) then
        (Dma.conflict_write g a v, out) else write_plain (Gb.Hdma.hooks) g a v out) := rfl
  rw [e, hides_link, clashes_link, u]
  cases (g.dma.busy && decide (a ≥ 0xFE00) && decide (a < 0xFF00))
  · simp only [Bool.false_eq_true, if_false]
    cases (g.dma.busy && Dma.in_conflict_area g.dma.src g.config.is_cgb a)
    · simp only [Bool.false_eq_true, if_false]
      exact write_plain_link g a v out
    · simp only [if_true]
      exact conflict_write_link g a v
  · simp only [if_true]

#print axioms cpu_read_link
#print axioms cpu_write_link

end Ratboy.Machine.Link
