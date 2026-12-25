/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Gb.Clock
import RatboyModel.Cpu.KernelRfl
import RatboyModel.Spec.GbDma
/-! The model's DMA functions are the specification. `crates/gb` proves `OamDma::idle`,
`OamDma::busy`, `source_of`, `in_conflict_area`, `write` (`dma.rt`), `read_key1` (`speed.rt`),
`ticks_per_t` and `stall_cycles` (`clock.rt`) equal to `specs/GbDma.antt` (exported to
`RatboyModel.Spec.GbDma`); the theorems here prove the model's functions equal to the same.
`abs*` are the Lean twins of `specs/GbDmaAbs.antt`. The rest of DMA, HDMA, the speed switch and the
M-cycle call into the PPU and APU and have no contract: they are tied to the code by testing only. -/

namespace Ratboy.Gb.Dma

open Ratboy.Gb RatboyModel.Spec

def absSrc : DmaSrc → GbDma.GbDmaSrc
  | .Off => .SOff | .Rom => .SRom | .Sram => .SSram | .Vram => .SVram | .Wram => .SWram
  | .Invalid => .SInvalid

def absDma (d : OamDma) : GbDma.GbDmaCore :=
  { reg := d.reg.toNat, pos := d.pos.toNat, start_pos := d.start_pos.toNat, running := d.running,
    src := absSrc d.src, halted_before := d.halted_before }

theorem idle_eq : absDma {} = GbDma.idle := by kernel_rfl

theorem ble_false (a b : Nat) (h : b < a) : Nat.ble a b = false := by
  cases e : Nat.ble a b
  · rfl
  · exact absurd (Nat.le_of_ble_eq_true e) (by omega)

theorem ble_true (a b : Nat) (h : a ≤ b) : Nat.ble a b = true := Nat.ble_eq_true_of_le h

theorem busy_eq (d : OamDma) : d.busy = GbDma.busy (absDma d) := by
  simp only [OamDma.busy, GbDma.busy, absDma]
  congr 1
  by_cases h : d.pos.toNat < 160
  · have l : d.pos < 160 := by rw [UInt8.lt_iff_toNat_lt]; exact h
    rw [ble_false _ _ h]; simp [l]
  · have l : ¬ d.pos < 160 := by rw [UInt8.lt_iff_toNat_lt]; exact h
    rw [ble_true _ _ (by omega)]; simp [l]

theorem ofNat_toNat (v : UInt8) : UInt8.ofNat v.toNat = v := by
  apply UInt8.toNat_inj.mp
  simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt v.toNat_lt]

/-- Every value of `$FF46` on either console, checked one by one. -/
theorem source_of_all :
    (List.range 256).all (fun n => decide (∀ c : Bool,
      (absSrc (source_of (UInt8.ofNat n) c)).ctorIdx = (GbDma.source_of n c).ctorIdx)) = true := by
  kernel_rfl

theorem ctorIdx_inj (a b : GbDma.GbDmaSrc) (h : a.ctorIdx = b.ctorIdx) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem source_of_eq (v : UInt8) (cgb : Bool) :
    absSrc (source_of v cgb) = GbDma.source_of v.toNat cgb := by
  have h := List.all_eq_true.mp source_of_all v.toNat (List.mem_range.mpr v.toNat_lt)
  have := of_decide_eq_true h cgb
  rw [ofNat_toNat] at this
  exact ctorIdx_inj _ _ this

/-- The conflict map has the same page bit in the model and the specification. -/
theorem in_conflict_area_all :
    (List.range 16).all (fun p => decide (∀ cgb : Bool,
      (∀ s ∈ [DmaSrc.Off, .Rom, .Sram, .Vram, .Wram, .Invalid],
        ((match s with
          | .Off => (0 : UInt16) | .Rom => 0xFCFF | .Sram => 0xFCFF | .Vram => 0x0300
          | .Wram => if cgb then 0xF000 else 0xFCFF
          | .Invalid => if cgb then 0xFCFF else 0x0000) >>> UInt16.ofNat p &&& 1 != 0)
          = !(Nat.beq (Nat.land (GbDma.conflict_map (absSrc s) cgb / GbDma.page_size p) 1) 0)))) = true := by
  kernel_rfl

theorem in_conflict_area_eq (src : DmaSrc) (cgb : Bool) (addr : UInt16) :
    in_conflict_area src cgb addr = GbDma.in_conflict_area (absSrc src) cgb addr.toNat := by
  unfold in_conflict_area GbDma.in_conflict_area
  by_cases h : addr ≥ 0xFE00
  · have : 65024 ≤ addr.toNat := by
      have := UInt16.le_iff_toNat_le.mp h
      simpa using this
    simp [h, ble_true _ _ this]
  · have lt : addr.toNat < 65024 := by
      have : ¬ (65024 ≤ addr.toNat) := fun c => h (UInt16.le_iff_toNat_le.mpr (by simpa using c))
      omega
    have hp : addr.toNat / 4096 < 16 := by omega
    have e : addr >>> 12 = UInt16.ofNat (addr.toNat / 4096) := by
      apply UInt16.toNat_inj.mp
      simp [UInt16.toNat_shiftRight, UInt16.toNat_ofNat', Nat.shiftRight_eq_div_pow]
      omega
    have a := List.all_eq_true.mp in_conflict_area_all _ (List.mem_range.mpr hp)
    have b := of_decide_eq_true a cgb src (by cases src <;> simp)
    simp only [h, if_false, ble_false _ _ lt, e]
    exact b

theorem write_eq {P A : Type} (gb : Gb P A) (v : UInt8) :
    absDma (write gb v).dma = GbDma.write (absDma gb.dma) v.toNat gb.config.is_cgb := by
  simp only [write, absDma, GbDma.write, source_of_eq]
  simp [UInt8.toNat_add]

/-- The bytes `ticks_per_t` returns are the model's counts. -/
theorem ticks_per_t_eq {P A : Type} (gb : Gb P A) :
    Clock.ticks_per_t gb = GbDma.ticks_per_t gb.double_speed := by
  unfold Clock.ticks_per_t GbDma.ticks_per_t
  cases gb.double_speed <;> rfl

theorem read_key1_eq {P A : Type} (gb : Gb P A) :
    (read_key1 gb).toNat = GbDma.read_key1 gb.config.is_cgb gb.double_speed gb.speed_armed := by
  unfold read_key1 GbDma.read_key1
  cases gb.config.is_cgb <;> cases gb.double_speed <;> cases gb.speed_armed <;> rfl

end Ratboy.Gb.Dma
