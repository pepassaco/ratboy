/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Gb.Bus
/-! # Plain memory on the bus

crates/quick reads and writes plain memory directly (lib.rt `quick_cycle`, block.rt `rd`):
ROM and the boot ROM, cartridge RAM, WRAM and its echo, HRAM, IE as read. These lemmas say that
`bus::cpu_read` / `bus::cpu_write` (crates/gb bus.rt, `Gb/Bus.lean`) do exactly that there when no
OAM DMA is running, with no effect on anything else. -/

namespace Ratboy.Quick.PlainBus

set_option linter.unusedSectionVars false

open Ratboy.Gb

variable {P A : Type} [PpuPort P] [ApuPort A]

/-- Decides the `if`s on address ranges once they are about `toNat`. -/
macro "ranges" : tactic =>
  `(tactic| (try simp only [UInt16.reduceToNat]) <;>
    repeat (first | (rw [if_pos (by first | (refine ⟨?_, ?_⟩ <;> omega) | omega)])
                  | (rw [if_neg (by intro hc; first | (obtain ⟨_, _⟩ := hc; omega) | omega)])))

/-- A Boolean range test that is false, proved without classical logic (`omega` on a goal that is
a disjunction would use it). -/
macro "bool_false" : tactic =>
  `(tactic| (rw [Bool.eq_false_iff]; intro hc; simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ge_iff_le, UInt16.le_iff_toNat_le, UInt16.lt_iff_toNat_lt, UInt16.reduceToNat, beq_iff_eq, bne_iff_ne, ne_eq, ← UInt16.toNat_inj] at hc; omega))

/-- `¬ (b = true)` for a Boolean range test `b` that the hypotheses refute. -/
macro "bool_not" : tactic =>
  `(tactic| (intro hc; simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ge_iff_le, UInt16.le_iff_toNat_le, UInt16.lt_iff_toNat_lt, UInt16.reduceToNat, beq_iff_eq, bne_iff_ne, ne_eq, ← UInt16.toNat_inj] at hc; omega))

theorem u16_lt (a b : UInt16) : (a < b) ↔ a.toNat < b.toNat := UInt16.lt_iff_toNat_lt
theorem u16_le (a b : UInt16) : (a ≤ b) ↔ a.toNat ≤ b.toNat := UInt16.le_iff_toNat_le

theorem not_hidden (gb : Gb P A) (a : UInt16) (h : a.toNat < 0xFF00 ∨ 0xFF80 ≤ a.toNat) :
    compat_hidden gb a = false := by
  unfold compat_hidden
  have : ((a == 0xFF6B) || (a == 0xFF6C)) = false := by bool_false
  rw [this, Bool.false_and, Bool.false_and, Bool.false_and]

theorem not_ppu (a : UInt16) (h : a.toNat < 0x8000 ∨ (0xA000 ≤ a.toNat ∧ a.toNat < 0xFE00) ∨
    0xFF80 ≤ a.toNat) : ppu_owned a = false := by
  unfold ppu_owned is_ppu_register
  bool_false

/-- What `read_other` gives for the plain ranges. -/
theorem read_other_wram (gb : Gb P A) (a : UInt16) (h1 : 0xC000 ≤ a.toNat) (h2 : a.toNat < 0xFE00) :
    read_other gb a = gb.wram.get! (wram_index gb a) := by
  simp only [read_other, u16_lt]; ranges

theorem read_other_hram (gb : Gb P A) (a : UInt16) (h1 : 0xFF80 ≤ a.toNat) (h2 : a.toNat < 0xFFFF) :
    read_other gb a = gb.hram.get! (a - 0xFF80).toNat := by
  simp only [read_other, read_high, u16_lt, u16_le, Bool.and_eq_true, decide_eq_true_eq]
  ranges

theorem read_other_ie (gb : Gb P A) : read_other gb 0xFFFF = gb.ie := by
  unfold read_other read_high
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_pos (by decide)]

theorem read_other_cart_ram (gb : Gb P A) (a : UInt16) (h1 : 0xA000 ≤ a.toNat) (h2 : a.toNat < 0xC000) :
    read_other gb a = gb.cart.read a := by
  simp only [read_other, u16_lt]; ranges

/-- A CPU read of plain memory with no OAM DMA running: nothing changes, and the byte is
`read_other`'s (the boot ROM or the cartridge below $8000). -/
theorem cpu_read_plain (h : BusHooks P A) (gb : Gb P A) (a : UInt16) (hdma : gb.dma.busy = false)
    (ha : a.toNat < 0x8000 ∨ (0xA000 ≤ a.toNat ∧ a.toNat < 0xFE00) ∨ 0xFF80 ≤ a.toNat) :
    cpu_read h gb a = (gb, read_other gb a) := by
  have hh := not_hidden gb a (by
    rcases ha with h | ⟨_, h⟩ | h
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr h)
  have hp := not_ppu a ha
  unfold cpu_read
  rw [if_neg (by rw [hdma]; exact Bool.false_ne_true), if_neg (by rw [hdma]; exact Bool.false_ne_true)]
  unfold read_plain
  rw [if_neg (by rw [hh]; exact Bool.false_ne_true), if_neg (by rw [hp]; exact Bool.false_ne_true)]
  rw [if_neg (by rcases ha with h | ⟨_, h⟩ | h <;> bool_not)]

/-- A CPU write to WRAM or its echo with no OAM DMA running. -/
theorem cpu_write_wram (h : BusHooks P A) (gb : Gb P A) (a : UInt16) (v : UInt8) (out : Output)
    (hdma : gb.dma.busy = false) (h1 : 0xC000 ≤ a.toNat) (h2 : a.toNat < 0xFE00) :
    cpu_write h gb a v out = ({ gb with wram := gb.wram.set! (wram_index gb a) v }, out) := by
  simp only [cpu_write, hdma, Bool.false_and, Bool.false_eq_true, if_false, write_plain, u16_lt,
    u16_le, Bool.and_eq_true, decide_eq_true_eq]
  ranges

/-- A CPU write to HRAM with no OAM DMA running. -/
theorem cpu_write_hram (h : BusHooks P A) (gb : Gb P A) (a : UInt16) (v : UInt8) (out : Output)
    (hdma : gb.dma.busy = false) (h1 : 0xFF80 ≤ a.toNat) (h2 : a.toNat < 0xFFFF) :
    cpu_write h gb a v out = ({ gb with hram := gb.hram.set! (a - 0xFF80).toNat v }, out) := by
  simp only [cpu_write, hdma, Bool.false_and, Bool.false_eq_true, if_false, write_plain, u16_lt,
    u16_le, Bool.and_eq_true, decide_eq_true_eq]
  ranges

/-- A CPU write to the cartridge (ROM area registers or cartridge RAM) with no OAM DMA running. -/
theorem cpu_write_cart (h : BusHooks P A) (gb : Gb P A) (a : UInt16) (v : UInt8) (out : Output)
    (hdma : gb.dma.busy = false) (ha : a.toNat < 0x8000 ∨ (0xA000 ≤ a.toNat ∧ a.toNat < 0xC000)) :
    cpu_write h gb a v out = ({ gb with cart := gb.cart.write a v }, out) := by
  rcases ha with ha | ⟨ha1, ha2⟩ <;>
  simp only [cpu_write, hdma, Bool.false_and, Bool.false_eq_true, if_false, write_plain, u16_lt,
    u16_le, Bool.and_eq_true, decide_eq_true_eq] <;>
  ranges

/-- A CPU write to VRAM with no OAM DMA running goes to the PPU. -/
theorem cpu_write_vram (h : BusHooks P A) (gb : Gb P A) (a : UInt16) (v : UInt8) (out : Output)
    (hdma : gb.dma.busy = false) (h1 : 0x8000 ≤ a.toNat) (h2 : a.toNat < 0xA000) :
    cpu_write h gb a v out = ({ gb with ppu := PpuPort.write gb.ppu a v }, out) := by
  simp only [cpu_write, hdma, Bool.false_and, Bool.false_eq_true, if_false, write_plain, u16_lt,
    u16_le, Bool.and_eq_true, decide_eq_true_eq]
  ranges

/-- quick's WRAM offset (lib.rt `wram_at`, with `Quick::wram_hi` = the offset of $D000) is
`bus::wram_index`. -/
theorem wram_index_split (gb : Gb P A) (a : UInt16) :
    wram_index gb a = if (a &&& 0x1FFF).toNat < 0x1000 then (a &&& 0x1FFF).toNat
      else wram_index gb 0xD000 + ((a &&& 0x1FFF).toNat - 0x1000) := by
  have h : ((0xD000 : UInt16) &&& 0x1FFF).toNat = 0x1000 := by decide
  conv => rhs; arg 3; arg 1; unfold wram_index
  rw [h]
  dsimp only
  rw [if_neg (Nat.lt_irrefl _), Nat.sub_self, Nat.add_zero]
  unfold wram_index
  dsimp only

end Ratboy.Quick.PlainBus
