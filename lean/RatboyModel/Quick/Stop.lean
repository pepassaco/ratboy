/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.Final
/-! # quick = cycle: the stop condition

`run` looks at `should_stop` on its lagging console; the reference looks at it on the real state.
They agree after the loop head (`obs`): the tick and M-cycle counts are the CPU's, the frame
counter cannot have moved before the next event (`Quiet`), serial output is not left behind, and
`Stop::opcode` peeks only at plain memory or after everything is caught up. -/

namespace Ratboy.Quick.Stop

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Quick.Behind Ratboy.Quick.Lib Ratboy.Quick.Loop
  Ratboy.Quick.Assembly Ratboy.Quick.Frame

variable {P A : Type} [LibPpu P] [QuickApu A]

theorem ticks_apu_flush (q : Lag) (g : Gb P A) : (apu_flush q g).2.counters.ticks = g.counters.ticks := by
  unfold apu_flush; dsimp only; split <;> rfl

/-- The real state is at the CPU's tick. -/
theorem real_ticks (chunk : Bool) (q : Lag) (g : Gb P A) :
    (real chunk q g).counters.ticks = g.counters.ticks := by
  show (flushed chunk q g).counters.ticks = _
  unfold flushed
  rw [ticks_apu_flush, (Final.sync_ticks chunk q g).1]

/-- Nothing behind can be seen before the next event: no IF bit that IE enables, no frame. -/
def Quiet (q : Quick) (gb : Gb P A) (cart0 : Cart.Cart) : Prop :=
  ∀ j, q.lag.synced.toNat + j * ticks_per_t gb < q.next_event.toNat →
    (run_t j (base q.lag gb cart0)).iflag &&& gb.ie &&& 0x1F = gb.iflag &&& gb.ie &&& 0x1F ∧
      (run_t j (base q.lag gb cart0)).counters.frames = gb.counters.frames

/-- Before the next event the real state's frame counter is the lagging console's. -/
theorem real_frames (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Quick}
    {gb : Gb P A} {n : Nat} {cart0 : Cart.Cart} (h : LagOk Good q.lag gb n cart0)
    (hq : Quiet q gb cart0) (hlt : gb.counters.ticks.toNat < q.next_event.toNat) :
    (real chunk q.lag gb).counters.frames = gb.counters.frames := by
  have e : q.lag.synced.toNat + n * ticks_per_t gb < q.next_event.toNat := by
    have := h.len; have := h.sync; have := h.cart; omega
  show (flushed chunk q.lag gb).counters.frames = _
  rw [flushed_base chunk law h]
  exact (hq n e).2

/-- `peek_plain` of plain memory (ROM, WRAM and its echo, HRAM, IE) depends only on the CPU's side
and the ROM map. -/
theorem peek_plain_rest (g g' : Gb P A) (hr : SameRest g g') (hc : CartRom.SameRom g.cart g'.cart)
    (pc : UInt16) (hp : plain_pc pc = true) : peek_plain g' pc = peek_plain g pc := by
  have hrange : pc.toNat < 0x8000 ∨ (0xC000 ≤ pc.toNat ∧ pc.toNat < 0xFE00) ∨ 0xFF80 ≤ pc.toNat := by
    unfold plain_pc at hp
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le,
      UInt16.le_iff_toNat_le, UInt16.lt_iff_toNat_lt, UInt16.reduceToNat] at hp
    rcases hp with (h | ⟨h1, h2⟩) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr h)
  have side : pc.toNat < 0xFF00 ∨ 0xFF80 ≤ pc.toNat := by
    rcases hrange with h | ⟨_, h⟩ | h
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr h
  have hh := PlainBus.not_hidden g pc side
  have hh' := PlainBus.not_hidden g' pc side
  have hpo := PlainBus.not_ppu pc (by
    rcases hrange with h | ⟨h1, h2⟩ | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨by omega, h2⟩)
    · exact Or.inr (Or.inr h))
  unfold peek_plain
  rw [if_neg (by rw [hh']; exact Bool.false_ne_true), if_neg (by rw [hpo]; exact Bool.false_ne_true),
    if_neg (by rw [hh]; exact Bool.false_ne_true), if_neg (by rw [hpo]; exact Bool.false_ne_true)]
  rcases hrange with h | ⟨h1, h2⟩ | h
  · exact read_other_rom g g' hr hc pc h
  · exact read_other_rest g g' hr pc (Or.inl ⟨h1, h2⟩)
  · by_cases e : pc = 0xFFFF
    · exact read_other_rest g g' hr pc (Or.inr (Or.inr e))
    · have : pc.toNat < 0xFFFF := by
        have := pc.toNat_lt
        have : pc.toNat ≠ 0xFFFF := fun x => e (UInt16.toNat_inj.mp (by rw [x]; rfl))
        omega
      exact read_other_rest g g' hr pc (Or.inr (Or.inl ⟨h, this⟩))

/-- `at_stop_pc` reads the CPU's side, and the byte at PC only when `Stop::opcode` is watched. -/
theorem at_stop_pc_agree (g g' : Gb P A) (stop : Stop) (hr : SameRest g g')
    (hpeek : decide (stop.opcode ≤ 0xFF) = true → peek_plain g' g.cpu.pc = peek_plain g g.cpu.pc) :
    at_stop_pc g' stop = at_stop_pc g stop := by
  unfold at_stop_pc
  rw [hr.powered, hr.cpu, hr.stall, hr.hdma]
  cases hw : decide (stop.opcode ≤ 0xFF)
  · simp only [Bool.false_and, Bool.or_false]
  · dsimp only; rw [hpeek hw]

/-- **The stop condition agrees** when the tick, M-cycle and frame counts and `at_stop_pc` agree
(serial output is the same `Output`). -/
theorem stop_agree (g g' : Gb P A) (out : Output) (stop : Stop) (f0 : UInt64) (s0 : Nat)
    (ht : g'.counters.ticks = g.counters.ticks) (hc : g'.counters.cycles = g.counters.cycles)
    (hf : g'.counters.frames = g.counters.frames) (ha : at_stop_pc g' stop = at_stop_pc g stop) :
    should_stop g' out stop f0 s0 = should_stop g out stop f0 s0 := by
  unfold should_stop
  rw [ht, hc, hf, ha]

end Ratboy.Quick.Stop
