/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Gb.ClockTick
/-! `run_t` commutes with any change `f` of the PPU that the PPU's operations commute with (on PPUs
with `Q`). `HaltGb.lean` is the case `f = set_halted`. -/

namespace Ratboy.Gb.Clock.Equivar

open Ratboy.Gb Ratboy.Gb.Clock

variable {P A : Type} [DmaPpu P] [ClockApu A]

/-- What `run_t` needs of the PPU under the condition `Q`. -/
structure EquivPpu (f : P → P) (Q : P → Prop) : Prop where
  dot : ∀ p : P, Q p → DmaPpu.dot (f p) = f (DmaPpu.dot p)
  dot_q : ∀ p : P, Q p → Q (DmaPpu.dot p)
  irq_cc : ∀ p : P, DmaPpu.irq_cc (f p) = DmaPpu.irq_cc p
  irq_lines : ∀ p : P, DmaPpu.irq_lines (f p) =
    (f (DmaPpu.irq_lines p).1, (DmaPpu.irq_lines p).2)
  irq_lines_q : ∀ p : P, Q p → Q (DmaPpu.irq_lines p).1
  cc : ∀ p : P, DmaPpu.cc (f p) = DmaPpu.cc p
  vblank : ∀ p : P, DmaPpu.vblank_started (f p) = DmaPpu.vblank_started p
  lcd_on : ∀ p : P, DmaPpu.lcd_on (f p) = DmaPpu.lcd_on p
  paint : ∀ (p : P) c, DmaPpu.paint (f p) c = f (DmaPpu.paint p c)
  paint_q : ∀ (p : P) c, Q p → Q (DmaPpu.paint p c)

/-- `gb` with `f` applied to the PPU. -/
def mapped (f : P → P) (gb : Gb P A) : Gb P A := { gb with ppu := f gb.ppu }
variable {f : P → P}

variable {Q : P → Prop}

/-- `g` commutes with `mapped f` on consoles with `Q`, and keeps `Q`. -/
def Comm (Q : P → Prop) (f : P → P) (g : Gb P A → Gb P A) : Prop :=
  ∀ gb, Q gb.ppu → g (mapped f gb) = mapped f (g gb) ∧ Q (g gb).ppu

theorem Comm.comp {f : P → P} {g1 g2 : Gb P A → Gb P A} (hf : Comm Q f g1) (hg : Comm Q f g2) :
    Comm Q f (fun gb => g2 (g1 gb)) := by
  intro gb h
  obtain ⟨e1, q1⟩ := hf gb h
  obtain ⟨e2, q2⟩ := hg (g1 gb) q1
  refine ⟨?_, q2⟩
  show g2 (g1 (mapped f gb)) = mapped f (g2 (g1 gb))
  rw [e1, e2]

theorem take_comm (L : EquivPpu f Q) : Comm (A := A) Q f take_ppu_irqs := by
  intro gb h
  have hq := L.irq_lines_q _ h
  unfold take_ppu_irqs mapped
  simp only [L.irq_cc, L.irq_lines, L.cc]
  generalize hr : DmaPpu.irq_lines gb.ppu = r at hq ⊢
  obtain ⟨p', lines⟩ := r
  dsimp only at hq ⊢
  constructor
  · repeat' split
    all_goals (try simp only [L.cc] at *)
    all_goals first | rfl | (exfalso; simp_all; done) | simp_all
  · repeat' split
    all_goals exact hq

theorem blit_comm (L : EquivPpu f Q) : Comm (A := A) Q f blit := by
  intro gb h
  have hp : Comm (A := A) Q f paint_blank := by
    intro gb h
    unfold paint_blank mapped
    dsimp only
    split
    · exact ⟨by simp only [L.paint], L.paint_q _ _ h⟩
    · exact ⟨rfl, h⟩
  have e : DmaPpu.lcd_on (mapped f gb).ppu = DmaPpu.lcd_on gb.ppu := L.lcd_on _
  have eb : (mapped f gb).blank_lcd = gb.blank_lcd := rfl
  unfold blit
  dsimp only
  rw [e, eb]
  split
  · obtain ⟨e1, q1⟩ := hp gb h
    rw [e1]; exact ⟨rfl, q1⟩
  · exact ⟨rfl, h⟩

theorem count_comm (L : EquivPpu f Q) : Comm (A := A) Q f count_frame := by
  intro gb h
  obtain ⟨e, q⟩ := blit_comm (A := A) L  gb h
  unfold count_frame
  dsimp only
  rw [e]
  have el : DmaPpu.lcd_on (mapped f (blit gb)).ppu = DmaPpu.lcd_on (blit gb).ppu := L.lcd_on _
  have el' : DmaPpu.lcd_on (f (blit gb).ppu) = DmaPpu.lcd_on (blit gb).ppu := L.lcd_on _
  unfold mapped at el ⊢
  simp only [el']
  split <;> exact ⟨rfl, q⟩

theorem dot_comm (L : EquivPpu f Q) : Comm (A := A) Q f dot := by
  intro gb h
  have h0 : Q { gb with ppu := DmaPpu.dot gb.ppu }.ppu := L.dot_q _ h
  obtain ⟨e1, q1⟩ := take_comm (A := A) L  _ h0
  have e0 : { mapped f gb with ppu := DmaPpu.dot (mapped f gb).ppu } =
      mapped f { gb with ppu := DmaPpu.dot gb.ppu } := by
    unfold mapped; simp only [L.dot _ h]
  unfold dot
  dsimp only
  rw [e0, e1]
  generalize take_ppu_irqs { gb with ppu := DmaPpu.dot gb.ppu } = t at q1 ⊢
  have ev : DmaPpu.vblank_started (mapped f t).ppu = DmaPpu.vblank_started t.ppu := L.vblank _
  rw [ev]
  have mid : (if DmaPpu.vblank_started t.ppu = true then count_frame (mapped f t) else mapped f t) =
        mapped f (if DmaPpu.vblank_started t.ppu = true then count_frame t else t) ∧
      Q (if DmaPpu.vblank_started t.ppu = true then count_frame t else t).ppu := by
    split
    · exact count_comm (A := A) L  t q1
    · exact ⟨rfl, q1⟩
  obtain ⟨e2, q2⟩ := mid
  rw [e2]
  generalize (if DmaPpu.vblank_started t.ppu = true then count_frame t else t) = m at q2 ⊢
  -- the APU's tick (skipped in STOP mode) does not touch the PPU
  have es : (mapped f m).stop_mode = m.stop_mode := rfl
  try simp only [es]
  (try split) <;> exact ⟨rfl, q2⟩

def bump (gb : Gb P A) : Gb P A :=
  { gb with tick_phase := gb.tick_phase + 1,
            counters := { gb.counters with ticks := gb.counters.ticks + 1 } }
def dotIf (gb : Gb P A) : Gb P A := if gb.tick_phase &&& 1 == 0 then dot gb else gb
def crystal (gb : Gb P A) : Gb P A := if gb.tick_phase == 0 then { gb with cart := gb.cart.tick } else gb

theorem tick_eq (gb : Gb P A) : tick gb = crystal (dotIf (bump gb)) := rfl

theorem tick_comm (L : EquivPpu f Q) : Comm (A := A) Q f tick := by
  have hb : Comm (A := A) Q f bump := fun gb h => ⟨rfl, h⟩
  have hd : Comm (A := A) Q f dotIf := by
    intro gb h
    have e : (mapped f gb).tick_phase = gb.tick_phase := rfl
    unfold dotIf
    rw [e]
    split
    · exact dot_comm L gb h
    · exact ⟨rfl, h⟩
  have hc : Comm (A := A) Q f crystal := by
    intro gb h
    have e : (mapped f gb).tick_phase = gb.tick_phase := rfl
    unfold crystal
    rw [e]
    split <;> exact ⟨rfl, h⟩
  exact Comm.comp (g1 := fun g => dotIf (bump g)) (g2 := crystal) (Comm.comp (g1 := bump) (g2 := dotIf) hb hd) hc

theorem ticks_n_comm (L : EquivPpu f Q) (n : Nat) : Comm (A := A) Q f (ticks_n n) := by
  induction n with
  | zero => intro gb h; exact ⟨rfl, h⟩
  | succ n ih =>
    intro gb h
    exact Comm.comp (tick_comm L) ih gb h

theorem counter_comm : Comm (A := A) Q f counter_t := by
  intro gb h
  unfold counter_t mapped apply_edges
  dsimp only
  split
  · exact ⟨rfl, h⟩
  · constructor
    · repeat' split
      all_goals first | rfl | simp_all
    · repeat' split
      all_goals exact h

theorem t_cycle_comm (L : EquivPpu f Q) : Comm (A := A) Q f t_cycle := by
  have h2 : Comm (A := A) Q f (fun gb => ticks_n (ticks_per_t gb) gb) := by
    intro gb h
    have et : ticks_per_t (mapped f gb) = ticks_per_t gb := rfl
    obtain ⟨e, q⟩ := ticks_n_comm (A := A) L  (ticks_per_t gb) gb h
    refine ⟨?_, q⟩
    show ticks_n (ticks_per_t (mapped f gb)) (mapped f gb) = _
    rw [et]; exact e
  exact Comm.comp (g1 := counter_t) (g2 := fun gb => ticks_n (ticks_per_t gb) gb) counter_comm h2

/-- **The halt flag law**, for any PPU meeting `HaltPpu`. -/
theorem run_t_mapped (L : EquivPpu f Q) (n : Nat) : Comm (A := A) Q f (run_t n) := by
  induction n with
  | zero => intro gb h; exact ⟨rfl, h⟩
  | succ n ih =>
    intro gb h
    exact Comm.comp (t_cycle_comm L) ih gb h



end Ratboy.Gb.Clock.Equivar
