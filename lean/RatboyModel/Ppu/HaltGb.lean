/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.HaltPpu
import RatboyModel.Ppu.Port
import RatboyModel.Gb.ClockTick
/-! The halt flag law on the console: with no OAM DMA in the PPU and HBlank DMA off, the
T-cycles (`run_t`) do not read `cpu_halted`. -/

namespace Ratboy.Gb.Clock

open Ratboy.Gb

variable {P A : Type} [DmaPpu P] [ClockApu A]

/-- What `run_t` needs of the PPU under the condition `Q`. -/
structure HaltPpu (Q : P → Prop) : Prop where
  dot : ∀ (p : P) b, Q p → DmaPpu.dot (DmaPpu.set_halted p b) = DmaPpu.set_halted (DmaPpu.dot p) b
  dot_q : ∀ p : P, Q p → Q (DmaPpu.dot p)
  irq_cc : ∀ (p : P) b, DmaPpu.irq_cc (DmaPpu.set_halted p b) = DmaPpu.irq_cc p
  irq_lines : ∀ (p : P) b, DmaPpu.irq_lines (DmaPpu.set_halted p b) =
    (DmaPpu.set_halted (DmaPpu.irq_lines p).1 b, (DmaPpu.irq_lines p).2)
  irq_lines_q : ∀ p : P, Q p → Q (DmaPpu.irq_lines p).1
  cc : ∀ (p : P) b, DmaPpu.cc (DmaPpu.set_halted p b) = DmaPpu.cc p
  vblank : ∀ (p : P) b, DmaPpu.vblank_started (DmaPpu.set_halted p b) = DmaPpu.vblank_started p
  lcd_on : ∀ (p : P) b, DmaPpu.lcd_on (DmaPpu.set_halted p b) = DmaPpu.lcd_on p
  paint : ∀ (p : P) b c, DmaPpu.paint (DmaPpu.set_halted p b) c = DmaPpu.set_halted (DmaPpu.paint p c) b
  paint_q : ∀ (p : P) c, Q p → Q (DmaPpu.paint p c)

/-- `gb` with the PPU told `b`. -/
def halted (b : Bool) (gb : Gb P A) : Gb P A := { gb with ppu := DmaPpu.set_halted gb.ppu b }

variable {Q : P → Prop}

/-- `g` commutes with `halted b` on consoles with `Q`, and keeps `Q`. -/
def Comm (Q : P → Prop) (b : Bool) (g : Gb P A → Gb P A) : Prop :=
  ∀ gb, Q gb.ppu → g (halted b gb) = halted b (g gb) ∧ Q (g gb).ppu

theorem Comm.comp {b : Bool} {f g : Gb P A → Gb P A} (hf : Comm Q b f) (hg : Comm Q b g) :
    Comm Q b (fun gb => g (f gb)) := by
  intro gb h
  obtain ⟨e1, q1⟩ := hf gb h
  obtain ⟨e2, q2⟩ := hg (f gb) q1
  refine ⟨?_, q2⟩
  show g (f (halted b gb)) = halted b (g (f gb))
  rw [e1, e2]

theorem take_comm (L : HaltPpu (P := P) Q) (b : Bool) : Comm (A := A) Q b take_ppu_irqs := by
  intro gb h
  have hq := L.irq_lines_q _ h
  unfold take_ppu_irqs halted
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

theorem blit_comm (L : HaltPpu (P := P) Q) (b : Bool) : Comm (A := A) Q b blit := by
  intro gb h
  have hp : Comm (A := A) Q b paint_blank := by
    intro gb h
    unfold paint_blank halted
    dsimp only
    split
    · exact ⟨by simp only [L.paint], L.paint_q _ _ h⟩
    · exact ⟨rfl, h⟩
  have e : DmaPpu.lcd_on (halted b gb).ppu = DmaPpu.lcd_on gb.ppu := L.lcd_on _ _
  have eb : (halted b gb).blank_lcd = gb.blank_lcd := rfl
  unfold blit
  dsimp only
  rw [e, eb]
  split
  · obtain ⟨e1, q1⟩ := hp gb h
    rw [e1]; exact ⟨rfl, q1⟩
  · exact ⟨rfl, h⟩

theorem count_comm (L : HaltPpu (P := P) Q) (b : Bool) : Comm (A := A) Q b count_frame := by
  intro gb h
  obtain ⟨e, q⟩ := blit_comm (A := A) L b gb h
  unfold count_frame
  dsimp only
  rw [e]
  have el : DmaPpu.lcd_on (halted b (blit gb)).ppu = DmaPpu.lcd_on (blit gb).ppu := L.lcd_on _ _
  have el' : DmaPpu.lcd_on (DmaPpu.set_halted (blit gb).ppu b) = DmaPpu.lcd_on (blit gb).ppu := L.lcd_on _ _
  unfold halted at el ⊢
  simp only [el']
  split <;> exact ⟨rfl, q⟩

theorem dot_comm (L : HaltPpu (P := P) Q) (b : Bool) : Comm (A := A) Q b dot := by
  intro gb h
  have h0 : Q { gb with ppu := DmaPpu.dot gb.ppu }.ppu := L.dot_q _ h
  obtain ⟨e1, q1⟩ := take_comm (A := A) L b _ h0
  have e0 : { halted b gb with ppu := DmaPpu.dot (halted b gb).ppu } =
      halted b { gb with ppu := DmaPpu.dot gb.ppu } := by
    unfold halted; simp only [L.dot _ b h]
  unfold dot
  dsimp only
  rw [e0, e1]
  generalize take_ppu_irqs { gb with ppu := DmaPpu.dot gb.ppu } = t at q1 ⊢
  have ev : DmaPpu.vblank_started (halted b t).ppu = DmaPpu.vblank_started t.ppu := L.vblank _ _
  rw [ev]
  have mid : (if DmaPpu.vblank_started t.ppu = true then count_frame (halted b t) else halted b t) =
        halted b (if DmaPpu.vblank_started t.ppu = true then count_frame t else t) ∧
      Q (if DmaPpu.vblank_started t.ppu = true then count_frame t else t).ppu := by
    split
    · exact count_comm (A := A) L b t q1
    · exact ⟨rfl, q1⟩
  obtain ⟨e2, q2⟩ := mid
  rw [e2]
  generalize (if DmaPpu.vblank_started t.ppu = true then count_frame t else t) = m at q2 ⊢
  -- the APU's tick (skipped in STOP mode) does not touch the PPU
  have es : (halted b m).stop_mode = m.stop_mode := rfl
  try simp only [es]
  (try split) <;> exact ⟨rfl, q2⟩

def bump (gb : Gb P A) : Gb P A :=
  { gb with tick_phase := gb.tick_phase + 1,
            counters := { gb.counters with ticks := gb.counters.ticks + 1 } }
def dotIf (gb : Gb P A) : Gb P A := if gb.tick_phase &&& 1 == 0 then dot gb else gb
def crystal (gb : Gb P A) : Gb P A := if gb.tick_phase == 0 then { gb with cart := gb.cart.tick } else gb

theorem tick_eq (gb : Gb P A) : tick gb = crystal (dotIf (bump gb)) := rfl

theorem tick_comm (L : HaltPpu (P := P) Q) (b : Bool) : Comm (A := A) Q b tick := by
  have hb : Comm (A := A) Q b bump := fun gb h => ⟨rfl, h⟩
  have hd : Comm (A := A) Q b dotIf := by
    intro gb h
    have e : (halted b gb).tick_phase = gb.tick_phase := rfl
    unfold dotIf
    rw [e]
    split
    · exact dot_comm L b gb h
    · exact ⟨rfl, h⟩
  have hc : Comm (A := A) Q b crystal := by
    intro gb h
    have e : (halted b gb).tick_phase = gb.tick_phase := rfl
    unfold crystal
    rw [e]
    split <;> exact ⟨rfl, h⟩
  exact Comm.comp (f := fun g => dotIf (bump g)) (g := crystal) (Comm.comp (f := bump) (g := dotIf) hb hd) hc

theorem ticks_n_comm (L : HaltPpu (P := P) Q) (b : Bool) (n : Nat) : Comm (A := A) Q b (ticks_n n) := by
  induction n with
  | zero => intro gb h; exact ⟨rfl, h⟩
  | succ n ih =>
    intro gb h
    exact Comm.comp (tick_comm L b) ih gb h

theorem counter_comm (b : Bool) : Comm (A := A) Q b counter_t := by
  intro gb h
  unfold counter_t halted apply_edges
  dsimp only
  split
  · exact ⟨rfl, h⟩
  · constructor
    · repeat' split
      all_goals first | rfl | simp_all
    · repeat' split
      all_goals exact h

theorem t_cycle_comm (L : HaltPpu (P := P) Q) (b : Bool) : Comm (A := A) Q b t_cycle := by
  have h2 : Comm (A := A) Q b (fun gb => ticks_n (ticks_per_t gb) gb) := by
    intro gb h
    have et : ticks_per_t (halted b gb) = ticks_per_t gb := rfl
    obtain ⟨e, q⟩ := ticks_n_comm (A := A) L b (ticks_per_t gb) gb h
    refine ⟨?_, q⟩
    show ticks_n (ticks_per_t (halted b gb)) (halted b gb) = _
    rw [et]; exact e
  exact Comm.comp (f := counter_t) (g := fun gb => ticks_n (ticks_per_t gb) gb) (counter_comm b) h2

/-- **The halt flag law**, for any PPU meeting `HaltPpu`. -/
theorem run_t_halted (L : HaltPpu (P := P) Q) (b : Bool) (n : Nat) : Comm (A := A) Q b (run_t n) := by
  induction n with
  | zero => intro gb h; exact ⟨rfl, h⟩
  | succ n ih =>
    intro gb h
    exact Comm.comp (t_cycle_comm L b) ih gb h

end Ratboy.Gb.Clock

namespace Ratboy.Ppu
open Ratboy.Gb Ratboy.Gb.Clock

/-- No OAM DMA in the PPU, HBlank DMA off. -/
def Unit.Quiet (u : Unit) : Prop := NoDma u.ppu.toCore

theorem Unit.haltPpu : HaltPpu (P := Unit) Unit.Quiet where
  dot u b h := by
    have e := (Ppu.dot_set_halted u.ppu b u.video h).1
    show Unit.dot (u.map (Ppu.set_halted · b)) = (Unit.dot u).map (Ppu.set_halted · b)
    simp only [Unit.dot, Unit.map, e]
  dot_q u h := (Ppu.dot_set_halted u.ppu false u.video h).2
  irq_cc _ _ := rfl
  irq_lines _ _ := rfl
  irq_lines_q _ h := ⟨h.oam_dma, h.hdma⟩
  cc _ _ := rfl
  vblank _ _ := rfl
  lcd_on _ _ := rfl
  paint _ _ _ := rfl
  paint_q _ _ h := h

/-- The law in the form `Quick.Assembly.Laws.halt_flag` wants, with the PPU's own `oam_dma = false`
in place of `dma.running = false`. -/
theorem Unit.halt_flag {A : Type} [ClockApu A] (n : Nat) (gb : Gb Unit A) (b : Bool)
    (hdma : gb.ppu.ppu.oam_dma = false) (hen : DmaPpu.hdma_enabled gb.ppu = false) :
    run_t n { gb with ppu := DmaPpu.set_halted gb.ppu b } =
      { run_t n gb with ppu := DmaPpu.set_halted (run_t n gb).ppu b } := by
  have hq : Unit.Quiet gb.ppu := by
    refine ⟨hdma, ?_⟩
    have : (gb.ppu.ppu.evAt EV_HDMA != DISABLED) = false := hen
    simpa only [bne_eq_false_iff_eq] using this
  exact (run_t_halted Unit.haltPpu b n gb hq).1

end Ratboy.Ppu
