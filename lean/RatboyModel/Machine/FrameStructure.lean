/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine
import RatboyModel.Gb.ConsoleCycle
/-! # Frame structure

docs/design.md: "a frame is `cycle` until the next start of VBlank (or, with the LCD off, every
70224 dots)". Here:

- `tick_dot`, `tick_no_dot`: the console gives the PPU a dot on every second tick of absolute time
  (the ticks that make the tick phase even), and the frame counter moves exactly when the PPU
  reports the start of VBlank after that dot (`count_frame`), whatever the speed. So the dots in an
  interval are half its ticks: at normal speed 4 per M-cycle, at double speed 2.
- `FrameLaw inv pos vb`: what the display unit must satisfy for "a frame is 70224 dots": on the
  states of its invariant `inv` (which dots keep) with the LCD on, each dot moves its position in
  the frame by one, modulo 70224, and VBlank starts exactly when the position reaches `vb`. For any
  such PPU, `vblank_once`: among any 70224 consecutive dots from such a state, VBlank starts after
  exactly one (`vblanks_eq` gives which).

`FrameLaw` for the PPU model (`Ratboy.Ppu.Unit`) is lean-ppu's to prove; that no other operation of
an M-cycle moves the position while LCDC is not written, and that every M-cycle is exactly 8 (normal
speed) or 4 (double speed) ticks, are walks of `clock::m_cycle` still to do (docs/lean.md). -/

namespace Ratboy.Machine

open Ratboy.Gb

variable {P A : Type} [MachinePpu P] [MachineApu A]
set_option linter.unusedSectionVars false

/-! ## A dot every second tick -/

/-- `tick`'s first step: the phase and the tick count move. -/
def ticked (g : Gb P A) : Gb P A :=
  { g with tick_phase := g.tick_phase + 1, counters := { g.counters with ticks := g.counters.ticks + 1 } }

theorem tick_dot (g : Gb P A) (h : (g.tick_phase + 1) &&& 1 = 0) :
    (Clock.tick g).ppu = (Clock.dot (ticked g)).ppu := by
  unfold Clock.tick
  dsimp only
  have h' : ((g.tick_phase + 1) &&& 1 == 0) = true := by rw [h]; rfl
  simp only [h', if_true]
  split <;> rfl

theorem tick_no_dot (g : Gb P A) (h : (g.tick_phase + 1) &&& 1 ≠ 0) :
    (Clock.tick g).ppu = g.ppu ∧ (Clock.tick g).counters.frames = g.counters.frames := by
  unfold Clock.tick
  dsimp only
  have : ((g.tick_phase + 1) &&& 1 == 0) = false := by simpa using h
  simp only [this, Bool.false_eq_true, if_false]
  split <;> exact ⟨rfl, rfl⟩

theorem blit_counters (g : Gb P A) : (Clock.blit g).counters = g.counters := by
  unfold Clock.blit
  dsimp only
  split
  · unfold Clock.paint_blank; dsimp only; split <;> rfl
  · rfl

theorem count_frame_frames (g : Gb P A) :
    (Clock.count_frame g).counters.frames = g.counters.frames + 1 := by
  unfold Clock.count_frame
  dsimp only
  split <;> simp only [blit_counters]

/-- The frame counter moves at a dot exactly when the PPU reports the start of VBlank. -/
theorem dot_frames (g : Gb P A) :
    (Clock.dot g).counters.frames =
      (Clock.take_ppu_irqs { g with ppu := DmaPpu.dot g.ppu }).counters.frames +
        (if DmaPpu.vblank_started (Clock.take_ppu_irqs { g with ppu := DmaPpu.dot g.ppu }).ppu
         then 1 else 0) := by
  unfold Clock.dot
  dsimp only
  rw [apply_ite (fun g : Gb P A => g.counters.frames), ite_self]
  split <;> simp_all [count_frame_frames]

/-! ## The length of an M-cycle -/

/-- **An M-cycle is 8 ticks at normal speed and 4 at double speed** (so 4 or 2 dots), except the
zero-length step that ends an HDMA transfer made inside a speed switch's pause: a powered
`cycle` advances the tick count and the tick phase by `t * ticks_per_t` with `t = 4` or `0`.
From lean-console's `m_cycle_ticks` (`Gb/ConsoleCycle.lean`). -/
theorem cycle_ticks (gb : Gb P A) (i : Input) (hp : gb.powered = true) (hi : i.power = true) :
    let g0 : Gb P A := { gb with joypad := { gb.joypad with buttons := i.buttons } }
    (cycle gb i).1.counters.ticks = gb.counters.ticks +
        UInt64.ofNat ((if zero_length (Clock.prologue g0) then 0 else 4) *
          Clock.ticks_per_t (cycle gb i).1) ∧
      (cycle gb i).1.tick_phase = gb.tick_phase +
        UInt8.ofNat ((if zero_length (Clock.prologue g0) then 0 else 4) *
          Clock.ticks_per_t (cycle gb i).1) := by
  intro g0
  have e : (cycle gb i).1 = (Clock.m_cycle g0 {}).1 := by
    obtain ⟨b, pw⟩ := i
    simp only at hi
    subst hi
    simp [cycle, Ratboy.Gb.cycle, settle, hp, g0]
  have r := m_cycle_ticks g0 {}
  unfold Ran at r
  rw [e]
  exact ⟨r.ticks, r.phase⟩

/-- At normal speed a frame of 70224 dots is 140448 ticks, i.e. 17556 M-cycles of 8 ticks. -/
theorem frame_m_cycles : 2 * 70224 = 17556 * 8 := rfl

end Ratboy.Machine

namespace Ratboy.Machine

open Ratboy.Gb

section Law
variable {P : Type} [MachinePpu P]

/-! ## 70224 dots a frame -/

def FRAME : Nat := 70224
/-- What "a frame is 70224 dots and VBlank starts at one fixed position in it" means for a PPU:
`pos p` is the position in the frame as the PPU counts it and `vb` the position after the dot that
raises VBlank (r717 and hardware: frame cycle 144 × 456 − 2). The laws hold under an invariant
`inv` of the PPU's states that dots keep (the PPU model's own: established at power-on, after the
boot and when the LCD is switched on), not for arbitrary values of its fields. -/
structure FrameLaw (inv : P → Prop) (pos : P → Nat) (vb : Nat) : Prop where
  vb_lt : vb < FRAME
  inv_dot : ∀ p : P, inv p → DmaPpu.lcd_on p = true → inv (DmaPpu.dot p)
  lcd_dot : ∀ p : P, inv p → DmaPpu.lcd_on p = true → DmaPpu.lcd_on (DmaPpu.dot p) = true
  dot_pos : ∀ p : P, inv p → DmaPpu.lcd_on p = true → pos (DmaPpu.dot p) = (pos p + 1) % FRAME
  vblank : ∀ p : P, inv p → DmaPpu.lcd_on p = true →
    (DmaPpu.vblank_started (DmaPpu.dot p) = true ↔ pos (DmaPpu.dot p) = vb)

/-- `n` dots. -/
def dots : Nat → P → P
  | 0, p => p
  | n + 1, p => dots n (DmaPpu.dot p)

/-- How many of the next `n` dots start VBlank. -/
def vblanks : Nat → P → Nat
  | 0, _ => 0
  | n + 1, p => (if DmaPpu.vblank_started (DmaPpu.dot p) then 1 else 0) + vblanks n (DmaPpu.dot p)

theorem dots_inv {inv : P → Prop} {pos : P → Nat} {vb : Nat} (law : FrameLaw inv pos vb) (n : Nat)
    (p : P) (hi : inv p) (h : DmaPpu.lcd_on p = true) :
    inv (dots n p) ∧ DmaPpu.lcd_on (dots n p) = true := by
  induction n generalizing p with
  | zero => exact ⟨hi, h⟩
  | succ n ih => exact ih _ (law.inv_dot p hi h) (law.lcd_dot p hi h)

/-- The count, by the positions the dots reach. -/
theorem vblanks_eq {inv : P → Prop} {pos : P → Nat} {vb : Nat} (law : FrameLaw inv pos vb)
    (n : Nat) (p : P) (hi : inv p) (h : DmaPpu.lcd_on p = true) :
    vblanks n p = ((List.range n).filter fun i => decide ((pos p + i + 1) % FRAME = vb)).length := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [vblanks]
    rw [ih _ (law.inv_dot p hi h) (law.lcd_dot p hi h), law.dot_pos p hi h]
    have hv := law.vblank p hi h
    rw [law.dot_pos p hi h] at hv
    rw [List.range_succ_eq_map]
    simp only [List.filter_cons, List.filter_map]
    have e : ((fun i => decide ((pos p + i + 1) % FRAME = vb)) ∘ Nat.succ) =
        (fun i => decide (((pos p + 1) % FRAME + i + 1) % FRAME = vb)) := by
      funext i; simp only [Function.comp, FRAME]; congr 2; omega
    rw [e]
    by_cases hb : DmaPpu.vblank_started (DmaPpu.dot p) = true
    · have h1 := hv.1 hb
      have h2 : decide ((pos p + 0 + 1) % FRAME = vb) = true := by rw [Nat.add_zero]; exact decide_eq_true h1
      rw [if_pos hb, if_pos h2, List.length_cons, List.length_map]
      omega
    · have h1 : ¬ (pos p + 1) % FRAME = vb := fun x => hb (hv.2 x)
      have h2 : ¬ decide ((pos p + 0 + 1) % FRAME = vb) = true := by
        rw [Nat.add_zero]; exact fun x => h1 (of_decide_eq_true x)
      rw [if_neg hb, if_neg h2, List.length_map]
      omega

theorem filter_single (c n : Nat) :
    ([n].filter fun x => decide (x = c)).length = if n = c then 1 else 0 := by
  by_cases h : n = c
  · rw [if_pos h, h]; simp only [List.filter, decide_true, List.length_singleton]
  · have e : decide (n = c) = false := decide_eq_false h
    rw [if_neg h]; simp only [List.filter, e, List.length_nil]

theorem count_eq (c : Nat) : ∀ n, ((List.range n).filter fun x => decide (x = c)).length = if c < n then 1 else 0
  | 0 => by rw [if_neg (Nat.not_lt_zero c)]; rfl
  | n + 1 => by
    rw [List.range_succ, List.filter_append, List.length_append, count_eq c n, filter_single]
    by_cases h1 : c < n
    · rw [if_pos h1, if_neg (by omega), if_pos (by omega)]
    · by_cases h2 : n = c
      · rw [if_neg h1, if_pos h2, if_pos (by omega)]
      · rw [if_neg h1, if_neg h2, if_neg (by omega)]

/-- Among `FRAME` consecutive numbers exactly one is `≡ vb`. -/
theorem one_in_frame (s vb : Nat) (hv : vb < FRAME) :
    ((List.range FRAME).filter fun i => decide ((s + i + 1) % FRAME = vb)).length = 1 := by
  have key : ∀ i, i < FRAME →
      decide ((s + i + 1) % FRAME = vb) = decide (i = (vb + FRAME - (s + 1) % FRAME) % FRAME) := by
    intro i hi
    unfold FRAME at hi hv ⊢
    by_cases hc : (s + i + 1) % 70224 = vb
    · rw [decide_eq_true hc, decide_eq_true (by omega)]
    · rw [decide_eq_false hc, decide_eq_false (by omega)]
  rw [List.filter_congr (fun i hi => key i (List.mem_range.mp hi)), count_eq]
  rw [if_pos (Nat.mod_lt _ (by decide))]

/-- **VBlank starts once per frame.** For a PPU satisfying `FrameLaw`, from any state of its
invariant with the LCD on, any 70224 consecutive dots contain exactly one start of VBlank. -/
theorem vblank_once {inv : P → Prop} {pos : P → Nat} {vb : Nat} (law : FrameLaw inv pos vb) (p : P)
    (hi : inv p) (h : DmaPpu.lcd_on p = true) : vblanks FRAME p = 1 := by
  rw [vblanks_eq law FRAME p hi h, one_in_frame _ _ law.vb_lt]

end Law

end Ratboy.Machine
