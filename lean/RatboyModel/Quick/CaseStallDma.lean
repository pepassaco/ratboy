/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.Assembly
import RatboyModel.Quick.Loop
import RatboyModel.Quick.Commute
import RatboyModel.Quick.CompleteEq
/-! # quick = cycle: `skip_stall` and `dma_cycle`

* `run_t_St`: the T-cycles read `Gb::stall` only to paint a blank frame (`blit`), so they commute
  with changing it when the sign of `stall` is the same or no frame ends in them.
* `stall_iter`, `skip_stall_step`: `skip_stall`'s jump is that many reference cycles.
* `dma_body`: the reference body of an M-cycle in the middle of an OAM DMA with the CPU in HRAM.
* `dma_cycle_step`: `dma_cycle` is that reference M-cycle of the real state. The PPU facts it needs
  are the fields of `DmaLaws`. -/

namespace Ratboy.Quick.CaseStallDma

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Quick.Behind Ratboy.Quick.Frame Ratboy.Quick.Assembly
  Ratboy.Quick.Lib Ratboy.Quick.Loop

set_option linter.unusedSectionVars false

variable {P A : Type} [LibPpu P] [QuickApu A]

/-! ## The T-cycles and the stall counter -/

def St (s : UInt32) (g : Gb P A) : Gb P A := { g with stall := s }

/-- The old and new stall count are both positive or both zero. -/
def SameSign (s : UInt32) (g : Gb P A) : Prop := decide (s > 0) = decide (g.stall > 0)

theorem take_St (s : UInt32) (g : Gb P A) : take_ppu_irqs (St s g) = St s (take_ppu_irqs g) := by
  unfold take_ppu_irqs St
  dsimp only
  repeat' split
  all_goals rfl

theorem paint_St (s : UInt32) (g : Gb P A) (h : SameSign s g) :
    paint_blank (St s g) = St s (paint_blank g) := by
  unfold SameSign at h
  unfold paint_blank St
  dsimp only
  rw [h]
  split <;> rfl

theorem blit_St (s : UInt32) (g : Gb P A) (h : SameSign s g) : blit (St s g) = St s (blit g) := by
  unfold blit
  rw [show (St s g).ppu = g.ppu from rfl, show (St s g).blank_lcd = g.blank_lcd from rfl]
  dsimp only
  split
  · rw [paint_St s g h]; rfl
  · rfl

theorem count_frame_St (s : UInt32) (g : Gb P A) (h : SameSign s g) :
    count_frame (St s g) = St s (count_frame g) := by
  unfold count_frame
  rw [blit_St s g h]
  dsimp only
  generalize blit g = x
  show (if DmaPpu.lcd_on x.ppu = true then _ else _) = St s (if DmaPpu.lcd_on x.ppu = true then _ else _)
  split <;> rfl

theorem blit_counters (g : Gb P A) : (blit g).counters = g.counters := by
  unfold blit paint_blank
  dsimp only
  repeat' split
  all_goals rfl

theorem take_counters (g : Gb P A) : (take_ppu_irqs g).counters = g.counters := by
  unfold take_ppu_irqs
  dsimp only
  repeat' split
  all_goals rfl

theorem count_frame_frames (g : Gb P A) : (count_frame g).counters.frames = g.counters.frames + 1 := by
  unfold count_frame
  dsimp only
  split
  · show (blit g).counters.frames + 1 = _; rw [blit_counters]
  · show (blit g).counters.frames + 1 = _; rw [blit_counters]

theorem succ_ne (x : UInt64) : x + 1 ≠ x := by
  intro h
  have := congrArg UInt64.toNat h
  rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl] at this
  have := x.toNat_lt
  omega

/-- A dot ends at most one frame. -/
theorem ppu_dot_frames (g : Gb P A) : (ppu_dot g).counters.frames = g.counters.frames ∨
    (ppu_dot g).counters.frames = g.counters.frames + 1 := by
  unfold ppu_dot after_dot
  dsimp only
  split
  · right; rw [count_frame_frames, take_counters]
  · left; rw [take_counters]

theorem blit_keeps (g : Gb P A) : (blit g).stall = g.stall ∧ (blit g).tick_phase = g.tick_phase := by
  unfold blit paint_blank
  dsimp only
  repeat' split
  all_goals exact ⟨rfl, rfl⟩

theorem take_keeps (g : Gb P A) :
    (take_ppu_irqs g).stall = g.stall ∧ (take_ppu_irqs g).tick_phase = g.tick_phase := by
  unfold take_ppu_irqs
  dsimp only
  repeat' split
  all_goals exact ⟨rfl, rfl⟩

theorem count_frame_keeps (g : Gb P A) :
    (count_frame g).stall = g.stall ∧ (count_frame g).tick_phase = g.tick_phase := by
  unfold count_frame
  dsimp only
  split <;> exact blit_keeps g

theorem ppu_dot_keeps (g : Gb P A) :
    (ppu_dot g).stall = g.stall ∧ (ppu_dot g).tick_phase = g.tick_phase := by
  unfold ppu_dot after_dot
  dsimp only
  have t := take_keeps { g with ppu := DmaPpu.dot g.ppu }
  split
  · have c := count_frame_keeps (take_ppu_irqs { g with ppu := DmaPpu.dot g.ppu })
    exact ⟨c.1.trans t.1, c.2.trans t.2⟩
  · exact t

theorem ppu_dot_St (s : UInt32) (g : Gb P A)
    (h : SameSign s g ∨ (ppu_dot g).counters.frames = g.counters.frames) :
    ppu_dot (St s g) = St s (ppu_dot g) := by
  unfold ppu_dot after_dot at *
  rw [show ({ St s g with ppu := DmaPpu.dot (St s g).ppu } : Gb P A) =
    St s { g with ppu := DmaPpu.dot g.ppu } from rfl, take_St]
  dsimp only at *
  rw [show (St s (take_ppu_irqs { g with ppu := DmaPpu.dot g.ppu })).ppu =
    (take_ppu_irqs { g with ppu := DmaPpu.dot g.ppu }).ppu from rfl]
  by_cases hv : DmaPpu.vblank_started (take_ppu_irqs { g with ppu := DmaPpu.dot g.ppu }).ppu = true
  · rw [if_pos hv, if_pos hv]
    rcases h with h | h
    · rw [count_frame_St]
      unfold SameSign at *; rw [(take_keeps _).1]; exact h
    · rw [if_pos hv, count_frame_frames, take_counters] at h
      exact absurd h (succ_ne _)
  · rw [if_neg hv, if_neg hv]

theorem Ap_counters (g : Gb P A) : (Ap g).counters = g.counters := by
  unfold Ap; split <;> rfl

theorem tick_frames_eq (g : Gb P A) : (tick g).counters.frames =
    (if (g.tick_phase + 1) &&& 1 == 0 then (ppu_dot (Ht 1 g)).counters.frames
     else g.counters.frames) := by
  rw [tick_parts]
  dsimp only
  have p : (Ht 1 g).tick_phase = g.tick_phase + 1 := rfl
  have k : ∀ y : Gb P A, (if y.tick_phase == 0 then Kt y else y).counters = y.counters := by
    intro y; split <;> rfl
  rw [k, p]
  split
  · rw [Ap_counters]
  · rfl

theorem tick_St (s : UInt32) (g : Gb P A)
    (h : SameSign s g ∨ (tick g).counters.frames = g.counters.frames) :
    tick (St s g) = St s (tick g) := by
  rw [tick_frames_eq] at h
  rw [tick_parts, tick_parts]
  dsimp only
  have h1 : Ht 1 (St s g) = St s (Ht 1 g) := rfl
  have p : ∀ y : Gb P A, (St s y).tick_phase = y.tick_phase := fun _ => rfl
  have ap : ∀ y : Gb P A, Ap (St s y) = St s (Ap y) := by
    intro y; unfold Ap; rw [show (St s y).stop_mode = y.stop_mode from rfl]; split <;> rfl
  have kt : ∀ y : Gb P A, Kt (St s y) = St s (Kt y) := fun _ => rfl
  have q : (Ht 1 g).tick_phase = g.tick_phase + 1 := rfl
  rw [h1, p, q]
  by_cases e : ((g.tick_phase + 1) &&& 1 == 0) = true
  · rw [if_pos e] at h
    have d : ppu_dot (St s (Ht 1 g)) = St s (ppu_dot (Ht 1 g)) := by
      refine ppu_dot_St s (Ht 1 g) ?_
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr h
    rw [if_pos e, if_pos e, d, ap, p]
    split
    · rw [kt]
    · rfl
  · rw [if_neg e, if_neg e, p]
    split
    · rw [kt]
    · rfl

theorem two_dots (p : UInt8) (a : ((p + 1) &&& 1 == 0) = true) (b : ((p + 1 + 1) &&& 1 == 0) = true) :
    False := by
  have k : ∀ x : UInt8, ((x &&& 1) == 0) = true → x.toNat % 2 = 0 := by
    intro x h
    have := congrArg UInt8.toNat (eq_of_beq h)
    rw [UInt8.toNat_and, show (1 : UInt8).toNat = 1 from rfl, Nat.and_one_is_mod] at this
    exact this
  have a' := k _ a
  have b' := k _ b
  rw [UInt8.toNat_add (p + 1), show (1 : UInt8).toNat = 1 from rfl] at b'
  omega

theorem C_St (s : UInt32) (g : Gb P A) : C (St s g) = St s (C g) := by
  unfold C
  rw [show (St s g).stop_mode = g.stop_mode from rfl]
  split <;> rfl

theorem C_keeps (g : Gb P A) : (C g).counters = g.counters ∧ (C g).stall = g.stall := by
  rw [← counter_t_eq]
  unfold counter_t apply_edges
  split
  · exact ⟨rfl, rfl⟩
  · dsimp only
    repeat' split
    all_goals exact ⟨rfl, rfl⟩

theorem tick_keeps (g : Gb P A) : (tick g).stall = g.stall ∧ (tick g).tick_phase = g.tick_phase + 1 := by
  rw [tick_parts]
  dsimp only
  have ap : ∀ w : Gb P A, (Ap w).stall = w.stall ∧ (Ap w).tick_phase = w.tick_phase := by
    intro w; unfold Ap; split <;> exact ⟨rfl, rfl⟩
  have k : ∀ w : Gb P A, (if w.tick_phase == 0 then Kt w else w).stall = w.stall ∧
      (if w.tick_phase == 0 then Kt w else w).tick_phase = w.tick_phase := by
    intro w; split <;> exact ⟨rfl, rfl⟩
  have d := ppu_dot_keeps (Ht 1 g)
  refine ⟨(k _).1.trans ?_, (k _).2.trans ?_⟩
  · split
    · exact (ap _).1.trans d.1
    · rfl
  · split
    · exact (ap _).2.trans d.2
    · rfl

theorem t_cycle_St (s : UInt32) (g : Gb P A)
    (h : SameSign s g ∨ (t_cycle g).counters.frames = g.counters.frames) :
    t_cycle (St s g) = St s (t_cycle g) := by
  have ct : ∀ x : Gb P A, ticks_per_t (C x) = ticks_per_t x := by
    intro x; unfold C; split <;> rfl
  have tc : ∀ x : Gb P A, t_cycle x = ticks_n (ticks_per_t x) (C x) := by
    intro x
    show ticks_n (ticks_per_t (counter_t x)) (counter_t x) = _
    rw [counter_t_eq, ct]
  obtain ⟨cc, cs⟩ := C_keeps g
  have h' : SameSign s (C g) ∨
      (ticks_n (ticks_per_t g) (C g)).counters.frames = (C g).counters.frames := by
    rcases h with h | h
    · left; unfold SameSign at *; rw [cs]; exact h
    · right
      rw [cc, ← h, tc g]
  have tpt : ticks_per_t (St s g) = ticks_per_t g := rfl
  rw [tc (St s g), tc g, tpt, C_St]
  generalize C g = x at h' ⊢
  have two : ticks_per_t g = 1 ∨ ticks_per_t g = 2 := by unfold ticks_per_t; split <;> simp
  rcases two with e | e <;> rw [e] at h' ⊢
  · exact tick_St s x h'
  · show tick (tick (St s x)) = St s (tick (tick x))
    rcases h' with h' | h'
    · rw [tick_St s x (Or.inl h'), tick_St s (tick x) (Or.inl (by unfold SameSign at *; rw [(tick_keeps x).1]; exact h'))]
    · have h2 : (tick (tick x)).counters.frames = x.counters.frames := h'
      have ph := (tick_keeps x).2
      have first : (tick x).counters.frames = x.counters.frames := by
        rw [tick_frames_eq]
        split
        case isFalse => rfl
        case isTrue e1 =>
          rcases ppu_dot_frames (Ht 1 x) with d | d
          · exact d
          · have f1 : (tick x).counters.frames = x.counters.frames + 1 := by
              rw [tick_frames_eq, if_pos e1]; exact d
            have f2 : (tick (tick x)).counters.frames = (tick x).counters.frames := by
              rw [tick_frames_eq (tick x), if_neg]
              intro e2; rw [ph] at e2; exact two_dots _ e1 e2
            rw [f2, f1] at h2
            exact absurd h2 (succ_ne _)
      rw [tick_St s x (Or.inr first), tick_St s (tick x) (Or.inr (h2.trans first.symm))]

/-- No frame ends in the first `n` T-cycles from `g`. -/
def NoFrame (n : Nat) (g : Gb P A) : Prop := ∀ j, j ≤ n → (run_t j g).counters.frames = g.counters.frames

/-- **The T-cycles commute with the stall counter** when it stays positive (or stays zero), or
when no frame ends in them. -/
theorem run_t_St (s : UInt32) : ∀ (n : Nat) (g : Gb P A), SameSign s g ∨ NoFrame n g →
    run_t n (St s g) = St s (run_t n g) := by
  intro n
  induction n with
  | zero => intro g _; rfl
  | succ n ih =>
    intro g h
    have h1 : SameSign s g ∨ (t_cycle g).counters.frames = g.counters.frames :=
      h.imp id (fun h => h 1 (by omega))
    show run_t n (t_cycle (St s g)) = St s (run_t n (t_cycle g))
    rw [t_cycle_St s g h1]
    apply ih
    rcases h with h | h
    · left
      have := (t_cycle_rest g).stall
      unfold SameSign at *; rw [this]; exact h
    · right
      intro j hj
      have a : (run_t (j + 1) g).counters.frames = g.counters.frames := h (j + 1) (by omega)
      have b : (t_cycle g).counters.frames = g.counters.frames := h 1 (by omega)
      exact a.trans b.symm

/-! ## `skip_stall` -/

/-- `Good` and `Idle` are conditions on the PPU: the stall counter is not part of them. -/
structure StallLaws (Good Idle : Gb P A → Prop) : Prop where
  good_stall : ∀ (gb : Gb P A) s, Good gb → Good (St s gb)
  idle_stall : ∀ (gb : Gb P A) s, Idle gb → Idle (St s gb)

/-- One M-cycle of `skip_stall` on the lagging console. -/
def advs (g : Gb P A) : Gb P A :=
  St (g.stall - 1) (adv g g.cpu g.wram g.hram (g.counters.cycles + 1) g.counters.instructions)

theorem base_advs (q : Lag) (gb : Gb P A) (cart0 : Cart.Cart) :
    base q (advs gb) cart0 = St (gb.stall - 1)
      (Gc gb.cpu gb.wram gb.hram (gb.counters.cycles + 1) gb.counters.instructions (base q gb cart0)) := rfl

theorem lagok_advs {Good Idle : Gb P A → Prop} (law : Laws Good Idle) (sl : StallLaws Good Idle)
    {q : Lag} {gb : Gb P A} {n : Nat} {cart0 : Cart.Cart} (h : LagOk Good q gb n cart0)
    (hroom : gb.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18)
    (howed : q.apu_owed.toNat + hits gb.tick_phase.toNat ((n + 4) * ticks_per_t gb) 2 < 2 ^ 64) :
    LagOk Good q (advs gb) (n + 4) cart0 := by
  have a := lagok_adv law h gb.cpu gb.wram gb.hram (gb.counters.cycles + 1) gb.counters.instructions hroom howed
  exact ⟨sl.good_stall _ _ a.good, a.sync, a.cart, a.len, a.crystal, a.owed, a.clock, a.tick, a.apu⟩

/-- **One M-cycle of the reset stall is a reference M-cycle of the real state.** `hnf`: the stall
stays positive, or no frame ends in the T-cycles still behind. -/
theorem stall_step (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle)
    (sl : StallLaws Good Idle) {q : Lag} {gb : Gb P A} {n : Nat} {cart0 : Cart.Cart}
    (h : LagOk Good q gb n cart0) (out : Output)
    (hroom : gb.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18)
    (howed : q.apu_owed.toNat + hits gb.tick_phase.toNat ((n + 4) * ticks_per_t gb) 2 < 2 ^ 64)
    (hl : gb.joypad.lines_now = gb.joypad.lines) (hh : gb.cpu.joypad_held = (gb.joypad.lines != 0x0F))
    (hs : gb.stop_mode = false) (hph : gb.cpu.phase ≠ .halted) (hpause : gb.switch_pause = 0)
    (hwas : gb.hdma.was_halted = false) (hcopy : gb.hdma.copying = false) (hstall : gb.stall ≠ 0)
    (hbefore : gb.dma.halted_before = false) (hrun : gb.dma.running = false)
    (hen : DmaPpu.hdma_enabled (flushed chunk q gb).ppu = false)
    (hrq : DmaPpu.take_hdma_request (real chunk q gb).ppu = ((real chunk q gb).ppu, false))
    (hidle : Idle (base q gb cart0))
    (hnf : 1 < gb.stall.toNat ∨ NoFrame n (base q gb cart0)) :
    m_cycle (real chunk q gb) out = (real chunk q (advs gb), out) := by
  have rr := rest_real chunk law h
  have hbody := Steps.body_stall (real chunk q gb) out
    ⟨by rw [rr.joypad]; exact hl, by rw [rr.cpu, rr.joypad]; exact hh, by rw [rr.stop_mode]; exact hs, hrq⟩
    (by rw [rr.cpu]; exact hph) (by rw [rr.switch_pause]; exact hpause)
    (by rw [rr.hdma]; exact hwas) (by rw [rr.hdma]; exact hcopy) (by rw [rr.stall]; exact hstall)
    (by rw [rr.dma]; exact hbefore) (by rw [rr.dma]; exact hrun)
  have hR := flushed_base chunk law h
  have hR' := flushed_base chunk law (lagok_advs law sl h hroom howed)
  simp only [m_cycle, hbody, if_true]
  generalize hRdef : flushed chunk q gb = R at hR hen
  have e1 : ({ real chunk q gb with
          counters := { (real chunk q gb).counters with cycles := (real chunk q gb).counters.cycles + 1 },
          stall := (real chunk q gb).stall - 1 } : Gb P A) =
      { St (gb.stall - 1) (Gc gb.cpu gb.wram gb.hram (gb.counters.cycles + 1) gb.counters.instructions R) with
        ppu := DmaPpu.set_halted (St (gb.stall - 1)
          (Gc gb.cpu gb.wram gb.hram (gb.counters.cycles + 1) gb.counters.instructions R)).ppu (held R) } := by
    have c1 : (real chunk q gb).cpu = gb.cpu := rr.cpu
    have c2 : (real chunk q gb).wram = gb.wram := rr.wram
    have c3 : (real chunk q gb).hram = gb.hram := rr.hram
    have c4 : (real chunk q gb).counters.cycles = gb.counters.cycles := rr.cycles
    have c5 : (real chunk q gb).counters.instructions = gb.counters.instructions := rr.instructions
    have c6 : (real chunk q gb).stall = gb.stall := rr.stall
    rw [c4, c6]
    revert c1 c2 c3 c5
    simp only [real, tail, hRdef]
    intro c1 c2 c3 c5
    rw [← c1, ← c2, ← c3, ← c5]
    rfl
  have hd : Idle (St (gb.stall - 1)
      (Gc gb.cpu gb.wram gb.hram (gb.counters.cycles + 1) gb.counters.instructions R)) := by
    rw [hR]; exact sl.idle_stall _ _ (law.idle_gc _ _ _ _ _ _ (law.idle_run_t n _ hidle))
  rw [e1, law.halt_flag M_T _ (held R) hd hen]
  have hstop : (gb.cpu.phase == .stopped) = ((base q gb cart0).cpu.phase == .stopped) := rfl
  have gc : ∀ j, run_t j (Gc gb.cpu gb.wram gb.hram (gb.counters.cycles + 1) gb.counters.instructions
      (base q gb cart0)) = Gc gb.cpu gb.wram gb.hram (gb.counters.cycles + 1) gb.counters.instructions
      (run_t j (base q gb cart0)) := fun j => run_t_Gc j _ _ _ _ _ _ hstop
  have comm : run_t n (St (gb.stall - 1) (Gc gb.cpu gb.wram gb.hram (gb.counters.cycles + 1)
        gb.counters.instructions (base q gb cart0))) =
      St (gb.stall - 1) (Gc gb.cpu gb.wram gb.hram (gb.counters.cycles + 1) gb.counters.instructions R) := by
    rw [run_t_St, gc, hR]
    rcases hnf with hnf | hnf
    · left
      unfold SameSign
      have a : (0 : UInt32) < gb.stall := by
        rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_zero]; omega
      have b : (0 : UInt32) < gb.stall - 1 := by
        have le : (1 : UInt32) ≤ gb.stall := by
          rw [UInt32.le_iff_toNat_le, show (1 : UInt32).toNat = 1 from rfl]; omega
        rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_zero, UInt32.toNat_sub_of_le _ _ le,
          show (1 : UInt32).toNat = 1 from rfl]
        omega
      show decide (gb.stall - 1 > 0) = decide (gb.stall > 0)
      rw [decide_eq_true a, decide_eq_true b]
    · right
      intro j hj
      rw [gc]
      exact hnf j hj
  have e3 : run_t M_T (St (gb.stall - 1)
        (Gc gb.cpu gb.wram gb.hram (gb.counters.cycles + 1) gb.counters.instructions R)) =
      flushed chunk q (advs gb) := by
    rw [hR', base_advs, Equiv.run_t_add, comm]
    rfl
  rw [e3]
  simp only [m_cycle_tail, real, tail, law.halted_twice]
  rfl

/-- `k` M-cycles of `skip_stall` on the lagging console. -/
def advsN : Nat → Gb P A → Gb P A
  | 0, g => g
  | k + 1, g => advsN k (advs g)

/-- What the real state must agree on at each stall M-cycle. -/
structure StallAt (chunk : Bool) (q : Lag) (g : Gb P A) (n : Nat) : Prop where
  room : g.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18
  owed : q.apu_owed.toNat + hits g.tick_phase.toNat ((n + 4) * ticks_per_t g) 2 < 2 ^ 64
  en : DmaPpu.hdma_enabled (flushed chunk q g).ppu = false
  rq : DmaPpu.take_hdma_request (real chunk q g).ppu = ((real chunk q g).ppu, false)

theorem stall_pred (s : UInt32) (h : s ≠ 0) : (s - 1).toNat = s.toNat - 1 := by
  have : s.toNat ≠ 0 := fun x => h (UInt32.toNat_inj.mp (by rw [x, UInt32.toNat_zero]))
  have le : (1 : UInt32) ≤ s := by
    rw [UInt32.le_iff_toNat_le, show (1 : UInt32).toNat = 1 from rfl]; omega
  rw [UInt32.toNat_sub_of_le _ _ le, show (1 : UInt32).toNat = 1 from rfl]

/-- **`k` stall M-cycles are `k` reference cycles**, `k ≤ stall`. `hnf`: if the stall runs out
(`k = stall`), no frame ends before the last of them (the T-cycles of the last M-cycle run with
`stall = 0` on both sides). -/
theorem stall_iter (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle)
    (sl : StallLaws Good Idle) (input : Input) (hi : input.power = true) (out : Output) :
    ∀ (k : Nat) (q : Lag) (gb : Gb P A) (n : Nat) (cart0 : Cart.Cart), LagOk Good q gb n cart0 →
    gb.powered = true → gb.joypad.buttons = input.buttons →
    gb.joypad.lines_now = gb.joypad.lines → gb.cpu.joypad_held = (gb.joypad.lines != 0x0F) →
    gb.stop_mode = false → gb.cpu.phase ≠ .halted → gb.switch_pause = 0 →
    gb.hdma.was_halted = false → gb.hdma.copying = false → gb.dma.halted_before = false →
    gb.dma.running = false → Idle (base q gb cart0) → k ≤ gb.stall.toNat →
    (0 < k → gb.stall.toNat ≤ k → NoFrame (n + 4 * k - 4) (base q gb cart0)) →
    (∀ j, j < k → StallAt chunk q (advsN j gb) (n + 4 * j)) →
    LagOk Good q (advsN k gb) (n + 4 * k) cart0 ∧
    (real chunk q (advsN k gb), out) =
      Sim.iter (fun s => Ratboy.Gb.cycle m_cycle s.1 input s.2) k (real chunk q gb, out) := by
  intro k
  induction k with
  | zero => intro q gb n cart0 h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; exact ⟨h, rfl⟩
  | succ k ih =>
    intro q gb n cart0 h hpw hbt hl hh hs hph hpause hwas hcopy hbefore hrun hidle hk hnf hat
    have a0 := hat 0 (by omega)
    simp only [advsN, Nat.mul_zero, Nat.add_zero] at a0
    have rr := rest_real chunk law h
    have hstall : gb.stall ≠ 0 := by
      intro e; rw [e, UInt32.toNat_zero] at hk; omega
    have hnf1 : 1 < gb.stall.toNat ∨ NoFrame n (base q gb cart0) := by
      by_cases c : 1 < gb.stall.toNat
      · exact Or.inl c
      · right
        intro j hj
        exact hnf (by omega) (by omega) j (by omega)
    have step := stall_step chunk law sl h out a0.room a0.owed hl hh hs hph hpause hwas hcopy hstall
      hbefore hrun a0.en a0.rq hidle hnf1
    have hw : Ratboy.Gb.cycle m_cycle (real chunk q gb) input out = m_cycle (real chunk q gb) out :=
      whole_m_cycle _ input out (by rw [rr.powered]; exact hpw) hi (by rw [rr.joypad]; exact hbt)
    have h' := lagok_advs law sl h a0.room a0.owed
    have pred := stall_pred gb.stall hstall
    have es : (advs gb).stall = gb.stall - 1 := rfl
    have hstop : (gb.cpu.phase == .stopped) = ((base q gb cart0).cpu.phase == .stopped) := rfl
    have hidle' : Idle (base q (advs gb) cart0) := by
      rw [base_advs]; exact sl.idle_stall _ _ (law.idle_gc _ _ _ _ _ _ hidle)
    have hnf' : 0 < k → (advs gb).stall.toNat ≤ k → NoFrame (n + 4 + 4 * k - 4) (base q (advs gb) cart0) := by
      intro kpos hle j hj
      rw [es, pred] at hle
      rw [base_advs, run_t_St, run_t_Gc j _ _ _ _ _ _ hstop]
      · exact hnf (by omega) (by omega) j (by omega)
      · left
        unfold SameSign
        have a : (0 : UInt32) < gb.stall := by
          rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_zero]; omega
        have b : (0 : UInt32) < gb.stall - 1 := by
          rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_zero, pred]; omega
        show decide (gb.stall - 1 > 0) = decide (gb.stall > 0)
        rw [decide_eq_true a, decide_eq_true b]
    have r := ih q (advs gb) (n + 4) cart0 h' hpw hbt hl hh hs hph hpause hwas hcopy hbefore hrun
      hidle' (by rw [es, pred]; exact Nat.le_sub_of_add_le hk) hnf' (by
        intro j hj
        have := hat (j + 1) (by omega)
        rw [show n + 4 * (j + 1) = n + 4 + 4 * j by omega] at this
        exact this)
    refine ⟨?_, ?_⟩
    · rw [show n + 4 * (k + 1) = n + 4 + 4 * k by omega]; exact r.1
    · show (real chunk q (advsN k (advs gb)), out) =
        Sim.iter (fun s => Ratboy.Gb.cycle m_cycle s.1 input s.2) k
          (Ratboy.Gb.cycle m_cycle (real chunk q gb) input out)
      rw [hw, step]
      exact r.2

theorem advsN_eq : ∀ (k : Nat) (gb : Gb P A), advsN k gb =
    { gb with
      stall := gb.stall - UInt32.ofNat k
      counters := { gb.counters with cycles := gb.counters.cycles + UInt64.ofNat k,
                                     ticks := gb.counters.ticks + UInt64.ofNat k * m_ticks gb } } := by
  intro k
  induction k with
  | zero =>
    intro gb
    have z : UInt64.ofNat 0 * m_ticks gb = 0 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_mul, show (UInt64.ofNat 0).toNat = 0 from rfl, Nat.zero_mul]; rfl
    show gb = _
    rw [z, show UInt32.ofNat 0 = 0 from rfl, show UInt64.ofNat 0 = 0 from rfl, UInt32.sub_zero,
      UInt64.add_zero, UInt64.add_zero]
  | succ k ih =>
    intro gb
    show advsN k (advs gb) = _
    rw [ih (advs gb)]
    have mt : m_ticks (advs gb) = m_ticks gb := rfl
    have one : (1 : UInt64) * m_ticks gb = m_ticks gb := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_mul, show (1 : UInt64).toNat = 1 from rfl, Nat.one_mul]
      exact Nat.mod_eq_of_lt (m_ticks gb).toBitVec.isLt
    have e1 : (advs gb).stall - UInt32.ofNat k = gb.stall - UInt32.ofNat (k + 1) := by
      show gb.stall - 1 - UInt32.ofNat k = _
      rw [UInt32.ofNat_add, show UInt32.ofNat 1 = 1 from rfl, UInt32.sub_eq_add_neg,
        UInt32.sub_eq_add_neg, UInt32.sub_eq_add_neg, UInt32.neg_add, UInt32.add_assoc,
        UInt32.add_comm (-1), UInt32.sub_eq_add_neg]
    have e2 : (advs gb).counters.cycles + UInt64.ofNat k = gb.counters.cycles + UInt64.ofNat (k + 1) := by
      show gb.counters.cycles + 1 + UInt64.ofNat k = _
      rw [UInt64.ofNat_add, show UInt64.ofNat 1 = 1 from rfl, UInt64.add_assoc,
        UInt64.add_comm 1]
    have e3 : (advs gb).counters.ticks + UInt64.ofNat k * m_ticks (advs gb) =
        gb.counters.ticks + UInt64.ofNat (k + 1) * m_ticks gb := by
      rw [mt]
      show gb.counters.ticks + UInt64.ofNat (4 * ticks_per_t gb) + UInt64.ofNat k * m_ticks gb = _
      rw [← m_ticks_eq, UInt64.ofNat_add, show UInt64.ofNat 1 = 1 from rfl, UInt64.add_mul, one,
        UInt64.add_assoc, UInt64.add_comm (m_ticks gb)]
    rw [e1, e2, e3]
    rfl

/-- **`skip_stall` is that many reference cycles of the real state.** `k` is the number of M-cycles
it takes (`min(cycles_to, stall)`). -/
theorem skip_stall_step (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle)
    (sl : StallLaws Good Idle) (input : Input) (hi : input.power = true) (out : Output)
    (q : Lag) (gb g' : Gb P A) (n : Nat) (cart0 : Cart.Cart) («until» : UInt64) (stop : Stop)
    (hsk : skip_stall gb «until» stop = some g') (h : LagOk Good q gb n cart0)
    (k : Nat) (hkdef : k = min (cycles_to gb «until» stop) gb.stall.toNat)
    (hpw : gb.powered = true) (hbt : gb.joypad.buttons = input.buttons)
    (hl : gb.joypad.lines_now = gb.joypad.lines) (hh : gb.cpu.joypad_held = (gb.joypad.lines != 0x0F))
    (hs : gb.stop_mode = false) (hpause : gb.switch_pause = 0) (hcopy : gb.hdma.copying = false)
    (hrun : gb.dma.running = false) (hidle : Idle (base q gb cart0))
    (hnf : gb.stall.toNat ≤ k → NoFrame (n + 4 * k - 4) (base q gb cart0))
    (hat : ∀ j, j < k → StallAt chunk q (advsN j gb) (n + 4 * j)) :
    LagOk Good q g' (n + 4 * k) cart0 ∧
    (real chunk q g', out) =
      Sim.iter (fun s => Ratboy.Gb.cycle m_cycle s.1 input s.2) k (real chunk q gb, out) := by
  unfold skip_stall at hsk
  split at hsk
  · cases hsk
  rename_i hc
  have ek : (if cycles_to gb «until» stop > gb.stall.toNat then gb.stall.toNat
      else cycles_to gb «until» stop) = k := by
    rw [hkdef]
    split
    · rename_i c; exact (Nat.min_eq_right (Nat.le_of_lt c)).symm
    · rename_i c; exact (Nat.min_eq_left (Nat.le_of_not_lt c)).symm
  dsimp only at hsk
  rw [ek] at hsk
  split at hsk
  · cases hsk
  injection hsk with hsk
  have eg : g' = advsN k gb := by rw [advsN_eq, ← hsk]
  have c1 : gb.cpu.phase ≠ .halted := by
    intro e; apply hc; rw [e]; rfl
  have c2 : gb.hdma.was_halted = false := by
    cases e : gb.hdma.was_halted
    · rfl
    · exact absurd (by rw [e, Bool.or_true, Bool.true_or]) hc
  have c3 : gb.dma.halted_before = false := by
    cases e : gb.dma.halted_before
    · rfl
    · exact absurd (by rw [e, Bool.or_true]) hc
  rw [eg]
  exact stall_iter chunk law sl input hi out k q gb n cart0 h hpw hbt hl hh hs c1 hpause c2 hcopy c3
    hrun hidle (hkdef ▸ Nat.min_le_right _ _) (fun _ => hnf) hat

/-! ## `dma_cycle` -/

/-- The OAM byte OAM DMA writes. -/
def wr (i v : UInt8) (g : Gb P A) : Gb P A := { g with ppu := DmaPpu.dma_write g.ppu i v }

/-- What `dma_cycle` relies on in the PPU. `Owned g`: the PPU draws no pixels
(`ppu.render = false`) and OAM DMA owns OAM (`ppu.oam_dma = true`).

Why they hold for crates/ppu:
* `write_run_t`: the timing core reads OAM only through `render.rt oam_at`, which gives $FF while
  `oam_dma`; the direct reads of `p.oam` are the pixel pipeline's (`fifo/mode3.rt obj_oam`, not run
  with `render = false`: `fifo.rt run` only `follow`s the clock) and the CPU's (`lcd.rt`,
  `oam_bug.rt`), none in a T-cycle. `dma_write` changes only `oam`.
* `halted_run_t`: `cpu_halted` is read by `lcd.rt flag_hdma_video` (HBlank DMA off) and
  `fifo/line.rt add_object` (pipeline not run).
* `halted_write`, `en_write`, `en_halted`: `dma_write` and `set_halted` write different fields,
  neither of them the HBlank DMA flag.
* `vram_run_t`: no dot writes VRAM (only CPU and HDMA writes do); `vram_halted`: nor does
  `set_halted`.
* `own_run_t`: only `set_oam_dma` and `set_render` move the two flags, no dot calls them;
  `own_rest`: `Owned` is a property of the PPU alone.
* `good_write`: `Good` does not constrain the bytes of OAM. -/
structure DmaLaws (Good Owned : Gb P A → Prop) : Prop where
  good_write : ∀ (gb : Gb P A) i v, Good gb → Good (wr i v gb)
  own_run_t : ∀ (n : Nat) (gb : Gb P A), Owned gb → Owned (run_t n gb)
  own_rest : ∀ gb gb' : Gb P A, gb'.ppu = gb.ppu → Owned gb → Owned gb'
  own_write : ∀ (gb : Gb P A) i v, Owned gb → Owned (wr i v gb)
  write_run_t : ∀ (n : Nat) (gb : Gb P A) i v, Owned gb → run_t n (wr i v gb) = wr i v (run_t n gb)
  halted_run_t : ∀ (n : Nat) (gb : Gb P A) (b : Bool), Owned gb →
    DmaPpu.hdma_enabled gb.ppu = false →
    run_t n { gb with ppu := DmaPpu.set_halted gb.ppu b } =
      { run_t n gb with ppu := DmaPpu.set_halted (run_t n gb).ppu b }
  halted_write : ∀ (p : P) (b : Bool) i v,
    DmaPpu.set_halted (DmaPpu.dma_write p i v) b = DmaPpu.dma_write (DmaPpu.set_halted p b) i v
  en_write : ∀ (p : P) i v, DmaPpu.hdma_enabled (DmaPpu.dma_write p i v) = DmaPpu.hdma_enabled p
  en_halted : ∀ (p : P) b, DmaPpu.hdma_enabled (DmaPpu.set_halted p b) = DmaPpu.hdma_enabled p
  vram_run_t : ∀ (n : Nat) (gb : Gb P A),
    PpuPort.vram (run_t n gb).ppu = PpuPort.vram gb.ppu ∧
      DmaPpu.vram_bank (run_t n gb).ppu = DmaPpu.vram_bank gb.ppu
  vram_halted : ∀ (p : P) (b : Bool),
    PpuPort.vram (DmaPpu.set_halted p b) = PpuPort.vram p ∧
      DmaPpu.vram_bank (DmaPpu.set_halted p b) = DmaPpu.vram_bank p

/-- The CPU's access is to HRAM, or none. -/
def HramAccess : Cpu.Access → Prop
  | .read a => 0xFF80 ≤ a.toNat ∧ a.toNat < 0xFFFF
  | .write a _ => 0xFF80 ≤ a.toNat ∧ a.toNat < 0xFFFF
  | .idle => True

/-- The byte the CPU completes with. -/
def dmaData (g : Gb P A) : UInt8 :=
  match g.cpu.next with
  | .read a => g.hram.get! (a - 0xFF80).toNat
  | _ => 0xFF

/-- HRAM after the access. -/
def dmaHram (g : Gb P A) : ByteArray :=
  match g.cpu.next with
  | .write a v => g.hram.set! (a - 0xFF80).toNat v
  | _ => g.hram

/-- The CPU after the M-cycle. -/
def dmaCpu (g : Gb P A) : Cpu.Cpu :=
  Cpu.clock g.cpu (dmaData g) { pending := g.ie &&& g.iflag &&& 0x1F }

/-- Everything an M-cycle of `dma_cycle` changes apart from the OAM byte, with the values taken
from `s`. None of it is read by a T-cycle. -/
def U (s g : Gb P A) : Gb P A :=
  Commute.Wr s.halt_cycles
    (if halt_checking s.cpu then { s.hdma with halt_snapshot := 0 } else s.hdma)
    { s.dma with pos := s.dma.pos + 1, halted_before := false } s.ie s.joypad
    (Gc (dmaCpu s) s.wram (dmaHram s) (s.counters.cycles + 1)
      (if Cpu.at_fetch s.cpu then s.counters.instructions + 1 else s.counters.instructions) g)

/-- The conditions of an M-cycle of `dma_cycle` on the reference side. -/
structure DmaCond (G : Gb P A) : Prop where
  quiet : Steps.Quiet G
  phase : G.cpu.phase ≠ .halted
  phase2 : G.cpu.phase ≠ .stopped
  was : G.hdma.was_halted = false
  copy : G.hdma.copying = false
  stall : G.stall = 0
  halt : G.halt_cycles = 0
  req : G.hdma.request = .None
  pre : G.hdma.prefetched = false
  noirq : G.hdma.no_irq = false
  pause : G.switch_pause = 0
  running : G.dma.running = true
  pos : G.dma.pos.toNat < 159
  start : G.dma.start_pos = 0
  before : G.dma.halted_before = false
  hold : halt_checking G.cpu = true → G.ppu_irq_hold &&& G.ie = 0
  acc : HramAccess G.cpu.next
  ack : (dmaCpu G).irq_ack = none
  cstop : (dmaCpu G).phase ≠ .stopped

theorem pos_succ (p : UInt8) (h : p.toNat < 159) : (p + 1).toNat = p.toNat + 1 := by
  rw [UInt8.toNat_add, show (1 : UInt8).toNat = 1 from rfl]; omega

/-- `dma::begin` in the middle of a transfer: the position advances and the byte is written. -/
theorem begin_mid (g : Gb P A) (hrun : g.dma.running = true) (hpos : g.dma.pos.toNat < 159)
    (hstart : g.dma.start_pos = 0) (hb : g.dma.halted_before = false) (hh : held g = false) :
    Dma.begin g = wr (g.dma.pos + 1) (Dma.source_byte g (g.dma.pos + 1))
      { g with dma := { g.dma with pos := g.dma.pos + 1, halted_before := false } } := by
  have hp := pos_succ _ hpos
  have ne : (g.dma.pos + 1 == 0) = false := by
    cases e : g.dma.pos + 1 == 0
    · rfl
    · have := congrArg UInt8.toNat (eq_of_beq e)
      rw [hp, show (0 : UInt8).toNat = 0 from rfl] at this
      omega
  have lt : g.dma.pos + 1 < Dma.OAM_SIZE := by
    rw [UInt8.lt_iff_toNat_lt, show Dma.OAM_SIZE.toNat = 160 from rfl, hp]; omega
  unfold Dma.begin
  dsimp only
  rw [hh, hb, hrun, if_neg (by simp)]
  unfold Dma.step Dma.advance
  dsimp only
  rw [hstart, ne, if_neg Bool.false_ne_true]
  dsimp only
  rw [if_pos lt]
  unfold wr
  rfl

/-- An HRAM read with OAM DMA running: no conflict. -/
theorem read_hram (g : Gb P A) (a : UInt16) (h1 : 0xFF80 ≤ a.toNat) (h2 : a.toNat < 0xFFFF) :
    cpu_read Hdma.hooks g a = (g, g.hram.get! (a - 0xFF80).toNat) := by
  have hi : (a ≥ 0xFE00) := by
    show (0xFE00 : UInt16) ≤ a
    rw [UInt16.le_iff_toNat_le, show (0xFE00 : UInt16).toNat = 0xFE00 from rfl]; omega
  have lo : decide (a < 0xFF00) = false := by
    apply decide_eq_false
    rw [UInt16.lt_iff_toNat_lt, show (0xFF00 : UInt16).toNat = 0xFF00 from rfl]; omega
  have nc : Hdma.hooks.in_conflict_area (P := P) (A := A) g.dma.src g.config.is_cgb a = false := by
    show Dma.in_conflict_area _ _ a = false
    unfold Dma.in_conflict_area
    rw [if_pos hi]
  have no : ppu_owned a = false := PlainBus.not_ppu a (Or.inr (Or.inr h1))
  have nh := PlainBus.not_hidden g a (Or.inr h1)
  have fea : (decide (a ≥ 0xFEA0) && decide (a < 0xFF00)) = false := by rw [lo, Bool.and_false]
  unfold cpu_read
  rw [lo, nc]
  simp only [Bool.and_false, Bool.false_eq_true, if_false]
  unfold read_plain
  rw [nh, no, fea]
  simp only [Bool.false_eq_true, if_false]
  rw [PlainBus.read_other_hram _ _ h1 h2]

/-- An HRAM write with OAM DMA running: no conflict. -/
theorem write_hram (g : Gb P A) (a : UInt16) (v : UInt8) (out : Output) (h1 : 0xFF80 ≤ a.toNat)
    (h2 : a.toNat < 0xFFFF) :
    cpu_write Hdma.hooks g a v out = ({ g with hram := g.hram.set! (a - 0xFF80).toNat v }, out) := by
  have hi : (a ≥ 0xFE00) := by
    show (0xFE00 : UInt16) ≤ a
    rw [UInt16.le_iff_toNat_le, show (0xFE00 : UInt16).toNat = 0xFE00 from rfl]; omega
  have lo : decide (a < 0xFF00) = false := by
    apply decide_eq_false
    rw [UInt16.lt_iff_toNat_lt, show (0xFF00 : UInt16).toNat = 0xFF00 from rfl]; omega
  have nc : Hdma.hooks.in_conflict_area (P := P) (A := A) g.dma.src g.config.is_cgb a = false := by
    show Dma.in_conflict_area _ _ a = false
    unfold Dma.in_conflict_area
    rw [if_pos hi]
  have n : ∀ x : UInt16, x.toNat ≤ 0xFF80 → decide (a < x) = false := by
    intro x hx
    apply decide_eq_false
    rw [UInt16.lt_iff_toNat_lt]; omega
  have ge : decide (a ≥ 0xFF80) = true := by
    apply decide_eq_true
    show (0xFF80 : UInt16) ≤ a
    rw [UInt16.le_iff_toNat_le, show (0xFF80 : UInt16).toNat = 0xFF80 from rfl]; omega
  have top : decide (a < 0xFFFF) = true := by
    apply decide_eq_true
    rw [UInt16.lt_iff_toNat_lt, show (0xFFFF : UInt16).toNat = 0xFFFF from rfl]; omega
  have c : ∀ x : UInt16, x.toNat ≤ 0xFF80 → ¬ a < x := fun x hx => of_decide_eq_false (n x hx)
  unfold cpu_write
  rw [lo, nc]
  simp only [Bool.and_false, Bool.false_eq_true, if_false]
  unfold write_plain
  rw [if_neg (c 0x8000 (by decide)), if_neg (c 0xA000 (by decide)), if_neg (c 0xC000 (by decide)),
    if_neg (c 0xFE00 (by decide)), if_neg (c 0xFEA0 (by decide)), if_neg (c 0xFF00 (by decide)),
    ge, top, if_pos (by rfl)]

/-- `complete_cpu` with HBlank DMA off and no request. -/
theorem complete_off (g : Gb P A) (d : UInt8) (hnoirq : g.hdma.no_irq = false)
    (hreq : g.hdma.request = .None) (hen : DmaPpu.hdma_enabled g.ppu = false)
    (hhold : halt_checking g.cpu = true → g.ppu_irq_hold &&& g.ie = 0) (hpause : g.switch_pause = 0)
    (hack : (Cpu.clock g.cpu d { pending := g.ie &&& g.iflag &&& 0x1F }).irq_ack = none)
    (hstop : (Cpu.clock g.cpu d { pending := g.ie &&& g.iflag &&& 0x1F }).phase ≠ .stopped) :
    complete_cpu g d =
      { g with cpu := Cpu.clock g.cpu d { pending := g.ie &&& g.iflag &&& 0x1F },
               hdma := if halt_checking g.cpu then { g.hdma with halt_snapshot := 0 } else g.hdma } := by
  cases hc : halt_checking g.cpu
  · rw [Steps.complete_plain g d hnoirq hc hack hstop hpause]
    rfl
  · have hk : Hdma.halt_check g = { g with hdma := { g.hdma with halt_snapshot := 0 } } := by
      have r : (g.hdma.request == .Hblank) = false := by rw [hreq]; rfl
      unfold Hdma.halt_check Hdma.enabled_in_period
      rw [r, hen]
      rfl
    have hL : complete g d =
        { g with cpu := Cpu.clock g.cpu d { pending := g.ie &&& g.iflag &&& 0x1F },
                 hdma := { g.hdma with halt_snapshot := 0 } } := by
      unfold complete
      unfold halt_checking at hc
      dsimp only
      rw [hc, if_pos rfl, hk]
      dsimp only
      have z : ((0 : UInt8) == 2) = false := by decide
      rw [z, Bool.and_false, if_neg Bool.false_ne_true]
    rw [CompleteEq.complete_eq g d hnoirq (hhold hc) hpause (by rw [hL]; exact hack)
      (by rw [hL]; exact hstop), hL]
    rfl

/-- **The reference body of an OAM DMA M-cycle with the CPU in HRAM**: count, `dma::begin` (one
OAM byte), the HRAM access, `complete`. -/
theorem dma_body (G : Gb P A) (out : Output) (c : DmaCond G)
    (hen : DmaPpu.hdma_enabled (DmaPpu.dma_write G.ppu (G.dma.pos + 1)
      (Dma.source_byte G (G.dma.pos + 1))) = false) :
    m_cycle_body G out =
      (U G (wr (G.dma.pos + 1) (Dma.source_byte G (G.dma.pos + 1)) G), out, true) := by
  rw [Steps.body_running G out c.quiet c.phase c.phase2 c.was c.copy c.stall c.halt c.req]
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := Steps.count_fetch_fields
    { G with counters := { G.counters with cycles := G.counters.cycles + 1 } }
  have hheld : held G = false := by
    have e1 : (G.cpu.phase == .halted) = false := by
      have := c.phase; cases e : G.cpu.phase <;> first | rfl | exact absurd e this
    have e2 : (G.cpu.phase == .stopped) = false := by
      have := c.phase2; cases e : G.cpu.phase <;> first | rfl | exact absurd e this
    unfold held; rw [e1, e2]; rfl
  have hcf : count_fetch { G with counters := { G.counters with cycles := G.counters.cycles + 1 } } =
      { G with counters := { G.counters with
          cycles := G.counters.cycles + 1,
          instructions := if Cpu.at_fetch G.cpu then G.counters.instructions + 1
            else G.counters.instructions } } := by
    unfold count_fetch
    dsimp only
    split <;> rfl
  have hb := begin_mid (count_fetch { G with counters := { G.counters with cycles := G.counters.cycles + 1 } })
    (by rw [c2]; exact c.running) (by rw [c2]; exact c.pos) (by rw [c2]; exact c.start)
    (by rw [c2]; exact c.before) (by rw [Steps.held_count_fetch]; exact hheld)
  rw [hcf] at hb
  have pre : (G.hdma.prefetched && Cpu.at_fetch G.cpu) = false := by rw [c.pre, Bool.false_and]
  -- the state after `dma::begin`
  generalize hG2 : wr (G.dma.pos + 1) (Dma.source_byte G (G.dma.pos + 1))
    { G with
      counters := { G.counters with
        cycles := G.counters.cycles + 1,
        instructions := if Cpu.at_fetch G.cpu then G.counters.instructions + 1
          else G.counters.instructions }
      dma := { G.dma with pos := G.dma.pos + 1, halted_before := false } } = G2
  have hb' : Dma.begin (count_fetch
      { G with counters := { G.counters with cycles := G.counters.cycles + 1 } }) = G2 := by
    rw [hcf, hb, ← hG2]; rfl
  have busy : G2.dma.busy = true := by
    rw [← hG2]
    show (G.dma.running && decide (G.dma.pos + 1 < 160)) = true
    have lt : G.dma.pos + 1 < 160 := by
      rw [UInt8.lt_iff_toNat_lt, show (160 : UInt8).toNat = 160 from rfl, pos_succ _ c.pos]
      have := c.pos; omega
    rw [c.running, decide_eq_true lt]; rfl
  have hpre2 : G2.hdma.prefetched = false := by rw [← hG2]; exact c.pre
  have hacc : access G2 G.cpu.next false out =
      ({ G2 with hram := dmaHram G }, dmaData G, out) := by
    have h2 : G2.hram = G.hram := by rw [← hG2]; rfl
    have ha := c.acc
    unfold dmaHram dmaData
    cases e : G.cpu.next with
    | read a =>
      rw [e] at ha
      simp only [access, Bool.false_eq_true, if_false, read_hram G2 a ha.1 ha.2, h2]
      rw [← h2]
    | write a v =>
      rw [e] at ha
      simp only [access, write_hram G2 a v out ha.1 ha.2, h2]
    | idle =>
      simp only [access]
      rw [← h2]
  have hcomp := complete_off ({ G2 with hram := dmaHram G } : Gb P A) (dmaData G)
    (by rw [← hG2]; exact c.noirq) (by rw [← hG2]; exact c.req) (by rw [← hG2]; exact hen)
    (by rw [← hG2]; exact c.hold) (by rw [← hG2]; exact c.pause)
    (by rw [← hG2]; exact c.ack) (by rw [← hG2]; exact c.cstop)
  have bug : ∀ g : Gb P A, g.dma.busy = true → oam_bug g G.cpu.next = g := by
    intro g hg; unfold oam_bug; rw [if_pos hg]
  have pins : Cpu.pins ({ G with counters := { G.counters with cycles := G.counters.cycles + 1 } } :
      Gb P A).cpu = G.cpu.next := rfl
  have pre2 : (G2.hdma.prefetched && Cpu.at_fetch G2.cpu) = false := by rw [hpre2, Bool.false_and]
  have fin : cpu_access { G with counters := { G.counters with cycles := G.counters.cycles + 1 } } out =
      (complete_cpu { G2 with hram := dmaHram G } (dmaData G), out) := by
    unfold cpu_access
    dsimp only
    rw [show Cpu.pins G.cpu = G.cpu.next from rfl, hb', pre2]
    simp only [Bool.false_eq_true, if_false, hacc]
    split
    · rw [bug _ (by exact busy)]
    · rfl
  rw [fin, hcomp, ← hG2]
  rfl

/-- The access `dma_cycle` accepts (the match in its body). -/
def dmaAcc (fetch : Bool) (hram : ByteArray) (nx : Cpu.Access) : Option (UInt8 × Option (UInt16 × UInt8)) :=
  match nx with
  | .read a =>
    if a < 0xFF80 || a == 0xFFFF then none
    else
      let v := hram.get! (a - 0xFF80).toNat
      if fetch && v == 0x10 then none else some (v, none)
  | .write a v => if a < 0xFF80 || a == 0xFFFF then none else some (0xFF, some (a, v))
  | .idle => some (0xFF, none)

/-- HRAM after `dma_cycle`'s store. -/
def stored (hram : ByteArray) : Option (UInt16 × UInt8) → ByteArray
  | some (a, v) => hram.set! (a - 0xFF80).toNat v
  | none => hram

theorem dmaAcc_some (g : Gb P A) (fetch : Bool) (data : UInt8) (store : Option (UInt16 × UInt8))
    (h : dmaAcc fetch g.hram g.cpu.next = some (data, store)) :
    HramAccess g.cpu.next ∧ data = dmaData g ∧ stored g.hram store = dmaHram g := by
  have rng : ∀ a : UInt16, ¬ (decide (a < 0xFF80) || a == 0xFFFF) = true →
      0xFF80 ≤ a.toNat ∧ a.toNat < 0xFFFF := by
    intro a ha
    simp only [Bool.or_eq_true, not_or, decide_eq_true_eq] at ha
    obtain ⟨x, y⟩ := ha
    rw [UInt16.lt_iff_toNat_lt, show (0xFF80 : UInt16).toNat = 0xFF80 from rfl] at x
    have : a.toNat ≠ 0xFFFF := by
      intro e
      apply y
      have : a = 0xFFFF := UInt16.toNat_inj.mp (by rw [e]; rfl)
      rw [this]; rfl
    have := a.toNat_lt
    exact ⟨x |> Nat.le_of_not_lt, by omega⟩
  unfold dmaData dmaHram
  generalize g.cpu.next = nx at h ⊢
  unfold dmaAcc at h
  cases nx with
  | read a =>
    dsimp only at h
    split at h
    · cases h
    rename_i ha
    split at h
    · cases h
    injection h with h
    injection h with h1 h2
    subst h2
    exact ⟨rng a ha, h1.symm, rfl⟩
  | write a v =>
    dsimp only at h
    split at h
    · cases h
    rename_i ha
    injection h with h
    injection h with h1 h2
    subst h2
    exact ⟨rng a ha, h1.symm, rfl⟩
  | idle =>
    dsimp only at h
    injection h with h
    injection h with h1 h2
    subst h2
    exact ⟨trivial, h1.symm, rfl⟩

/-- What `lib.rt dma_cycle` returns, and what it checked. -/
theorem dma_cycle_some (gb g' : Gb P A) (h : dma_cycle gb = some g')
    (hreq : gb.hdma.request = .None)
    (hen : DmaPpu.hdma_enabled gb.ppu = false)
    (hen' : ∀ i v, DmaPpu.hdma_enabled (DmaPpu.dma_write gb.ppu i v) = DmaPpu.hdma_enabled gb.ppu)
    (hrun : gb.dma.running = true) (hph : gb.cpu.phase ≠ .halted) (hph2 : gb.cpu.phase ≠ .stopped) :
    (gb.dma.start_pos = 0 ∧ gb.dma.pos.toNat < 159 ∧ gb.dma.src ≠ .Sram ∧ runnable gb = true ∧
      gb.stall = 0 ∧ LibPpu.render gb.ppu = false ∧ HramAccess gb.cpu.next) ∧
    g' = { U gb (wr (gb.dma.pos + 1) (Dma.source_byte gb (gb.dma.pos + 1)) gb) with
      counters := { (U gb (wr (gb.dma.pos + 1) (Dma.source_byte gb (gb.dma.pos + 1)) gb)).counters with
        ticks := gb.counters.ticks + m_ticks gb } } := by
  unfold dma_cycle at h
  dsimp only at h
  split at h
  · cases h
  rename_i hc
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩ := hc
  have start : gb.dma.start_pos = 0 := by
    have : ¬ (gb.dma.start_pos != 0) = true := by rw [c1]; exact Bool.false_ne_true
    simpa using this
  have pos : gb.dma.pos.toNat < 159 := by
    have := of_decide_eq_false c2
    rw [ge_iff_le, UInt8.le_iff_toNat_le, show (159 : UInt8).toNat = 159 from rfl] at this
    omega
  have src : gb.dma.src ≠ .Sram := by
    intro e; rw [e] at c3; exact Bool.noConfusion c3
  have rb : runnable gb = true := by
    cases e : runnable gb
    · rw [e] at c4; exact Bool.noConfusion c4
    · rfl
  have stall : gb.stall = 0 := by
    have : ¬ (gb.stall != 0) = true := by rw [c5]; exact Bool.false_ne_true
    simpa using this
  have before : gb.dma.halted_before = false := by
    unfold runnable at rb
    cases e : gb.dma.halted_before
    · rfl
    · rw [e] at rb; simp at rb
  split at h
  · cases h
  split at h
  · cases h
  rename_i data store hacc
  injection h with h
  obtain ⟨acc, ed, es⟩ := dmaAcc_some gb (gb.cpu.phase == .fetch) data store hacc
  refine ⟨⟨start, pos, src, rb, stall, c6, acc⟩, ?_⟩
  rw [← h]
  -- the state before `complete`
  have hheld : held gb = false := by
    have e1 : (gb.cpu.phase == .halted) = false := by
      cases e : gb.cpu.phase <;> first | rfl | exact absurd e hph
    have e2 : (gb.cpu.phase == .stopped) = false := by
      cases e : gb.cpu.phase <;> first | rfl | exact absurd e hph2
    unfold held; rw [e1, e2]; rfl
  have hG3 : ∀ G3 : Gb P A, G3.cpu = gb.cpu → G3.ie = gb.ie → G3.iflag = gb.iflag →
      G3.hdma = gb.hdma → DmaPpu.hdma_enabled G3.ppu = false → complete G3 data =
      { G3 with cpu := dmaCpu gb,
                hdma := if halt_checking gb.cpu then { gb.hdma with halt_snapshot := 0 } else gb.hdma } := by
    intro G3 a1 a2 a3 a4 a5
    unfold dmaCpu
    rw [← ed]
    cases hk : halt_checking gb.cpu
    · have hk' : (G3.cpu.phase == .exec && G3.cpu.opcode == 0x76 && G3.cpu.step == 1) = false := by
        rw [a1]; exact hk
      rw [complete_nocheck G3 data hk', a1, a2, a3]
      simp only [Bool.false_eq_true, if_false]
      rw [← a4, ← a1]
    · have hk' : (G3.cpu.phase == .exec && G3.cpu.opcode == 0x76 && G3.cpu.step == 1) = true := by
        rw [a1]; exact hk
      have hc : Hdma.halt_check G3 = { G3 with hdma := { G3.hdma with halt_snapshot := 0 } } := by
        have r : (G3.hdma.request == .Hblank) = false := by rw [a4, hreq]; rfl
        unfold Hdma.halt_check Hdma.enabled_in_period
        rw [r, a5]
        rfl
      unfold complete
      dsimp only
      rw [hk', if_pos rfl, hc]
      dsimp only
      have z : ((0 : UInt8) == 2) = false := by decide
      rw [z, Bool.and_false, if_neg Bool.false_ne_true, a1, a2, a3, a4]
      rfl
  have en3 : ∀ i v, DmaPpu.hdma_enabled (DmaPpu.dma_write gb.ppu i v) = false :=
    fun i v => (hen' i v).trans hen
  -- the state before `complete`
  generalize hG1 : ({ gb with counters := { gb.counters with
      cycles := gb.counters.cycles + 1,
      instructions := if gb.cpu.phase == .fetch then gb.counters.instructions + 1
        else gb.counters.instructions } } : Gb P A) = G1
  have hb := begin_mid G1 (by subst hG1; exact hrun) (by subst hG1; exact pos)
    (by subst hG1; exact start) (by subst hG1; exact before) (by subst hG1; exact hheld)
  have sb : Dma.source_byte G1 (G1.dma.pos + 1) = Dma.source_byte gb (gb.dma.pos + 1) := by
    subst hG1; rfl
  have pe : G1.dma.pos + 1 = gb.dma.pos + 1 := by subst hG1; rfl
  rw [sb, pe] at hb
  generalize Dma.source_byte gb (gb.dma.pos + 1) = v at hb ⊢
  have en4 : DmaPpu.hdma_enabled (wr (gb.dma.pos + 1) v gb).ppu = false := en3 _ _
  -- for whatever HRAM the store leaves
  have fin : ∀ (hh : ByteArray) (g3 : Gb P A), g3 = { Dma.begin G1 with hram := hh } →
      ({ complete g3 data with counters := { (complete g3 data).counters with
          ticks := (complete g3 data).counters.ticks + m_ticks (complete g3 data) } } : Gb P A) =
      { Commute.Wr gb.halt_cycles
          (if halt_checking gb.cpu then { gb.hdma with halt_snapshot := 0 } else gb.hdma)
          { gb.dma with pos := gb.dma.pos + 1, halted_before := false } gb.ie gb.joypad
          (Gc (dmaCpu gb) gb.wram hh (gb.counters.cycles + 1)
            (if Cpu.at_fetch gb.cpu then gb.counters.instructions + 1 else gb.counters.instructions)
            (wr (gb.dma.pos + 1) v gb)) with
        counters := { (wr (gb.dma.pos + 1) v gb).counters with
          cycles := gb.counters.cycles + 1,
          instructions := if Cpu.at_fetch gb.cpu then gb.counters.instructions + 1
            else gb.counters.instructions,
          ticks := gb.counters.ticks + m_ticks gb } } := by
    intro hh g3 eg3
    have e3 : g3 = Commute.Wr gb.halt_cycles gb.hdma
        { gb.dma with pos := gb.dma.pos + 1, halted_before := false } gb.ie gb.joypad
        (Gc gb.cpu gb.wram hh (gb.counters.cycles + 1)
          (if Cpu.at_fetch gb.cpu then gb.counters.instructions + 1 else gb.counters.instructions)
          (wr (gb.dma.pos + 1) v gb)) := by
      rw [eg3, hb, ← hG1]
      generalize gb.dma.pos + 1 = i
      rfl
    have e := hG3 g3 (by rw [e3]; rfl) (by rw [e3]; rfl) (by rw [e3]; rfl) (by rw [e3]; rfl)
      (by rw [e3]; exact en4)
    rw [e, e3]
    rfl
  unfold U
  cases store with
  | none =>
    unfold stored at es
    dsimp only at es ⊢
    generalize dmaHram gb = hh at es ⊢
    subst es
    exact fin gb.hram _ (by rw [hb, ← hG1]; rfl)
  | some av =>
    obtain ⟨a, x⟩ := av
    unfold stored at es
    dsimp only at es ⊢
    generalize dmaHram gb = hh at es ⊢
    subst es
    exact fin _ _ (by rw [hb, ← hG1]; rfl)

/-- **`dma_cycle` is a reference M-cycle of the real state.** -/
theorem dma_cycle_step (chunk : Bool) {Good Idle Owned : Gb P A → Prop} (law : Laws Good Idle)
    (dl : DmaLaws Good Owned) {q : Lag} {gb g' : Gb P A} {n : Nat} {cart0 : Cart.Cart}
    (h : LagOk Good q gb n cart0) (out : Output) (hc : dma_cycle gb = some g')
    (hroom : gb.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18)
    (howed : q.apu_owed.toNat + hits gb.tick_phase.toNat ((n + 4) * ticks_per_t gb) 2 < 2 ^ 64)
    (hl : gb.joypad.lines_now = gb.joypad.lines) (hh : gb.cpu.joypad_held = (gb.joypad.lines != 0x0F))
    (hs : gb.stop_mode = false) (hcopy : gb.hdma.copying = false) (hreq : gb.hdma.request = .None)
    (hpre : gb.hdma.prefetched = false) (hnoirq : gb.hdma.no_irq = false)
    (hpause : gb.switch_pause = 0) (hrun : gb.dma.running = true)
    (hrom : gb.dma.src = .Rom → gb.dma.reg < 0x80)
    (hack : (dmaCpu gb).irq_ack = none) (hcstop : (dmaCpu gb).phase ≠ .stopped)
    (hpend : gb.ie &&& (flushed chunk q gb).iflag &&& 0x1F = gb.ie &&& gb.iflag &&& 0x1F)
    (hhold : halt_checking gb.cpu = true → (flushed chunk q gb).ppu_irq_hold &&& gb.ie = 0)
    (hen : DmaPpu.hdma_enabled (flushed chunk q gb).ppu = false)
    (hen0 : DmaPpu.hdma_enabled gb.ppu = false)
    (hrq : DmaPpu.take_hdma_request (real chunk q gb).ppu = ((real chunk q gb).ppu, false))
    (hown : Owned (base q gb cart0)) :
    LagOk Good q g' (n + 4) cart0 ∧ m_cycle (real chunk q gb) out = (real chunk q g', out) := by
  have hrunnable : runnable gb = true := by
    cases e : runnable gb
    · unfold dma_cycle at hc
      dsimp only at hc
      rw [e] at hc
      simp at hc
    · rfl
  have run4 : running gb = true ∧ gb.halt_cycles = 0 ∧ gb.hdma.was_halted = false ∧
      gb.dma.halted_before = false := by
    unfold runnable at hrunnable
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hrunnable
    exact ⟨hrunnable.1.1.1, hrunnable.1.1.2, hrunnable.1.2, hrunnable.2⟩
  obtain ⟨hrn, hhalt, hwas, hbefore⟩ := run4
  have hph : gb.cpu.phase ≠ .halted := by
    intro e; unfold running at hrn; rw [e] at hrn; exact Bool.noConfusion hrn
  have hph2 : gb.cpu.phase ≠ .stopped := by
    intro e; unfold running at hrn; rw [e] at hrn; exact Bool.noConfusion hrn
  obtain ⟨⟨start, pos, src, _, stall, _, acc⟩, eg⟩ := dma_cycle_some gb g' hc hreq hen0
    (fun i v => dl.en_write _ i v) hrun hph hph2
  -- the OAM byte
  generalize hv : Dma.source_byte gb (gb.dma.pos + 1) = v at eg
  generalize hi : gb.dma.pos + 1 = i at eg hv
  have rr := rest_real chunk law h
  have rom := rom_real chunk law h
  have hR := flushed_base chunk law h
  -- the lagging console after the M-cycle
  have lag' : LagOk Good q g' (n + 4) cart0 := by
    have a := lagok_adv law h (dmaCpu gb) gb.wram (dmaHram gb) (gb.counters.cycles + 1)
      (if Cpu.at_fetch gb.cpu then gb.counters.instructions + 1 else gb.counters.instructions) hroom howed
    rw [eg, ← m_ticks_eq gb |>.symm]
    exact ⟨law.good_wr _ _ _ _ _ _ (dl.good_write _ i v a.good), a.sync, a.cart, a.len, a.crystal, a.owed,
      by show (DmaPpu.cc (DmaPpu.dma_write _ i v)).toNat ≤ _; rw [law.cc_write]; exact a.clock, a.tick, a.apu⟩
  refine ⟨lag', ?_⟩
  have hR' := flushed_base chunk law lag'
  -- the source byte is the same on the real state
  have vr : PpuPort.vram (real chunk q gb).ppu = PpuPort.vram gb.ppu ∧
      DmaPpu.vram_bank (real chunk q gb).ppu = DmaPpu.vram_bank gb.ppu := by
    have a := dl.vram_run_t n (base q gb cart0)
    rw [← hR] at a
    have b := dl.vram_halted (flushed chunk q gb).ppu (held (flushed chunk q gb))
    exact ⟨b.1.trans a.1, b.2.trans a.2⟩
  have hsrc : Dma.source_byte (real chunk q gb) i = v := by
    rw [← hv]
    unfold Dma.source_byte
    rw [rr.dma]
    dsimp only
    cases e : gb.dma.src with
    | Rom =>
      have lt : ((gb.dma.reg.toUInt16 <<< 8) ||| i.toUInt16).toNat < 0x8000 := by
        have r := hrom e
        rw [UInt8.lt_iff_toNat_lt, show (0x80 : UInt8).toNat = 0x80 from rfl] at r
        have hb := i.toNat_lt
        rw [UInt16.toNat_or, UInt16.toNat_shiftLeft, UInt8.toNat_toUInt16, UInt8.toNat_toUInt16,
          show (8 : UInt16).toNat % 16 = 8 from rfl, Nat.shiftLeft_eq]
        exact Nat.or_lt_two_pow (n := 15) (by omega) (by omega)
      have l : (gb.dma.reg.toUInt16 <<< 8) ||| i.toUInt16 < 0x8000 := by
        rw [UInt16.lt_iff_toNat_lt]; exact lt
      show (real chunk q gb).cart.read _ = gb.cart.read _
      unfold Cart.Cart.read Cart.Cart.read_driven
      rw [if_pos l, if_pos l, rom.1, rom.2]
    | Sram => exact absurd e src
    | Vram => dsimp only; rw [vr.1, vr.2]
    | Wram =>
      dsimp only
      unfold wram_index
      rw [rr.cgb_mode, rr.svbk, rr.wram]
    | Invalid => rfl
    | Off => rfl
  have hp : (real chunk q gb).ie &&& (real chunk q gb).iflag &&& 0x1F = gb.ie &&& gb.iflag &&& 0x1F := by
    show (real chunk q gb).ie &&& (flushed chunk q gb).iflag &&& 0x1F = _
    rw [rr.ie, hpend]
  have eData : dmaData (real chunk q gb) = dmaData gb := by unfold dmaData; rw [rr.cpu, rr.hram]
  have eHram : dmaHram (real chunk q gb) = dmaHram gb := by unfold dmaHram; rw [rr.cpu, rr.hram]
  have eCpu : dmaCpu (real chunk q gb) = dmaCpu gb := by unfold dmaCpu; rw [rr.cpu, hp, eData]
  have eU : ∀ g : Gb P A, U (real chunk q gb) g = U gb g := by
    intro g
    unfold U
    rw [rr.halt_cycles, rr.cpu, rr.hdma, rr.dma, rr.ie, rr.joypad, eCpu, rr.wram, eHram, rr.cycles,
      rr.instructions]
  have cond : DmaCond (real chunk q gb) :=
    { quiet := ⟨by rw [rr.joypad]; exact hl, by rw [rr.cpu, rr.joypad]; exact hh,
        by rw [rr.stop_mode]; exact hs, hrq⟩
      phase := by rw [rr.cpu]; exact hph
      phase2 := by rw [rr.cpu]; exact hph2
      was := by rw [rr.hdma]; exact hwas
      copy := by rw [rr.hdma]; exact hcopy
      stall := by rw [rr.stall]; exact stall
      halt := by rw [rr.halt_cycles]; exact hhalt
      req := by rw [rr.hdma]; exact hreq
      pre := by rw [rr.hdma]; exact hpre
      noirq := by rw [rr.hdma]; exact hnoirq
      pause := by rw [rr.switch_pause]; exact hpause
      running := by rw [rr.dma]; exact hrun
      pos := by rw [rr.dma]; exact pos
      start := by rw [rr.dma]; exact start
      before := by rw [rr.dma]; exact hbefore
      hold := by rw [rr.cpu, rr.ie]; exact hhold
      acc := by rw [rr.cpu]; exact acc
      ack := by rw [eCpu]; exact hack
      cstop := by rw [eCpu]; exact hcstop }
  have hbody := dma_body (real chunk q gb) out cond (by
    rw [dl.en_write]
    exact (dl.en_halted _ _).trans hen)
  rw [rr.dma, hi, hsrc, eU] at hbody
  simp only [m_cycle, hbody, if_true]
  generalize hRdef : flushed chunk q gb = R at hR hen
  have e1 : U gb (wr i v (real chunk q gb)) =
      { U gb (wr i v R) with ppu := DmaPpu.set_halted (U gb (wr i v R)).ppu (held R) } := by
    have w : wr i v (real chunk q gb) =
        { wr i v R with ppu := DmaPpu.set_halted (wr i v R).ppu (held R) } := by
      simp only [real, tail, hRdef, wr, dl.halted_write]
    rw [w]; rfl
  have own : Owned (U gb (wr i v R)) := by
    refine dl.own_rest (wr i v R) _ rfl (dl.own_write _ _ _ ?_)
    rw [hR]; exact dl.own_run_t n _ hown
  have en : DmaPpu.hdma_enabled (U gb (wr i v R)).ppu = false :=
    (dl.en_write _ i v).trans hen
  rw [e1, dl.halted_run_t M_T _ (held R) own en]
  have hstop : ((dmaCpu gb).phase == .stopped) = ((wr i v (base q gb cart0)).cpu.phase == .stopped) := by
    have a : ((dmaCpu gb).phase == .stopped) = false := by
      cases e : (dmaCpu gb).phase <;> first | rfl | exact absurd e hcstop
    have b : (gb.cpu.phase == .stopped) = false := by
      cases e : gb.cpu.phase <;> first | rfl | exact absurd e hph2
    exact a.trans b.symm
  have comm : run_t n (U gb (wr i v (base q gb cart0))) = U gb (wr i v R) := by
    unfold U
    rw [Commute.run_t_Wr, run_t_Gc n _ _ _ _ _ _ hstop, dl.write_run_t n _ i v hown, ← hR]
  have hbase : base q g' cart0 = U gb (wr i v (base q gb cart0)) := by rw [eg]; rfl
  have e3 : run_t M_T (U gb (wr i v R)) = flushed chunk q g' := by
    rw [hR', hbase, Equiv.run_t_add, comm]
    rfl
  rw [e3]
  simp only [m_cycle_tail, real, tail, law.halted_twice]
  rfl

end Ratboy.Quick.CaseStallDma
