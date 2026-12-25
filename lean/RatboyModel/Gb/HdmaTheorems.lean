/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Gb.Clock
/-! HDMA and GDMA: the T-cycles of a held M-cycle leave the DMA alone, a byte window moves the next
bytes, a general transfer of `n` blocks moves `16 n` bytes and ends with FF55 = $FF, and an HBlank
request moves at most one block. -/

namespace Ratboy.Gb

open Ratboy.Gb

variable {P A : Type} [DmaPpu P] [ClockApu A]

/-- What the T-cycles of an M-cycle leave alone: they run the timer, the serial port, the PPU's
dots and interrupt requests, the APU and the cartridge clock. -/
structure Ticked (a b : Gb P A) : Prop where
  cpu : b.cpu = a.cpu
  hdma : b.hdma = a.hdma
  dma : b.dma = a.dma
  double_speed : b.double_speed = a.double_speed
  switch_pause : b.switch_pause = a.switch_pause
  ie : b.ie = a.ie
  config : b.config = a.config
  stop_mode : b.stop_mode = a.stop_mode
  speed_armed : b.speed_armed = a.speed_armed
  cgb_mode : b.cgb_mode = a.cgb_mode
  stall : b.stall = a.stall
  counter_reset_due : b.counter_reset_due = a.counter_reset_due
  wram : b.wram = a.wram
  joypad : b.joypad = a.joypad

theorem Ticked.refl (a : Gb P A) : Ticked a a :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Ticked.trans {a b c : Gb P A} (x : Ticked a b) (y : Ticked b c) : Ticked a c :=
  ⟨y.cpu.trans x.cpu, y.hdma.trans x.hdma, y.dma.trans x.dma, y.double_speed.trans x.double_speed,
   y.switch_pause.trans x.switch_pause, y.ie.trans x.ie, y.config.trans x.config,
   y.stop_mode.trans x.stop_mode, y.speed_armed.trans x.speed_armed, y.cgb_mode.trans x.cgb_mode,
   y.stall.trans x.stall, y.counter_reset_due.trans x.counter_reset_due, y.wram.trans x.wram,
   y.joypad.trans x.joypad⟩

namespace Clock

open Ratboy.Timer

theorem ticked_ite {g a b : Gb P A} {c : Prop} [Decidable c] (x : Ticked g a) (y : Ticked g b) :
    Ticked g (if c then a else b) := by
  split
  · exact x
  · exact y

/-- A record update that leaves the fields of `Ticked` alone. -/
local macro "hdma_same_tac" : term => `(⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem ticked_take_ppu_irqs (g : Gb P A) : Ticked g (take_ppu_irqs g) := by
  unfold take_ppu_irqs
  generalize DmaPpu.irq_lines g.ppu = r
  generalize DmaPpu.irq_cc g.ppu = due
  obtain ⟨p, lines⟩ := r
  dsimp only
  have h : ∀ x : Gb P A, Ticked g x → Ticked g
      (if x.ppu_irq_hold != 0 && decide (DmaPpu.cc x.ppu ≥ x.ppu_irq_due) then
        { x with iflag := x.iflag ||| x.ppu_irq_hold, ppu_irq_hold := 0, irq_time := x.ppu_irq_due }
      else x) :=
    fun x t => ticked_ite (t.trans hdma_same_tac) t
  apply h
  have p0 : Ticked g { g with ppu := p } := hdma_same_tac
  exact ticked_ite (ticked_ite (p0.trans hdma_same_tac) (p0.trans hdma_same_tac)) p0

theorem ticked_paint_blank (g : Gb P A) : Ticked g (paint_blank g) := by
  unfold paint_blank
  exact ticked_ite hdma_same_tac (Ticked.refl g)

theorem ticked_blit (g : Gb P A) : Ticked g (blit g) := by
  unfold blit
  have a : Ticked g (if (DmaPpu.lcd_on g.ppu || g.blank_lcd) = true then paint_blank g else g) :=
    ticked_ite (ticked_paint_blank g) (Ticked.refl g)
  exact ⟨a.cpu, a.hdma, a.dma, a.double_speed, a.switch_pause, a.ie, a.config, a.stop_mode,
    a.speed_armed, a.cgb_mode, a.stall, a.counter_reset_due, a.wram, a.joypad⟩

theorem ticked_count_frame (g : Gb P A) : Ticked g (count_frame g) := by
  unfold count_frame
  have b := ticked_blit g
  generalize blit g = x at b ⊢
  dsimp only
  exact b.trans (ticked_ite hdma_same_tac hdma_same_tac)

/-- `dot`'s last two steps, for any state. -/
theorem ticked_after_irqs (x : Gb P A) :
    Ticked x (let gb := if DmaPpu.vblank_started x.ppu then count_frame x else x
              if gb.stop_mode then gb else { gb with apu := ClockApu.tick gb.apu }) := by
  dsimp only
  have c : Ticked x (if DmaPpu.vblank_started x.ppu then count_frame x else x) :=
    ticked_ite (ticked_count_frame x) (Ticked.refl x)
  exact ticked_ite c ⟨c.cpu, c.hdma, c.dma, c.double_speed, c.switch_pause, c.ie, c.config,
    c.stop_mode, c.speed_armed, c.cgb_mode, c.stall, c.counter_reset_due, c.wram, c.joypad⟩

theorem ticked_dot (g : Gb P A) : Ticked g (dot g) := by
  have p0 : Ticked g { g with ppu := DmaPpu.dot g.ppu } := hdma_same_tac
  exact (p0.trans (ticked_take_ppu_irqs _)).trans (ticked_after_irqs _)

/-- `tick`'s steps after the counters, for any state. -/
theorem ticked_after_count (x : Gb P A) :
    Ticked x (let gb := if x.tick_phase &&& 1 == 0 then dot x else x
              if gb.tick_phase == 0 then { gb with cart := gb.cart.tick } else gb) := by
  dsimp only
  have c : Ticked x (if x.tick_phase &&& 1 == 0 then dot x else x) :=
    ticked_ite (ticked_dot x) (Ticked.refl x)
  exact ticked_ite ⟨c.cpu, c.hdma, c.dma, c.double_speed, c.switch_pause, c.ie, c.config,
    c.stop_mode, c.speed_armed, c.cgb_mode, c.stall, c.counter_reset_due, c.wram, c.joypad⟩ c

theorem ticked_tick (g : Gb P A) : Ticked g (tick g) := by
  have a : Ticked g { g with tick_phase := g.tick_phase + 1,
                              counters := { g.counters with ticks := g.counters.ticks + 1 } } := hdma_same_tac
  exact a.trans (ticked_after_count _)

theorem ticked_serial (x : Gb P A) :
    Ticked x (let (s, done) := x.serial.tick
              let gb := { x with serial := s }
              if done then { gb with iflag := gb.iflag ||| 0x08 } else gb) := by
  generalize x.serial.tick = q
  obtain ⟨sr, done⟩ := q
  dsimp only
  exact ticked_ite hdma_same_tac hdma_same_tac

theorem ticked_counter_t (g : Gb P A) : Ticked g (counter_t g) := by
  unfold counter_t
  apply ticked_ite (Ticked.refl g)
  generalize g.timer.tick (apu_bit g.double_speed) 0 = r
  obtain ⟨t, edges⟩ := r
  have a : Ticked g (apply_edges { g with timer := t } edges) := by
    unfold apply_edges
    exact ticked_ite hdma_same_tac hdma_same_tac
  exact a.trans (ticked_serial _)

theorem ticked_ticks_n (n : Nat) : ∀ g : Gb P A, Ticked g (ticks_n n g) := by
  induction n with
  | zero => exact fun g => Ticked.refl g
  | succ n ih => exact fun g => Ticked.trans (ticked_tick g) (ih (tick g))

theorem ticked_t_cycle (g : Gb P A) : Ticked g (t_cycle g) :=
  Ticked.trans (ticked_counter_t g) (ticked_ticks_n _ _)

theorem ticked_run_t (n : Nat) : ∀ g : Gb P A, Ticked g (run_t n g) := by
  induction n with
  | zero => exact fun g => Ticked.refl g
  | succ n ih => exact fun g => Ticked.trans (ticked_t_cycle g) (ih (t_cycle g))

end Clock

namespace Hdma

/-! ## One byte -/

/-- Equal in what an OAM DMA step leaves alone. -/
structure Kept (g g' : Gb P A) : Prop where
  hdma : g'.hdma = g.hdma
  cpu : g'.cpu = g.cpu
  double_speed : g'.double_speed = g.double_speed
  switch_pause : g'.switch_pause = g.switch_pause

theorem Kept.refl (g : Gb P A) : Kept g g := ⟨rfl, rfl, rfl, rfl⟩
theorem Kept.trans {a b c : Gb P A} (x : Kept a b) (y : Kept b c) : Kept a c :=
  ⟨y.hdma.trans x.hdma, y.cpu.trans x.cpu, y.double_speed.trans x.double_speed,
   y.switch_pause.trans x.switch_pause⟩

theorem kept_ite {g a b : Gb P A} {c : Prop} [Decidable c] (x : Kept g a) (y : Kept g b) :
    Kept g (if c then a else b) := by
  split
  · exact x
  · exact y

theorem kept_advance (g : Gb P A) : Kept g (Dma.advance g) := by
  unfold Dma.advance
  exact kept_ite ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩

theorem kept_finish_dma (g : Gb P A) : Kept g (Dma.finish_dma g) := by
  unfold Dma.finish_dma
  exact kept_ite ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩

theorem kept_hdma_oam_write (g : Gb P A) (src : UInt16) (v : UInt8) :
    Kept g (Dma.hdma_oam_write g src v) := by
  unfold Dma.hdma_oam_write
  exact kept_ite ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩

theorem step_during_hdma_frame (g : Gb P A) (src : UInt16) (v : UInt8) :
    Kept g (Dma.step_during_hdma g src v) := by
  unfold Dma.step_during_hdma
  refine kept_ite (Kept.refl g) ?_
  have a := kept_advance g
  generalize Dma.advance g = x at a ⊢
  exact kept_ite (a.trans (kept_hdma_oam_write x src v))
    (kept_ite (a.trans (kept_finish_dma x)) a)

/-- What moving bytes changes: the source and destination counters and the bytes left. -/
structure Moved (g g' : Gb P A) (k : Nat) : Prop where
  src : g'.hdma.src = g.hdma.src + UInt16.ofNat k
  dst : g'.hdma.dst = g.hdma.dst + UInt16.ofNat k
  left : g'.hdma.bytes_left.toNat = g.hdma.bytes_left.toNat - k
  hdma : g'.hdma = { g.hdma with src := g'.hdma.src, dst := g'.hdma.dst,
                                 bytes_left := g'.hdma.bytes_left }
  cpu : g'.cpu = g.cpu
  double_speed : g'.double_speed = g.double_speed
  switch_pause : g'.switch_pause = g.switch_pause

theorem Moved.zero (g : Gb P A) : Moved g g 0 :=
  ⟨by simp, by simp, by simp, rfl, rfl, rfl, rfl⟩

theorem Moved.trans {a b c : Gb P A} {i j : Nat} (x : Moved a b i) (y : Moved b c j) :
    Moved a c (i + j) := by
  refine ⟨?_, ?_, ?_, ?_, y.cpu.trans x.cpu, y.double_speed.trans x.double_speed,
    y.switch_pause.trans x.switch_pause⟩
  · rw [y.src, x.src, UInt16.ofNat_add, UInt16.add_assoc]
  · rw [y.dst, x.dst, UInt16.ofNat_add, UInt16.add_assoc]
  · rw [y.left, x.left]; omega
  · rw [y.hdma, x.hdma]

theorem moved_of_ticked {a b : Gb P A} (t : Ticked a b) : Moved a b 0 :=
  ⟨by simp [t.hdma], by simp [t.hdma], by simp [t.hdma], by simp [t.hdma], t.cpu, t.double_speed,
   t.switch_pause⟩

theorem moved_copy_byte (g : Gb P A) (s : Bool) (h : 0 < g.hdma.bytes_left.toNat) :
    Moved g (copy_byte g s) 1 := by
  have sub : (g.hdma.bytes_left - 1).toNat = g.hdma.bytes_left.toNat - 1 := by
    rw [UInt16.toNat_sub_of_le]
    · rfl
    · rw [UInt16.le_iff_toNat_le]; exact h
  cases s with
  | false => exact ⟨rfl, rfl, sub, rfl, rfl, rfl, rfl⟩
  | true =>
    have f := step_during_hdma_frame
      { g with hdma := { g.hdma with src := g.hdma.src + 1 } } g.hdma.src (read_source g g.hdma.src)
    unfold copy_byte
    simp only [if_true]
    generalize Dma.step_during_hdma { g with hdma := { g.hdma with src := g.hdma.src + 1 } }
      g.hdma.src (read_source g g.hdma.src) = x at f ⊢
    obtain ⟨hh, hc, hd, hp⟩ := f
    refine ⟨?_, ?_, ?_, ?_, hc, hd, hp⟩
    · show x.hdma.src = _
      rw [hh]
      rfl
    · show x.hdma.dst + 1 = _
      rw [hh]
      rfl
    · show (x.hdma.bytes_left - 1).toNat = _
      rw [hh]
      exact sub
    · show ({ x.hdma with dst := x.hdma.dst + 1, bytes_left := x.hdma.bytes_left - 1 } : Ratboy.Gb.Hdma) = _
      rw [hh]

theorem moved_copy_if (g : Gb P A) (s : Bool) :
    Moved g (copy_if g s) (min 1 g.hdma.bytes_left.toNat) := by
  unfold copy_if
  split
  · rename_i h
    have h' : 0 < g.hdma.bytes_left.toNat := by
      have := UInt16.lt_iff_toNat_lt.mp h
      simpa using this
    rw [Nat.min_eq_left h']
    exact moved_copy_byte g s h'
  · rename_i h
    have h' : g.hdma.bytes_left.toNat = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro c
      exact h (UInt16.lt_iff_toNat_lt.mpr (by simpa using c))
    rw [h']
    exact Moved.zero g

/-- Bytes a held M-cycle can move: two at single speed, one at double speed. -/
def per_cycle (double_speed : Bool) : Nat := if double_speed then 1 else 2

/-- **A byte window moves the next bytes, at most `per_cycle`.** -/
theorem moved_copy_window (g : Gb P A) :
    Moved g (copy_window g) (min (per_cycle g.double_speed) g.hdma.bytes_left.toNat) := by
  unfold copy_window per_cycle
  cases hd : g.double_speed with
  | true =>
    simp only [if_true]
    have a := moved_of_ticked (Clock.ticked_run_t Clock.M_T g)
    have b := moved_copy_if (Clock.run_t Clock.M_T g) true
    have l : (Clock.run_t Clock.M_T g).hdma.bytes_left.toNat = g.hdma.bytes_left.toNat := by
      rw [(Clock.ticked_run_t Clock.M_T g).hdma]
    rw [l] at b
    have := a.trans b
    rwa [Nat.zero_add] at this
  | false =>
    simp only [Bool.false_eq_true, if_false]
    have a := moved_of_ticked (Clock.ticked_run_t (Clock.M_T / 2) g)
    have b := moved_copy_if (Clock.run_t (Clock.M_T / 2) g) false
    have l : (Clock.run_t (Clock.M_T / 2) g).hdma.bytes_left.toNat = g.hdma.bytes_left.toNat := by
      rw [(Clock.ticked_run_t (Clock.M_T / 2) g).hdma]
    rw [l] at b
    have ab := a.trans b
    rw [Nat.zero_add] at ab
    generalize copy_if (Clock.run_t (Clock.M_T / 2) g) false = g1 at ab ⊢
    have c := moved_of_ticked (Clock.ticked_run_t (Clock.M_T - Clock.M_T / 2) g1)
    have d := moved_copy_if (Clock.run_t (Clock.M_T - Clock.M_T / 2) g1) true
    have l2 : (Clock.run_t (Clock.M_T - Clock.M_T / 2) g1).hdma.bytes_left.toNat
        = g.hdma.bytes_left.toNat - min 1 g.hdma.bytes_left.toNat := by
      rw [(Clock.ticked_run_t _ g1).hdma, ab.left]
    rw [l2] at d
    have all := (ab.trans c).trans d
    have n : min 1 g.hdma.bytes_left.toNat + 0 +
        min 1 (g.hdma.bytes_left.toNat - min 1 g.hdma.bytes_left.toNat)
        = min 2 g.hdma.bytes_left.toNat := by omega
    rwa [n] at all

/-! ## A whole service -/

/-- `n` byte windows. -/
def windows : Nat → Gb P A → Gb P A
  | 0, g => g
  | n + 1, g => windows n (copy_window g)

theorem moved_windows (n : Nat) : ∀ g : Gb P A,
    Moved g (windows n g) (min (n * per_cycle g.double_speed) g.hdma.bytes_left.toNat) := by
  induction n with
  | zero => intro g; simp only [Nat.zero_mul, Nat.zero_min]; exact Moved.zero g
  | succ n ih =>
    intro g
    have a := moved_copy_window g
    have b := ih (copy_window g)
    rw [a.double_speed, a.left] at b
    have c := a.trans b
    have e : min (per_cycle g.double_speed) g.hdma.bytes_left.toNat +
        min (n * per_cycle g.double_speed)
          (g.hdma.bytes_left.toNat - min (per_cycle g.double_speed) g.hdma.bytes_left.toNat)
        = min ((n + 1) * per_cycle g.double_speed) g.hdma.bytes_left.toNat := by
      rw [Nat.succ_mul]; omega
    rw [e] at c
    exact c

/-- The windows move every byte of the request, and no more. -/
theorem windows_move_all (g : Gb P A) (n : Nat)
    (h : g.hdma.bytes_left.toNat ≤ n * per_cycle g.double_speed) :
    let g' := windows n g
    g'.hdma.bytes_left = 0 ∧ g'.hdma.src = g.hdma.src + g.hdma.bytes_left ∧
      g'.hdma.dst = g.hdma.dst + g.hdma.bytes_left ∧ g'.hdma.ff55 = g.hdma.ff55 ∧
      g'.hdma.after_len = g.hdma.after_len := by
  intro g'
  have m := moved_windows n g
  rw [Nat.min_eq_right h] at m
  have k : UInt16.ofNat g.hdma.bytes_left.toNat = g.hdma.bytes_left := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply UInt16.toNat_inj.mp
    rw [m.left]; simp
  · rw [m.src, k]
  · rw [m.dst, k]
  · rw [m.hdma]
  · rw [m.hdma]

/-! ## The length of a request, and the end of a service -/

/-- A general request asks for every block; an HBlank request for one; neither passes the end of
the destination counter. -/
theorem lengths_general (h : Hdma) (hr : h.request = .General)
    (hfit : h.dst.toNat + ((h.ff55 &&& 0x7F).toNat + 1) * 16 < 0x10000) :
    lengths h = (((h.ff55 &&& 0x7F).toNat + 1) * 16, 0, h.ff55) := by
  unfold lengths
  have nc : decide (h.dst.toNat + ((h.ff55 &&& 0x7F).toNat + 1) * 16 ≥ 65536) = false :=
    decide_eq_false (by omega)
  have hn : (h.request == Request.Hblank) = false := by rw [hr]; rfl
  simp only [hn, Bool.false_eq_true, if_false, nc, Nat.sub_self]

theorem lengths_hblank_le (h : Hdma) (hr : h.request = .Hblank) : (lengths h).1 ≤ 16 := by
  unfold lengths
  simp only [hr, beq_self_eq_true, if_true]
  by_cases c : h.dst.toNat + 16 ≥ 65536
  · simp [c]; omega
  · simp [c]

theorem blocks_len (h : Hdma) : (lengths h).1 ≤ 2048 := by
  have a : (h.ff55 &&& 0x7F).toNat ≤ 127 := by
    rw [UInt8.toNat_and]
    exact Nat.and_le_right
  have d : h.dst.toNat < 65536 := h.dst.toNat_lt
  unfold lengths
  split <;> (simp only [decide_eq_true_eq]; split <;> omega)

/-- **An HBlank request moves at most one block.** -/
theorem hblank_at_most_one_block (g : Gb P A) (op : UInt8) (hr : g.hdma.request = .Hblank) :
    (start g op).hdma.bytes_left.toNat ≤ 16 := by
  have := lengths_hblank_le g.hdma hr
  show (UInt16.ofNat (lengths g.hdma).1).toNat ≤ 16
  rw [UInt16.toNat_ofNat']
  exact Nat.le_trans (Nat.mod_le _ _) this

/-- **A general request starts with all `16 n` bytes**, `n` = FF55 bits 0-6 plus 1. -/
theorem gdma_start (g : Gb P A) (op : UInt8) (hr : g.hdma.request = .General)
    (hfit : g.hdma.dst.toNat + ((g.hdma.ff55 &&& 0x7F).toNat + 1) * 16 < 0x10000) :
    let g' := start g op
    g'.hdma.bytes_left.toNat = 16 * ((g.hdma.ff55 &&& 0x7F).toNat + 1) ∧ g'.hdma.after_len = 0 ∧
      g'.hdma.ff55 = g.hdma.ff55 ∧ g'.hdma.src = g.hdma.src ∧ g'.hdma.dst = g.hdma.dst ∧
      g'.hdma.copying = true ∧ g'.cpu = g.cpu ∧ g'.double_speed = g.double_speed := by
  intro g'
  have l := lengths_general g.hdma hr hfit
  have bound : (g.hdma.ff55 &&& 0x7F).toNat ≤ 127 := by
    rw [UInt8.toNat_and]; exact Nat.and_le_right
  have e : g' = start g op := rfl
  unfold start at e
  rw [l] at e
  simp only at e
  rw [e]
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · show (UInt16.ofNat _).toNat = _
    rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    omega
  · show UInt16.ofNat _ = 0
    split <;> rfl

/-- `switch_off` with FF55 = $FF. -/
theorem switch_off_done (x : Gb P A) (h : x.hdma.ff55 = 0xFF) :
    (switch_off x).hdma = { x.hdma with off_active := false } := by
  unfold switch_off
  have n : (x.hdma.ff55 &&& 0x80 != 0) = true := by rw [h]; rfl
  rw [if_pos n]
  dsimp only
  split <;> rfl

theorem finish_hdma_ff55 (g : Gb P A) (nh : held g = false) (z : g.hdma.after_len = 0)
    (b7 : g.hdma.ff55 &&& 0x80 = 0) :
    (finish g).hdma.ff55 = 0xFF ∧ (finish g).hdma.request = .None ∧
      (finish g).hdma.copying = false ∧ (finish g).hdma.src = g.hdma.src ∧
      (finish g).hdma.dst = g.hdma.dst := by
  unfold finish take_request
  dsimp only
  generalize (DmaPpu.take_hdma_request g.ppu) = r
  generalize hy : ({ g with
      ppu := DmaPpu.set_hdma_in_progress r.1 false
      hdma := { g.hdma with copying := false, tail := false, short := false, request := .None } }
    : Gb P A) = y
  have yh : y.hdma = { g.hdma with copying := false, tail := false, short := false,
                                    request := .None } := by rw [← hy]
  have yn : held y = false := by rw [← hy]; exact nh
  have v : finish_ff55 y = 0xFF := by
    unfold finish_ff55
    rw [yn, yh]
    simp only [Bool.false_eq_true, if_false, z, b7]
    decide
  rw [switch_off_done _ v]
  dsimp only
  try simp only [v, yh]

  all_goals exact ⟨trivial, trivial, trivial, trivial, trivial⟩

/-- **A GDMA of `n` blocks moves `16 n` bytes and FF55 ends at $FF.** From the start of the
service, any number of byte windows that is enough at the current speed (`16 n / 2` at single,
`16 n` at double speed) moves exactly `16 n` bytes, and `finish` then leaves FF55 = $FF. The CPU
is not halted (in a speed switch's pause FF55 keeps the length instead: `finish_ff55`), and the
destination counter does not pass $FFFF. -/
theorem gdma_moves (g : Gb P A) (op : UInt8) (hr : g.hdma.request = .General)
    (hfit : g.hdma.dst.toNat + ((g.hdma.ff55 &&& 0x7F).toNat + 1) * 16 < 0x10000)
    (b7 : g.hdma.ff55 &&& 0x80 = 0) (run : g.cpu.phase ≠ .halted ∧ g.cpu.phase ≠ .stopped)
    (n : Nat) (hn : 16 * ((g.hdma.ff55 &&& 0x7F).toNat + 1) ≤ n * per_cycle g.double_speed) :
    let len := UInt16.ofNat (16 * ((g.hdma.ff55 &&& 0x7F).toNat + 1))
    let g' := finish (windows n (start g op))
    g'.hdma.src = g.hdma.src + len ∧ g'.hdma.dst = g.hdma.dst + len ∧ g'.hdma.ff55 = 0xFF ∧
      g'.hdma.request = .None ∧ g'.hdma.copying = false := by
  intro len g'
  obtain ⟨hl, ha, hf, hs, hd, _, hc, hds⟩ := gdma_start g op hr hfit
  have w := windows_move_all (start g op) n (by rw [hl, hds]; exact hn)
  obtain ⟨_, wsrc, wdst, wf, wa⟩ := w
  have m := moved_windows n (start g op)
  have nh : held (windows n (start g op)) = false := by
    unfold held
    rw [m.cpu, hc]
    cases hp : g.cpu.phase <;> simp_all
  have fin := finish_hdma_ff55 (windows n (start g op)) nh (wa.trans ha) (by rw [wf, hf]; exact b7)
  obtain ⟨f1, f2, f3, f4, f5⟩ := fin
  have el : (start g op).hdma.bytes_left = len := by
    apply UInt16.toNat_inj.mp
    have bound : (g.hdma.ff55 &&& 0x7F).toNat ≤ 127 := by
      rw [UInt8.toNat_and]; exact Nat.and_le_right
    rw [hl]
    show _ = (UInt16.ofNat _).toNat
    rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_, f1, f2, f3⟩
  · rw [f4, wsrc, hs, el]
  · rw [f5, wdst, hd, el]

/-! ## Requests -/

theorem switch_off_kept (x : Gb P A) :
    (switch_off x).hdma.request = x.hdma.request ∧ (switch_off x).hdma.copying = x.hdma.copying ∧
      (switch_off x).hdma.tail = x.hdma.tail := by
  unfold switch_off
  generalize (x.hdma.ff55 &&& 0x80 != 0) = c
  cases c
  · exact ⟨rfl, rfl, rfl⟩
  · dsimp only [if_true]
    generalize DmaPpu.hdma_enabled x.ppu = e
    cases e <;> exact ⟨rfl, rfl, rfl⟩

/-- **`finish` leaves no request and no transfer running**: without a new request from the PPU, a
register write or a HALT exit, nothing more moves (`no_request_no_service`). -/
theorem finish_clears (g : Gb P A) :
    (finish g).hdma.request = .None ∧ (finish g).hdma.copying = false ∧
      (finish g).hdma.tail = false := by
  unfold finish take_request
  dsimp only
  exact switch_off_kept _

end Hdma

namespace Clock

/-- **No request, no bytes.** With no HDMA request and no transfer running, the M-cycle is the
CPU's (or a stall's), not a service. -/
theorem no_request_no_service (g : Gb P A) (out : Output)
    (hc : (prologue g).hdma.copying = false)
    (hw : (dmg_early_wake (prologue g)).hdma.request = .None) :
    (m_cycle_body g out).2.2 = true := by
  have s : serves (dmg_early_wake (prologue g)) = false := by
    unfold serves
    generalize dmg_early_wake (prologue g) = x at hw ⊢
    have n : (x.hdma.request != Request.None) = false := by rw [hw]; rfl
    rw [n, Bool.false_and]
  unfold m_cycle_body
  dsimp only
  generalize prologue g = x at hc s ⊢
  rw [hc]
  simp only [Bool.false_eq_true, if_false]
  split
  · rfl
  · rw [s]
    simp only [Bool.false_eq_true, if_false]

end Clock
end Ratboy.Gb
