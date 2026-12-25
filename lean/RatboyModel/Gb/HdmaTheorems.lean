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

theorem ticked_take_ppu_irqs (g : Gb P A) : Ticked g (take_ppu_irqs g) := by
  unfold take_ppu_irqs
  simp only
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ticked_count_frame (g : Gb P A) : Ticked g (count_frame g) := by
  unfold count_frame blit
  simp only
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ticked_dot (g : Gb P A) : Ticked g (dot g) := by
  unfold dot
  simp only
  have a : Ticked g (take_ppu_irqs { g with ppu := DmaPpu.dot g.ppu }) :=
    Ticked.trans (b := { g with ppu := DmaPpu.dot g.ppu })
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (ticked_take_ppu_irqs _)
  split
  · exact Ticked.trans (Ticked.trans a (ticked_count_frame _))
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact Ticked.trans a ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ticked_tick (g : Gb P A) : Ticked g (tick g) := by
  unfold tick
  simp only
  let g1 : Gb P A := { g with tick_phase := g.tick_phase + 1,
                              counters := { g.counters with ticks := g.counters.ticks + 1 } }
  have a : Ticked g g1 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  split <;> split
  · exact Ticked.trans (Ticked.trans a (ticked_dot g1))
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact Ticked.trans a (ticked_dot g1)
  · exact Ticked.trans a ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact a

theorem ticked_counter_t (g : Gb P A) : Ticked g (counter_t g) := by
  unfold counter_t apply_edges
  simp only
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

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

/-- What an OAM DMA step during a transfer leaves alone. -/
theorem step_during_hdma_frame (g : Gb P A) (src : UInt16) (v : UInt8) :
    let g' := Dma.step_during_hdma g src v
    g'.hdma = g.hdma ∧ g'.cpu = g.cpu ∧ g'.double_speed = g.double_speed ∧
      g'.switch_pause = g.switch_pause := by
  unfold Dma.step_during_hdma Dma.hdma_oam_write Dma.advance Dma.finish_dma
  simp only
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl, rfl⟩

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
      { g with hdma := { g.hdma with src := g.hdma.src + 1 } } g.hdma.src (source g)
    obtain ⟨hh, hc, hd, hp⟩ := f
    unfold copy_byte
    simp only [if_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [hh, hc, hd, hp]
    · rfl
    · rfl
    · exact sub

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
  have nc : ¬ (h.dst.toNat + ((h.ff55 &&& 0x7F).toNat + 1) * 16 ≥ 65536) := by omega
  simp [hr, nc]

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

theorem finish_hdma_ff55 (g : Gb P A) (nh : held g = false) (z : g.hdma.after_len = 0)
    (b7 : g.hdma.ff55 &&& 0x80 = 0) :
    (finish g).hdma.ff55 = 0xFF ∧ (finish g).hdma.request = .None ∧
      (finish g).hdma.copying = false ∧ (finish g).hdma.src = g.hdma.src ∧
      (finish g).hdma.dst = g.hdma.dst := by
  have v : finish_ff55 ((fun h : Gb P A =>
      { h with ppu := DmaPpu.set_hdma_in_progress h.ppu false })
      (take_request { g with hdma := { g.hdma with copying := false, tail := false,
                                                    short := false, request := .None } }).1)
      = 0xFF := by
    unfold finish_ff55 take_request
    have nh' : held ((fun h : Gb P A =>
        { h with ppu := DmaPpu.set_hdma_in_progress h.ppu false })
        (take_request { g with hdma := { g.hdma with copying := false, tail := false,
                                                      short := false, request := .None } }).1)
        = false := nh
    unfold take_request at nh'
    simp only at nh' ⊢
    rw [nh']
    simp only [Bool.false_eq_true, if_false, z, b7]
    decide
  unfold finish
  simp only
  unfold switch_off
  simp only at v ⊢
  rw [v]
  have n : ((0xFF : UInt8) &&& 0x80 != 0) = true := by decide
  simp only [n, if_true]
  unfold take_request
  simp only
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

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

/-- `finish` takes the PPU's flag and clears the request: without a new one, nothing more moves. -/
theorem finish_clears (g : Gb P A)
    (law : ∀ p : P, (DmaPpu.take_hdma_request (DmaPpu.take_hdma_request p).1).2 = false) :
    (finish g).hdma.request = .None ∧ (finish g).hdma.copying = false ∧
      (finish g).hdma.tail = false := by
  unfold finish switch_off take_request
  simp only
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl⟩

end Hdma

namespace Clock

/-- **No request, no bytes.** With no HDMA request and no transfer running, the M-cycle is the
CPU's (or a stall's), not a service. -/
theorem no_request_no_service (g : Gb P A) (out : Output)
    (hc : (prologue g).hdma.copying = false) (hr : (prologue g).hdma.request = .None)
    (hw : (dmg_early_wake (prologue g)).hdma.request = .None) :
    (m_cycle_body g out).2.2 = true := by
  unfold m_cycle_body
  simp only [hc, Bool.false_eq_true, if_false]
  split
  · rfl
  · have s : serves (dmg_early_wake (prologue g)) = false := by
      unfold serves
      rw [hw]; rfl
    simp only [s, Bool.false_eq_true, if_false]

end Clock
end Ratboy.Gb
