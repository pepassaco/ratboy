/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.MachineLink
/-! The functions of `clock.rt` that `Gb::cycle` runs: the model's (`Gb/ClockTick.lean`,
`Gb/Clock.lean`) are the specifications of `GbClock.antt` through `absG`. -/

namespace Ratboy.Machine.Link

open Ratboy.Gb RatboyModel.Spec

variable {P A : Type}

/-! ## Numbers -/

private theorem beq_u8 (x y : UInt8) : (x == y) = Nat.beq x.toNat y.toNat := by
  cases h : Nat.beq x.toNat y.toNat with
  | true =>
    have e : x = y := UInt8.toNat_inj.mp (Nat.eq_of_beq_eq_true h)
    rw [e]; exact decide_eq_true rfl
  | false =>
    refine decide_eq_false (fun e => ?_)
    rw [e] at h
    have r : Nat.beq y.toNat y.toNat = true := Nat.beq_eq ▸ rfl
    rw [r] at h; exact Bool.noConfusion h

private theorem pos32 (x : UInt32) : decide (x > 0) = !Nat.beq x.toNat 0 := by
  cases h : Nat.beq x.toNat 0 with
  | true =>
    have e : x = 0 := UInt32.toNat_inj.mp (Nat.eq_of_beq_eq_true h)
    rw [e]; rfl
  | false =>
    refine decide_eq_true (UInt32.lt_iff_toNat_lt.mpr ?_)
    have : x.toNat ≠ 0 := fun e => by rw [e] at h; exact absurd h (by decide)
    exact Nat.pos_of_ne_zero this

private theorem add64 (x : UInt64) : (x + 1).toNat = GbClock.wrap64 (x.toNat + 1) := by
  rw [UInt64.toNat_add]; rfl

private theorem ble32 (x y : UInt32) : decide (x ≤ y) = Nat.ble x.toNat y.toNat := by
  cases h : Nat.ble x.toNat y.toNat with
  | true => exact decide_eq_true (UInt32.le_iff_toNat_le.mpr (Nat.le_of_ble_eq_true h))
  | false =>
    refine decide_eq_false (fun l => ?_)
    rw [Nat.ble_eq_true_of_le (UInt32.le_iff_toNat_le.mp l)] at h
    exact Bool.noConfusion h

/-! ## The picture at a frame boundary -/

section
variable [MachinePpu P]

omit [MachinePpu P] in
private theorem blit_held_link (gb : Gb P A) :
    (decide (gb.stall > 0) || (gb.cpu.phase == .stopped && decide (gb.switch_pause > 0))) =
      GbClock.blit_held (absG gb) := by
  rw [pos32, pos32]
  unfold GbClock.blit_held
  dsimp only
  show _ = (!Nat.beq gb.stall.toNat 0 ||
    (_ && !Nat.beq gb.switch_pause.toNat 0))
  have e : (gb.cpu.phase == .stopped) = (match gb.cpu.phase with | .stopped => true | _ => false) := by
    cases gb.cpu.phase <;> rfl
  rw [e]
  show _ = (!Nat.beq gb.stall.toNat 0 ||
    (_ && !Nat.beq gb.switch_pause.toNat 0))
  congr 2
  show _ = _
  have p : (absG gb).cpu.phase = Cpu.absPhase gb.cpu.phase := rfl
  rw [p]
  cases gb.cpu.phase <;> rfl

private theorem paint_blank_link (gb : Gb P A) :
    absG (Clock.paint_blank gb) = GbClock.paint_blank (portOf P) (absG gb) := by
  have h := blit_held_link gb
  unfold Clock.paint_blank GbClock.paint_blank GbClock.blank_colour
  dsimp only
  rw [h]
  have e1 : (absG gb).blank_lcd = gb.blank_lcd := rfl
  have e2 : (absG gb).config.cgb = gb.config.is_cgb := rfl
  rw [e1, e2]
  cases GbClock.blit_held (absG gb) <;> cases gb.blank_lcd <;> cases gb.config.is_cgb <;> rfl

theorem blit_link (gb : Gb P A) :
    absG (Clock.blit gb) = GbClock.blit (portOf P) (absG gb) := by
  have k := paint_blank_link gb
  unfold Clock.blit GbClock.blit
  dsimp only
  have l : (portOf P).lcd_on (absG gb).ppu = DmaPpu.lcd_on gb.ppu := rfl
  have e1 : (absG gb).blank_lcd = gb.blank_lcd := rfl
  rw [l, e1]
  cases DmaPpu.lcd_on gb.ppu <;> cases gb.blank_lcd
  · rfl
  · show _ = { GbClock.paint_blank (portOf P) (absG gb) with blank_lcd := !false }
    rw [← k]; rfl
  · show _ = { GbClock.paint_blank (portOf P) (absG gb) with blank_lcd := !true }
    rw [← k]; rfl
  · show _ = { GbClock.paint_blank (portOf P) (absG gb) with blank_lcd := !true }
    rw [← k]; rfl

theorem count_frame_link (gb : Gb P A) :
    absG (Clock.count_frame gb) = GbClock.count_frame (portOf P) (absG gb) := by
  unfold Clock.count_frame GbClock.count_frame
  dsimp only
  rw [← blit_link gb]
  generalize Clock.blit gb = g
  have f : absG { g with counters := { g.counters with frames := g.counters.frames + 1 } } =
      GbClock.frame_counted (absG g) := by
    show _ = { absG g with counters := { absCounters g.counters with
      frames := GbClock.wrap64 (g.counters.frames.toNat + 1) } }
    rw [← add64]; rfl
  rw [← f]
  unfold GbClock.count_vblank
  dsimp only
  show _ = (match DmaPpu.lcd_on g.ppu with | true => _ | false => _)
  cases DmaPpu.lcd_on g.ppu with
  | false => rfl
  | true =>
    show _ = GbClock.vblank_counted _
    unfold GbClock.vblank_counted
    show _ = { absG g with counters := { absCounters g.counters with
      frames := (g.counters.frames + 1).toNat,
      vblanks := GbClock.wrap64 (g.counters.vblanks.toNat + 1) } }
    rw [← add64 g.counters.vblanks]; rfl

/-! ## `m_cycle_tail` and the CPU's state -/

omit [MachinePpu P] in
theorem held_link (gb : Gb P A) : held gb = GbClock.held_g (absG gb) := by
  unfold held GbClock.held_g
  rw [pos32]
  dsimp only
  have p : (absG gb).cpu.phase = Cpu.absPhase gb.cpu.phase := rfl
  have q : (absG gb).switch_pause = gb.switch_pause.toNat := rfl
  have r : (absG gb).stop_mode = gb.stop_mode := rfl
  rw [p, q, r]
  cases gb.cpu.phase <;> rfl

theorem m_cycle_tail_link (gb : Gb P A) :
    absG (Clock.m_cycle_tail gb) = GbClock.m_cycle_tail (portOf P) (absG gb) := by
  unfold GbClock.m_cycle_tail
  dsimp only
  rw [← held_link]
  rfl

omit [MachinePpu P] in
private theorem halt_checking_link (gb : Gb P A) :
    Clock.halt_checking gb.cpu = GbClock.halt_checking (absG gb) := by
  unfold Clock.halt_checking GbClock.halt_checking
  dsimp only
  rw [beq_u8, beq_u8]
  have p : (absG gb).cpu.phase = Cpu.absPhase gb.cpu.phase := rfl
  rw [p]
  cases gb.cpu.phase <;> rfl

omit [MachinePpu P] in
theorem halt_prefetch_link (gb : Gb P A) :
    Clock.halt_prefetch gb = GbClock.halt_prefetch (absG gb) := by
  unfold Clock.halt_prefetch GbClock.halt_prefetch
  rw [halt_checking_link]
  have e : (gb.ie &&& (gb.iflag ||| gb.ppu_irq_hold) &&& 0x1F != 0) =
      !Nat.beq (Nat.land (Nat.land (absG gb).ie
        (Nat.lor (absG gb).iflag (absG gb).ppu_irq_hold)) 31) 0 := by
    show (!(gb.ie &&& (gb.iflag ||| gb.ppu_irq_hold) &&& 0x1F == 0)) = _
    rw [beq_u8, UInt8.toNat_and, UInt8.toNat_and, UInt8.toNat_or]
    rfl
  rw [e]

omit [MachinePpu P] in
theorem shorten_pause_link (gb : Gb P A) :
    absG (Clock.shorten_pause gb) = GbClock.shorten_pause_g (absG gb) := by
  unfold Clock.shorten_pause GbClock.shorten_pause_g
  dsimp only
  have p : (absG gb).cpu.phase = Cpu.absPhase gb.cpu.phase := rfl
  have q : (absG gb).switch_pause = gb.switch_pause.toNat := rfl
  rw [p, q]
  have lt : decide (gb.switch_pause > 17) = Nat.blt 17 gb.switch_pause.toNat := by
    cases h : Nat.blt 17 gb.switch_pause.toNat with
    | true =>
      exact decide_eq_true (UInt32.lt_iff_toNat_lt.mpr (Nat.le_of_ble_eq_true h))
    | false =>
      refine decide_eq_false (fun l => ?_)
      have : Nat.blt 17 gb.switch_pause.toNat = true :=
        Nat.ble_eq_true_of_le (UInt32.lt_iff_toNat_lt.mp l)
      rw [this] at h; exact Bool.noConfusion h
  have st : (gb.cpu.phase == .stopped) = Step.is_stopped (Cpu.absPhase gb.cpu.phase) := by
    cases gb.cpu.phase <;> rfl
  rw [lt, st]
  cases h : (Step.is_stopped (Cpu.absPhase gb.cpu.phase) && Nat.blt 17 gb.switch_pause.toNat) with
  | false => rfl
  | true =>
    have b : Nat.blt 17 gb.switch_pause.toNat = true := (Bool.and_eq_true _ _ ▸ h).2
    have c : 17 < gb.switch_pause.toNat := Nat.le_of_ble_eq_true b
    have s : (gb.switch_pause - 17).toNat = gb.switch_pause.toNat - 17 := by
      have := gb.switch_pause.toNat_lt
      rw [UInt32.toNat_sub, show (17 : UInt32).toNat = 17 from rfl]; omega
    show _ = { absG gb with switch_pause := gb.switch_pause.toNat - 17 }
    rw [← s]; rfl

private theorem sat32 (x : UInt32) :
    (if (x == 0xFFFFFFFF) = true then x else x + 1).toNat = GbClock.sat32_inc x.toNat := by
  unfold GbClock.sat32_inc
  dsimp only
  cases h : Nat.beq x.toNat 4294967295 with
  | true =>
    have e : x = 0xFFFFFFFF := UInt32.toNat_inj.mp (Nat.eq_of_beq_eq_true h)
    rw [e]; rfl
  | false =>
    have n : x.toNat ≠ 4294967295 := fun e => by
      rw [e] at h; exact absurd h (by decide)
    have m : (x == 0xFFFFFFFF) = false :=
      decide_eq_false (fun e => n (by rw [e]; rfl))
    have := x.toNat_lt
    rw [m, if_neg Bool.false_ne_true]
    show (x + 1).toNat = x.toNat + 1
    rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl]; omega

private theorem irq_age_link (g : Gb P A) :
    GbClock.irq_age (portOf P) (absG g) = (DmaPpu.cc g.ppu - g.irq_time).toNat := by
  unfold GbClock.irq_age
  dsimp only [portOf, absG]
  have a := (DmaPpu.cc g.ppu).toNat_lt
  have b := g.irq_time.toNat_lt
  rw [UInt64.toNat_sub]; omega

/-- The model's `dmg_early_wake` after the count of HALT cycles. -/
private def m_early_wake [ClockApu A] (g : Gb P A) : Gb P A :=
  if (g.config.is_cgb || decide (g.halt_cycles < 2) || (g.ie &&& g.iflag &&& 0x1F == 0)) = true then g
  else if (decide (DmaPpu.cc g.ppu - g.irq_time ≥ 2) &&
      decide (DmaPpu.cc g.ppu - g.irq_time < 4)) = true then
    { g with cpu := Cpu.clock g.cpu 0xFF { pending := g.ie &&& g.iflag &&& 0x1F } }
  else g

private theorem early_wake_link [ClockApu A] (g : Gb P A) :
    absG (m_early_wake g) = GbClock.early_wake (portOf P) (absG g) := by
  have pe : (g.ie &&& g.iflag &&& 0x1F).toNat = GbIrq.pending (absG g).ie (absG g).iflag := by
    rw [UInt8.toNat_and, UInt8.toNat_and]; rfl
  have l2 : decide (g.halt_cycles < 2) = Nat.blt (absG g).halt_cycles 2 := by
    show _ = Nat.blt g.halt_cycles.toNat 2
    cases w : Nat.blt g.halt_cycles.toNat 2 with
    | true => exact decide_eq_true (UInt32.lt_iff_toNat_lt.mpr (Nat.le_of_ble_eq_true w))
    | false =>
      refine decide_eq_false (fun l => ?_)
      have : Nat.blt g.halt_cycles.toNat 2 = true :=
        Nat.ble_eq_true_of_le (UInt32.lt_iff_toNat_lt.mp l)
      rw [this] at w; exact Bool.noConfusion w
  have a2 : ∀ x : UInt64, decide (x ≥ 2) = Nat.ble 2 x.toNat := by
    intro x
    cases w : Nat.ble 2 x.toNat with
    | true => exact decide_eq_true (UInt64.le_iff_toNat_le.mpr (Nat.le_of_ble_eq_true w))
    | false =>
      refine decide_eq_false (fun l => ?_)
      have : Nat.ble 2 x.toNat = true := Nat.ble_eq_true_of_le (UInt64.le_iff_toNat_le.mp l)
      rw [this] at w; exact Bool.noConfusion w
  have a4 : ∀ x : UInt64, decide (x < 4) = Nat.blt x.toNat 4 := by
    intro x
    cases w : Nat.blt x.toNat 4 with
    | true => exact decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (Nat.le_of_ble_eq_true w))
    | false =>
      refine decide_eq_false (fun l => ?_)
      have : Nat.blt x.toNat 4 = true := Nat.ble_eq_true_of_le (UInt64.lt_iff_toNat_lt.mp l)
      rw [this] at w; exact Bool.noConfusion w
  have z : (g.ie &&& g.iflag &&& 0x1F == 0) =
      Nat.beq (GbIrq.pending (absG g).ie (absG g).iflag) 0 := by
    rw [beq_u8, pe]; rfl
  have key : ∀ b c : Bool,
      absG (if b = true then g
        else if c = true then
          { g with cpu := Cpu.clock g.cpu 0xFF { pending := g.ie &&& g.iflag &&& 0x1F } }
        else g) =
      (match b with
        | true => absG g
        | false =>
          match c with
          | true => { absG g with
              cpu := Step.clock (absG g).cpu 255 (GbIrq.pending (absG g).ie (absG g).iflag) }
          | false => absG g) := by
    intro b c
    cases b
    · cases c
      · rfl
      · have k := Cpu.clock_eq g.cpu 0xFF { pending := g.ie &&& g.iflag &&& 0x1F }
        have ff : (0xFF : UInt8).toNat = 255 := rfl
        rw [ff, pe] at k
        show _ = { absG g with
          cpu := Step.clock (Cpu.abs g.cpu) 255 (GbIrq.pending (absG g).ie (absG g).iflag) }
        rw [← k]; rfl
    · rfl
  unfold GbClock.early_wake m_early_wake
  dsimp only
  rw [irq_age_link, l2, a2, a4, z]
  exact key _ _

theorem dmg_early_wake_link [ClockApu A] (gb : Gb P A) :
    absG (Clock.dmg_early_wake gb) = GbClock.dmg_early_wake (portOf P) (absG gb) := by
  have hp : (gb.cpu.phase == .halted) = Step.is_halted (Cpu.absPhase gb.cpu.phase) := by
    cases gb.cpu.phase <;> rfl
  have hc := sat32 gb.halt_cycles
  have shape : Clock.dmg_early_wake gb =
      if (!(gb.cpu.phase == .halted)) = true then { gb with halt_cycles := 0 }
      else m_early_wake { gb with halt_cycles :=
        if (gb.halt_cycles == 0xFFFFFFFF) = true then gb.halt_cycles else gb.halt_cycles + 1 } :=
    rfl
  rw [shape]
  generalize (if (gb.halt_cycles == 0xFFFFFFFF) = true then gb.halt_cycles
    else gb.halt_cycles + 1) = n at hc ⊢
  have key : ∀ b : Bool,
      absG (if (!b) = true then { gb with halt_cycles := 0 }
        else m_early_wake { gb with halt_cycles := n }) =
      (match b with
        | true => GbClock.early_wake (portOf P) { absG gb with halt_cycles := n.toNat }
        | false => { absG gb with halt_cycles := 0 }) := by
    intro b
    cases b
    · rfl
    · exact early_wake_link { gb with halt_cycles := n }
  unfold GbClock.dmg_early_wake
  dsimp only
  have p : (absG gb).cpu.phase = Cpu.absPhase gb.cpu.phase := rfl
  have q : (absG gb).halt_cycles = gb.halt_cycles.toNat := rfl
  rw [p, ← hp, q, ← hc]
  exact key _

end

/-! ## Ticks -/

section
variable [MachinePpu P] [MachineApu A]

theorem dot_link (gb : Gb P A) :
    absG (Clock.dot gb) = GbClock.dot (portOf P) (coreOf P) (apuOf A) (absG gb) := by
  unfold Clock.dot GbClock.dot
  dsimp only
  have t : absG (Clock.take_ppu_irqs { gb with ppu := DmaPpu.dot gb.ppu }) =
      GbClock.take_ppu_irqs (portOf P) { absG gb with ppu := (coreOf P).dot (absG gb).ppu } :=
    take_ppu_irqs_link _
  rw [← t]
  generalize Clock.take_ppu_irqs { gb with ppu := DmaPpu.dot gb.ppu } = g
  have f : absG (if DmaPpu.vblank_started g.ppu = true then Clock.count_frame g else g) =
      GbClock.frame_dot (portOf P) (absG g) := by
    unfold GbClock.frame_dot
    dsimp only
    show _ = (match DmaPpu.vblank_started g.ppu with | true => _ | false => _)
    cases DmaPpu.vblank_started g.ppu with
    | false => rfl
    | true => exact count_frame_link g
  rw [← f]
  generalize (if DmaPpu.vblank_started g.ppu = true then Clock.count_frame g else g) = g2
  have key : ∀ b : Bool,
      absG (if b = true then g2 else { g2 with apu := ClockApu.tick g2.apu }) =
        (match b with
          | true => absG g2
          | false => { absG g2 with apu := (apuOf A).tick (absG g2).apu }) :=
    fun b => by cases b <;> rfl
  exact key g2.stop_mode

/-! `Clock.tick` in the three steps of the specification. -/

private def m_ticked (gb : Gb P A) : Gb P A :=
  { gb with tick_phase := gb.tick_phase + 1,
            counters := { gb.counters with ticks := gb.counters.ticks + 1 } }

private def m_dot_on_even (gb : Gb P A) : Gb P A :=
  if (gb.tick_phase &&& 1 == 0) = true then Clock.dot gb else gb

private def m_crystal (gb : Gb P A) : Gb P A :=
  if (gb.tick_phase == 0) = true then { gb with cart := gb.cart.tick } else gb

private theorem tick_steps (gb : Gb P A) :
    Clock.tick gb = m_crystal (m_dot_on_even (m_ticked gb)) := rfl

omit [MachinePpu P] [MachineApu A] in
private theorem ticked_link (gb : Gb P A) : absG (m_ticked gb) = GbClock.ticked (absG gb) := by
  unfold GbClock.ticked m_ticked
  dsimp only
  show _ = { absG gb with tick_phase := (gb.tick_phase.toNat + 1) % 256,
                          counters := { absCounters gb.counters with
                            ticks := GbClock.wrap64 (gb.counters.ticks.toNat + 1) } }
  have a : (gb.tick_phase + 1).toNat = (gb.tick_phase.toNat + 1) % 256 := by
    rw [UInt8.toNat_add]; rfl
  rw [← add64, ← a]; rfl

private theorem dot_on_even_link (g : Gb P A) :
    absG (m_dot_on_even g) =
      GbClock.dot_on_even (portOf P) (coreOf P) (apuOf A) (absG g) := by
  have key : ∀ b : Bool, absG (if b = true then Clock.dot g else g) =
      (match b with
        | true => GbClock.dot (portOf P) (coreOf P) (apuOf A) (absG g)
        | false => absG g) :=
    fun b => by
      cases b
      · rfl
      · exact dot_link g
  have c : (g.tick_phase &&& 1 == 0) = Nat.beq (Nat.land g.tick_phase.toNat 1) 0 := by
    rw [beq_u8, UInt8.toNat_and]; rfl
  unfold m_dot_on_even
  rw [c]
  exact key _

omit [MachinePpu P] [MachineApu A] in
private theorem crystal_link (g : Gb P A) : absG (m_crystal g) = GbClock.crystal (absG g) := by
  have key : ∀ b : Bool, absG (if b = true then { g with cart := g.cart.tick } else g) =
      (match b with
        | true => { absG g with cart := CartBoard.cart_tick (absG g).cart }
        | false => absG g) :=
    fun b => by
      cases b
      · rfl
      · show _ = { absG g with cart := CartBoard.cart_tick (Cart.absCart g.cart) }
        rw [← Cart.tick_abs]; rfl
  have c : (g.tick_phase == 0) = Nat.beq g.tick_phase.toNat 0 := by
    rw [beq_u8]; rfl
  unfold m_crystal
  rw [c]
  exact key _

theorem tick_link (gb : Gb P A) :
    absG (Clock.tick gb) = GbClock.tick (portOf P) (coreOf P) (apuOf A) (absG gb) := by
  rw [tick_steps, crystal_link, dot_on_even_link, ticked_link]
  rfl

omit [MachinePpu P] [MachineApu A] in
/-- The specification applies its last tick outermost, the model its first innermost. -/
private theorem spec_ticks_comm (port : GbMachine.GbPpuPort P) (core : GbMachine.GbPpuCore P)
    (apu : GbMachine.GbApuOps A) (n : Nat) (g : GbMachine.GbCore P A) :
    GbClock.ticks_n n port core apu (GbClock.tick port core apu g) =
      GbClock.tick port core apu (GbClock.ticks_n n port core apu g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show GbClock.tick port core apu (GbClock.ticks_n n port core apu _) =
      GbClock.tick port core apu (GbClock.tick port core apu (GbClock.ticks_n n port core apu g))
    rw [ih]

theorem ticks_n_link (n : Nat) (gb : Gb P A) :
    absG (Clock.ticks_n n gb) =
      GbClock.ticks_n n (portOf P) (coreOf P) (apuOf A) (absG gb) := by
  induction n generalizing gb with
  | zero => rfl
  | succ n ih =>
    show absG (Clock.ticks_n n (Clock.tick gb)) =
      GbClock.tick (portOf P) (coreOf P) (apuOf A)
        (GbClock.ticks_n n (portOf P) (coreOf P) (apuOf A) (absG gb))
    rw [ih, tick_link, spec_ticks_comm]

/-! ### The serial port stands still in a tick -/

omit [MachineApu A] in
private theorem blit_serial (gb : Gb P A) : (Clock.blit gb).serial = gb.serial := by
  unfold Clock.blit Clock.paint_blank
  dsimp only
  repeat' split
  all_goals rfl

omit [MachineApu A] in
private theorem count_frame_serial (gb : Gb P A) : (Clock.count_frame gb).serial = gb.serial := by
  unfold Clock.count_frame
  dsimp only
  split <;> exact blit_serial gb

private theorem dot_serial (gb : Gb P A) : (Clock.dot gb).serial = gb.serial := by
  unfold Clock.dot
  dsimp only
  have t : (Clock.take_ppu_irqs { gb with ppu := DmaPpu.dot gb.ppu }).serial = gb.serial :=
    (take_ppu_irqs_abs _).2.2.1
  revert t
  generalize Clock.take_ppu_irqs { gb with ppu := DmaPpu.dot gb.ppu } = g
  intro t
  have f : (if DmaPpu.vblank_started g.ppu = true then Clock.count_frame g else g).serial =
      gb.serial := by
    split
    · exact (count_frame_serial g).trans t
    · exact t
  revert f
  generalize (if DmaPpu.vblank_started g.ppu = true then Clock.count_frame g else g) = g2
  intro f
  split <;> exact f

theorem tick_serial (gb : Gb P A) : (Clock.tick gb).serial = gb.serial := by
  have d : ∀ g : Gb P A, (m_dot_on_even g).serial = g.serial := fun g => by
    unfold m_dot_on_even
    split
    · exact dot_serial g
    · rfl
  have c : ∀ g : Gb P A, (m_crystal g).serial = g.serial := fun g => by
    unfold m_crystal
    split <;> rfl
  rw [tick_steps, c, d]
  rfl

theorem tick_serial_bound (gb : Gb P A) (h : SerialBound gb.serial) :
    SerialBound (Clock.tick gb).serial := by
  rw [tick_serial]; exact h

theorem ticks_n_serial (n : Nat) (gb : Gb P A) : (Clock.ticks_n n gb).serial = gb.serial := by
  induction n generalizing gb with
  | zero => rfl
  | succ n ih =>
    show (Clock.ticks_n n (Clock.tick gb)).serial = _
    rw [ih, tick_serial]

theorem t_cycle_serial_bound (gb : Gb P A) (h : SerialBound gb.serial) :
    SerialBound (Clock.t_cycle gb).serial := by
  unfold Clock.t_cycle
  dsimp only
  rw [ticks_n_serial]
  exact serial_bound_counter_t gb h

theorem run_t_serial_bound (n : Nat) (gb : Gb P A) (h : SerialBound gb.serial) :
    SerialBound (Clock.run_t n gb).serial := by
  induction n generalizing gb with
  | zero => exact h
  | succ n ih => exact ih _ (t_cycle_serial_bound gb h)

theorem t_cycle_link (gb : Gb P A) (h : SerialBound gb.serial) :
    absG (Clock.t_cycle gb) = GbClock.t_cycle (portOf P) (coreOf P) (apuOf A) (absG gb) := by
  unfold Clock.t_cycle GbClock.t_cycle
  dsimp only
  rw [← counter_t_link gb (serial_ok_of_bound _ h), ticks_n_link]
  generalize Clock.counter_t gb = g
  rw [Dma.ticks_per_t_eq]
  rfl

omit [MachinePpu P] [MachineApu A] in
private theorem spec_run_comm (port : GbMachine.GbPpuPort P) (core : GbMachine.GbPpuCore P)
    (apu : GbMachine.GbApuOps A) (n : Nat) (g : GbMachine.GbCore P A) :
    GbClock.run_t n port core apu (GbClock.t_cycle port core apu g) =
      GbClock.t_cycle port core apu (GbClock.run_t n port core apu g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show GbClock.t_cycle port core apu (GbClock.run_t n port core apu _) =
      GbClock.t_cycle port core apu (GbClock.t_cycle port core apu (GbClock.run_t n port core apu g))
    rw [ih]

theorem run_t_link (n : Nat) (gb : Gb P A) (h : SerialBound gb.serial) :
    absG (Clock.run_t n gb) = GbClock.run_t n (portOf P) (coreOf P) (apuOf A) (absG gb) := by
  induction n generalizing gb with
  | zero => rfl
  | succ n ih =>
    show absG (Clock.run_t n (Clock.t_cycle gb)) =
      GbClock.t_cycle (portOf P) (coreOf P) (apuOf A)
        (GbClock.run_t n (portOf P) (coreOf P) (apuOf A) (absG gb))
    rw [ih _ (t_cycle_serial_bound gb h), t_cycle_link gb h, spec_run_comm]

/-! ## The acknowledge -/

private theorem latch_link (gb : Gb P A) (cgb : UInt32) :
    absG (Clock.ack_serial gb cgb) = GbClock.latch_serial_g (absG gb) (3 + cgb).toNat := by
  have k := ack_serial_abs gb cgb
  have shape : Clock.ack_serial gb cgb =
      { gb with serial := (Clock.ack_serial gb cgb).serial,
                iflag := (Clock.ack_serial gb cgb).iflag } := by
    unfold Clock.ack_serial
    cases gb.serial.active && decide (gb.serial.left ≤ 3 + cgb) <;> rfl
  rw [shape]
  unfold GbClock.latch_serial_g
  show _ = { absG gb with serial := GbIrq.latch_serial (absSerial gb.serial) (3 + cgb).toNat,
                          iflag := GbIrq.latch_serial_if gb.iflag.toNat (absSerial gb.serial)
                            (3 + cgb).toNat }
  rw [← k.1, ← k.2.1]
  rfl

omit [MachinePpu P] [MachineApu A] in
private theorem ack_timer_link (gb : Gb P A) (cgb : UInt32) (c : Nat)
    (e : (3 + cgb).toNat = 3 + c) :
    absG (Clock.ack_timer gb cgb) = GbClock.ack_timer_g (absG gb) c := by
  have d : (gb.timer.reload == .Overflowed && !gb.timer.irq_sent &&
      decide (gb.timer.reload_t.toUInt32 ≤ 3 + cgb)) =
      GbIrq.due (Timer.absTimer gb.timer) (3 + c) := by
    have o : (gb.timer.reload == .Overflowed) =
        GbTimer.overflowed (Timer.absReload gb.timer.reload) := by
      cases gb.timer.reload <;> rfl
    rw [ble32, e, o, UInt8.toNat_toUInt32]; rfl
  unfold Clock.ack_timer GbClock.ack_timer_g GbIrq.mark_due GbIrq.request
  dsimp only
  have t : (absG gb).timer = Timer.absTimer gb.timer := rfl
  rw [d, t]
  cases GbIrq.due (Timer.absTimer gb.timer) (3 + c) with
  | false => rfl
  | true =>
    show _ = { absG gb with timer := { Timer.absTimer gb.timer with irq_sent := true },
                            iflag := Nat.lor gb.iflag.toNat 4 }
    have o : (gb.iflag ||| 0x04).toNat = Nat.lor gb.iflag.toNat 4 := by
      rw [UInt8.toNat_or]; rfl
    rw [← o]; rfl

private theorem not8 (mask : UInt8) : (~~~mask).toNat = 255 - mask.toNat := by
  have all : ∀ n < 256, (~~~(UInt8.ofNat n)).toNat = 255 - n := by
    set_option maxRecDepth 4000 in decide
  have h := all mask.toNat mask.toNat_lt
  rwa [UInt8.ofNat_toNat] at h

theorem ack_irq_link (gb : Gb P A) (mask : UInt8) :
    absG (Clock.ack_irq gb mask) =
      GbClock.ack_irq (portOf P) (coreOf P) (absG gb) mask.toNat := by
  unfold Clock.ack_irq GbClock.ack_irq GbClock.ack_synced GbClock.ack_latched
  dsimp only
  generalize hc : (if gb.config.is_cgb = true then (1 : UInt32) else 0) = cgb
  have b : GbClock.cgb_bit (absG gb) = if gb.config.is_cgb = true then 1 else 0 := by
    show (match gb.config.is_cgb with | true => 1 | false => 0) = _
    cases gb.config.is_cgb <;> rfl
  have e : (3 + cgb).toNat = 3 + GbClock.cgb_bit (absG gb) := by
    rw [b, ← hc]; cases gb.config.is_cgb <;> rfl
  rw [← e, ← latch_link, ← ack_timer_link _ cgb _ e]
  generalize Clock.ack_timer (Clock.ack_serial gb cgb) cgb = g1
  have t : absG (Clock.take_ppu_irqs { g1 with ppu := PpuPort.sync_ahead g1.ppu 2 }) =
      GbClock.take_ppu_irqs (portOf P)
        { absG g1 with ppu := (coreOf P).sync_ahead (absG g1).ppu 2 } :=
    take_ppu_irqs_link _
  rw [← t]
  generalize Clock.take_ppu_irqs { g1 with ppu := PpuPort.sync_ahead g1.ppu 2 } = g2
  unfold GbClock.clear_if GbClock.release_held GbIrq.released GbIrq.clear
  have h0 : (absG g2).ppu_irq_hold = g2.ppu_irq_hold.toNat := rfl
  have i0 : (absG g2).iflag = g2.iflag.toNat := rfl
  have bn : (g2.ppu_irq_hold != 0) = !Nat.beq g2.ppu_irq_hold.toNat 0 := by
    show (!(g2.ppu_irq_hold == 0)) = _
    rw [beq_u8]; rfl
  dsimp only
  rw [h0, i0, bn]
  cases h : Nat.beq g2.ppu_irq_hold.toNat 0 with
  | true =>
    have z : g2.ppu_irq_hold.toNat = 0 := Nat.eq_of_beq_eq_true h
    show _ = { absG g2 with iflag := Nat.land g2.iflag.toNat (255 - mask.toNat),
                            ppu_irq_hold := 0 }
    rw [← z, ← not8]
    have a : (g2.iflag &&& ~~~mask).toNat = Nat.land g2.iflag.toNat (~~~mask).toNat := by
      rw [UInt8.toNat_and]; rfl
    rw [← a]; rfl
  | false =>
    show _ = { absG g2 with
      iflag := Nat.land (Nat.lor g2.iflag.toNat g2.ppu_irq_hold.toNat) (255 - mask.toNat),
      ppu_irq_hold := 0 }
    have a : ((g2.iflag ||| g2.ppu_irq_hold) &&& ~~~mask).toNat =
        Nat.land (Nat.lor g2.iflag.toNat g2.ppu_irq_hold.toNat) (255 - mask.toNat) := by
      rw [UInt8.toNat_and, UInt8.toNat_or, not8]; rfl
    rw [← a]; rfl

end

#print axioms blit_link
#print axioms count_frame_link
#print axioms held_link
#print axioms m_cycle_tail_link
#print axioms halt_prefetch_link
#print axioms shorten_pause_link
#print axioms dmg_early_wake_link
#print axioms dot_link
#print axioms tick_link
#print axioms ticks_n_link
#print axioms tick_serial_bound
#print axioms t_cycle_serial_bound
#print axioms run_t_serial_bound
#print axioms t_cycle_link
#print axioms run_t_link
#print axioms ack_irq_link

end Ratboy.Machine.Link
