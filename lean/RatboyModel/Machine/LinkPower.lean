/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.LinkLemmas
import RatboyModel.Machine.LinkCycle
import RatboyModel.Machine
/-! The whole of `Gb::cycle`: the buttons, the power line, the M-cycle or the powerless one, and
the serial byte sent, are the specification `GbCycle.cycle`, through `absG`, for every PPU and
APU. Powering up enters `cycle_link` as a hypothesis about the one state it applies to;
`LinkPowerUp` discharges it. -/

namespace Ratboy.Machine.Link

open Ratboy.Gb RatboyModel.Spec

variable {P A : Type} [MachinePpu P] [MachineApu A]

/-! ## The serial byte an M-cycle starts to send -/

private theorem and81 (v : UInt8) :
    (v &&& 0x81 != 0x81) = !Nat.beq (Nat.land v.toNat 129) 129 := by
  show (!(v &&& 0x81 == 0x81)) = _
  rw [← Ratboy.nbeq8, UInt8.toNat_and]; rfl

/-- The bytes `out'` has beyond `out`, as the specification states them. -/
def Sent (out out' : Gb.Output) (s : Option Nat) : Prop :=
  out'.serial.map UInt8.toNat = out.serial.map UInt8.toNat ++ s.toList

theorem sent_none (out : Gb.Output) : Sent out out none := (List.append_nil _).symm

theorem write_plain_out (g : Gb P A) (a : UInt16) (v : UInt8) (out : Gb.Output)
    (h : a ≠ 0xFF02) : (write_plain (Gb.Hdma.hooks) g a v out).2 = out := by
  unfold write_plain
  dsimp only
  by_cases c1 : a < 0x8000
  · rw [if_pos c1]
  rw [if_neg c1]
  by_cases c2 : a < 0xA000
  · rw [if_pos c2]
  rw [if_neg c2]
  by_cases c3 : a < 0xC000
  · rw [if_pos c3]
  rw [if_neg c3]
  by_cases c4 : a < 0xFE00
  · rw [if_pos c4]
  rw [if_neg c4]
  by_cases c5 : a < 0xFEA0
  · rw [if_pos c5]
  rw [if_neg c5]
  by_cases c6 : a < 0xFF00
  · rw [if_pos c6]
  rw [if_neg c6]
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · rfl
  unfold write_io
  split
  · rename_i c
    have m : a ∈ [(0xFF00 : UInt16), 0xFF01, 0xFF02, 0xFF04, 0xFF05, 0xFF06, 0xFF07, 0xFF0F] := by
      unfold is_low_io at c
      rw [List.contains_iff_mem] at c
      simp only [List.mem_cons, List.not_mem_nil, or_false] at c ⊢
      have j : ∀ b : UInt16, a.toNat = b.toNat → a = b := fun b k => UInt16.toNat_inj.mp k
      rcases c with c | c | c | c | c | c | c | c
      · exact Or.inl (j _ c)
      · exact Or.inr (Or.inl (j _ c))
      · exact Or.inr (Or.inr (Or.inl (j _ c)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (j _ c))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (j _ c)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (j _ c))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (j _ c)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (j _ c)))))))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | rfl | exact absurd rfl h
  · rfl

theorem cpu_write_sent (g : Gb P A) (a : UInt16) (v : UInt8) (out : Gb.Output) :
    Sent out (cpu_write (Gb.Hdma.hooks) g a v out).2
      (GbBusMachine.sent_byte (absG g) a.toNat v.toNat) := by
  have hides : GbBusMachine.dma_hides (absG g) a.toNat =
      (g.dma.busy && decide (a ≥ 0xFE00) && decide (a < 0xFF00)) := by
    have x : Nat.ble 65024 a.toNat = decide (a ≥ 0xFE00) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.ble_eq]
      exact (UInt16.le_iff_toNat_le (a := 0xFE00) (b := a)).symm
    have y : Nat.blt a.toNat 65280 = decide (a < 0xFF00) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.blt_eq]
      exact (UInt16.lt_iff_toNat_lt (a := a) (b := 0xFF00)).symm
    show (GbDma.busy (Dma.absDma g.dma) && Nat.ble 65024 a.toNat && Nat.blt a.toNat 65280) = _
    rw [← Dma.busy_eq, x, y]
  have clashes : GbBusMachine.dma_clashes (absG g) a.toNat =
      (g.dma.busy && Dma.in_conflict_area g.dma.src g.config.is_cgb a) := by
    show (GbDma.busy (Dma.absDma g.dma) &&
      GbDma.in_conflict_area (Dma.absSrc g.dma.src) g.config.is_cgb a.toNat) = _
    rw [← Dma.busy_eq, ← Dma.in_conflict_area_eq]
  have e : GbBusMachine.sent_byte (absG g) a.toNat v.toNat =
      (match (Nat.beq a.toNat 65282 && Nat.beq (Nat.land v.toNat 129) 129 &&
          !(GbBusMachine.dma_hides (absG g) a.toNat || GbBusMachine.dma_clashes (absG g) a.toNat)) with
        | true => some g.serial.sb.toNat
        | false => none) := rfl
  have q : Nat.beq a.toNat 65282 = (a == 0xFF02) := beq16 a 0xFF02
  have u : cpu_write (Gb.Hdma.hooks) g a v out =
      (if (g.dma.busy && decide (a ≥ 0xFE00) && decide (a < 0xFF00)) then (g, out)
      else if (g.dma.busy && Dma.in_conflict_area g.dma.src g.config.is_cgb a) then
        (Dma.conflict_write g a v, out) else write_plain (Gb.Hdma.hooks) g a v out) := rfl
  rw [e, hides, clashes, q, u]
  cases (g.dma.busy && decide (a ≥ 0xFE00) && decide (a < 0xFF00))
  · simp only [Bool.false_eq_true, if_false, Bool.false_or]
    cases (g.dma.busy && Dma.in_conflict_area g.dma.src g.config.is_cgb a)
    · simp only [Bool.false_eq_true, if_false, Bool.not_false, Bool.and_true]
      cases c : (a == 0xFF02)
      · have n : a ≠ 0xFF02 := fun k => by rw [k] at c; exact absurd c (by decide)
        rw [write_plain_out g a v out n]
        exact sent_none out
      · have k : a = 0xFF02 := eq_of_beq c
        subst k
        have w : (write_plain (Gb.Hdma.hooks) g 0xFF02 v out).2 =
            (match (g.serial.write_sc v g.cgb_mode g.timer.counter).2 with
              | some b => { out with serial := out.serial ++ [b] } | none => out) := rfl
        rw [w]
        have s : (g.serial.write_sc v g.cgb_mode g.timer.counter).2 =
            (if v &&& 0x81 != 0x81 then none else some g.serial.sb) := by
          unfold Serial.write_sc
          dsimp only
          split <;> rfl
        rw [s, and81, Bool.true_and]
        cases Nat.beq (Nat.land v.toNat 129) 129
        · exact sent_none out
        · show (out.serial ++ [g.serial.sb]).map UInt8.toNat = _
          rw [List.map_append]; rfl
    · simp only [if_true, Bool.not_true, Bool.and_false]
      exact sent_none out
  · simp only [if_true, Bool.true_or, Bool.not_true, Bool.and_false]
    exact sent_none out

theorem cpu_access_sent (g : Gb P A) (out : Gb.Output) :
    Sent out (Clock.cpu_access g out).2
      (GbCycle.cpu_access_sent (portOf P) (coreOf P) (absG g)) := by
  let h := Dma.«begin» (Clock.count_fetch g)
  let pre := h.hdma.prefetched && Cpu.at_fetch h.cpu
  let h2 := if pre then Clock.take_prefetch h else h
  have b : GbCycle.before_access (portOf P) (coreOf P) (absG g) = absG h2 := by
    have hs : GbCycle.dma_stepped (portOf P) (coreOf P) (absG g) = absG h := by
      show GbDmaMachine.dma_begin (portOf P) (coreOf P) (GbCycle.count_fetch (absG g)) = _
      rw [← count_fetch_link, ← dma_begin_link]
    have w : GbCycle.prefetch_waits (absG h) = pre := by
      show (h.hdma.prefetched && Step.is_fetch (absG h).cpu.phase) = _
      rw [at_fetch_g]
    have e : GbCycle.before_access (portOf P) (coreOf P) (absG g) =
        GbCycle.taken_if (GbCycle.prefetch_waits (GbCycle.dma_stepped (portOf P) (coreOf P) (absG g)))
          (GbCycle.dma_stepped (portOf P) (coreOf P) (absG g)) := rfl
    rw [e, hs, w]
    show GbCycle.taken_if pre (absG h) = absG (if pre then Clock.take_prefetch h else h)
    cases pre <;> rfl
  have e : GbCycle.cpu_access_sent (portOf P) (coreOf P) (absG g) =
      GbCycle.access_sent (absG g).cpu.next (GbCycle.before_access (portOf P) (coreOf P) (absG g)) := rfl
  have acc : (absG g).cpu.next = Cpu.absAccess (Cpu.pins g.cpu) := (Cpu.pins_link g.cpu).symm
  rw [e, b, acc]
  have o : (Clock.cpu_access g out).2 = (Clock.access h2 (Cpu.pins g.cpu) pre out).2.2 := rfl
  rw [o]
  generalize Cpu.pins g.cpu = x
  cases x with
  | read a => cases pre <;> exact sent_none out
  | write a v => exact cpu_write_sent h2 a v out
  | idle => exact sent_none out

theorem m_cycle_sent_link (g : Gb P A) (out : Gb.Output) :
    Sent out (Clock.m_cycle g out).2 (GbCycle.m_cycle_sent (portOf P) (coreOf P) (absG g)) := by
  have o : (Clock.m_cycle g out).2 = (Clock.m_cycle_body g out).2.1 := by
    unfold Clock.m_cycle
    dsimp only
  have p := prologue_link g
  let h := Clock.prologue g
  have w : GbCycle.woken_cycle (portOf P) (coreOf P) (absG g) = absG (Clock.dmg_early_wake h) := by
    show GbClock.dmg_early_wake (portOf P) (GbCycle.prologue (portOf P) (coreOf P) (absG g)) = _
    rw [← p, ← dmg_early_wake_link]
  have e : GbCycle.m_cycle_sent (portOf P) (coreOf P) (absG g) =
      (match (GbCycle.prologue (portOf P) (coreOf P) (absG g)).hdma.copying with
        | true => none
        | false => match Nat.blt 0 (GbCycle.prologue (portOf P) (coreOf P) (absG g)).stall with
          | true => none
          | false => match GbCycle.serves (GbCycle.woken_cycle (portOf P) (coreOf P) (absG g)) with
            | true => none
            | false => GbCycle.cpu_access_sent (portOf P) (coreOf P)
                (GbCycle.woken_cycle (portOf P) (coreOf P) (absG g))) := rfl
  have st : Nat.blt 0 (absG h).stall = decide (h.stall > 0) := by
    show Nat.blt 0 h.stall.toNat = _
    rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.blt_eq]
    exact (UInt32.lt_iff_toNat_lt (a := 0) (b := h.stall)).symm
  have co : (absG h).hdma.copying = h.hdma.copying := rfl
  rw [o, e, w, ← p, co, st, serves_link, body_unfold]
  change Sent out (if h.hdma.copying then (h, out, false) else if h.stall > 0 then
        ({ Dma.«begin» h with stall := (Dma.«begin» h).stall - 1 }, out, true)
      else if Clock.serves (Clock.dmg_early_wake h) then (Clock.dmg_early_wake h, out, false)
      else ((Clock.cpu_access (Clock.dmg_early_wake h) out).1,
        (Clock.cpu_access (Clock.dmg_early_wake h) out).2, true)).2.1 _
  cases h.hdma.copying
  · simp only [Bool.false_eq_true, if_false]
    by_cases c : h.stall > 0
    · rw [decide_eq_true c, if_pos c]
      exact sent_none out
    · rw [decide_eq_false c, if_neg c]
      dsimp only
      cases Clock.serves (Clock.dmg_early_wake h)
      · simp only [Bool.false_eq_true, if_false]
        exact cpu_access_sent _ out
      · simp only [if_true]
        exact sent_none out
  · simp only [if_true]
    exact sent_none out

/-! ## Powering up leaves no serial transfer -/

theorem post_boot_serial (g : Gb P A) : (post_boot g).serial = g.serial := by
  have s : ∀ (h : Gb P A) (b : Bool) (c : BootChoice), (boot_start h b c).serial = h.serial :=
    fun h b c => by unfold boot_start; dsimp only; repeat' split
                    all_goals rfl
  have cl : ∀ h : Gb P A, (boot_clear h).serial = h.serial := fun h => by
    unfold boot_clear; dsimp only
  have m : ∀ (h : Gb P A) (b : Bool) (t : UInt8), (boot_memory h b t).serial = h.serial :=
    fun h b t => by unfold boot_memory; dsimp only; repeat' split
                    all_goals rfl
  have v : ∀ (h : Gb P A) (c : BootChoice) (b : Bool), (boot_ppu h c b).serial = h.serial :=
    fun h c b => by unfold boot_ppu; dsimp only; repeat' split
                    all_goals rfl
  have f : ∀ (h : Gb P A) (b : Bool) (c : BootChoice), (boot_finish h b c).serial = h.serial :=
    fun h b c => by unfold boot_finish; dsimp only; repeat' split
                    all_goals rfl
  unfold post_boot
  dsimp only
  rw [f, v, m]
  split
  · rw [cl, s]
  · rw [s]

theorem power_up_bounded (g : Gb P A) : SerialBound (power_up g).serial := by
  have a : ∀ (h : Gb P A) (i : InitData), (apply_io h i).serial.active = h.serial.active :=
    fun h i => by unfold apply_io apply_io_ppu; dsimp only
  have k : (power_up g).serial.active = false := by
    unfold power_up fresh
    dsimp only
    split
    · rw [post_boot_serial, a]; rfl
    · rw [a]; rfl
  intro h
  rw [k] at h
  exact absurd h Bool.false_ne_true

/-! ## The power line and the whole cycle -/


theorem off_cycle_link (g : Gb P A) :
    absG (Gb.off_cycle g) = GbCycle.off_cycle (absG g) := by
  have k := off_cycle_eq g
  dsimp only at k
  obtain ⟨c8, o⟩ : ∃ c, off_ticks 8 g = { g with tick_phase := g.tick_phase + 8, cart := c } :=
    ⟨_, off_ticks_others 8 g⟩
  have shape : Gb.off_cycle g =
      { g with
        tick_phase := (Gb.off_cycle g).tick_phase
        cart := (Gb.off_cycle g).cart
        lcd_off_dots := (Gb.off_cycle g).lcd_off_dots
        counters :=
          { g.counters with
            ticks := (Gb.off_cycle g).counters.ticks
            cycles := (Gb.off_cycle g).counters.cycles
            frames := (Gb.off_cycle g).counters.frames } } := by
    unfold Gb.off_cycle
    rw [o]
    dsimp only
    split <;> rfl
  have cart : (Gb.off_cycle g).cart = (off_ticks 8 g).cart := by
    unfold Gb.off_cycle
    rw [o]
    dsimp only
    split <;> rfl
  have c : Cart.absCart (Gb.off_cycle g).cart = GbCycle.crystal_off (absG g) := by
    rw [cart, off_ticks_eight]
    have lt : decide (g.tick_phase + 8 < 8) =
        Nat.blt (GbConsole.off_tick_phase g.tick_phase.toNat) 8 := by
      have s : (g.tick_phase + 8).toNat = GbConsole.off_tick_phase g.tick_phase.toNat := by
        rw [UInt8.toNat_add]; rfl
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.blt_eq, UInt8.lt_iff_toNat_lt, s]
      rfl
    have e : GbCycle.crystal_off (absG g) =
        (match Nat.blt (GbConsole.off_tick_phase g.tick_phase.toNat) 8 with
          | true => CartBoard.cart_tick (Cart.absCart g.cart)
          | false => Cart.absCart g.cart) := rfl
    rw [e, ← lt]
    by_cases h : g.tick_phase + 8 < 8
    · rw [decide_eq_true h, if_pos h]
      exact Cart.tick_abs g.cart
    · rw [decide_eq_false h, if_neg h]
  generalize Gb.off_cycle g = r at k shape c ⊢
  have m : absG { g with
        tick_phase := r.tick_phase
        cart := r.cart
        lcd_off_dots := r.lcd_off_dots
        counters :=
          { g.counters with
            ticks := r.counters.ticks
            cycles := r.counters.cycles
            frames := r.counters.frames } } =
      { absG g with
        tick_phase := r.tick_phase.toNat
        cart := Cart.absCart r.cart
        lcd_off_dots := r.lcd_off_dots.toNat
        counters :=
          { (absG g).counters with
            ticks := r.counters.ticks.toNat
            cycles := r.counters.cycles.toNat
            frames := r.counters.frames.toNat } } := rfl
  rw [shape, m, k.1, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2, c]
  rfl

/-- `cut`: the power line falls. -/
theorem cut_link (g : Gb P A) :
    absG { g with powered := false, cart := g.cart.power_cycle, lcd_off_dots := 0 } =
      GbCycle.cut (absG g) := by
  show { absG g with powered := false, cart := Cart.absCart g.cart.power_cycle, lcd_off_dots := 0 } = _
  rw [Cart.power_cycle_abs]
  rfl

/-- **`Gb::cycle` is the specification**, for every PPU and APU. `up` is powering up, given its
specification. -/
theorem cycle_link (g : Gb P A) (i : Input) (inv : SerialBound g.serial)
    (up : GbMachine.GbCore P A → GbMachine.GbCore P A)
    (hup : up (absG { g with joypad := { g.joypad with buttons := i.buttons } }) =
      absG (power_up { g with joypad := { g.joypad with buttons := i.buttons } })) :
    absG (Machine.cycle g i).1 =
        GbCycle.cycle (portOf P) (coreOf P) (apuOf A) up (absG g) i.buttons.toNat i.power ∧
      (Machine.cycle g i).2.serial.map UInt8.toNat =
        (GbCycle.cycle_sent (portOf P) (coreOf P) up (absG g) i.buttons.toNat i.power).toList := by
  let g0 : Gb P A := { g with joypad := { g.joypad with buttons := i.buttons } }
  have b : GbCycle.buttons_set (absG g) i.buttons.toNat = absG g0 := rfl
  have i0 : SerialBound g0.serial := inv
  have st : GbCycle.settled up (absG g0) i.power = absG (settle g0 i.power).1 := by
    have e : GbCycle.settled up (absG g0) i.power =
        (match g0.powered with
          | true => match i.power with | true => absG g0 | false => GbCycle.cut (absG g0)
          | false => match i.power with | true => up (absG g0) | false => absG g0) := rfl
    rw [e]
    unfold settle
    cases g0.powered
    · simp only [Bool.false_eq_true, if_false]
      cases i.power
      · rfl
      · simp only [Bool.not_true, Bool.false_eq_true, if_false]; exact hup
    · simp only [if_true]
      cases i.power
      · simp only [Bool.false_eq_true, if_false]; exact (cut_link g0).symm
      · rfl
  have run : (settle g0 i.power).2 = i.power := by
    unfold settle
    cases g0.powered <;> cases i.power <;> rfl
  have sb : i.power = true → SerialBound (settle g0 i.power).1.serial := by
    intro p
    rw [p]
    unfold settle
    cases g0.powered
    · simp only [Bool.false_eq_true, if_false, Bool.not_true]
      exact power_up_bounded g0
    · exact i0
  have e : GbCycle.cycle (portOf P) (coreOf P) (apuOf A) up (absG g) i.buttons.toNat i.power =
      GbCycle.powered_cycle (portOf P) (coreOf P) (apuOf A) i.power
        (GbCycle.settled up (GbCycle.buttons_set (absG g) i.buttons.toNat) i.power) := rfl
  have es : GbCycle.cycle_sent (portOf P) (coreOf P) up (absG g) i.buttons.toNat i.power =
      (match i.power with
        | true => GbCycle.m_cycle_sent (portOf P) (coreOf P)
            (GbCycle.settled up (GbCycle.buttons_set (absG g) i.buttons.toNat) i.power)
        | false => none) := rfl
  have m : (Machine.cycle g i).1 = (Gb.cycle Clock.m_cycle g i {}).1 := rfl
  have mo : (Machine.cycle g i).2.serial = (Gb.cycle Clock.m_cycle g i {}).2.serial := rfl
  have c : Gb.cycle Clock.m_cycle g i {} =
      (if (settle g0 i.power).2 then Clock.m_cycle (settle g0 i.power).1 {}
        else (Gb.off_cycle (settle g0 i.power).1, {})) := by
    unfold Gb.cycle
    rfl
  rw [m, mo, e, es, b, st, c, run]
  cases p : i.power
  · simp only [Bool.false_eq_true, if_false]
    refine ⟨off_cycle_link _, rfl⟩
  · simp only [if_true]
    have s := sb p
    rw [p] at s
    refine ⟨m_cycle_link _ _ s, ?_⟩
    have k := m_cycle_sent_link (settle g0 true).1 {}
    unfold Sent at k
    rw [k]
    rfl

#print axioms cycle_link

end Ratboy.Machine.Link
