/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Spec.GbCycle
import RatboyModel.Machine.LinkBus
/-! `clock::m_cycle`: the model's M-cycle is the specification over the whole console
(`crates/gb/specs/GbCycle.antt`), through `absG`, for every PPU and APU. -/

namespace Ratboy.Machine.Link

open Ratboy.Gb RatboyModel.Spec

variable {P A : Type} [MachinePpu P] [MachineApu A]

theorem at_fetch_g (g : Gb P A) : Step.is_fetch (absG g).cpu.phase = Cpu.at_fetch g.cpu :=
  (Cpu.at_fetch_link g.cpu).symm

theorem halted_g (g : Gb P A) : Step.is_halted (absG g).cpu.phase = (g.cpu.phase == .halted) := by
  show Step.is_halted (Cpu.absPhase g.cpu.phase) = _
  cases g.cpu.phase <;> rfl

theorem stopped_g (g : Gb P A) : Step.is_stopped (absG g).cpu.phase = (g.cpu.phase == .stopped) := by
  show Step.is_stopped (Cpu.absPhase g.cpu.phase) = _
  cases g.cpu.phase <;> rfl

theorem checking_g (g : Gb P A) : GbClock.halt_checking (absG g) = Clock.halt_checking g.cpu := by
  have e : GbClock.halt_checking (absG g) =
      (GbClock.is_exec (Cpu.absPhase g.cpu.phase) && Nat.beq g.cpu.opcode.toNat 118 &&
        Nat.beq g.cpu.step.toNat 1) := rfl
  have p : GbClock.is_exec (Cpu.absPhase g.cpu.phase) = (g.cpu.phase == .exec) := by
    cases g.cpu.phase <;> rfl
  have o : Nat.beq g.cpu.opcode.toNat 118 = (g.cpu.opcode == 0x76) := Gb.Hdma.beq8_nat _ 0x76
  have s : Nat.beq g.cpu.step.toNat 1 = (g.cpu.step == 1) := Gb.Hdma.beq8_nat _ 1
  rw [e, p, o, s]
  rfl

private theorem halt_check_keeps (g : Gb P A) :
    (Gb.Hdma.halt_check g).ie = g.ie ∧ (Gb.Hdma.halt_check g).serial = g.serial ∧
      (Gb.Hdma.halt_check g).cpu = g.cpu := by
  unfold Gb.Hdma.halt_check Gb.Hdma.enabled_in_period Gb.Hdma.hdma_period
  cases h1 : (g.hdma.request == .Hblank)
  · simp only [Bool.false_eq_true, if_false]
    cases h2 : DmaPpu.hdma_enabled g.ppu
    · simp only [Bool.false_eq_true, if_false, and_self]
    · simp only [if_true, and_self]
  · simp only [if_true, and_self]

/-- The CPU is shown `IE & IF`, as `cpu_irq` computes it. -/
theorem cpu_irq_link (g : Gb P A) :
    absG (Clock.cpu_irq g).1 =
        GbCycle.checked_cycle (portOf P) (coreOf P) (absG g) ∧
      (Clock.cpu_irq g).2.pending.toNat = GbCycle.cpu_lines (portOf P) (coreOf P) (absG g) := by
  have d : GbCycle.irq_dropped (absG g) = absG { g with hdma := { g.hdma with no_irq := false } } := rfl
  have c : Clock.halt_checking g.cpu = GbClock.halt_checking (absG g) := (checking_g g).symm
  have l : GbCycle.shown_lines (absG g) = (if g.hdma.no_irq then 0 else g.iflag).toNat := by
    show (match g.hdma.no_irq with | true => 0 | false => g.iflag.toNat) = _
    cases g.hdma.no_irq <;> rfl
  have e1 : GbCycle.checked_cycle (portOf P) (coreOf P) (absG g) =
      (match GbClock.halt_checking (absG g) with
        | true => GbDmaMachine.halt_check (portOf P) (coreOf P) (GbCycle.irq_dropped (absG g))
        | false => GbCycle.irq_dropped (absG g)) := rfl
  have e2 : GbCycle.cpu_lines (portOf P) (coreOf P) (absG g) =
      (match GbClock.halt_checking (absG g) with
        | true => GbCycle.shown (absG g).ie (Nat.lor (GbCycle.shown_lines (absG g))
            (GbCycle.checked_cycle (portOf P) (coreOf P) (absG g)).ppu_irq_hold)
        | false => GbCycle.shown (absG g).ie (GbCycle.shown_lines (absG g))) := rfl
  rw [e2, e1, ← c, d, ← halt_check_link, l]
  unfold Clock.cpu_irq
  dsimp only
  have cc : Clock.halt_checking ({ g with hdma := { g.hdma with no_irq := false } } : Gb P A).cpu =
      Clock.halt_checking g.cpu := rfl
  cases h : Clock.halt_checking g.cpu
  · simp only [Bool.false_eq_true, if_false]
    refine ⟨trivial, ?_⟩
    show (g.ie &&& _ &&& 0x1F).toNat = Nat.land (Nat.land g.ie.toNat _) 31
    rw [UInt8.toNat_and, UInt8.toNat_and]; rfl
  · simp only [if_true]
    refine ⟨trivial, ?_⟩
    have k := (halt_check_keeps ({ g with hdma := { g.hdma with no_irq := false } } : Gb P A)).1
    show ((Gb.Hdma.halt_check _).ie &&& _ &&& 0x1F).toNat = Nat.land (Nat.land g.ie.toNat
      (Nat.lor _ (Gb.Hdma.halt_check _).ppu_irq_hold.toNat)) 31
    rw [k, UInt8.toNat_and, UInt8.toNat_and, UInt8.toNat_or]; rfl

private theorem cpu_irq_cpu (g : Gb P A) : (Clock.cpu_irq g).1.cpu = g.cpu := by
  unfold Clock.cpu_irq
  dsimp only
  split
  · exact (halt_check_keeps _).2.2
  · rfl

theorem halt_prefetched_link (g : Gb P A) (check : Bool) (data : UInt8) :
    absG (Clock.halt_prefetched g check data) =
      GbCycle.halt_prefetched (absG g) check data.toNat := by
  have s : Nat.beq (absG g).hdma.halt_snapshot 2 = (g.hdma.halt_snapshot == 2) :=
    Gb.Hdma.beq8_nat _ 2
  have e : GbCycle.halt_prefetched (absG g) check data.toNat =
      (match (check && Step.is_halted (absG g).cpu.phase && Nat.beq (absG g).hdma.halt_snapshot 2) with
        | true => GbCycle.prefetched_at_halt (absG g) data.toNat
        | false => absG g) := rfl
  rw [e, halted_g, s]
  unfold Clock.halt_prefetched
  cases (check && g.cpu.phase == .halted && g.hdma.halt_snapshot == 2)
  · simp only [Bool.false_eq_true, if_false]
  · simp only [if_true]; rfl

theorem clock_cpu_link (g : Gb P A) (data : UInt8) :
    absG (Clock.clock_cpu g data) =
      GbCycle.clock_cpu (portOf P) (coreOf P) (absG g) data.toNat := by
  have k := cpu_irq_link g
  have c := cpu_irq_cpu g
  have e : GbCycle.clock_cpu (portOf P) (coreOf P) (absG g) data.toNat =
      GbCycle.halt_prefetched
        (GbCycle.cpu_clocked (GbCycle.checked_cycle (portOf P) (coreOf P) (absG g)) data.toNat
          (GbCycle.cpu_lines (portOf P) (coreOf P) (absG g)))
        (GbClock.halt_checking (absG g)) data.toNat := rfl
  rw [e, ← k.1, ← k.2, checking_g]
  unfold Clock.clock_cpu
  dsimp only
  generalize hq : Clock.cpu_irq g = q at c ⊢
  obtain ⟨h, irq⟩ := q
  dsimp only at c ⊢
  rw [halt_prefetched_link]
  have m : absG { h with cpu := Cpu.clock h.cpu data irq } =
      GbCycle.cpu_clocked (absG h) data.toNat irq.pending.toNat := by
    show { absG h with cpu := Cpu.abs (Cpu.clock h.cpu data irq) } = _
    rw [Cpu.clock_eq]; rfl
  rw [m]

theorem acknowledge_link (g : Gb P A) :
    absG (Clock.acknowledge g) = GbCycle.acknowledge (portOf P) (coreOf P) (absG g) := by
  have e : GbCycle.acknowledge (portOf P) (coreOf P) (absG g) =
      GbCycle.ack_if (portOf P) (coreOf P) (GbCycle.cpu_acked (absG g))
        (g.cpu.irq_ack.map UInt8.toNat) := rfl
  rw [e]
  unfold Clock.acknowledge Cpu.ack
  dsimp only
  cases g.cpu.irq_ack with
  | none => rfl
  | some m =>
    show absG (Clock.ack_irq _ m) = GbClock.ack_irq (portOf P) (coreOf P) _ m.toNat
    rw [ack_irq_link]
    rfl

theorem complete_cpu_link (g : Gb P A) (data : UInt8) :
    absG (Clock.complete_cpu g data) =
      GbCycle.complete_cpu (portOf P) (coreOf P) (apuOf A) (absG g) data.toNat := by
  have e : GbCycle.complete_cpu (portOf P) (coreOf P) (apuOf A) (absG g) data.toNat =
      GbDmaMachine.after_clock (portOf P) (coreOf P) (apuOf A)
        (GbBusMachine.reads (coreOf P) (apuOf A))
        (GbCycle.acknowledge (portOf P) (coreOf P)
          (GbCycle.clock_cpu (portOf P) (coreOf P) (absG g) data.toNat)) := rfl
  rw [e, ← clock_cpu_link, ← acknowledge_link]
  exact after_clock_link _ bus_agrees _

/-! ## The CPU's access -/

theorem count_fetch_link (g : Gb P A) :
    absG (Clock.count_fetch g) = GbCycle.count_fetch (absG g) := by
  have e : GbCycle.count_fetch (absG g) =
      (match Step.is_fetch (absG g).cpu.phase with
        | true => { absG g with counters := { (absG g).counters with
            instructions := ((absG g).counters.instructions + 1) % 18446744073709551616 } }
        | false => absG g) := rfl
  rw [e, at_fetch_g]
  unfold Clock.count_fetch
  cases Cpu.at_fetch g.cpu
  · simp only [Bool.false_eq_true, if_false]
  · simp only [if_true]
    have n : (g.counters.instructions + 1).toNat =
        (g.counters.instructions.toNat + 1) % 18446744073709551616 := by
      rw [UInt64.toNat_add]; rfl
    have m : absG { g with counters := { g.counters with instructions := g.counters.instructions + 1 } }
        = { absG g with counters := { (absG g).counters with
              instructions := (g.counters.instructions + 1).toNat } } := rfl
    rw [m, n]
    rfl

theorem bugged_link (g : Gb P A) (a : UInt16) (k : UInt8) :
    absG (if decide (a ≥ 0xFE00) && decide (a ≤ 0xFEFF) then
        { g with ppu := DmaPpu.oam_bug g.ppu a k } else g) =
      GbCycle.bugged (coreOf P) (absG g) a.toNat k.toNat := by
  have i : GbCycle.in_oam a.toNat = (decide (a ≥ 0xFE00) && decide (a ≤ 0xFEFF)) := by
    have x : Nat.ble 65024 a.toNat = decide (a ≥ 0xFE00) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.ble_eq]
      exact (UInt16.le_iff_toNat_le (a := 0xFE00) (b := a)).symm
    have y : Nat.ble a.toNat 65279 = decide (a ≤ 0xFEFF) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.ble_eq]
      exact (UInt16.le_iff_toNat_le (a := a) (b := 0xFEFF)).symm
    show (Nat.ble 65024 a.toNat && Nat.ble a.toNat 65279) = _
    rw [x, y]
  have e : GbCycle.bugged (coreOf P) (absG g) a.toNat k.toNat =
      (match GbCycle.in_oam a.toNat with
        | true => { absG g with ppu := (coreOf P).oam_bug (absG g).ppu a.toNat k.toNat }
        | false => absG g) := rfl
  rw [e, i]
  cases (decide (a ≥ 0xFE00) && decide (a ≤ 0xFEFF))
  · simp only [Bool.false_eq_true, if_false]
  · simp only [if_true]
    show _ = { absG g with ppu := DmaPpu.oam_bug g.ppu (UInt16.ofNat a.toNat) (UInt8.ofNat k.toNat) }
    rw [a16, a8]; rfl

private theorem idu_link (h : Gb P A) :
    absG (match h.cpu.idu_addr with
      | some a => if decide (a ≥ 0xFE00) && decide (a ≤ 0xFEFF) then
          { h with ppu := DmaPpu.oam_bug h.ppu a 2 } else h
      | none => h) =
      GbCycle.bug_of_idu (coreOf P) (absG h).cpu.idu_addr (absG h) := by
  have i : (absG h).cpu.idu_addr = h.cpu.idu_addr.map UInt16.toNat := rfl
  rw [i]
  cases h.cpu.idu_addr with
  | none => rfl
  | some a => exact bugged_link h a 2

theorem oam_bug_access_link (g : Gb P A) (acc : Cpu.Access) :
    absG (Clock.oam_bug_access g acc) =
      GbCycle.oam_bug_access (coreOf P) (Cpu.absAccess acc) (absG g) := by
  have e : ∀ x : Gb P A, GbCycle.bug_of_access (coreOf P) (Cpu.absAccess acc) (absG g) = absG x →
      GbCycle.oam_bug_access (coreOf P) (Cpu.absAccess acc) (absG g) =
        GbCycle.bug_of_idu (coreOf P) (absG x).cpu.idu_addr (absG x) := by
    intro x hx
    unfold GbCycle.oam_bug_access
    dsimp only
    rw [hx]
  cases acc with
  | read a =>
    rw [e _ (bugged_link g a 0).symm]
    exact idu_link _
  | write a v =>
    rw [e _ (bugged_link g a 1).symm]
    exact idu_link _
  | idle =>
    rw [e g rfl]
    exact idu_link g

theorem dmg_oam_bug_link (g : Gb P A) (acc : Cpu.Access) :
    absG (if g.config.model == .Dmg then Clock.oam_bug g acc else g) =
      GbCycle.dmg_oam_bug (coreOf P) (Cpu.absAccess acc) (absG g) := by
  have busy : ((absG g).dma.running && Nat.blt (absG g).dma.pos 160) = g.dma.busy := by
    have l : Nat.blt g.dma.pos.toNat 160 = decide (g.dma.pos < 160) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.blt_eq]
      exact (UInt8.lt_iff_toNat_lt (a := g.dma.pos) (b := 160)).symm
    show (g.dma.running && Nat.blt g.dma.pos.toNat 160) = _
    rw [l]; rfl
  have cgb : (absG g).config.cgb = !(g.config.model == .Dmg) := by
    show (g.config.model == .Cgb) = _
    cases g.config.model <;> rfl
  have e : GbCycle.dmg_oam_bug (coreOf P) (Cpu.absAccess acc) (absG g) =
      (match ((absG g).config.cgb || ((absG g).dma.running && Nat.blt (absG g).dma.pos 160)) with
        | true => absG g
        | false => GbCycle.oam_bug_access (coreOf P) (Cpu.absAccess acc) (absG g)) := rfl
  rw [e, busy, cgb]
  unfold Clock.oam_bug
  cases (g.config.model == .Dmg)
  · simp only [Bool.false_eq_true, if_false, Bool.not_false, Bool.true_or]
  · simp only [if_true, Bool.not_true, Bool.false_or]
    cases g.dma.busy
    · simp only [Bool.false_eq_true, if_false]; exact oam_bug_access_link g acc
    · simp only [if_true]

theorem access_link (g : Gb P A) (acc : Cpu.Access) (pre : Bool) (out : Output) :
    absG (Clock.access g acc pre out).1 =
        GbCycle.accessed (portOf P) (coreOf P) (apuOf A) (Cpu.absAccess acc) pre (absG g) ∧
      (Clock.access g acc pre out).2.1.toNat =
        GbCycle.access_data (portOf P) (coreOf P) (apuOf A) (Cpu.absAccess acc) pre (absG g) := by
  cases acc with
  | read a =>
    cases pre with
    | true => exact ⟨rfl, rfl⟩
    | false => exact cpu_read_link g a
  | write a v => exact ⟨cpu_write_link g a v out, rfl⟩
  | idle => exact ⟨rfl, rfl⟩

theorem cpu_access_link (g : Gb P A) (out : Output) :
    absG (Clock.cpu_access g out).1 =
      GbCycle.cpu_access (portOf P) (coreOf P) (apuOf A) (absG g) := by
  let h := Dma.«begin» (Clock.count_fetch g)
  have hs : GbCycle.dma_stepped (portOf P) (coreOf P) (absG g) = absG h := by
    show GbDmaMachine.dma_begin (portOf P) (coreOf P) (GbCycle.count_fetch (absG g)) = _
    rw [← count_fetch_link, ← dma_begin_link]
  have w : GbCycle.prefetch_waits (absG h) = (h.hdma.prefetched && Cpu.at_fetch h.cpu) := by
    show (h.hdma.prefetched && Step.is_fetch (absG h).cpu.phase) = _
    rw [at_fetch_g]
  let pre := h.hdma.prefetched && Cpu.at_fetch h.cpu
  let h2 := if pre then Clock.take_prefetch h else h
  have b : GbCycle.before_access (portOf P) (coreOf P) (absG g) = absG h2 := by
    have e : GbCycle.before_access (portOf P) (coreOf P) (absG g) =
        GbCycle.taken_if (GbCycle.prefetch_waits (GbCycle.dma_stepped (portOf P) (coreOf P) (absG g)))
          (GbCycle.dma_stepped (portOf P) (coreOf P) (absG g)) := rfl
    rw [e, hs, w]
    show GbCycle.taken_if pre (absG h) = absG (if pre then Clock.take_prefetch h else h)
    cases pre <;> rfl
  have e : GbCycle.cpu_access (portOf P) (coreOf P) (apuOf A) (absG g) =
      GbCycle.cpu_access_with (portOf P) (coreOf P) (apuOf A) (absG g).cpu.next
        (GbCycle.prefetch_waits (GbCycle.dma_stepped (portOf P) (coreOf P) (absG g)))
        (GbCycle.before_access (portOf P) (coreOf P) (absG g)) := rfl
  have acc : (absG g).cpu.next = Cpu.absAccess (Cpu.pins g.cpu) := (Cpu.pins_link g.cpu).symm
  rw [e, hs, w, b, acc]
  have k := access_link h2 (Cpu.pins g.cpu) pre out
  unfold Clock.cpu_access
  show absG (Clock.complete_cpu
      (if (Clock.access h2 (Cpu.pins g.cpu) pre out).1.config.model == .Dmg then
        Clock.oam_bug (Clock.access h2 (Cpu.pins g.cpu) pre out).1 (Cpu.pins g.cpu)
       else (Clock.access h2 (Cpu.pins g.cpu) pre out).1)
      (Clock.access h2 (Cpu.pins g.cpu) pre out).2.1) = _
  rw [complete_cpu_link, dmg_oam_bug_link, k.1, k.2]
  rfl

/-! ## The serial port stays in bounds (what `run_t` needs) -/

/-- `f` keeps the serial port's bound. -/
def Bounded (g g' : Gb P A) : Prop := SerialBound g.serial → SerialBound g'.serial

theorem bounded_of_eq {g g' : Gb P A} (h : g'.serial = g.serial) : Bounded g g' :=
  fun b => h ▸ b

theorem Bounded.trans {a b c : Gb P A} (x : Bounded a b) (y : Bounded b c) : Bounded a c :=
  fun h => y (x h)

private theorem joypad_serial (g : Gb P A) : (joypad_update g).serial = g.serial := rfl

private theorem stop_wake_serial (g : Gb P A) : (Gb.Speed.stop_wake g).serial = g.serial := by
  unfold Gb.Speed.stop_wake; split <;> rfl

private theorem poll_serial (g : Gb P A) : (Gb.Hdma.poll g).serial = g.serial := by
  unfold Gb.Hdma.poll Gb.Hdma.take_request
  dsimp only
  split <;> rfl

private theorem halt_exit_serial (g : Gb P A) : (Gb.Hdma.halt_exit g).serial = g.serial := by
  unfold Gb.Hdma.halt_exit Gb.Hdma.hdma_period
  dsimp only
  repeat' split
  all_goals rfl

private theorem track_halt_serial (g : Gb P A) : (Gb.Hdma.track_halt g).serial = g.serial := by
  have p := poll_serial g
  unfold Gb.Hdma.track_halt
  dsimp only
  generalize Gb.Hdma.poll g = q at p ⊢
  split
  · exact p
  · split
    · exact (halt_exit_serial q).trans p
    · exact p

private theorem begin_serial (g : Gb P A) : (Dma.«begin» g).serial = g.serial := by
  unfold Dma.«begin» Dma.step Dma.advance Dma.finish_dma
  dsimp only
  repeat' split
  all_goals rfl

private theorem early_wake_serial (g : Gb P A) : (Clock.dmg_early_wake g).serial = g.serial := by
  unfold Clock.dmg_early_wake
  dsimp only
  repeat' split
  all_goals rfl

private theorem count_fetch_serial (g : Gb P A) : (Clock.count_fetch g).serial = g.serial := by
  unfold Clock.count_fetch; split <;> rfl

private theorem read_plain_serial (g : Gb P A) (a : UInt16) :
    (read_plain g a).1.serial = g.serial := by
  unfold read_plain
  dsimp only
  repeat' split
  all_goals rfl

private theorem cpu_read_serial (g : Gb P A) (a : UInt16) :
    (cpu_read (Gb.Hdma.hooks) g a).1.serial = g.serial := by
  have c : (Dma.conflict_read g a).1.serial = g.serial := by
    unfold Dma.conflict_read Dma.set_oam_at
    dsimp only
    repeat' split
    all_goals rfl
  have u : cpu_read (Gb.Hdma.hooks) g a =
      (if (g.dma.busy && decide (a ≥ 0xFE00) && decide (a < 0xFF00)) then (g, 0xFF)
      else if (g.dma.busy && Dma.in_conflict_area g.dma.src g.config.is_cgb a) then
        Dma.conflict_read g a else read_plain g a) := rfl
  rw [u]
  repeat' split
  · rfl
  · exact c
  · exact read_plain_serial g a

private theorem take_serial (g : Gb P A) : (Clock.take_ppu_irqs g).serial = g.serial :=
  (take_ppu_irqs_abs g).2.2.1

private theorem write_if_bounded (g : Gb P A) (v : UInt8) :
    Bounded g (write_if (Gb.Hdma.hooks) g v) := by
  intro b
  have s0 : ∀ a : UInt32, SerialBound (write_if_serial g a).serial := fun a => by
    unfold write_if_serial
    dsimp only
    split
    · exact serial_bound_tick _ (serial_bound_one _)
    · exact b
  have s := s0 (if g.double_speed then 2 else 1)
  have t : ∀ (h : Gb P A) (x : UInt32), (write_if_timer h x).serial = h.serial := fun h x => by
    unfold write_if_timer; dsimp only; split <;> rfl
  show SerialBound (Clock.take_ppu_irqs _).serial
  rw [take_serial]
  show SerialBound (write_if_timer _ _).serial
  rw [t]
  exact s

private theorem write_div_bounded (g : Gb P A) : Bounded g (write_div g) := fun b =>
  serial_bound_div_reset _ b

private theorem hdma_write_serial (g : Gb P A) (a : UInt16) (v : UInt8) :
    (Gb.Hdma.write g a v).serial = g.serial := by
  unfold Gb.Hdma.write Gb.Hdma.write5 Gb.Hdma.write5_stop Gb.Hdma.write5_new
  dsimp only
  repeat' split
  all_goals first | rfl | exact poll_serial _

private theorem lcd_on_serial (g : Gb P A) : (Gb.Hdma.lcd_turned_on g).serial = g.serial := by
  unfold Gb.Hdma.lcd_turned_on
  dsimp only
  split
  · exact poll_serial _
  · rfl

private theorem write_io_high_serial (g : Gb P A) (a : UInt16) (v : UInt8) :
    (write_io_high (Gb.Hdma.hooks) g a v).serial = g.serial := by
  unfold write_io_high
  dsimp only
  split
  all_goals (repeat' split)
  all_goals first
    | rfl
    | exact hdma_write_serial _ _ _
    | (unfold write_ff50; (repeat' split) <;> rfl)

private theorem write_io_bounded (g : Gb P A) (a : UInt16) (v : UInt8) (out : Output) :
    Bounded g (write_io (Gb.Hdma.hooks) g a v out).1 := by
  unfold write_io
  split
  · unfold write_io_low
    dsimp only
    split
    · exact bounded_of_eq rfl
    · exact fun b => b
    · intro _
      exact serial_bound_write_sc g.serial v g.cgb_mode g.timer.counter
    · exact write_div_bounded g
    · exact bounded_of_eq rfl
    · exact bounded_of_eq rfl
    · exact bounded_of_eq rfl
    · exact write_if_bounded g v
  · exact bounded_of_eq (write_io_high_serial g a v)

private theorem write_plain_bounded (g : Gb P A) (a : UInt16) (v : UInt8) (out : Output) :
    Bounded g (write_plain (Gb.Hdma.hooks) g a v out).1 := by
  unfold write_plain
  dsimp only
  have u : (write_unusable g a v).serial = g.serial := by
    unfold write_unusable
    dsimp only
    repeat' split
    all_goals rfl
  by_cases c1 : a < 0x8000
  · rw [if_pos c1]; exact bounded_of_eq rfl
  rw [if_neg c1]
  by_cases c2 : a < 0xA000
  · rw [if_pos c2]; exact bounded_of_eq rfl
  rw [if_neg c2]
  by_cases c3 : a < 0xC000
  · rw [if_pos c3]; exact bounded_of_eq rfl
  rw [if_neg c3]
  by_cases c4 : a < 0xFE00
  · rw [if_pos c4]; exact bounded_of_eq rfl
  rw [if_neg c4]
  by_cases c5 : a < 0xFEA0
  · rw [if_pos c5]; exact bounded_of_eq rfl
  rw [if_neg c5]
  by_cases c6 : a < 0xFF00
  · rw [if_pos c6]; exact bounded_of_eq u
  rw [if_neg c6]
  split
  · exact bounded_of_eq rfl
  split
  · exact bounded_of_eq rfl
  split
  · exact bounded_of_eq rfl
  split
  · split
    · exact bounded_of_eq (lcd_on_serial _)
    · exact bounded_of_eq rfl
  · exact write_io_bounded g a v out

private theorem cpu_write_bounded (g : Gb P A) (a : UInt16) (v : UInt8) (out : Output) :
    Bounded g (cpu_write (Gb.Hdma.hooks) g a v out).1 := by
  have c : (Dma.conflict_write g a v).serial = g.serial := by
    unfold Dma.conflict_write Dma.set_oam_at
    dsimp only
    repeat' split
    all_goals rfl
  have u : cpu_write (Gb.Hdma.hooks) g a v out =
      (if (g.dma.busy && decide (a ≥ 0xFE00) && decide (a < 0xFF00)) then (g, out)
      else if (g.dma.busy && Dma.in_conflict_area g.dma.src g.config.is_cgb a) then
        (Dma.conflict_write g a v, out) else write_plain (Gb.Hdma.hooks) g a v out) := rfl
  rw [u]
  split
  · exact bounded_of_eq rfl
  split
  · exact bounded_of_eq c
  · exact write_plain_bounded g a v out

private theorem access_bounded (g : Gb P A) (acc : Cpu.Access) (pre : Bool) (out : Output) :
    Bounded g (Clock.access g acc pre out).1 := by
  cases acc with
  | read a =>
    cases pre with
    | true => exact bounded_of_eq rfl
    | false => exact bounded_of_eq (cpu_read_serial g a)
  | write a v => exact cpu_write_bounded g a v out
  | idle => exact bounded_of_eq rfl

private theorem oam_bug_serial (g : Gb P A) (acc : Cpu.Access) :
    (Clock.oam_bug g acc).serial = g.serial := by
  unfold Clock.oam_bug Clock.oam_bug_access
  dsimp only
  repeat' split
  all_goals rfl

private theorem clock_cpu_serial (g : Gb P A) (data : UInt8) :
    (Clock.clock_cpu g data).serial = g.serial := by
  have i : (Clock.cpu_irq g).1.serial = g.serial := by
    unfold Clock.cpu_irq
    dsimp only
    split
    · exact (halt_check_keeps _).2.1
    · rfl
  have p : ∀ (h : Gb P A) (c : Bool) (d : UInt8), (Clock.halt_prefetched h c d).serial = h.serial :=
    fun h c d => by unfold Clock.halt_prefetched; split <;> rfl
  unfold Clock.clock_cpu
  dsimp only
  rw [p]
  exact i

private theorem ack_irq_bounded (g : Gb P A) (mask : UInt8) : Bounded g (Clock.ack_irq g mask) := by
  intro b
  have s : ∀ c : UInt32, SerialBound (Clock.ack_serial g c).serial := fun c => by
    unfold Clock.ack_serial
    split
    · exact serial_bound_tick _ (serial_bound_one _)
    · exact b
  have t : ∀ (h : Gb P A) (c : UInt32), (Clock.ack_timer h c).serial = h.serial := fun h c => by
    unfold Clock.ack_timer; dsimp only; split <;> rfl
  have e : (Clock.ack_irq g mask).serial =
      (Clock.ack_serial g (if g.config.is_cgb then 1 else 0)).serial := by
    unfold Clock.ack_irq
    dsimp only
    generalize (if g.config.is_cgb = true then (1 : UInt32) else 0) = c
    have u : ∀ h : Gb P A, (Clock.take_ppu_irqs { h with ppu := PpuPort.sync_ahead h.ppu 2 }).serial
        = h.serial := fun h => take_serial _
    have v := (u (Clock.ack_timer (Clock.ack_serial g c) c)).trans (t _ _)
    split
    · exact v
    · exact v
  rw [e]
  exact s _

private theorem acknowledge_bounded (g : Gb P A) : Bounded g (Clock.acknowledge g) := by
  unfold Clock.acknowledge Cpu.ack
  dsimp only
  cases g.cpu.irq_ack with
  | none => exact bounded_of_eq rfl
  | some m => exact ack_irq_bounded { g with cpu := { g.cpu with irq_ack := none } } m

private theorem reset_counter_bounded (g : Gb P A) (sw : Bool) :
    Bounded g (Gb.Speed.reset_counter g sw) := by
  intro b
  unfold Gb.Speed.reset_counter
  dsimp only
  refine serial_bound_div_reset _ ?_
  rw [apply_ite Gb.serial]
  simp only [ite_self]
  exact b

private theorem speed_switch_serial (g : Gb P A) : (Gb.Hdma.speed_switch g).serial = g.serial := by
  have k : ∀ h : Gb P A, (Gb.Hdma.keep_prefetch h).serial = h.serial := fun h => by
    unfold Gb.Hdma.keep_prefetch
    dsimp only
    exact read_plain_serial _ _
  have e : ∀ h : Gb P A, (Gb.Hdma.enabled_in_period h).1.serial = h.serial := fun h => by
    unfold Gb.Hdma.enabled_in_period Gb.Hdma.hdma_period
    split <;> rfl
  unfold Gb.Hdma.speed_switch
  dsimp only
  have p := (e (Gb.Hdma.poll g)).trans (poll_serial g)
  generalize Gb.Hdma.enabled_in_period (Gb.Hdma.poll g) = q at p ⊢
  obtain ⟨h, high⟩ := q
  dsimp only at p ⊢
  repeat' split
  all_goals first | exact p | exact (k _).trans p

private theorem after_clock_bounded (g : Gb P A) : Bounded g (Gb.Speed.after_clock g) := by
  unfold Gb.Speed.after_clock
  split
  · unfold Gb.Speed.after_running
    split
    · dsimp only
      split
      · exact fun b => reset_counter_bounded
          { g with switch_pause := g.switch_pause - 1, counter_reset_due := false } true b
      · exact bounded_of_eq rfl
    · exact bounded_of_eq rfl
  split
  · unfold Gb.Speed.after_paused
    dsimp only
    split <;> exact bounded_of_eq rfl
  split
  · exact bounded_of_eq rfl
  split
  · have s : Bounded g (Gb.Speed.switch_counter g) := by
      unfold Gb.Speed.switch_counter
      split
      · exact bounded_of_eq rfl
      · exact reset_counter_bounded g true
    exact s.trans (bounded_of_eq (speed_switch_serial _))
  · exact (reset_counter_bounded g false).trans (bounded_of_eq rfl)

theorem complete_cpu_bounded (g : Gb P A) (data : UInt8) : Bounded g (Clock.complete_cpu g data) :=
  (bounded_of_eq (clock_cpu_serial g data)).trans
    ((acknowledge_bounded _).trans (after_clock_bounded _))

theorem cpu_access_bounded (g : Gb P A) (out : Output) : Bounded g (Clock.cpu_access g out).1 := by
  let h := Dma.«begin» (Clock.count_fetch g)
  let pre := h.hdma.prefetched && Cpu.at_fetch h.cpu
  let h2 := if pre then Clock.take_prefetch h else h
  have a : h2.serial = g.serial := by
    have x : h.serial = g.serial := (begin_serial _).trans (count_fetch_serial g)
    show (if pre then Clock.take_prefetch h else h).serial = _
    split <;> exact x
  have y := access_bounded h2 (Cpu.pins g.cpu) pre out
  have o : ∀ k : Gb P A, (if k.config.model == .Dmg then Clock.oam_bug k (Cpu.pins g.cpu) else k).serial
      = k.serial := fun k => by
    split
    · exact oam_bug_serial _ _
    · rfl
  exact (bounded_of_eq a).trans (y.trans ((bounded_of_eq (o _)).trans (complete_cpu_bounded _ _)))

/-! ## The M-cycle -/

private theorem run_rt : RunT P A SerialBound :=
  ⟨fun n g h => run_t_link n g h, fun n g h => run_t_serial_bound n g h⟩

theorem prologue_link (g : Gb P A) :
    absG (Clock.prologue g) = GbCycle.prologue (portOf P) (coreOf P) (absG g) := by
  have e : GbCycle.prologue (portOf P) (coreOf P) (absG g) =
      GbDmaMachine.track_halt (portOf P) (coreOf P) (GbDmaMachine.stop_wake (portOf P)
        (GbBusMachine.joypad_update (GbCycle.counted_cycle (absG g)))) := rfl
  have c : GbCycle.counted_cycle (absG g) =
      absG { g with counters := { g.counters with cycles := g.counters.cycles + 1 } } := by
    have n : (g.counters.cycles + 1).toNat = (g.counters.cycles.toNat + 1) % 18446744073709551616 := by
      rw [UInt64.toNat_add]; rfl
    have m : absG { g with counters := { g.counters with cycles := g.counters.cycles + 1 } } =
        { absG g with counters := { (absG g).counters with
            cycles := (g.counters.cycles + 1).toNat } } := rfl
    rw [m, n]; rfl
  rw [e, c, ← joypad_update_link, ← stop_wake_link, ← track_halt_link]
  rfl

private theorem prologue_bounded (g : Gb P A) : Bounded g (Clock.prologue g) :=
  bounded_of_eq ((track_halt_serial _).trans ((stop_wake_serial _).trans (joypad_serial _)))

theorem serves_link (g : Gb P A) : GbCycle.serves (absG g) = Clock.serves g := by
  have e : GbCycle.serves (absG g) =
      (GbCycle.asking (absG g).hdma.request &&
        (Step.is_fetch (absG g).cpu.phase || GbClock.halt_prefetch (absG g) ||
          (Step.is_stopped (absG g).cpu.phase && Nat.blt 0 (absG g).switch_pause))) := rfl
  have a : GbCycle.asking (absG g).hdma.request = (g.hdma.request != .None) := by
    show GbCycle.asking (Gb.Hdma.absReq g.hdma.request) = _
    cases g.hdma.request <;> rfl
  have s : Nat.blt 0 (absG g).switch_pause = decide (g.switch_pause > 0) := by
    show Nat.blt 0 g.switch_pause.toNat = _
    rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.blt_eq]
    exact (UInt32.lt_iff_toNat_lt (a := 0) (b := g.switch_pause)).symm
  rw [e, a, at_fetch_g, ← halt_prefetch_link, stopped_g, s]
  rfl

theorem body_unfold (g : Gb P A) (out : Output) :
    Clock.m_cycle_body g out =
      (if (Clock.prologue g).hdma.copying then (Clock.prologue g, out, false)
      else if (Clock.prologue g).stall > 0 then
        ({ Dma.«begin» (Clock.prologue g) with
            stall := (Dma.«begin» (Clock.prologue g)).stall - 1 }, out, true)
      else if Clock.serves (Clock.dmg_early_wake (Clock.prologue g)) then
        (Clock.dmg_early_wake (Clock.prologue g), out, false)
      else ((Clock.cpu_access (Clock.dmg_early_wake (Clock.prologue g)) out).1,
        (Clock.cpu_access (Clock.dmg_early_wake (Clock.prologue g)) out).2, true)) := by
  unfold Clock.m_cycle_body
  dsimp only

theorem body_link (g : Gb P A) (out : Output) :
    absG (Clock.m_cycle_body g out).1 =
        GbCycle.body_after (portOf P) (coreOf P) (apuOf A) (absG g) ∧
      (Clock.m_cycle_body g out).2.2 = GbCycle.body_runs (portOf P) (coreOf P) (absG g) := by
  have p := prologue_link g
  let h := Clock.prologue g
  have e1 : GbCycle.body_after (portOf P) (coreOf P) (apuOf A) (absG g) =
      (match (GbCycle.prologue (portOf P) (coreOf P) (absG g)).hdma.copying with
        | true => GbCycle.prologue (portOf P) (coreOf P) (absG g)
        | false => match Nat.blt 0 (GbCycle.prologue (portOf P) (coreOf P) (absG g)).stall with
          | true => GbCycle.stall_step (portOf P) (coreOf P)
              (GbCycle.prologue (portOf P) (coreOf P) (absG g))
          | false => GbCycle.body_cpu (portOf P) (coreOf P) (apuOf A)
              (GbCycle.woken_cycle (portOf P) (coreOf P) (absG g))) := rfl
  have e2 : GbCycle.body_runs (portOf P) (coreOf P) (absG g) =
      (match (GbCycle.prologue (portOf P) (coreOf P) (absG g)).hdma.copying with
        | true => false
        | false => match Nat.blt 0 (GbCycle.prologue (portOf P) (coreOf P) (absG g)).stall with
          | true => true
          | false => !(GbCycle.serves (GbCycle.woken_cycle (portOf P) (coreOf P) (absG g)))) := rfl
  have w : GbCycle.woken_cycle (portOf P) (coreOf P) (absG g) = absG (Clock.dmg_early_wake h) := by
    show GbClock.dmg_early_wake (portOf P) (GbCycle.prologue (portOf P) (coreOf P) (absG g)) = _
    rw [← p, ← dmg_early_wake_link]
  have st : Nat.blt 0 (absG h).stall = decide (h.stall > 0) := by
    show Nat.blt 0 h.stall.toNat = _
    rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.blt_eq]
    exact (UInt32.lt_iff_toNat_lt (a := 0) (b := h.stall)).symm
  have co : (absG h).hdma.copying = h.hdma.copying := rfl
  rw [e1, e2, w, ← p, co, st]
  rw [body_unfold]
  change absG (if h.hdma.copying then (h, out, false) else if h.stall > 0 then
        ({ Dma.«begin» h with stall := (Dma.«begin» h).stall - 1 }, out, true)
      else if Clock.serves (Clock.dmg_early_wake h) then (Clock.dmg_early_wake h, out, false)
      else ((Clock.cpu_access (Clock.dmg_early_wake h) out).1,
        (Clock.cpu_access (Clock.dmg_early_wake h) out).2, true)).1 = _ ∧
    (if h.hdma.copying then (h, out, false) else if h.stall > 0 then
        ({ Dma.«begin» h with stall := (Dma.«begin» h).stall - 1 }, out, true)
      else if Clock.serves (Clock.dmg_early_wake h) then (Clock.dmg_early_wake h, out, false)
      else ((Clock.cpu_access (Clock.dmg_early_wake h) out).1,
        (Clock.cpu_access (Clock.dmg_early_wake h) out).2, true)).2.2 = _
  cases h.hdma.copying
  · simp only [Bool.false_eq_true, if_false]
    by_cases c : h.stall > 0
    · rw [decide_eq_true c]
      simp only [if_pos c]
      refine ⟨?_, trivial⟩
      have b : absG (Dma.«begin» h) = GbDmaMachine.dma_begin (portOf P) (coreOf P) (absG h) :=
        dma_begin_link h
      have sb : (Dma.«begin» h).stall = h.stall := by
        unfold Dma.«begin» Dma.step Dma.advance Dma.finish_dma
        dsimp only
        repeat' split
        all_goals rfl
      have n : ((Dma.«begin» h).stall - 1).toNat = (Dma.«begin» h).stall.toNat - 1 := by
        rw [sb, UInt32.toNat_sub_of_le]
        · rfl
        · have := (UInt32.lt_iff_toNat_lt (a := 0) (b := h.stall)).mp c
          rw [UInt32.le_iff_toNat_le]
          have z : (0 : UInt32).toNat = 0 := rfl
          have o : (1 : UInt32).toNat = 1 := rfl
          omega
      have m : absG { Dma.«begin» h with stall := (Dma.«begin» h).stall - 1 } =
          { absG (Dma.«begin» h) with stall := ((Dma.«begin» h).stall - 1).toNat } := rfl
      show absG { Dma.«begin» h with stall := (Dma.«begin» h).stall - 1 } =
        GbCycle.stall_step (portOf P) (coreOf P) (absG h)
      rw [m, n]
      unfold GbCycle.stall_step
      dsimp only
      rw [← b]
      rfl
    · rw [decide_eq_false c]
      simp only [if_neg c]
      have s := serves_link (Clock.dmg_early_wake h)
      have bc : GbCycle.body_cpu (portOf P) (coreOf P) (apuOf A) (absG (Clock.dmg_early_wake h)) =
          (match GbCycle.serves (absG (Clock.dmg_early_wake h)) with
            | true => absG (Clock.dmg_early_wake h)
            | false => GbCycle.cpu_access (portOf P) (coreOf P) (apuOf A)
                (absG (Clock.dmg_early_wake h))) := rfl
      rw [bc, s]
      cases Clock.serves (Clock.dmg_early_wake h)
      · simp only [Bool.false_eq_true, if_false]
        exact ⟨cpu_access_link _ out, rfl⟩
      · simp only [if_true]
        exact ⟨trivial, rfl⟩
  · simp only [if_true]
    exact ⟨rfl, trivial⟩

theorem body_bounded (g : Gb P A) (out : Output) : Bounded g (Clock.m_cycle_body g out).1 := by
  have p : Bounded g (Clock.prologue g) := prologue_bounded g
  rw [body_unfold]
  generalize Clock.prologue g = h at p ⊢
  split
  · exact p
  split
  · show Bounded g (Dma.«begin» h)
    exact Bounded.trans (b := h) p (bounded_of_eq (begin_serial h))
  have w : Bounded g (Clock.dmg_early_wake h) :=
    Bounded.trans (b := h) p (bounded_of_eq (early_wake_serial h))
  generalize Clock.dmg_early_wake h = k at w ⊢
  split
  · exact w
  have c := cpu_access_bounded k out
  generalize Clock.cpu_access k out = q at c ⊢
  exact Bounded.trans (b := k) w c

/-! ## An HDMA/GDMA service -/

private theorem take_req_serial (g : Gb P A) : (Gb.Hdma.take_request g).1.serial = g.serial := rfl

private theorem finish_serial (g : Gb P A) : (Gb.Hdma.finish g).serial = g.serial := by
  unfold Gb.Hdma.finish Gb.Hdma.switch_off Gb.Hdma.take_request
  dsimp only
  repeat' split
  all_goals rfl

private theorem shorten_serial (g : Gb P A) : (Clock.shorten_pause g).serial = g.serial := by
  unfold Clock.shorten_pause; split <;> rfl

theorem bytes_done_link (g : Gb P A) :
    absG (Clock.bytes_done g) = GbCycle.bytes_done (portOf P) (absG g) := by
  have e : GbCycle.bytes_done (portOf P) (absG g) =
      (match (GbClock.shorten_pause_g (absG g)).hdma.short with
        | true => GbCycle.with_short_flags
            (GbDmaMachine.hdma_finish (portOf P) (GbClock.shorten_pause_g (absG g)))
        | false => { GbClock.shorten_pause_g (absG g) with
            hdma := { (GbClock.shorten_pause_g (absG g)).hdma with tail := true } }) := rfl
  rw [e, ← shorten_pause_link]
  unfold Clock.bytes_done
  dsimp only
  generalize Clock.shorten_pause g = h
  have sh : (absG h).hdma.short = h.hdma.short := rfl
  rw [sh]
  cases h.hdma.short
  · simp only [Bool.false_eq_true, if_false]; rfl
  · simp only [if_true]
    rw [← hdma_finish_link]
    rfl

theorem window_link (g : Gb P A) (b : SerialBound g.serial) :
    absG (Clock.window g) = GbCycle.window (portOf P) (coreOf P) (apuOf A) (absG g) := by
  have k := copy_cycle_link _ bus_agrees SerialBound run_rt g b
  have e : GbCycle.window (portOf P) (coreOf P) (apuOf A) (absG g) =
      (match GbDmaMachine.copy_cycle_result (portOf P) (coreOf P) (apuOf A)
          (GbBusMachine.reads (coreOf P) (apuOf A)) (absG g) with
        | true => GbCycle.bytes_done (portOf P) (GbDmaMachine.copy_cycle (portOf P) (coreOf P)
            (apuOf A) (GbBusMachine.reads (coreOf P) (apuOf A)) (absG g))
        | false => GbDmaMachine.copy_cycle (portOf P) (coreOf P) (apuOf A)
            (GbBusMachine.reads (coreOf P) (apuOf A)) (absG g)) := rfl
  rw [e, ← k.1, ← k.2]
  unfold Clock.window
  dsimp only
  generalize Gb.Hdma.copy_cycle g = q
  obtain ⟨h, done⟩ := q
  dsimp only
  cases done
  · simp only [Bool.false_eq_true, if_false]
  · simp only [if_true]; exact bytes_done_link h

theorem hdma_cycle_link (g : Gb P A) (b : SerialBound g.serial) :
    absG (Clock.hdma_cycle g) = GbCycle.hdma_cycle (portOf P) (coreOf P) (apuOf A) (absG g) := by
  have e : GbCycle.hdma_cycle (portOf P) (coreOf P) (apuOf A) (absG g) =
      (match g.hdma.resume with
        | true => GbCycle.resume_run (portOf P) (coreOf P) (apuOf A)
            (GbCycle.resume_step (portOf P) (coreOf P) (absG g))
        | false => match g.hdma.tail with
          | true => GbCycle.tail_cycle (portOf P) (coreOf P) (apuOf A) (absG g)
          | false => GbCycle.window (portOf P) (coreOf P) (apuOf A) (absG g)) := rfl
  rw [e]
  unfold Clock.hdma_cycle
  cases r : g.hdma.resume
  · simp only [Bool.false_eq_true, if_false]
    cases t : g.hdma.tail
    · simp only [Bool.false_eq_true, if_false]; exact window_link g b
    · simp only [if_true]
      have k := run_t_link Clock.M_T g b
      have m : GbCycle.tail_cycle (portOf P) (coreOf P) (apuOf A) (absG g) =
          GbCycle.tail_resumed (GbDmaMachine.hdma_finish (portOf P)
            (GbClock.run_t 4 (portOf P) (coreOf P) (apuOf A) (absG g))) := rfl
      have k4 : GbClock.run_t 4 (portOf P) (coreOf P) (apuOf A) (absG g) =
          absG (Clock.run_t Clock.M_T g) := k.symm
      rw [m, k4, ← hdma_finish_link]
      rfl
  · simp only [if_true]
    unfold Clock.resume_cycle
    let h : Gb P A := { g with hdma := { g.hdma with resume := false, copying := false } }
    let h2 := if !h.hdma.no_irq then Dma.«begin» h else h
    have hb : SerialBound h2.serial := by
      show SerialBound (if !h.hdma.no_irq then Dma.«begin» h else h).serial
      split
      · rw [begin_serial]; exact b
      · exact b
    have rs : GbCycle.resume_step (portOf P) (coreOf P) (absG g) = absG h2 := by
      have x : GbCycle.resume_step (portOf P) (coreOf P) (absG g) =
          (match !h.hdma.no_irq with
            | true => GbDmaMachine.dma_begin (portOf P) (coreOf P) (absG h)
            | false => absG h) := rfl
      rw [x]
      show _ = absG (if !h.hdma.no_irq then Dma.«begin» h else h)
      cases !h.hdma.no_irq
      · simp only [Bool.false_eq_true, if_false]
      · simp only [if_true]; rw [← dma_begin_link]
    have y : GbCycle.resume_run (portOf P) (coreOf P) (apuOf A) (absG h2) =
        (match Step.is_stopped (absG h2).cpu.phase with
          | true => absG h2
          | false => GbClock.run_t 4 (portOf P) (coreOf P) (apuOf A)
              (GbCycle.complete_cpu (portOf P) (coreOf P) (apuOf A) (absG h2)
                h2.hdma.fetched.toNat)) := rfl
    rw [rs, y, stopped_g]
    show absG (if h2.cpu.phase == .stopped then h2
      else Clock.run_t Clock.M_T (Clock.complete_cpu h2 h2.hdma.fetched)) = _
    cases (h2.cpu.phase == .stopped)
    · simp only [Bool.false_eq_true, if_false]
      rw [← complete_cpu_link]
      exact run_t_link Clock.M_T _ (complete_cpu_bounded h2 _ hb)
    · simp only [if_true]

theorem service_link (g : Gb P A) :
    absG (Clock.service_fetch g).1 = GbCycle.service_fetch (portOf P) (coreOf P) (absG g) ∧
      (Clock.service_fetch g).2.toNat =
        GbCycle.service_byte (portOf P) (coreOf P) (apuOf A) (absG g) := by
  have f : GbCycle.fetch_from_halt (absG g) =
      (g.hdma.short || (g.hdma.prefetched && Cpu.at_fetch g.cpu)) := by
    show (g.hdma.short || (g.hdma.prefetched && Step.is_fetch (absG g).cpu.phase)) = _
    rw [at_fetch_g]
  have acc : (absG g).cpu.next = Cpu.absAccess (Cpu.pins g.cpu) := (Cpu.pins_link g.cpu).symm
  have e1 : GbCycle.service_fetch (portOf P) (coreOf P) (absG g) =
      (match GbCycle.fetch_from_halt (absG g) with
        | true => GbCycle.take_prefetch (absG g)
        | false => GbCycle.service_read (portOf P) (coreOf P) (absG g).cpu.next (absG g)) := rfl
  have e2 : GbCycle.service_byte (portOf P) (coreOf P) (apuOf A) (absG g) =
      (match GbCycle.fetch_from_halt (absG g) with
        | true => g.hdma.halt_opcode.toNat
        | false => GbCycle.service_data (portOf P) (coreOf P) (apuOf A) (absG g).cpu.next (absG g)) := rfl
  rw [e1, e2, f, acc]
  unfold Clock.service_fetch
  cases (g.hdma.short || (g.hdma.prefetched && Cpu.at_fetch g.cpu))
  · simp only [Bool.false_eq_true, if_false]
    cases Cpu.pins g.cpu with
    | read a => exact cpu_read_link g a
    | write a v => exact ⟨rfl, rfl⟩
    | idle => exact ⟨rfl, rfl⟩
  · simp only [if_true]; exact ⟨rfl, trivial⟩

private theorem service_bounded (g : Gb P A) : Bounded g (Clock.service_fetch g).1 := by
  unfold Clock.service_fetch
  split
  · exact bounded_of_eq rfl
  · split
    · exact bounded_of_eq (cpu_read_serial g _)
    · exact bounded_of_eq rfl

theorem m_cycle_hdma_link (g : Gb P A) (b : SerialBound g.serial) :
    absG (Clock.m_cycle_hdma g) = GbCycle.m_cycle_hdma (portOf P) (coreOf P) (apuOf A) (absG g) := by
  have e : GbCycle.m_cycle_hdma (portOf P) (coreOf P) (apuOf A) (absG g) =
      (match g.hdma.copying with
        | true => GbCycle.hdma_cycle (portOf P) (coreOf P) (apuOf A) (absG g)
        | false => GbCycle.window (portOf P) (coreOf P) (apuOf A)
            (GbCycle.service_start (portOf P) (coreOf P) (apuOf A)
              (GbCycle.dma_stepped (portOf P) (coreOf P) (absG g)))) := rfl
  rw [e]
  unfold Clock.m_cycle_hdma
  cases g.hdma.copying
  · simp only [Bool.false_eq_true, if_false]
    let h := Dma.«begin» (Clock.count_fetch g)
    have hs : GbCycle.dma_stepped (portOf P) (coreOf P) (absG g) = absG h := by
      show GbDmaMachine.dma_begin (portOf P) (coreOf P) (GbCycle.count_fetch (absG g)) = _
      rw [← count_fetch_link, ← dma_begin_link]
    have k := service_link h
    have st : GbCycle.service_start (portOf P) (coreOf P) (apuOf A) (absG h) =
        absG (Gb.Hdma.start (Clock.service_fetch h).1 (Clock.service_fetch h).2) := by
      show GbDmaMachine.hdma_start (portOf P) (GbCycle.service_fetch (portOf P) (coreOf P) (absG h))
        (GbCycle.service_byte (portOf P) (coreOf P) (apuOf A) (absG h)) = _
      rw [← k.1, ← k.2, ← hdma_start_link]
    have sb : SerialBound (Gb.Hdma.start (Clock.service_fetch h).1 (Clock.service_fetch h).2).serial :=
      service_bounded h ((bounded_of_eq ((begin_serial _).trans (count_fetch_serial g))) b)
    rw [hs, st]
    exact window_link _ sb
  · simp only [if_true]; exact hdma_cycle_link g b

theorem m_cycle_link (g : Gb P A) (out : Output) (b : SerialBound g.serial) :
    absG (Clock.m_cycle g out).1 = GbCycle.m_cycle (portOf P) (coreOf P) (apuOf A) (absG g) := by
  have k := body_link g out
  have bb := body_bounded g out b
  have e : GbCycle.m_cycle (portOf P) (coreOf P) (apuOf A) (absG g) =
      GbClock.m_cycle_tail (portOf P) (GbCycle.m_cycle_run (portOf P) (coreOf P) (apuOf A)
        (GbCycle.body_after (portOf P) (coreOf P) (apuOf A) (absG g))
        (GbCycle.body_runs (portOf P) (coreOf P) (absG g))) := rfl
  rw [e, ← k.1, ← k.2]
  unfold Clock.m_cycle
  dsimp only
  generalize Clock.m_cycle_body g out = q at bb ⊢
  obtain ⟨h, o, ran⟩ := q
  dsimp only at bb ⊢
  rw [m_cycle_tail_link]
  cases ran
  · simp only [Bool.false_eq_true, if_false]
    rw [m_cycle_hdma_link h bb]
    rfl
  · simp only [if_true]
    rw [run_t_link Clock.M_T h bb]
    rfl



/-! ## The bound holds after the M-cycle -/

private theorem copy_byte_keeps (g : Gb P A) (b : Bool) :
    (Gb.Hdma.copy_byte g b).serial = g.serial := by
  unfold Gb.Hdma.copy_byte
  dsimp only
  split
  · exact (step_during_hdma_keeps _ _ _).2
  · rfl

private theorem copy_if_keeps (g : Gb P A) (b : Bool) : (Gb.Hdma.copy_if g b).serial = g.serial := by
  unfold Gb.Hdma.copy_if
  split
  · exact copy_byte_keeps g b
  · rfl

private theorem run_bounded (n : Nat) (g : Gb P A) : Bounded g (Clock.run_t n g) :=
  run_t_serial_bound n g

private theorem copy_bounded (g : Gb P A) : Bounded g (Gb.Hdma.copy_cycle g).1 := by
  show Bounded g (Gb.Hdma.copy_window g)
  unfold Gb.Hdma.copy_window
  split
  · exact Bounded.trans (run_bounded _ g) (bounded_of_eq (copy_if_keeps _ _))
  · dsimp only
    exact Bounded.trans (run_bounded _ g) (Bounded.trans (bounded_of_eq (copy_if_keeps _ _))
      (Bounded.trans (run_bounded _ _) (bounded_of_eq (copy_if_keeps _ _))))

private theorem bytes_done_keeps (g : Gb P A) : (Clock.bytes_done g).serial = g.serial := by
  unfold Clock.bytes_done
  dsimp only
  split
  · show (Gb.Hdma.finish (Clock.shorten_pause g)).serial = _
    rw [finish_serial, shorten_serial]
  · exact shorten_serial g

private theorem window_bounded (g : Gb P A) : Bounded g (Clock.window g) := by
  have c := copy_bounded g
  unfold Clock.window
  generalize Gb.Hdma.copy_cycle g = q at c ⊢
  obtain ⟨h, done⟩ := q
  dsimp only at c ⊢
  split
  · exact Bounded.trans c (bounded_of_eq (bytes_done_keeps h))
  · exact c

private theorem hdma_cycle_bounded (g : Gb P A) : Bounded g (Clock.hdma_cycle g) := by
  unfold Clock.hdma_cycle
  split
  · unfold Clock.resume_cycle
    let h : Gb P A := { g with hdma := { g.hdma with resume := false, copying := false } }
    let h2 := if !h.hdma.no_irq then Dma.«begin» h else h
    have a : h2.serial = g.serial := by
      show (if !h.hdma.no_irq then Dma.«begin» h else h).serial = _
      split
      · exact begin_serial h
      · rfl
    show Bounded g (if h2.cpu.phase == .stopped then h2
      else Clock.run_t Clock.M_T (Clock.complete_cpu h2 h2.hdma.fetched))
    split
    · exact bounded_of_eq a
    · exact Bounded.trans (bounded_of_eq a)
        (Bounded.trans (complete_cpu_bounded h2 _) (run_bounded _ _))
  split
  · exact Bounded.trans (run_bounded _ g) (bounded_of_eq (finish_serial _))
  · exact window_bounded g

private theorem m_cycle_hdma_bounded (g : Gb P A) : Bounded g (Clock.m_cycle_hdma g) := by
  unfold Clock.m_cycle_hdma
  split
  · exact hdma_cycle_bounded g
  · let h := Dma.«begin» (Clock.count_fetch g)
    have a : h.serial = g.serial := (begin_serial _).trans (count_fetch_serial g)
    have s := service_bounded h
    show Bounded g (Clock.window (Gb.Hdma.start (Clock.service_fetch h).1 (Clock.service_fetch h).2))
    generalize Clock.service_fetch h = q at s ⊢
    obtain ⟨k, d⟩ := q
    dsimp only at s ⊢
    have t : (Gb.Hdma.start k d).serial = k.serial := rfl
    exact Bounded.trans (bounded_of_eq a) (Bounded.trans s
      (Bounded.trans (bounded_of_eq t) (window_bounded _)))

/-- The M-cycle keeps the serial port's bound. -/
theorem m_cycle_bounded (g : Gb P A) (out : Gb.Output) : Bounded g (Clock.m_cycle g out).1 := by
  have b := body_bounded g out
  unfold Clock.m_cycle
  generalize Clock.m_cycle_body g out = q at b ⊢
  obtain ⟨h, o, ran⟩ := q
  dsimp only at b ⊢
  have t : ∀ k : Gb P A, (Clock.m_cycle_tail k).serial = k.serial := fun _ => rfl
  cases ran
  · exact Bounded.trans b (Bounded.trans (m_cycle_hdma_bounded h) (bounded_of_eq (t _)))
  · exact Bounded.trans b (Bounded.trans (run_bounded _ h) (bounded_of_eq (t _)))

#print axioms m_cycle_link
#print axioms m_cycle_bounded

end Ratboy.Machine.Link
