/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Spec.GbDmaMachine
import RatboyModel.Machine.LinkAbs
import RatboyModel.Gb.SpeedLink
/-! The model's OAM DMA, HDMA, STOP and speed-switch functions are the specification over the whole
console (`crates/gb/specs/GbDmaMachine.antt`), through `absG`, for every PPU and APU. Two things
are inputs: the bus reads (`busOf` is any dictionary that agrees with `read_other`, `read_plain`)
and, for the HDMA copy, the T-cycles (`RunT`: `run_t` is the specification's). -/

namespace Ratboy.Machine.Link

open Ratboy.Gb RatboyModel.Spec

variable {P A : Type} [MachinePpu P] [MachineApu A]

/-- The dictionary agrees with the model's bus reads. -/
structure BusAgrees (P A : Type) [MachinePpu P] [MachineApu A]
    (bus : GbDmaMachine.GbBusReads P A) : Prop where
  other : ∀ (g : Gb P A) (a : UInt16), bus.read_other (absG g) a.toNat = (read_other g a).toNat
  plain : ∀ (g : Gb P A) (a : UInt16), bus.read_plain (absG g) a.toNat = absG (read_plain g a).1
  result : ∀ (g : Gb P A) (a : UInt16),
    bus.read_plain_result (absG g) a.toNat = (read_plain g a).2.toNat

/-- `run_t` is the specification's, from the states `S` of the serial port, which it keeps. -/
structure RunT (P A : Type) [MachinePpu P] [MachineApu A] (S : Serial → Prop) : Prop where
  run : ∀ (n : Nat) (g : Gb P A), S g.serial →
    absG (Clock.run_t n g) = GbClock.run_t n (portOf P) (coreOf P) (apuOf A) (absG g)
  keeps : ∀ (n : Nat) (g : Gb P A), S g.serial → S (Clock.run_t n g).serial

theorem held_abs (g : Gb P A) : GbClock.held_g (absG g) = held g := by
  have h : RatboyModel.Spec.Step.is_halted (absG g).cpu.phase = (g.cpu.phase == .halted) := by
    show _ = _
    cases e : g.cpu.phase <;> simp [absG, Cpu.abs, e] <;> rfl
  have s : RatboyModel.Spec.Step.is_stopped (absG g).cpu.phase = (g.cpu.phase == .stopped) := by
    cases e : g.cpu.phase <;> simp [absG, Cpu.abs, e] <;> rfl
  have r : GbHdma.held (g.cpu.phase == .halted) (g.cpu.phase == .stopped) g.switch_pause.toNat
      g.stop_mode = held g := by
    unfold GbHdma.held held
    rw [Speed.pos32]
  unfold GbClock.held_g
  dsimp only
  rw [h, s]
  exact r

/-! ## OAM DMA -/

theorem source_byte_link (g : Gb P A) (i : UInt8) :
    GbDmaMachine.source_byte (portOf P) (absG g) i.toNat = (Dma.source_byte g i).toNat := by
  have hi : (g.dma.reg.toUInt16 <<< 8).toNat = g.dma.reg.toNat * 256 := by
    have := g.dma.reg.toNat_lt
    simp [UInt16.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  have ha : GbDmaMachine.dma_address (absG g) i.toNat
      = ((g.dma.reg.toUInt16 <<< 8) ||| i.toUInt16).toNat := by
    rw [UInt16.toNat_or, hi]; rfl
  unfold GbDmaMachine.source_byte
  dsimp only
  rw [ha]
  unfold Dma.source_byte
  dsimp only
  generalize ((g.dma.reg.toUInt16 <<< 8) ||| i.toUInt16) = addr
  have cart : GbDmaMachine.cart_byte (absG g) addr.toNat = (g.cart.read addr).toNat :=
    (Cart.read_abs g.cart addr).symm
  have s : (absG g).dma.src = Dma.absSrc g.dma.src := rfl
  rw [s]
  cases g.dma.src
  case Off => rfl
  case Invalid => rfl
  case Rom => exact cart
  case Sram => exact cart
  case Vram =>
    show GbDmaMachine.vram_source (portOf P) (absG g) addr.toNat = _
    unfold GbDmaMachine.vram_source
    dsimp only
    have w : GbDmaMachine.vram_window (portOf P) (absG g)
        = if (DmaPpu.vram_bank g.ppu != 0 && decide ((PpuPort.vram g.ppu).size > 0x2000)) = true
          then 0x2000 else 0 := by
      have e : GbDmaMachine.vram_window (portOf P) (absG g)
          = (match (Bool.not (Nat.beq (DmaPpu.vram_bank g.ppu).toNat 0)
                && Nat.blt 8192 (Cart.bytes (PpuPort.vram g.ppu)).length) with
            | true => 8192 | false => 0) := rfl
      have b : Bool.not (Nat.beq (DmaPpu.vram_bank g.ppu).toNat 0)
          = (DmaPpu.vram_bank g.ppu != 0) := by
        rw [show Nat.beq (DmaPpu.vram_bank g.ppu).toNat 0 = (DmaPpu.vram_bank g.ppu == 0) from
          Gb.Hdma.beq8_nat _ 0]
        rfl
      have l : Nat.blt 8192 (Cart.bytes (PpuPort.vram g.ppu)).length
          = decide ((PpuPort.vram g.ppu).size > 0x2000) := by
        rw [Cart.bytes_length, Bool.eq_iff_iff, decide_eq_true_eq, Nat.blt_eq]
      rw [e, b, l]
      cases (DmaPpu.vram_bank g.ppu != 0 && decide ((PpuPort.vram g.ppu).size > 0x2000)) <;> rfl
    have m : Nat.land addr.toNat 8191 = (addr &&& 0x1FFF).toNat := by
      rw [UInt16.toNat_and]; rfl
    rw [w, m]
    generalize (if (DmaPpu.vram_bank g.ppu != 0 && decide ((PpuPort.vram g.ppu).size > 0x2000)) = true
        then 0x2000 else 0) + (addr &&& 0x1FFF).toNat = k
    have l : (Cart.bytes (PpuPort.vram g.ppu)).length = (PpuPort.vram g.ppu).size :=
      Cart.bytes_length _
    by_cases c : k < (PpuPort.vram g.ppu).size
    · have t : Nat.blt k (Cart.bytes (PpuPort.vram g.ppu)).length = true := by
        rw [l, Nat.blt_eq]; exact c
      rw [show (portOf P).vram (absG g).ppu = Cart.bytes (PpuPort.vram g.ppu) from rfl, t, if_pos c]
      exact Cart.byte_at_bytes _ _
    · have f : Nat.blt k (Cart.bytes (PpuPort.vram g.ppu)).length = false := by
        rw [l, Bool.eq_false_iff, Ne, Nat.blt_eq]; exact c
      rw [show (portOf P).vram (absG g).ppu = Cart.bytes (PpuPort.vram g.ppu) from rfl, f, if_neg c]
      rfl
  case Wram =>
    show GbDmaMachine.wram_source (absG g) addr.toNat = _
    have m : Nat.lor 49152 (Nat.land addr.toNat 8191)
        = (0xC000 ||| (addr &&& 0x1FFF) : UInt16).toNat := by
      rw [UInt16.toNat_or, UInt16.toNat_and]; rfl
    have l : (Cart.bytes g.wram).length = g.wram.size := Cart.bytes_length _
    show CartHuc3.byte_at (Cart.bytes g.wram)
      (GbConsole.wram_index (Nat.lor 49152 (Nat.land addr.toNat 8191)) g.cgb_mode g.svbk.toNat
        (Cart.bytes g.wram).length) = _
    rw [m, l, ← wram_index_eq]
    exact Cart.byte_at_bytes _ _

theorem advance_link (g : Gb P A) :
    absG (Dma.advance g) = GbDmaMachine.advance_g (coreOf P) (absG g) := by
  have s : GbHdma.starts_now (Dma.absDma g.dma) = (g.dma.pos + 1 == g.dma.start_pos) := by
    rw [← Gb.Hdma.beq8_nat]
    unfold GbHdma.starts_now Dma.absDma
    simp [UInt8.toNat_add]
  have d := Gb.Hdma.advanced_dma_eq g
  have shape : Dma.advance g = { g with dma := (Dma.advance g).dma, ppu := (Dma.advance g).ppu } := by
    unfold Dma.advance
    dsimp only
    split <;> rfl
  have p : (Dma.advance g).ppu
      = (match g.dma.pos + 1 == g.dma.start_pos with
        | true => DmaPpu.set_oam_dma g.ppu true | false => g.ppu) := by
    unfold Dma.advance
    dsimp only
    cases g.dma.pos + 1 == g.dma.start_pos <;> rfl
  rw [shape]
  show { absG g with dma := Dma.absDma (Dma.advance g).dma, ppu := (Dma.advance g).ppu } = _
  rw [d, p, ← s]
  rfl

theorem finish_link (g : Gb P A) :
    absG (Dma.finish_dma g) = GbDmaMachine.finish_dma_g (coreOf P) (absG g) := by
  have d := Gb.Hdma.ended_dma_eq g
  have shape : Dma.finish_dma g
      = { g with dma := (Dma.finish_dma g).dma, ppu := DmaPpu.set_oam_dma g.ppu false } := by
    unfold Dma.finish_dma
    dsimp only
    split <;> rfl
  rw [shape]
  show { absG g with dma := Dma.absDma (Dma.finish_dma g).dma,
                     ppu := DmaPpu.set_oam_dma g.ppu false } = _
  rw [d]
  rfl

private theorem blt_pos (x : UInt8) : Nat.blt x.toNat 160 = decide (x < Dma.OAM_SIZE) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.blt_eq, UInt8.lt_iff_toNat_lt]; rfl

private theorem beq_pos (x : UInt8) : Nat.beq x.toNat 160 = (x == Dma.OAM_SIZE) :=
  Gb.Hdma.beq8_nat x Dma.OAM_SIZE

private theorem dma_end_link (g : Gb P A) :
    absG (if (g.dma.pos == Dma.OAM_SIZE) = true then Dma.finish_dma g else g)
      = GbDmaMachine.dma_end (coreOf P) (absG g) := by
  have e : GbDmaMachine.dma_end (coreOf P) (absG g)
      = (match Nat.beq g.dma.pos.toNat 160 with
        | true => GbDmaMachine.finish_dma_g (coreOf P) (absG g) | false => absG g) := rfl
  rw [e, beq_pos]
  cases g.dma.pos == Dma.OAM_SIZE
  · rfl
  · exact finish_link g

theorem step_link (g : Gb P A) :
    absG (Dma.step g) = GbDmaMachine.dma_step (portOf P) (coreOf P) (absG g) := by
  have e0 : GbDmaMachine.dma_step (portOf P) (coreOf P) (absG g)
      = GbDmaMachine.dma_stored (portOf P) (coreOf P) (GbDmaMachine.advance_g (coreOf P) (absG g)) := rfl
  rw [e0, ← advance_link]
  unfold Dma.step
  dsimp only
  generalize Dma.advance g = a
  have e : GbDmaMachine.dma_stored (portOf P) (coreOf P) (absG a)
      = (match Nat.blt a.dma.pos.toNat 160 with
        | true => GbDmaMachine.dma_put (portOf P) (absG a)
        | false => GbDmaMachine.dma_end (coreOf P) (absG a)) := rfl
  rw [e, blt_pos]
  by_cases h : a.dma.pos < Dma.OAM_SIZE
  · rw [if_pos h, decide_eq_true h]
    have v := source_byte_link a a.dma.pos
    have w : GbDmaMachine.dma_put (portOf P) (absG a)
        = { absG a with ppu := DmaPpu.dma_write a.ppu a.dma.pos.toNat.toUInt8 (GbDmaMachine.source_byte (portOf P) (absG a) a.dma.pos.toNat).toUInt8 } := rfl
    show _ = GbDmaMachine.dma_put (portOf P) (absG a)
    rw [w, v]
    show absG { a with ppu := DmaPpu.dma_write a.ppu a.dma.pos (Dma.source_byte a a.dma.pos) }
      = absG { a with ppu := DmaPpu.dma_write a.ppu (UInt8.ofNat a.dma.pos.toNat) (UInt8.ofNat (Dma.source_byte a a.dma.pos).toNat) }
    rw [Dma.ofNat_toNat, Dma.ofNat_toNat]
  · rw [if_neg h, decide_eq_false h]
    exact dma_end_link a

theorem dma_begin_link (g : Gb P A) :
    absG (Dma.«begin» g) = GbDmaMachine.dma_begin (portOf P) (coreOf P) (absG g) := by
  have n : GbDmaMachine.noted_halt (absG g)
      = absG { g with dma := { g.dma with halted_before := held g } } := by
    unfold GbDmaMachine.noted_halt
    dsimp only
    rw [held_abs]
    rfl
  have e : GbDmaMachine.dma_begin (portOf P) (coreOf P) (absG g)
      = (match (!g.dma.running || g.dma.halted_before) with
        | true => GbDmaMachine.noted_halt (absG g)
        | false => GbDmaMachine.dma_step (portOf P) (coreOf P) (GbDmaMachine.noted_halt (absG g))) := rfl
  rw [e, n, ← step_link]
  unfold Dma.«begin»
  dsimp only
  cases (!g.dma.running || g.dma.halted_before) <;> rfl

/-! ## The OAM DMA step inside an HDMA transfer -/

theorem step_during_hdma_hdma (g : Gb P A) (h : Ratboy.Gb.Hdma) (src : UInt16) (v : UInt8) :
    Dma.step_during_hdma { g with hdma := h } src v
      = { Dma.step_during_hdma g src v with hdma := h } := by
  have q : held { g with hdma := h } = held g := rfl
  unfold Dma.step_during_hdma Dma.advance Dma.hdma_oam_write Dma.finish_dma
  rw [q]
  dsimp only
  repeat' split
  all_goals rfl

theorem step_during_hdma_keeps (g : Gb P A) (src : UInt16) (v : UInt8) :
    (Dma.step_during_hdma g src v).hdma = g.hdma ∧
      (Dma.step_during_hdma g src v).serial = g.serial := by
  unfold Dma.step_during_hdma Dma.advance Dma.hdma_oam_write Dma.finish_dma
  dsimp only
  repeat' split
  all_goals exact ⟨rfl, rfl⟩

/-! ## HDMA requests and HALT -/

private theorem take_link (g : Gb P A) :
    absG (Gb.Hdma.take_request g).1 = GbDmaMachine.take_request (portOf P) (absG g) := rfl

theorem poll_link (g : Gb P A) :
    absG (Gb.Hdma.poll g) = GbDmaMachine.poll (portOf P) (absG g) := by
  have e : GbDmaMachine.poll (portOf P) (absG g)
      = (match (Gb.Hdma.take_request g).2 with
        | true => GbDmaMachine.flag_request (absG (Gb.Hdma.take_request g).1)
        | false => absG (Gb.Hdma.take_request g).1) := rfl
  rw [e]
  unfold Gb.Hdma.poll
  have k : (Gb.Hdma.take_request g).1.hdma = g.hdma := rfl
  have h : held (Gb.Hdma.take_request g).1 = held g := rfl
  generalize Gb.Hdma.take_request g = q at k h ⊢
  obtain ⟨y, r⟩ := q
  dsimp only at k h ⊢
  cases r
  · rfl
  · unfold GbDmaMachine.flag_request
    dsimp only
    rw [held_abs, h]
    have m : (absG y).hdma = Gb.Hdma.absHdma g.hdma := by rw [← k]; rfl
    rw [m]
    have f : GbHdma.flagged (Gb.Hdma.absHdma g.hdma) (held g)
        = (match (!held g && !g.hdma.was_halted) with
          | true => { Gb.Hdma.absHdma g.hdma with request := .RqHblank }
          | false => Gb.Hdma.absHdma g.hdma) := rfl
    rw [f, Bool.true_and]
    have kw : y.hdma.was_halted = g.hdma.was_halted := by rw [k]
    rw [kw]
    cases (!held g && !g.hdma.was_halted)
    · simp only [Bool.false_eq_true, if_false]
      rw [← m]
    · simp only [if_true]
      rw [k]
      rfl

private theorem period_link (g : Gb P A) :
    absG (Gb.Hdma.hdma_period g).1 = GbDmaMachine.period_g (coreOf P) (absG g) := rfl

theorem halt_exit_link (g : Gb P A) :
    absG (Gb.Hdma.halt_exit g) = GbDmaMachine.halt_exit (portOf P) (coreOf P) (absG g) := by
  have l := Gb.Hdma.leave_halt_eq g
  dsimp only at l
  have shape : Gb.Hdma.halt_exit g
      = { (if (DmaPpu.hdma_enabled g.ppu && g.hdma.halt_state == 0) = true
            then (Gb.Hdma.hdma_period g).1 else g) with hdma := (Gb.Hdma.halt_exit g).hdma } := by
    unfold Gb.Hdma.halt_exit
    dsimp only
    repeat' split
    all_goals rfl
  have ask : GbDmaMachine.wake_asks (portOf P) (absG g)
      = (DmaPpu.hdma_enabled g.ppu && g.hdma.halt_state == 0) := by
    have e : GbDmaMachine.wake_asks (portOf P) (absG g)
        = (DmaPpu.hdma_enabled g.ppu && Nat.beq g.hdma.halt_state.toNat 0) := rfl
    rw [e, show Nat.beq g.hdma.halt_state.toNat 0 = (g.hdma.halt_state == 0) from
      Gb.Hdma.beq8_nat _ 0]
  have e : GbDmaMachine.halt_exit (portOf P) (coreOf P) (absG g)
      = GbDmaMachine.left_halt
          (match GbDmaMachine.wake_asks (portOf P) (absG g) with
            | true => GbDmaMachine.period_g (coreOf P) (absG g) | false => absG g)
          (GbDmaMachine.wake_asks (portOf P) (absG g) && (Gb.Hdma.hdma_period g).2) := rfl
  rw [e, ask, shape]
  generalize hb : (DmaPpu.hdma_enabled g.ppu && g.hdma.halt_state == 0) = b at l ⊢
  cases b
  · show { absG g with hdma := Gb.Hdma.absHdma (Gb.Hdma.halt_exit g).hdma }
      = { absG g with hdma := GbHdma.leave_halt (Gb.Hdma.absHdma g.hdma) false }
    rw [l, Bool.false_and]
  · show { absG (Gb.Hdma.hdma_period g).1 with hdma := Gb.Hdma.absHdma (Gb.Hdma.halt_exit g).hdma }
      = { absG (Gb.Hdma.hdma_period g).1 with
          hdma := GbHdma.leave_halt (Gb.Hdma.absHdma g.hdma) (true && (Gb.Hdma.hdma_period g).2) }
    rw [l]

theorem halt_entry_link (g : Gb P A) :
    absG (Gb.Hdma.halt_entry g) = GbDmaMachine.halt_entry (absG g) := by
  have h := Gb.Hdma.enter_halt_eq g
  show { absG g with hdma := Gb.Hdma.absHdma (Gb.Hdma.halt_entry g).hdma } = _
  rw [h]
  rfl

theorem track_halt_link (g : Gb P A) :
    absG (Gb.Hdma.track_halt g) = GbDmaMachine.track_halt (portOf P) (coreOf P) (absG g) := by
  have e : GbDmaMachine.track_halt (portOf P) (coreOf P) (absG g)
      = GbDmaMachine.halt_tracked (portOf P) (coreOf P) (GbDmaMachine.poll (portOf P) (absG g)) := rfl
  rw [e, ← poll_link]
  unfold Gb.Hdma.track_halt
  dsimp only
  generalize Gb.Hdma.poll g = a
  unfold GbDmaMachine.halt_tracked GbDmaMachine.halt_change
  dsimp only
  rw [held_abs]
  have w : (absG a).hdma.was_halted = a.hdma.was_halted := rfl
  rw [w]
  have note : ∀ (x : Gb P A) (h : Bool),
      absG { x with hdma := { x.hdma with was_halted := h } }
        = GbDmaMachine.note_halted (absG x) h := fun _ _ => rfl
  rw [note]
  cases held a <;> cases a.hdma.was_halted <;>
    simp only [Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
      Bool.false_eq_true, if_false, if_true]
  all_goals first | rfl | rw [halt_entry_link] | rw [halt_exit_link]

private theorem enabled_link (g : Gb P A) :
    absG (Gb.Hdma.enabled_in_period g).1
        = GbDmaMachine.enabled_period (portOf P) (coreOf P) (absG g) ∧
      (Gb.Hdma.enabled_in_period g).2
        = GbDmaMachine.enabled_high (portOf P) (coreOf P) (absG g) := by
  have e1 : GbDmaMachine.enabled_period (portOf P) (coreOf P) (absG g)
      = (match DmaPpu.hdma_enabled g.ppu with
        | true => GbDmaMachine.period_g (coreOf P) (absG g) | false => absG g) := rfl
  have e2 : GbDmaMachine.enabled_high (portOf P) (coreOf P) (absG g)
      = (DmaPpu.hdma_enabled g.ppu && (Gb.Hdma.hdma_period g).2) := rfl
  rw [e1, e2]
  unfold Gb.Hdma.enabled_in_period
  cases DmaPpu.hdma_enabled g.ppu
  · exact ⟨rfl, rfl⟩
  · exact ⟨period_link g, (Bool.true_and _).symm⟩

theorem halt_check_link (g : Gb P A) :
    absG (Gb.Hdma.halt_check g) = GbDmaMachine.halt_check (portOf P) (coreOf P) (absG g) := by
  have w : GbHdma.waits_hblank (absG g).hdma.request = (g.hdma.request == .Hblank) :=
    Gb.Hdma.waits g.hdma.request
  have c := Gb.Hdma.checked_eq g
  dsimp only at c
  unfold GbDmaMachine.halt_check
  dsimp only
  rw [w]
  cases r : (g.hdma.request == .Hblank)
  · have n : (g.hdma.request != .Hblank) = true := by simp [bne, r]
    rw [n, Bool.true_and] at c
    have k := enabled_link g
    have shape : Gb.Hdma.halt_check g
        = { (Gb.Hdma.enabled_in_period g).1 with hdma := (Gb.Hdma.halt_check g).hdma } := by
      unfold Gb.Hdma.halt_check
      rw [r]
      rfl
    have m : (Gb.Hdma.enabled_in_period g).1.hdma = g.hdma := by
      unfold Gb.Hdma.enabled_in_period Gb.Hdma.hdma_period
      split <;> rfl
    show _ = GbDmaMachine.note_check _ _
    rw [← k.1, ← k.2, shape]
    show { absG (Gb.Hdma.enabled_in_period g).1 with
        hdma := Gb.Hdma.absHdma (Gb.Hdma.halt_check g).hdma }
      = { absG (Gb.Hdma.enabled_in_period g).1 with
          hdma := GbHdma.checked (Gb.Hdma.absHdma (Gb.Hdma.enabled_in_period g).1.hdma)
            (Gb.Hdma.enabled_in_period g).2 }
    rw [c, m]
  · have n : (g.hdma.request != .Hblank) = false := by simp [bne, r]
    rw [n, Bool.false_and] at c
    have shape : Gb.Hdma.halt_check g = { g with hdma := (Gb.Hdma.halt_check g).hdma } := by
      unfold Gb.Hdma.halt_check
      rw [r]
      rfl
    show _ = GbDmaMachine.note_check _ _
    rw [shape]
    show { absG g with hdma := Gb.Hdma.absHdma (Gb.Hdma.halt_check g).hdma }
      = { absG g with hdma := GbHdma.checked (Gb.Hdma.absHdma g.hdma) false }
    rw [c]

/-! ## A service -/

theorem hdma_start_link (g : Gb P A) (op : UInt8) :
    absG (Gb.Hdma.start g op) = GbDmaMachine.hdma_start (portOf P) (absG g) op.toNat := by
  have h := Gb.Hdma.begun_eq g op
  show { absG g with hdma := Gb.Hdma.absHdma (Gb.Hdma.start g op).hdma,
                     ppu := DmaPpu.set_hdma_in_progress g.ppu true } = _
  rw [h]
  rfl

private theorem read_other_hdma (g : Gb P A) (h : Ratboy.Gb.Hdma) (a : UInt16)
    (lt : a < 0xE000) : read_other { g with hdma := h } a = read_other g a := by
  have fe : a < 0xFE00 := by
    rw [UInt16.lt_iff_toNat_lt] at lt ⊢
    exact Nat.lt_trans lt (by decide)
  unfold read_other
  by_cases c : a < 0x8000
  · simp only [if_pos c]; rfl
  · by_cases d : a < 0xC000
    · simp only [if_neg c, if_pos d]
    · simp only [if_neg c, if_neg d, if_pos fe]; rfl

theorem read_source_link (bus : GbDmaMachine.GbBusReads P A) (hb : BusAgrees P A bus)
    (g : Gb P A) (h : Ratboy.Gb.Hdma) (src : UInt16) :
    GbDmaMachine.read_source bus (absG { g with hdma := h }) src.toNat
      = (Gb.Hdma.read_source g src).toNat := by
  have o : GbHdma.open_source src.toNat = (src &&& 0xE000 == 0x8000) := by
    have e : GbHdma.open_source src.toNat = Nat.beq (src &&& 0xE000).toNat 32768 := by
      rw [UInt16.toNat_and]; rfl
    rw [e, Bool.eq_iff_iff, beq_iff_eq]
    constructor
    · intro k
      exact UInt16.toNat_inj.mp (Nat.eq_of_beq_eq_true k)
    · intro k; rw [k]; rfl
  have l : Nat.ble 57344 src.toNat = decide (src ≥ 0xE000) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.ble_eq]
    exact (UInt16.le_iff_toNat_le (a := 0xE000) (b := src)).symm
  have e : GbDmaMachine.read_source bus (absG { g with hdma := h }) src.toNat
      = (match GbHdma.open_source src.toNat with
        | true => 255
        | false => match Nat.ble 57344 src.toNat with
          | true => GbDmaMachine.cart_byte (absG { g with hdma := h }) (src.toNat - 16384)
          | false => bus.read_other (absG { g with hdma := h }) src.toNat) := rfl
  rw [e, o, l]
  unfold Gb.Hdma.read_source
  cases c : (src &&& 0xE000 == 0x8000)
  · simp only [Bool.false_eq_true, if_false]
    cases d : decide (src ≥ 0xE000)
    · have lt : src < 0xE000 := by
        have := of_decide_eq_false d
        rw [UInt16.lt_iff_toNat_lt]
        rw [ge_iff_le, UInt16.le_iff_toNat_le] at this
        omega
      simp only [Bool.false_eq_true, if_false]
      rw [hb.other, read_other_hdma g h src lt]
    · have ge : (0x4000 : UInt16) ≤ src := by
        have := of_decide_eq_true d
        rw [UInt16.le_iff_toNat_le]
        rw [ge_iff_le, UInt16.le_iff_toNat_le] at this
        exact Nat.le_trans (by decide) this
      have s : (src - 0x4000).toNat = src.toNat - 16384 := by
        rw [UInt16.toNat_sub_of_le _ _ ge]; rfl
      simp only [if_true]
      rw [← s]
      exact (Cart.read_abs g.cart (src - 0x4000)).symm
  · simp only [if_true]; rfl

private theorem vram_put_link (g : Gb P A) (dst : UInt16) (v : UInt8) :
    absG { g with ppu := PpuPort.write g.ppu dst v }
      = GbDmaMachine.vram_put (coreOf P) (absG g) dst.toNat v.toNat := by
  show _ = { absG g with ppu := PpuPort.write g.ppu (UInt16.ofNat dst.toNat) (UInt8.ofNat v.toNat) }
  have a : UInt16.ofNat dst.toNat = dst := by
    apply UInt16.toNat_inj.mp
    simp [UInt16.toNat_ofNat', Nat.mod_eq_of_lt dst.toNat_lt]
  rw [a, Dma.ofNat_toNat]
  rfl

theorem step_during_hdma_link (g : Gb P A) (src : UInt16) (v : UInt8) :
    absG (Dma.step_during_hdma g src v)
      = GbDmaMachine.step_during_hdma (portOf P) (coreOf P) (absG g) src.toNat v.toNat := by
  have e : GbDmaMachine.step_during_hdma (portOf P) (coreOf P) (absG g) src.toNat v.toNat
      = (match (!g.dma.running || GbClock.held_g (absG g)) with
        | true => absG g
        | false => GbDmaMachine.hdma_stored (portOf P) (coreOf P)
            (GbDmaMachine.advance_g (coreOf P) (absG g)) src.toNat v.toNat) := rfl
  rw [e, held_abs, ← advance_link]
  unfold Dma.step_during_hdma
  dsimp only
  cases hrun : (!g.dma.running || held g)
  case true => rfl
  simp only [Bool.false_eq_true, if_false]
  generalize Dma.advance g = a
  have f : GbDmaMachine.hdma_stored (portOf P) (coreOf P) (absG a) src.toNat v.toNat
      = (match Nat.blt a.dma.pos.toNat 160 with
        | true => GbDmaMachine.oam_put (portOf P) (absG a) (Nat.land src.toNat 255) v.toNat
        | false => GbDmaMachine.dma_end (coreOf P) (absG a)) := rfl
  rw [f, blt_pos]
  by_cases h : a.dma.pos < Dma.OAM_SIZE
  · rw [if_pos h, decide_eq_true h]
    have i : Nat.land src.toNat 255 = (src &&& 0xFF).toNat := by
      rw [UInt16.toNat_and]; rfl
    show _ = GbDmaMachine.oam_put (portOf P) (absG a) (Nat.land src.toNat 255) v.toNat
    rw [i]
    unfold Dma.hdma_oam_write
    dsimp only
    have p : GbDmaMachine.oam_put (portOf P) (absG a) (src &&& 0xFF).toNat v.toNat
        = (match Nat.blt (src &&& 0xFF).toNat 160 with
          | true => { absG a with ppu := (portOf P).set_oam a.ppu (GbConsole.put_at (Cart.bytes (PpuPort.oam a.ppu)) (src &&& 0xFF).toNat v.toNat) }
          | false => (match a.config.is_agb with
            | true => absG a
            | false => { absG a with fea0 := GbConsole.put_at (Cart.bytes a.fea0) ((src &&& 0xFF).toNat - 160) v.toNat })) := rfl
    rw [p]
    have q : Nat.blt (src &&& 0xFF).toNat 160 = decide ((src &&& 0xFF).toNat < 160) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.blt_eq]
    rw [q]
    by_cases k : (src &&& 0xFF).toNat < 160
    · rw [if_pos k, decide_eq_true k]
      have s : GbConsole.put_at (Cart.bytes (PpuPort.oam a.ppu)) (src &&& 0xFF).toNat v.toNat
          = Cart.bytes ((PpuPort.oam a.ppu).set! (src &&& 0xFF).toNat v) :=
        (Cart.bytes_set _ _ _).symm
      have t : ∀ b : ByteArray, toBytes (Cart.bytes b) = b := by
        intro b
        cases b with
        | mk d =>
          have m : ∀ x : UInt8, x.toNat.toUInt8 = x := Dma.ofNat_toNat
          have id' : (Nat.toUInt8 ∘ UInt8.toNat) = id := funext m
          simp [toBytes, Cart.bytes, id']
      rw [s]
      have u : (portOf P).set_oam a.ppu
            (Cart.bytes ((PpuPort.oam a.ppu).set! (src &&& 0xFF).toNat v))
          = PpuPort.set_oam a.ppu ((PpuPort.oam a.ppu).set! (src &&& 0xFF).toNat v) :=
        congrArg (PpuPort.set_oam a.ppu) (t _)
      rw [u]
      rfl
    · rw [if_neg k, decide_eq_false k]
      have s : GbConsole.put_at (Cart.bytes a.fea0) ((src &&& 0xFF).toNat - 160) v.toNat
          = Cart.bytes (a.fea0.set! ((src &&& 0xFF).toNat - 160) v) :=
        (Cart.bytes_set _ _ _).symm
      cases a.config.is_agb
      · rw [s]
        rfl
      · rfl
  · rw [if_neg h, decide_eq_false h]
    exact dma_end_link a

theorem copy_byte_link (bus : GbDmaMachine.GbBusReads P A) (hb : BusAgrees P A bus)
    (g : Gb P A) (b : Bool) (left : 0 < g.hdma.bytes_left.toNat) :
    absG (Gb.Hdma.copy_byte g b)
      = GbDmaMachine.copy_byte (portOf P) (coreOf P) bus (absG g) b := by
  let h' : Ratboy.Gb.Hdma :=
    { g.hdma with src := g.hdma.src + 1, dst := g.hdma.dst + 1,
                  bytes_left := g.hdma.bytes_left - 1 }
  have taken : GbDmaMachine.took_dest (GbDmaMachine.took_source (absG g))
      = absG { g with hdma := h' } := by
    have s := Gb.Hdma.source_taken_eq g left
    dsimp only at s
    have d := (Gb.Hdma.dest_eq
      { g.hdma with src := g.hdma.src + 1, bytes_left := g.hdma.bytes_left - 1 }).2
    show { absG g with hdma := GbHdma.dest_taken (GbHdma.source_taken (Gb.Hdma.absHdma g.hdma)) }
      = { absG g with hdma := Gb.Hdma.absHdma h' }
    rw [← s, ← d]
  have dst : GbHdma.dest_address (absG g).hdma
      = (0x8000 ||| (g.hdma.dst &&& 0x1FFF) : UInt16).toNat :=
    (Gb.Hdma.dest_eq g.hdma).1.symm
  have e : GbDmaMachine.copy_byte (portOf P) (coreOf P) bus (absG g) b
      = GbDmaMachine.byte_moved (portOf P) (coreOf P)
          (GbDmaMachine.took_dest (GbDmaMachine.took_source (absG g))) g.hdma.src.toNat
          (GbHdma.dest_address (absG g).hdma)
          (GbDmaMachine.read_source bus
            (GbDmaMachine.took_dest (GbDmaMachine.took_source (absG g))) g.hdma.src.toNat) b := rfl
  rw [e, taken, dst, read_source_link bus hb]
  unfold GbDmaMachine.byte_moved
  have model : Gb.Hdma.copy_byte g b
      = (let v := Gb.Hdma.read_source g g.hdma.src
         let x : Gb P A := { g with hdma := h' }
         let y := if b = true then Dma.step_during_hdma x g.hdma.src v else x
         { y with ppu := PpuPort.write y.ppu (0x8000 ||| (g.hdma.dst &&& 0x1FFF)) v }) := by
    unfold Gb.Hdma.copy_byte
    dsimp only
    cases b
    · rfl
    · simp only [if_true]
      have c1 := step_during_hdma_hdma g { g.hdma with src := g.hdma.src + 1 } g.hdma.src
        (Gb.Hdma.read_source g g.hdma.src)
      have c2 := step_during_hdma_hdma g h' g.hdma.src (Gb.Hdma.read_source g g.hdma.src)
      rw [c1, c2]
  rw [model]
  dsimp only
  generalize Gb.Hdma.read_source g g.hdma.src = v
  have along : GbDmaMachine.oam_along (portOf P) (coreOf P) (absG { g with hdma := h' })
        g.hdma.src.toNat v.toNat b
      = absG (if b = true then Dma.step_during_hdma { g with hdma := h' } g.hdma.src v
          else { g with hdma := h' }) := by
    cases b
    · rfl
    · exact (step_during_hdma_link _ _ _).symm
  rw [along]
  exact vram_put_link _ _ _

private theorem copy_byte_serial (g : Gb P A) (b : Bool) :
    (Gb.Hdma.copy_byte g b).serial = g.serial := by
  unfold Gb.Hdma.copy_byte
  dsimp only
  cases b
  · rfl
  · simp only [if_true]
    exact (step_during_hdma_keeps _ _ _).2

private theorem copy_if_serial (g : Gb P A) (b : Bool) :
    (Gb.Hdma.copy_if g b).serial = g.serial := by
  unfold Gb.Hdma.copy_if
  split
  · exact copy_byte_serial g b
  · rfl

theorem copy_if_link (bus : GbDmaMachine.GbBusReads P A) (hb : BusAgrees P A bus)
    (g : Gb P A) (b : Bool) :
    absG (Gb.Hdma.copy_if g b) = GbDmaMachine.copy_if (portOf P) (coreOf P) bus (absG g) b := by
  have e : GbDmaMachine.copy_if (portOf P) (coreOf P) bus (absG g) b
      = (match Nat.blt 0 g.hdma.bytes_left.toNat with
        | true => GbDmaMachine.copy_byte (portOf P) (coreOf P) bus (absG g) b
        | false => absG g) := rfl
  have q : Nat.blt 0 g.hdma.bytes_left.toNat = decide (g.hdma.bytes_left > 0) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.blt_eq]
    exact (UInt16.lt_iff_toNat_lt (a := 0) (b := g.hdma.bytes_left)).symm
  rw [e, q]
  unfold Gb.Hdma.copy_if
  by_cases c : g.hdma.bytes_left > 0
  · rw [if_pos c, decide_eq_true c]
    exact copy_byte_link bus hb g b (UInt16.lt_iff_toNat_lt.mp c)
  · rw [if_neg c, decide_eq_false c]

theorem copy_cycle_link (bus : GbDmaMachine.GbBusReads P A) (hb : BusAgrees P A bus)
    (S : Serial → Prop) (rt : RunT P A S) (g : Gb P A) (ok : S g.serial) :
    absG (Gb.Hdma.copy_cycle g).1
        = GbDmaMachine.copy_cycle (portOf P) (coreOf P) (apuOf A) bus (absG g) ∧
      (Gb.Hdma.copy_cycle g).2
        = GbDmaMachine.copy_cycle_result (portOf P) (coreOf P) (apuOf A) bus (absG g) := by
  have main : absG (Gb.Hdma.copy_window g)
      = GbDmaMachine.copy_cycle (portOf P) (coreOf P) (apuOf A) bus (absG g) := by
    have e : GbDmaMachine.copy_cycle (portOf P) (coreOf P) (apuOf A) bus (absG g)
        = (match g.double_speed with
          | true => GbDmaMachine.window_double (portOf P) (coreOf P) (apuOf A) bus (absG g)
          | false => GbDmaMachine.window_single (portOf P) (coreOf P) (apuOf A) bus (absG g)) := rfl
    rw [e]
    unfold Gb.Hdma.copy_window
    have t : Clock.M_T / 2 = 2 := rfl
    have u : Clock.M_T - Clock.M_T / 2 = 2 := rfl
    have w : Clock.M_T = 4 := rfl
    rw [u, t, w]
    cases g.double_speed
    · simp only [Bool.false_eq_true, if_false]
      unfold GbDmaMachine.window_single
      dsimp only
      have ok' : S (Gb.Hdma.copy_if (Clock.run_t 2 g) false).serial := by
        rw [copy_if_serial]; exact rt.keeps 2 g ok
      rw [copy_if_link bus hb, rt.run 2 _ ok', copy_if_link bus hb, rt.run 2 g ok]
    · simp only [if_true]
      unfold GbDmaMachine.window_double
      dsimp only
      rw [copy_if_link bus hb, rt.run 4 g ok]
  refine ⟨main, ?_⟩
  have e : GbDmaMachine.copy_cycle_result (portOf P) (coreOf P) (apuOf A) bus (absG g)
      = Nat.beq (GbDmaMachine.copy_cycle (portOf P) (coreOf P) (apuOf A) bus
          (absG g)).hdma.bytes_left 0 := rfl
  rw [e, ← main]
  show ((Gb.Hdma.copy_window g).hdma.bytes_left == 0)
    = Nat.beq (Gb.Hdma.copy_window g).hdma.bytes_left.toNat 0
  generalize (Gb.Hdma.copy_window g).hdma.bytes_left = x
  by_cases h : x = 0
  · subst h; rfl
  · have n : x.toNat ≠ 0 := fun c => h (UInt16.toNat_inj.mp c)
    have m : Nat.beq x.toNat 0 = false := by
      cases k : Nat.beq x.toNat 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true k) n
    rw [m, beq_false_of_ne h]

theorem hdma_finish_link (g : Gb P A) :
    absG (Gb.Hdma.finish g) = GbDmaMachine.hdma_finish (portOf P) (absG g) := by
  let ended : Gb P A :=
    { g with hdma := { g.hdma with copying := false, tail := false, short := false,
                                   request := .None } }
  let taken := (Gb.Hdma.take_request ended).1
  let c : Gb P A := { taken with ppu := DmaPpu.set_hdma_in_progress taken.ppu false }
  let d : Gb P A := { c with hdma := { c.hdma with ff55 := Gb.Hdma.finish_ff55 c } }
  have model : Gb.Hdma.finish g = Gb.Hdma.switch_off d := rfl
  have e : GbDmaMachine.hdma_finish (portOf P) (absG g)
      = GbDmaMachine.switch_off (portOf P)
          (GbDmaMachine.final_g (GbDmaMachine.end_request (portOf P) (absG g))) := rfl
  have c' : GbDmaMachine.end_request (portOf P) (absG g) = absG c := rfl
  have d' : GbDmaMachine.final_g (absG c) = absG d := by
    unfold GbDmaMachine.final_g
    dsimp only
    rw [held_abs]
    have f := Gb.Hdma.final_ff55_eq c
    have r : ∀ (h : GbHdma.GbHdmaCore) (b : Bool),
        GbHdma.final_ff55 h b = { h with ff55 := (GbHdma.final_ff55 h b).ff55 } := by
      intro h b; cases b <;> rfl
    have m : (absG c).hdma = Gb.Hdma.absHdma c.hdma := rfl
    rw [m, r, ← f]
    rfl
  rw [model, e, c', d']
  generalize d = x
  have s : GbDmaMachine.switch_off (portOf P) (absG x)
      = (match Nat.beq (Nat.land x.hdma.ff55.toNat 128) 0 with
        | true => absG x
        | false => GbDmaMachine.disabled (portOf P) (GbDmaMachine.off_cleared (absG x))) := rfl
  have b : Nat.beq (Nat.land x.hdma.ff55.toNat 128) 0 = (x.hdma.ff55 &&& 0x80 == 0) := by
    rw [← Gb.Hdma.beq8_nat, UInt8.toNat_and]; rfl
  rw [s, b]
  unfold Gb.Hdma.switch_off
  cases h : (x.hdma.ff55 &&& 0x80 == 0)
  · have n : (x.hdma.ff55 &&& 0x80 != 0) = true := by simp [bne, h]
    rw [n]
    simp only [if_true]
    have q : GbDmaMachine.disabled (portOf P) (GbDmaMachine.off_cleared (absG x))
        = (match DmaPpu.hdma_enabled x.ppu with
          | true => { GbDmaMachine.off_cleared (absG x) with ppu := DmaPpu.disable_hdma x.ppu }
          | false => GbDmaMachine.off_cleared (absG x)) := rfl
    rw [q]
    cases DmaPpu.hdma_enabled x.ppu <;> rfl
  · have n : (x.hdma.ff55 &&& 0x80 != 0) = false := by simp [bne, h]
    rw [n]
    rfl

/-! ## STOP and the speed switch -/

theorem stop_wake_link (g : Gb P A) :
    absG (Gb.Speed.stop_wake g) = GbDmaMachine.stop_wake (portOf P) (absG g) := by
  have l : Nat.beq g.joypad.lines.toNat 15 = (g.joypad.lines == 0x0F) := Gb.Hdma.beq8_nat _ 0x0F
  have e : GbDmaMachine.stop_wake (portOf P) (absG g)
      = (match (g.stop_mode && !(Nat.beq g.joypad.lines.toNat 15)) with
        | true => GbDmaMachine.woken (portOf P) (absG g) | false => absG g) := rfl
  rw [e, l]
  unfold Gb.Speed.stop_wake
  have b : (g.joypad.lines != 0x0F) = !(g.joypad.lines == 0x0F) := rfl
  rw [b]
  cases (g.stop_mode && !(g.joypad.lines == 0x0F))
  · rfl
  · show _ = { absG g with stop_mode := false, ppu := DmaPpu.set_stopped g.ppu false,
                           cpu := RatboyModel.Spec.Step.leave_stop (Cpu.abs g.cpu) }
    rw [← Ratboy.Cpu.leave_stop_link]
    rfl

theorem counter_reset_link (g : Gb P A) (s : Bool) :
    absG (Gb.Speed.reset_counter g s) = GbDmaMachine.counter_reset (apuOf A) (absG g) s := by
  have k := Gb.Speed.reset_counter_eq g s
  have shape : Gb.Speed.reset_counter g s
      = { g with timer := (Gb.Speed.reset_counter g s).timer,
                 iflag := (Gb.Speed.reset_counter g s).iflag,
                 apu := ApuPort.div_reset g.apu, serial := g.serial.div_reset } := by
    unfold Gb.Speed.reset_counter
    dsimp only
    repeat' split
    all_goals rfl
  have e : GbDmaMachine.counter_reset (apuOf A) (absG g) s
      = { absG g with
          timer := GbHdma.reset_timer (Timer.absTimer g.timer) s,
          iflag := GbIrq.request g.iflag.toNat
            (GbHdma.reset_irq (Timer.absTimer g.timer) (GbTimer.apu_bit g.double_speed) s) 4,
          apu := ApuPort.div_reset g.apu,
          serial := GbConsole.div_reset (absSerial g.serial) } := rfl
  rw [e, ← k.1, ← k.2, ← div_reset_eq]
  conv => lhs; rw [shape]
  rfl

theorem after_running_link (g : Gb P A) :
    absG (Gb.Speed.after_running g) = GbDmaMachine.after_running (apuOf A) (absG g) := by
  have lc : GbHdma.late_counting g.switch_pause.toNat g.counter_reset_due
      = (decide (g.switch_pause > 0) && g.counter_reset_due) := by
    unfold GbHdma.late_counting
    rw [Gb.Speed.pos32]
  have e : GbDmaMachine.after_running (apuOf A) (absG g)
      = (match GbHdma.reset_now g.switch_pause.toNat g.counter_reset_due with
        | true => GbDmaMachine.counter_reset (apuOf A) (GbDmaMachine.count_reset (absG g)) true
        | false => GbDmaMachine.count_reset (absG g)) := rfl
  have cr : GbDmaMachine.count_reset (absG g)
      = { absG g with
          switch_pause := GbHdma.running_pause g.switch_pause.toNat g.counter_reset_due,
          counter_reset_due := GbHdma.due_left g.counter_reset_due
            (GbHdma.reset_now g.switch_pause.toNat g.counter_reset_due) } := rfl
  rw [e, cr]
  simp only [GbHdma.running_pause, GbHdma.reset_now, GbHdma.due_left, lc]
  unfold Gb.Speed.after_running
  cases c : (decide (g.switch_pause > 0) && g.counter_reset_due)
  · simp only [Bool.false_eq_true, if_false, Bool.false_and, Bool.not_false, Bool.and_true]
    rfl
  · have both := Bool.and_eq_true_iff.mp c
    have p : 0 < g.switch_pause.toNat :=
      UInt32.lt_iff_toNat_lt.mp (of_decide_eq_true both.1)
    have sub := Gb.Speed.sub_one _ p
    have z : Nat.beq (g.switch_pause.toNat - 1) 0 = (g.switch_pause - 1 == 0) := by
      rw [← sub, Gb.Speed.beq32_zero]
    simp only [if_true, Bool.true_and, z]
    cases h : (g.switch_pause - 1 == 0)
    · simp only [Bool.false_eq_true, if_false, Bool.not_false, Bool.and_true]
      rw [← sub]
      rfl
    · simp only [if_true, Bool.not_true, Bool.and_false]
      rw [counter_reset_link, ← sub]
      rfl

theorem after_paused_link (g : Gb P A) (h : 0 < g.switch_pause.toNat) :
    absG (Gb.Speed.after_paused g) = GbDmaMachine.after_paused (absG g) := by
  have k := Gb.Speed.pause_step_eq g h
  dsimp only at k
  have shape : Gb.Speed.after_paused g
      = { g with switch_pause := (Gb.Speed.after_paused g).switch_pause,
                 cpu := (Gb.Speed.after_paused g).cpu } := by
    unfold Gb.Speed.after_paused
    dsimp only
    repeat' split
    all_goals rfl
  have pend : GbDmaMachine.pending_irqs (absG g) = (g.ie &&& g.iflag &&& 0x1F).toNat := by
    rw [UInt8.toNat_and, UInt8.toNat_and]; rfl
  have e : GbDmaMachine.after_paused (absG g)
      = GbDmaMachine.paused_count
          (match GbHdma.pause_over g.switch_pause.toNat (GbDmaMachine.pending_irqs (absG g)) with
            | true => { absG g with cpu := RatboyModel.Spec.Step.leave_stop (Cpu.abs g.cpu) }
            | false => absG g)
          (GbHdma.paused_pause g.switch_pause.toNat (GbDmaMachine.pending_irqs (absG g))
            g.counter_reset_due) := rfl
  rw [e, pend, ← k.1]
  have c : Cpu.abs (Gb.Speed.after_paused g).cpu
      = (match GbHdma.pause_over g.switch_pause.toNat (g.ie &&& g.iflag &&& 0x1F).toNat with
        | true => RatboyModel.Spec.Step.leave_stop (Cpu.abs g.cpu)
        | false => Cpu.abs g.cpu) := by
    rw [k.2]
    cases GbHdma.pause_over g.switch_pause.toNat (g.ie &&& g.iflag &&& 0x1F).toNat
    · rfl
    · exact Ratboy.Cpu.leave_stop_link g.cpu
  have l : absG (Gb.Speed.after_paused g)
      = { absG g with switch_pause := (Gb.Speed.after_paused g).switch_pause.toNat,
                      cpu := Cpu.abs (Gb.Speed.after_paused g).cpu } := by
    conv => lhs; rw [shape]
    rfl
  rw [l, c]
  cases GbHdma.pause_over g.switch_pause.toNat (g.ie &&& g.iflag &&& 0x1F).toNat <;> rfl

private theorem switch_counter_link (g : Gb P A) :
    absG (Gb.Speed.switch_counter g) = GbDmaMachine.switch_counter (apuOf A) (absG g) := by
  have pend : GbDmaMachine.pending_irqs (absG g) = (g.ie &&& g.iflag &&& 0x1F).toNat := by
    rw [UInt8.toNat_and, UInt8.toNat_and]; rfl
  have e : GbDmaMachine.switch_counter (apuOf A) (absG g)
      = (match Nat.beq (GbDmaMachine.pending_irqs (absG g)) 0 with
        | true => GbDmaMachine.counter_reset (apuOf A) (absG g) true
        | false => GbDmaMachine.reset_later (absG g)) := rfl
  rw [e, pend, show Nat.beq (g.ie &&& g.iflag &&& 0x1F).toNat 0 = (g.ie &&& g.iflag &&& 0x1F == 0)
    from Gb.Hdma.beq8_nat _ 0]
  unfold Gb.Speed.switch_counter
  cases h : (g.ie &&& g.iflag &&& 0x1F == 0)
  · have n : (g.ie &&& g.iflag &&& 0x1F != 0) = true := by simp [bne, h]
    rw [n]
    rfl
  · have n : (g.ie &&& g.iflag &&& 0x1F != 0) = false := by simp [bne, h]
    rw [n]
    exact counter_reset_link g true

private theorem read_plain_shape (g : Gb P A) (a : UInt16) :
    (read_plain g a).1 = { g with ppu := (read_plain g a).1.ppu } := by
  unfold read_plain
  dsimp only
  repeat' split
  all_goals rfl

private theorem keep_prefetch_link (bus : GbDmaMachine.GbBusReads P A) (hb : BusAgrees P A bus)
    (g : Gb P A) :
    absG (Gb.Hdma.keep_prefetch g) = GbDmaMachine.keep_prefetch bus (absG g) := by
  let x : Gb P A := { g with cpu := { g.cpu with pc := g.cpu.pc - 1 } }
  have p : GbDmaMachine.back_pc g.cpu.pc.toNat = (g.cpu.pc - 1).toNat := by
    have := g.cpu.pc.toNat_lt
    have : (g.cpu.pc - 1).toNat = (g.cpu.pc.toNat + 65535) % 65536 := by
      rw [UInt16.toNat_sub]
      simp
      omega
    exact this.symm
  have b : GbDmaMachine.pc_back (absG g) = absG x := by
    show { absG g with cpu := { Cpu.abs g.cpu with pc := GbDmaMachine.back_pc g.cpu.pc.toNat } } = _
    rw [p]
    rfl
  have e : GbDmaMachine.keep_prefetch bus (absG g)
      = GbDmaMachine.prefetch_read bus (GbDmaMachine.pc_back (absG g)) := rfl
  have q : (absG x).cpu.pc = (g.cpu.pc - 1).toNat := rfl
  rw [e, b]
  unfold GbDmaMachine.prefetch_read
  dsimp only
  rw [q, hb.plain, hb.result]
  rfl

private theorem speed_switch_link (bus : GbDmaMachine.GbBusReads P A) (hb : BusAgrees P A bus)
    (g : Gb P A) :
    absG (Gb.Hdma.speed_switch g)
      = GbDmaMachine.speed_switch (portOf P) (coreOf P) bus (absG g) := by
  have e : GbDmaMachine.speed_switch (portOf P) (coreOf P) bus (absG g)
      = GbDmaMachine.speed_switch_polled (portOf P) (coreOf P) bus
          (GbDmaMachine.poll (portOf P) (absG g)) := rfl
  rw [e, ← poll_link]
  unfold Gb.Hdma.speed_switch
  dsimp only
  generalize Gb.Hdma.poll g = a
  have k := enabled_link a
  have m : (Gb.Hdma.enabled_in_period a).1.hdma = a.hdma ∧
      (Gb.Hdma.enabled_in_period a).1.double_speed = a.double_speed := by
    unfold Gb.Hdma.enabled_in_period Gb.Hdma.hdma_period
    split <;> exact ⟨rfl, rfl⟩
  have w : GbHdma.waits_hblank (absG a).hdma.request = (a.hdma.request == .Hblank) :=
    Gb.Hdma.waits a.hdma.request
  have s : GbDmaMachine.speed_switch_polled (portOf P) (coreOf P) bus (absG a)
      = GbDmaMachine.speed_switch_after (portOf P) (coreOf P) bus (absG a)
          (GbHdma.waits_hblank (absG a).hdma.request) := rfl
  rw [s, w]
  unfold GbDmaMachine.speed_switch_after
  dsimp only
  rw [← k.1, ← k.2]
  generalize Gb.Hdma.enabled_in_period a = q at m ⊢
  obtain ⟨y, high⟩ := q
  dsimp only at m ⊢
  obtain ⟨mh, md⟩ := m
  generalize hsk : (a.hdma.request == .Hblank) = skip
  let z : Gb P A :=
    { y with hdma := { y.hdma with
        halt_state := if (skip && y.double_speed) = true then 2 else if high = true then 1 else 0,
        was_halted := true } }
  have noted : GbDmaMachine.speed_note (absG y) high = absG z := by
    have n : GbHdma.speed_noted (Gb.Hdma.absHdma y.hdma) high y.double_speed
        = Gb.Hdma.absHdma z.hdma := by
      have wy : GbHdma.waits_hblank (Gb.Hdma.absHdma y.hdma).request = skip := by
        rw [← hsk, ← mh]; exact Gb.Hdma.waits _
      have sp : GbHdma.speed_noted (Gb.Hdma.absHdma y.hdma) high y.double_speed
          = { Gb.Hdma.absHdma y.hdma with
              halt_state := (match (GbHdma.waits_hblank (Gb.Hdma.absHdma y.hdma).request
                  && y.double_speed) with
                | true => 2 | false => match high with | true => 1 | false => 0),
              was_halted := true } := rfl
      rw [sp, wy]
      show _ = Gb.Hdma.absHdma { y.hdma with halt_state := _, was_halted := true }
      cases skip <;> cases y.double_speed <;> cases high <;> rfl
    show { absG y with hdma := GbHdma.speed_noted (Gb.Hdma.absHdma y.hdma) high y.double_speed }
      = { absG y with hdma := Gb.Hdma.absHdma z.hdma }
    rw [n]
  rw [noted]
  change absG (if (!(skip && !y.double_speed)
        && (if skip = true then Gb.Hdma.keep_prefetch z else z).hdma.request == .Hblank) = true
      then { (if skip = true then Gb.Hdma.keep_prefetch z else z) with
        hdma := { (if skip = true then Gb.Hdma.keep_prefetch z else z).hdma with request := .None } }
      else (if skip = true then Gb.Hdma.keep_prefetch z else z)) = _
  have pre : GbDmaMachine.prefetch_if bus skip (absG z)
      = absG (if skip = true then Gb.Hdma.keep_prefetch z else z) := by
    cases skip
    · rfl
    · exact (keep_prefetch_link bus hb z).symm
  rw [pre]
  have ds : (if skip = true then Gb.Hdma.keep_prefetch z else z).double_speed = y.double_speed := by
    cases skip
    · rfl
    · show (Gb.Hdma.keep_prefetch z).double_speed = _
      unfold Gb.Hdma.keep_prefetch
      dsimp only
      rw [read_plain_shape]
  generalize (if skip = true then Gb.Hdma.keep_prefetch z else z) = u at ds ⊢
  have drop : GbDmaMachine.speed_drop (absG u) skip
      = { absG u with hdma := GbHdma.speed_dropped (Gb.Hdma.absHdma u.hdma) skip u.double_speed } := rfl
  have sd : GbHdma.speed_dropped (Gb.Hdma.absHdma u.hdma) skip u.double_speed
      = (match (!(skip && !u.double_speed) && (u.hdma.request == .Hblank)) with
        | true => { Gb.Hdma.absHdma u.hdma with request := .RqNone }
        | false => Gb.Hdma.absHdma u.hdma) := by
    have h : GbHdma.waits_hblank (Gb.Hdma.absHdma u.hdma).request = (u.hdma.request == .Hblank) :=
      Gb.Hdma.waits _
    rw [← h]
    rfl
  rw [drop, sd, ds]
  cases (!(skip && !y.double_speed) && (u.hdma.request == .Hblank)) <;> rfl

theorem switch_speed_link (bus : GbDmaMachine.GbBusReads P A) (hb : BusAgrees P A bus)
    (g : Gb P A) :
    absG (Gb.Speed.switch_speed g)
      = GbDmaMachine.switch_speed (portOf P) (coreOf P) (apuOf A) bus (absG g) := by
  have e : GbDmaMachine.switch_speed (portOf P) (coreOf P) (apuOf A) bus (absG g)
      = GbDmaMachine.flip_speed (coreOf P) (apuOf A)
          (GbDmaMachine.speed_switch (portOf P) (coreOf P) bus
            (GbDmaMachine.switch_counter (apuOf A) (absG g))) := rfl
  rw [e, ← switch_counter_link, ← speed_switch_link bus hb]
  rfl

theorem enter_stop_link (g : Gb P A) :
    absG (Gb.Speed.enter_stop_mode g) = GbDmaMachine.enter_stop (portOf P) (apuOf A) (absG g) := by
  have e : GbDmaMachine.enter_stop (portOf P) (apuOf A) (absG g)
      = GbDmaMachine.stop_entered (portOf P)
          (GbDmaMachine.counter_reset (apuOf A) (absG g) false) := rfl
  rw [e, ← counter_reset_link]
  rfl

theorem after_clock_link (bus : GbDmaMachine.GbBusReads P A) (hb : BusAgrees P A bus)
    (g : Gb P A) :
    absG (Gb.Speed.after_clock g)
      = GbDmaMachine.after_clock (portOf P) (coreOf P) (apuOf A) bus (absG g) := by
  have s : RatboyModel.Spec.Step.is_stopped (absG g).cpu.phase = (g.cpu.phase == .stopped) := by
    cases e : g.cpu.phase <;> simp [absG, Cpu.abs, e] <;> rfl
  have e : GbDmaMachine.after_clock (portOf P) (coreOf P) (apuOf A) bus (absG g)
      = (match RatboyModel.Spec.Step.is_stopped (absG g).cpu.phase with
        | true => GbDmaMachine.in_stop (portOf P) (coreOf P) (apuOf A) bus (absG g)
        | false => GbDmaMachine.after_running (apuOf A) (absG g)) := rfl
  have i : GbDmaMachine.in_stop (portOf P) (coreOf P) (apuOf A) bus (absG g)
      = (match Nat.blt 0 g.switch_pause.toNat with
        | true => GbDmaMachine.after_paused (absG g)
        | false => match g.stop_mode with
          | true => absG g
          | false => match (g.cgb_mode && g.speed_armed) with
            | true => GbDmaMachine.switch_speed (portOf P) (coreOf P) (apuOf A) bus (absG g)
            | false => GbDmaMachine.enter_stop (portOf P) (apuOf A) (absG g)) := rfl
  have q : Nat.blt 0 g.switch_pause.toNat = decide (g.switch_pause > 0) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.blt_eq]
    exact (UInt32.lt_iff_toNat_lt (a := 0) (b := g.switch_pause)).symm
  rw [e, s, i, q]
  unfold Gb.Speed.after_clock
  cases (g.cpu.phase == .stopped)
  · exact after_running_link g
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  by_cases c : g.switch_pause > 0
  · rw [if_pos c, decide_eq_true c]
    exact after_paused_link g (UInt32.lt_iff_toNat_lt.mp c)
  rw [if_neg c, decide_eq_false c]
  cases g.stop_mode
  · simp only [Bool.false_eq_true, if_false]
    cases (g.cgb_mode && g.speed_armed)
    · exact enter_stop_link g
    · exact switch_speed_link bus hb g
  · rfl


end Ratboy.Machine.Link
