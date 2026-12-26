/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.Loop
import RatboyModel.Quick.Block
import RatboyModel.Cpu.Link
import RatboyModel.Gb.ConsoleLink
import RatboyModel.Cart.Link
import RatboyModel.Ppu.Wake
import RatboyModel.Gb.HdmaLink
import RatboyModel.Spec.QuickLib
import RatboyModel.Spec.QuickLibStep
/-! The model's decisions and jumps of the quick loop (`Quick/Lib.lean`, `Quick/Loop.lean`) are the
specification `crates/quick/specs/QuickLibStep.antt` (and `QuickLib.antt`), which `crates/quick`
proves its functions of `lib.rt` to compute. What the PPU answers is an argument on both sides. -/

namespace Ratboy.Quick.LinkLib

open Ratboy.Gb RatboyModel.Spec Ratboy.Quick.Lib
open Ratboy.Cpu (absPhase absAccess)
open Ratboy.Gb.Hdma (absHdma absReq)

variable {P A : Type}

/-! ## Comparisons -/

theorem ble_dec (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  by_cases h : a ≤ b
  · rw [decide_eq_true h, Nat.ble_eq_true_of_le h]
  · rw [decide_eq_false h]
    cases e : Nat.ble a b
    · rfl
    · exact absurd (Nat.le_of_ble_eq_true e) h

theorem blt_dec (a b : Nat) : Nat.blt a b = decide (a < b) := ble_dec (a + 1) b

theorem beq_dec (a b : Nat) : Nat.beq a b = decide (a = b) := by
  by_cases h : a = b
  · subst h; rw [Nat.beq_refl, decide_eq_true rfl]
  · rw [decide_eq_false h]
    cases e : Nat.beq a b
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true e) h

/-! ## The loop's decisions -/

theorem plain_pc_link (pc : UInt16) : plain_pc pc = QuickLibStep.plain_pc pc.toNat := by
  have a : decide (pc < 0x8000) = decide (pc.toNat < 32768) := decide_eq_decide.mpr UInt16.lt_iff_toNat_lt
  have b : decide (pc ≥ 0xC000) = decide (49152 ≤ pc.toNat) := decide_eq_decide.mpr UInt16.le_iff_toNat_le
  have c : decide (pc < 0xFE00) = decide (pc.toNat < 65024) := decide_eq_decide.mpr UInt16.lt_iff_toNat_lt
  have d : decide (pc ≥ 0xFF80) = decide (65408 ≤ pc.toNat) := decide_eq_decide.mpr UInt16.le_iff_toNat_le
  show _ = (Nat.blt pc.toNat 32768 || Nat.ble 49152 pc.toNat && Nat.blt pc.toNat 65024 || Nat.ble 65408 pc.toNat)
  unfold plain_pc
  rw [blt_dec, blt_dec, ble_dec, ble_dec, a, b, c, d]

theorem m_ticks_link (gb : Gb P A) : (m_ticks gb).toNat = QuickLibStep.m_ticks gb.double_speed := by
  unfold m_ticks QuickLibStep.m_ticks
  cases gb.double_speed <;> rfl

theorem running_link (gb : Gb P A) :
    Lib.running gb = QuickLibStep.running (absPhase gb.cpu.phase) gb.cpu.step.toNat := by
  have s : decide (gb.cpu.step < 4) = Nat.blt gb.cpu.step.toNat 4 := by
    rw [blt_dec]; exact decide_eq_decide.mpr UInt8.lt_iff_toNat_lt
  unfold Lib.running
  cases h : gb.cpu.phase <;> simp only [h, absPhase, QuickLibStep.running, s] <;> rfl

theorem runnable_link (gb : Gb P A) :
    runnable gb = QuickLibStep.runnable (absPhase gb.cpu.phase) gb.cpu.step.toNat
      gb.halt_cycles.toNat gb.hdma.was_halted gb.dma.halted_before := by
  have z : (gb.halt_cycles == 0) = Nat.beq gb.halt_cycles.toNat 0 := by
    rw [beq_dec]
    by_cases h : gb.halt_cycles = 0
    · rw [h]; rfl
    · have n : gb.halt_cycles.toNat ≠ 0 := fun c => h (UInt32.toNat_inj.mp c)
      rw [beq_false_of_ne h, decide_eq_false n]
  unfold runnable QuickLibStep.runnable
  rw [running_link, z]

theorem waiting_link (r : Request) : (r != .None) = QuickLibStep.waiting (absReq r) := by
  cases r <;> rfl

theorem hdma_on_link [LibPpu P] [DmaPpu P] (gb : Gb P A) :
    hdma_on gb = QuickLibStep.hdma_on (DmaPpu.hdma_enabled gb.ppu) (LibPpu.hdma_request gb.ppu)
      gb.hdma.copying (absReq gb.hdma.request) := by
  unfold hdma_on QuickLibStep.hdma_on
  rw [waiting_link]

/-! ## `cycles_to` -/

theorem cycles_to_link (gb : Gb P A) («until» : UInt64) (stop : Stop) :
    cycles_to gb «until» stop = QuickLibStep.cycles_to gb.counters.ticks.toNat
      gb.counters.cycles.toNat gb.double_speed «until».toNat stop.ticks.toNat stop.cycles.toNat := by
  have hsm : (if stop.ticks < «until» then stop.ticks else «until»).toNat
      = QuickLibStep.smaller stop.ticks.toNat «until».toNat := by
    dsimp only [QuickLibStep.smaller]
    rw [blt_dec]
    by_cases h : stop.ticks < «until»
    · rw [if_pos h, decide_eq_true (UInt64.lt_iff_toNat_lt.mp h)]
    · have h' : ¬stop.ticks.toNat < «until».toNat := fun c => h (UInt64.lt_iff_toNat_lt.mpr c)
      rw [if_neg h, decide_eq_false h']
  dsimp only [cycles_to, QuickLibStep.cycles_to]
  rw [← hsm]
  generalize (if stop.ticks < «until» then stop.ticks else «until») = t

  rw [ble_dec]
  by_cases h : t ≤ gb.counters.ticks
  · rw [if_pos h, decide_eq_true (UInt64.le_iff_toNat_le.mp h)]
  · have h' : ¬t.toNat ≤ gb.counters.ticks.toNat := fun c => h (UInt64.le_iff_toNat_le.mpr c)
    rw [if_neg h, decide_eq_false h']
    have ht := t.toNat_lt
    have hd : (t - gb.counters.ticks).toNat = t.toNat - gb.counters.ticks.toNat := by
      apply UInt64.toNat_sub_of_le
      exact UInt64.le_iff_toNat_le.mpr (by omega)
    have whole : (((t - gb.counters.ticks) >>> (if gb.double_speed then (2 : UInt64) else 3)) +
          (if (t - gb.counters.ticks) &&& ((1 <<< (if gb.double_speed then (2 : UInt64) else 3)) - 1) != 0
            then 1 else 0)).toNat
        = QuickLibStep.whole_cycles (t.toNat - gb.counters.ticks.toNat)
            (QuickLibStep.m_ticks gb.double_speed) := by
      rw [← hd]
      generalize t - gb.counters.ticks = d
      have hlt := d.toNat_lt
      dsimp only [QuickLibStep.whole_cycles, QuickLibStep.m_ticks]
      have key : ∀ (s : UInt64) (k m : Nat), s.toNat % 64 = k → 2 ^ k = m → 4 ≤ m →
          ((1 : UInt64) <<< s - 1).toNat = m - 1 →
          ((d >>> s) + (if d &&& ((1 <<< s) - 1) != 0 then 1 else 0)).toNat
            = d.toNat / m + (match Nat.beq (Nat.land d.toNat (m - 1)) 0 with | true => 0 | false => 1) := by
        intro s k m hs hm h4 hmask
        have hand : (d &&& ((1 <<< s) - 1)).toNat = Nat.land d.toNat (m - 1) := by
          rw [UInt64.toNat_and, hmask]; rfl
        have hz : (d &&& ((1 <<< s) - 1) != 0) = !(Nat.beq (Nat.land d.toNat (m - 1)) 0) := by
          rw [← hand, beq_dec]
          by_cases z : d &&& ((1 <<< s) - 1) = 0
          · rw [z]; rfl
          · have n : (d &&& ((1 <<< s) - 1)).toNat ≠ 0 := fun c => z (UInt64.toNat_inj.mp c)
            rw [decide_eq_false n, bne, beq_false_of_ne z]
        have hsh : (d >>> s).toNat = d.toNat / m := by
          rw [UInt64.toNat_shiftRight, hs, Nat.shiftRight_eq_div_pow, hm]
        have hb : d.toNat / m ≤ d.toNat / 4 := Nat.div_le_div_left h4 (by decide)
        rw [hz, UInt64.toNat_add, hsh]
        cases Nat.beq (Nat.land d.toNat (m - 1)) 0
        · show (d.toNat / m + 1) % 2 ^ 64 = d.toNat / m + 1
          exact Nat.mod_eq_of_lt (by omega)
        · show (d.toNat / m + 0) % 2 ^ 64 = d.toNat / m + 0
          exact Nat.mod_eq_of_lt (by omega)
      cases gb.double_speed
      · exact key 3 3 8 (by decide) (by decide) (by decide) (by decide)
      · exact key 2 2 4 (by decide) (by decide) (by decide) (by decide)
    rw [whole]
    generalize QuickLibStep.whole_cycles (t.toNat - gb.counters.ticks.toNat)
      (QuickLibStep.m_ticks gb.double_speed) = n
    dsimp only [QuickLibStep.capped]
    rw [blt_dec, blt_dec]
    by_cases hc : stop.cycles > gb.counters.cycles
    · have hc' : gb.counters.cycles.toNat < stop.cycles.toNat := UInt64.lt_iff_toNat_lt.mp hc
      have hs : (stop.cycles - gb.counters.cycles).toNat
          = stop.cycles.toNat - gb.counters.cycles.toNat :=
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
      rw [decide_eq_true hc', decide_eq_true hc, Bool.true_and, Bool.true_and, hs]
      by_cases hl : stop.cycles.toNat - gb.counters.cycles.toNat < n
      · rw [decide_eq_true hl]; rfl
      · rw [decide_eq_false hl]; rfl
    · have hc' : ¬gb.counters.cycles.toNat < stop.cycles.toNat :=
        fun c => hc (UInt64.lt_iff_toNat_lt.mpr c)
      rw [decide_eq_false hc', decide_eq_false hc, Bool.false_and, Bool.false_and]
      rfl

/-! ## Leaving HALT and the jumps -/

theorem beq32 (a : UInt32) (n : UInt32) : (a == n) = Nat.beq a.toNat n.toNat := by
  rw [beq_dec]
  by_cases h : a = n
  · rw [h, decide_eq_true rfl]; exact beq_iff_eq.mpr rfl
  · have m : a.toNat ≠ n.toNat := fun c => h (UInt32.toNat_inj.mp c)
    rw [beq_false_of_ne h, decide_eq_false m]

theorem held_link (gb : Gb P A) : held gb = GbHdma.held
    (match absPhase gb.cpu.phase with | .PHalted => true | _ => false)
    (match absPhase gb.cpu.phase with | .PStopped => true | _ => false)
    gb.switch_pause.toNat gb.stop_mode := by
  have z : decide (gb.switch_pause > 0) = !(Nat.beq gb.switch_pause.toNat 0) := by
    rw [beq_dec]
    by_cases h : gb.switch_pause.toNat = 0
    · have n : ¬gb.switch_pause > 0 := fun c => by
        have := UInt32.lt_iff_toNat_lt.mp c
        rw [h] at this; exact Nat.not_lt_zero _ this
      rw [decide_eq_true h, decide_eq_false n]; rfl
    · have p : gb.switch_pause > 0 := UInt32.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero h)
      rw [decide_eq_false h, decide_eq_true p]; rfl
  unfold held
  rw [z]
  cases gb.cpu.phase <;> rfl

/-- What the specification's `leave_halt` answers for the model's. -/
def leftHalt (gb : Gb P A) : Option (Gb P A) → QuickLibStep.LeaveHalt
  | none => { ok := false, hdma := absHdma gb.hdma, halt_cycles := gb.halt_cycles.toNat,
              dma := Dma.absDma gb.dma }
  | some g => { ok := true, hdma := absHdma g.hdma, halt_cycles := g.halt_cycles.toNat,
                dma := Dma.absDma g.dma }

theorem leave_halt_link [DmaPpu P] (gb : Gb P A) :
    QuickLibStep.leave_halt (absPhase gb.cpu.phase) gb.cpu.step.toNat (held gb) (absHdma gb.hdma)
        (DmaPpu.hdma_enabled gb.ppu) gb.halt_cycles.toNat (Dma.absDma gb.dma)
      = leftHalt gb (leave_halt gb) := by
  have two : Nat.beq gb.hdma.halt_state.toNat 2 = (gb.hdma.halt_state == 2) :=
    Ratboy.Gb.Hdma.beq8_nat gb.hdma.halt_state 2
  have r : QuickLibStep.running (absPhase gb.cpu.phase) gb.cpu.step.toNat = Lib.running gb :=
    (running_link gb).symm
  have w : (absHdma gb.hdma).was_halted = gb.hdma.was_halted := rfl
  have s : (absHdma gb.hdma).halt_state = gb.hdma.halt_state.toNat := rfl
  show (match (!(QuickLibStep.running (absPhase gb.cpu.phase) gb.cpu.step.toNat) || held gb) with
      | true => _
      | false => _) = _
  unfold leave_halt
  rw [r, w, s, two]
  cases e1 : (!Lib.running gb || held gb)
  · simp only [Bool.false_eq_true, if_false]
    cases e2 : (gb.hdma.was_halted && (gb.hdma.halt_state == 2 || DmaPpu.hdma_enabled gb.ppu))
    · simp only [Bool.false_eq_true, if_false]
      unfold leftHalt QuickLibStep.unhalted
      cases e3 : gb.hdma.was_halted <;> simp only [w, e3, Bool.false_eq_true, if_false, if_true] <;> rfl
    · simp only [if_true]; rfl
  · simp only [if_true]; rfl

/-- `leave_halt` changes only HDMA, the halted count and OAM DMA. -/
theorem leave_halt_frame [DmaPpu P] (gb g : Gb P A) (h : leave_halt gb = some g) :
    g = { gb with hdma := g.hdma, halt_cycles := g.halt_cycles, dma := g.dma } := by
  unfold leave_halt at h
  cases e1 : (!Lib.running gb || held gb) <;> rw [e1] at h
  · simp only [Bool.false_eq_true, if_false] at h
    cases e2 : (gb.hdma.was_halted && (gb.hdma.halt_state == 2 || DmaPpu.hdma_enabled gb.ppu)) <;>
      rw [e2] at h
    · simp only [Bool.false_eq_true, if_false, Option.some.injEq] at h
      cases e3 : gb.hdma.was_halted <;> rw [e3] at h <;>
        simp only [Bool.false_eq_true, if_false, if_true] at h <;> subst h <;> rfl
    · simp only [if_true, reduceCtorEq] at h
  · simp only [if_true, reduceCtorEq] at h

theorem m_ticks_mul (gb : Gb P A) (n : Nat) :
    (gb.counters.ticks + n.toUInt64 * m_ticks gb).toNat
      = QuickLibStep.skipped_ticks gb.counters.ticks.toNat n gb.double_speed := by
  have m : (m_ticks gb).toNat = QuickLibStep.m_ticks gb.double_speed := m_ticks_link gb
  show _ = (gb.counters.ticks.toNat + (n * QuickLibStep.m_ticks gb.double_speed) % 2 ^ 64) % 2 ^ 64
  rw [UInt64.toNat_add, UInt64.toNat_mul, ← m]
  have e : n.toUInt64.toNat = n % 2 ^ 64 := by exact UInt64.toNat_ofNat'
  rw [e, Nat.mod_mul_mod]

theorem cycles_add (c : UInt64) (n : Nat) :
    (c + n.toUInt64).toNat = QuickLibStep.skipped_cycles c.toNat n := by
  show _ = (c.toNat + n) % 2 ^ 64
  have e : n.toUInt64.toNat = n % 2 ^ 64 := by exact UInt64.toNat_ofNat'
  rw [UInt64.toNat_add, e, Nat.add_mod_mod]

theorem sat_add_link (a : UInt32) (n : Nat) :
    (sat_add a (if n > 0xFFFFFFFF then 0xFFFFFFFF else n.toUInt32)).toNat
      = QuickLibStep.skipped_halt a.toNat n := by
  have add : ((if n > 0xFFFFFFFF then 0xFFFFFFFF else n.toUInt32) : UInt32).toNat
      = QuickLibStep.smaller n 4294967295 := by
    dsimp only [QuickLibStep.smaller]
    rw [blt_dec]
    by_cases h : n > 0xFFFFFFFF
    · have h' : ¬n < 4294967295 := by omega
      rw [if_pos h, decide_eq_false h']; rfl
    · rw [if_neg h]
      have e : n.toUInt32.toNat = n := by
        have e' : n.toUInt32.toNat = n % 2 ^ 32 := by exact UInt32.toNat_ofNat'
        rw [e', Nat.mod_eq_of_lt (by omega)]
      rw [e]
      by_cases l : n < 4294967295
      · rw [decide_eq_true l]
      · rw [decide_eq_false l]; show n = 4294967295; omega
  dsimp only [QuickLibStep.skipped_halt, QuickLibStep.sat32]
  rw [← add]
  generalize ((if n > 0xFFFFFFFF then 0xFFFFFFFF else n.toUInt32) : UInt32) = b
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  dsimp only [sat_add, QuickLibStep.smaller]
  rw [blt_dec]
  by_cases h : a.toNat + b.toNat > 0xFFFFFFFF
  · have h' : ¬a.toNat + b.toNat < 4294967295 := by omega
    rw [if_pos h, decide_eq_false h']; rfl
  · have e : (a + b).toNat = a.toNat + b.toNat := by
      rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]
    rw [if_neg h, e]
    by_cases l : a.toNat + b.toNat < 4294967295
    · rw [decide_eq_true l]
    · rw [decide_eq_false l]; show a.toNat + b.toNat = 4294967295; omega

theorem skip_halt_link (gb g : Gb P A) («until» : UInt64) (stop : Stop)
    (h : skip_halt gb «until» stop = some g) :
    let n := QuickLibStep.cycles_to gb.counters.ticks.toNat gb.counters.cycles.toNat gb.double_speed
      «until».toNat stop.ticks.toNat stop.cycles.toNat
    g.counters.cycles.toNat = QuickLibStep.skipped_cycles gb.counters.cycles.toNat n ∧
    g.counters.ticks.toNat = QuickLibStep.skipped_ticks gb.counters.ticks.toNat n gb.double_speed ∧
    g.halt_cycles.toNat = QuickLibStep.skipped_halt gb.halt_cycles.toNat n ∧
    g = { gb with counters := g.counters, halt_cycles := g.halt_cycles } := by
  intro n
  have en : cycles_to gb «until» stop = n := cycles_to_link gb «until» stop
  unfold skip_halt at h
  cases e1 : (!gb.hdma.was_halted || !gb.dma.halted_before || gb.ie &&& gb.iflag &&& 0x1F != 0) <;>
    rw [e1] at h
  · simp only [Bool.false_eq_true, if_false, en] at h
    by_cases z : n = 0
    · rw [if_pos z] at h; exact absurd h (by intro c; cases c)
    · rw [if_neg z, Option.some.injEq] at h
      subst h
      exact ⟨cycles_add _ _, m_ticks_mul gb _, sat_add_link _ _, rfl⟩
  · simp only [if_true, reduceCtorEq] at h

theorem skip_stall_link (gb g : Gb P A) («until» : UInt64) (stop : Stop)
    (h : skip_stall gb «until» stop = some g) :
    let n := QuickLibStep.stall_n (QuickLibStep.cycles_to gb.counters.ticks.toNat
      gb.counters.cycles.toNat gb.double_speed «until».toNat stop.ticks.toNat stop.cycles.toNat)
      gb.stall.toNat
    g.counters.cycles.toNat = QuickLibStep.skipped_cycles gb.counters.cycles.toNat n ∧
    g.counters.ticks.toNat = QuickLibStep.skipped_ticks gb.counters.ticks.toNat n gb.double_speed ∧
    g.stall.toNat = gb.stall.toNat - n ∧
    g = { gb with counters := g.counters, stall := g.stall } := by
  intro n
  have en : (if cycles_to gb «until» stop > gb.stall.toNat then gb.stall.toNat
      else cycles_to gb «until» stop) = n := by
    rw [cycles_to_link]
    show _ = QuickLibStep.stall_n _ _
    dsimp only [QuickLibStep.stall_n]
    rw [blt_dec]
    by_cases c : QuickLibStep.cycles_to gb.counters.ticks.toNat gb.counters.cycles.toNat
        gb.double_speed «until».toNat stop.ticks.toNat stop.cycles.toNat > gb.stall.toNat
    · rw [if_pos c, decide_eq_true c]
    · rw [if_neg c, decide_eq_false c]
  have le : n ≤ gb.stall.toNat := by
    rw [← en]
    by_cases c : cycles_to gb «until» stop > gb.stall.toNat
    · rw [if_pos c]; exact Nat.le_refl _
    · rw [if_neg c]; omega
  unfold skip_stall at h
  cases e1 : (gb.cpu.phase == .halted || gb.hdma.was_halted || gb.dma.halted_before) <;> rw [e1] at h
  · simp only [Bool.false_eq_true, if_false, en] at h
    by_cases z : n = 0
    · rw [if_pos z] at h; exact absurd h (by intro c; cases c)
    · rw [if_neg z, Option.some.injEq] at h
      subst h
      have hs := gb.stall.toNat_lt
      have e : n.toUInt32.toNat = n := by
        have e' : n.toUInt32.toNat = n % 2 ^ 32 := by exact UInt32.toNat_ofNat'
        rw [e', Nat.mod_eq_of_lt (by omega)]
      have sub : (gb.stall - n.toUInt32).toNat = gb.stall.toNat - n := by
        rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega)), e]
      exact ⟨cycles_add _ _, m_ticks_mul gb _, sub, rfl⟩
  · simp only [if_true, reduceCtorEq] at h

/-! ## The M-cycle's completion -/

theorem halt_check_due_link (c : Cpu.Cpu) :
    (c.phase == .exec && c.opcode == 0x76 && c.step == 1)
      = QuickLibStep.halt_check_due (absPhase c.phase) c.opcode.toNat c.step.toNat := by
  have o : (c.opcode == 0x76) = Nat.beq c.opcode.toNat 118 := (Ratboy.Gb.Hdma.beq8_nat _ 0x76).symm
  have s : (c.step == 1) = Nat.beq c.step.toNat 1 := (Ratboy.Gb.Hdma.beq8_nat _ 1).symm
  unfold QuickLibStep.halt_check_due
  rw [o, s]
  cases c.phase <;> rfl

theorem pending_link (ie iflag : UInt8) :
    (ie &&& iflag &&& 0x1F).toNat = QuickLibStep.pending ie.toNat iflag.toNat := by
  rw [UInt8.toNat_and, UInt8.toNat_and]; rfl

theorem complete_link [DmaPpu P] [ClockApu A] (gb : Gb P A) (data : UInt8)
    (h : QuickLibStep.halt_check_due (absPhase gb.cpu.phase) gb.cpu.opcode.toNat gb.cpu.step.toNat
      = false) :
    Cpu.abs (complete gb data).cpu = Step.clock (Cpu.abs gb.cpu) data.toNat
        (QuickLibStep.pending gb.ie.toNat gb.iflag.toNat) ∧
      complete gb data = { gb with cpu := (complete gb data).cpu } := by
  rw [← halt_check_due_link] at h
  rw [complete_nocheck gb data h]
  exact ⟨by rw [← pending_link]; exact Cpu.clock_eq _ _ _, rfl⟩

/-! ## A halted M-cycle -/

theorem refused_link (gb : Gb P A) :
    (gb.hdma.no_irq || (!gb.config.is_cgb && gb.ie &&& gb.iflag &&& 0x1F != 0) || gb.cpu.next != .idle)
      = QuickLibStep.halted_refused gb.hdma.no_irq gb.config.is_cgb
          (QuickLibStep.pending gb.ie.toNat gb.iflag.toNat) (absAccess gb.cpu.next) := by
  have p : (gb.ie &&& gb.iflag &&& 0x1F != 0)
      = !(Nat.beq (QuickLibStep.pending gb.ie.toNat gb.iflag.toNat) 0) := by
    rw [← pending_link]
    show (!(_ == (0 : UInt8))) = _
    rw [← Ratboy.Gb.Hdma.beq8_nat]; rfl
  have n : (gb.cpu.next != .idle) = !(QuickLibStep.idle (absAccess gb.cpu.next)) := by
    cases gb.cpu.next <;> rfl
  unfold QuickLibStep.halted_refused
  rw [p, n]

theorem halted_cycle_refused [DmaPpu P] [ClockApu A] (gb : Gb P A) :
    (halted_cycle gb).isSome
      = !(QuickLibStep.halted_refused gb.hdma.no_irq gb.config.is_cgb
          (QuickLibStep.pending gb.ie.toNat gb.iflag.toNat) (absAccess gb.cpu.next)) := by
  rw [← refused_link]
  unfold halted_cycle
  dsimp only
  cases (gb.hdma.no_irq || (!gb.config.is_cgb && gb.ie &&& gb.iflag &&& 0x1F != 0) ||
    gb.cpu.next != .idle) <;> rfl

theorem halted_cycle_link [DmaPpu P] [ClockApu A] (gb g : Gb P A) (h : halted_cycle gb = some g)
    (c : QuickLibStep.halt_check_due (absPhase gb.cpu.phase) gb.cpu.opcode.toNat gb.cpu.step.toNat
      = false) :
    g.counters.cycles.toNat = QuickLibStep.skipped_cycles gb.counters.cycles.toNat 1 ∧
    g.counters.ticks.toNat = QuickLibStep.skipped_ticks gb.counters.ticks.toNat 1 gb.double_speed ∧
    absHdma g.hdma = QuickLibStep.halted_hdma (absHdma gb.hdma) ∧
    g.halt_cycles.toNat = QuickLibStep.sat32 gb.halt_cycles.toNat 1 ∧
    Dma.absDma g.dma = { Dma.absDma gb.dma with halted_before := true } ∧
    Cpu.abs g.cpu = Step.clock (Cpu.abs gb.cpu) 255
      (QuickLibStep.pending gb.ie.toNat gb.iflag.toNat) ∧
    g.ppu = DmaPpu.set_halted gb.ppu (held g) ∧
    g = { gb with counters := g.counters, hdma := g.hdma, halt_cycles := g.halt_cycles,
                  dma := g.dma, cpu := g.cpu, ppu := g.ppu } := by
  rw [← halt_check_due_link] at c
  unfold halted_cycle at h
  dsimp only at h
  cases e : (gb.hdma.no_irq || (!gb.config.is_cgb && gb.ie &&& gb.iflag &&& 0x1F != 0) ||
      gb.cpu.next != .idle) <;> rw [e] at h
  · simp only [Bool.false_eq_true, if_false, Option.some.injEq] at h
    have half : (1 : UInt32).toNat = 1 := rfl
    have hs : (sat_add gb.halt_cycles 1).toNat = QuickLibStep.sat32 gb.halt_cycles.toNat 1 := by
      have ha := gb.halt_cycles.toNat_lt
      dsimp only [sat_add, QuickLibStep.sat32, QuickLibStep.smaller]
      rw [blt_dec, half]
      by_cases k : gb.halt_cycles.toNat + 1 > 0xFFFFFFFF
      · have k' : ¬gb.halt_cycles.toNat + 1 < 4294967295 := by omega
        rw [if_pos k, decide_eq_false k']; rfl
      · have e1 : (gb.halt_cycles + 1).toNat = gb.halt_cycles.toNat + 1 := by
          rw [UInt32.toNat_add, half, Nat.mod_eq_of_lt (by omega)]
        rw [if_neg k, e1]
        by_cases l : gb.halt_cycles.toNat + 1 < 4294967295
        · rw [decide_eq_true l]
        · rw [decide_eq_false l]; show gb.halt_cycles.toNat + 1 = 4294967295; omega
    have cyc : (gb.counters.cycles + 1).toNat
        = QuickLibStep.skipped_cycles gb.counters.cycles.toNat 1 := cycles_add gb.counters.cycles 1
    have tk : ∀ (t : UInt64), (t + m_ticks gb).toNat
        = QuickLibStep.skipped_ticks t.toNat 1 gb.double_speed := by
      intro t
      show _ = (t.toNat + (1 * QuickLibStep.m_ticks gb.double_speed) % 2 ^ 64) % 2 ^ 64
      rw [UInt64.toNat_add, Nat.one_mul, ← m_ticks_link gb, Nat.mod_eq_of_lt (m_ticks gb).toNat_lt]
    cases w : gb.hdma.was_halted <;> rw [w] at h <;>
      simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false, if_true] at h <;>
      rw [complete_nocheck _ _ (by exact c)] at h <;> subst h <;>
      refine ⟨cyc, tk _, ?_, hs, rfl, Cpu.clock_eq _ _ _ |>.trans (by rw [← pending_link]; rfl),
        rfl, rfl⟩ <;>
      dsimp only [absHdma, QuickLibStep.halted_hdma] <;> rw [w]
  · simp only [if_true, reduceCtorEq] at h

/-! ## The memory map and what the PPU left behind still allows -/

theorem wram_at_link (q : Loop.Quick) (a : UInt16) (hb : q.wram_hi + 8192 < 18446744073709551616) :
    Loop.wram_at q a = QuickLib.wram_at q.wram_hi a.toNat := by
  have m : (q.wram_hi + (Nat.land a.toNat 8191 - 4096)) % 18446744073709551616
      = q.wram_hi + (Nat.land a.toNat 8191 - 4096) := by
    have : Nat.land a.toNat 8191 ≤ 8191 := Nat.and_le_right
    exact Nat.mod_eq_of_lt (by omega)
  have e : (a &&& 0x1FFF).toNat = Nat.land a.toNat 8191 := by rw [UInt16.toNat_and]; rfl
  show _ = (match Nat.blt (Nat.land a.toNat 8191) 4096 with
    | true => Nat.land a.toNat 8191
    | false => (q.wram_hi + (Nat.land a.toNat 8191 - 4096)) % 18446744073709551616)
  rw [m]
  unfold Loop.wram_at
  rw [blt_dec, ← e]
  dsimp only
  by_cases h : (a &&& 0x1FFF).toNat < 0x1000
  · rw [if_pos h, decide_eq_true h]
  · rw [if_neg h, decide_eq_false h]

theorem hits_two (p len : Nat) : Behind.hits p len 2 = QuickBehind.hits p len 2 := by
  have e : QuickBehind.first_hit p 2 = 2 - p % 2 := by
    show 2 - Nat.land p 1 = 2 - p % 2
    have : Nat.land p 1 = p % 2 := Nat.and_one_is_mod p
    rw [this]
  dsimp only [Behind.hits, QuickBehind.hits]
  rw [e, ble_dec]
  by_cases h : len < 2 - p % 2
  · have h' : ¬2 - p % 2 ≤ len := by omega
    rw [if_pos h, decide_eq_false h']
  · have h' : 2 - p % 2 ≤ len := by omega
    rw [if_neg h, decide_eq_true h']

theorem ppu_cc_now_link [LibPpu P] (q : Loop.Quick) (gb : Gb P A) :
    (Loop.ppu_cc_now q gb).toNat = QuickLibStep.ppu_cc_now (DmaPpu.cc gb.ppu).toNat
      gb.tick_phase.toNat gb.counters.ticks.toNat q.lag.synced.toNat
      (Behind.QuickPpu.ds gb.ppu) := by
  have len : (gb.counters.ticks - q.lag.synced).toNat
      = (gb.counters.ticks.toNat + 18446744073709551616 - q.lag.synced.toNat)
          % 18446744073709551616 := by
    rw [UInt64.toNat_sub]
    have := q.lag.synced.toNat_lt
    congr 1; omega
  have ofn : ∀ n : Nat, (UInt64.ofNat n).toNat = n % 2 ^ 64 := fun n => by
    exact UInt64.toNat_ofNat'
  dsimp only [Loop.ppu_cc_now, QuickLibStep.ppu_cc_now, QuickLibStep.wrap64]
  rw [UInt64.toNat_add, UInt64.toNat_mul, ofn, hits_two, len]
  have bound : ∀ x : Nat, QuickBehind.hits gb.tick_phase.toNat (x % 18446744073709551616) 2
      < 2 ^ 64 := by
    intro x
    rw [← hits_two]
    have := Nat.mod_lt x (show 18446744073709551616 > 0 by omega)
    dsimp only [Behind.hits]
    split <;> omega
  rw [Nat.mod_eq_of_lt (bound _)]
  cases Behind.QuickPpu.ds gb.ppu <;> rfl

theorem ly_now_link [LibPpu P] (q : Loop.Quick) (gb : Gb P A) (p : PpuState.PpuCore)
    (hl : p.lcdc = (Behind.QuickPpu.lcdc gb.ppu).toNat)
    (ht : p.ly_time = (LibPpu.ly_time gb.ppu).toNat)
    (hv : ∀ cc : UInt64, (LibPpu.ly_value gb.ppu cc).toNat = PpuLcd.ly_value p cc.toNat) :
    (Loop.ly_now q gb).map UInt8.toNat
      = QuickLibStep.ly_now p (Loop.ppu_cc_now q gb).toNat := by
  have z : (Behind.QuickPpu.lcdc gb.ppu &&& 0x80 == 0)
      = Nat.beq (Nat.land p.lcdc 128) 0 := by
    rw [hl, ← Ratboy.Gb.Hdma.beq8_nat, UInt8.toNat_and]; rfl
  dsimp only [QuickLibStep.ly_now]
  unfold Loop.ly_now
  rw [z, ble_dec, ht]
  cases Nat.beq (Nat.land p.lcdc 128) 0
  · simp only [Bool.false_eq_true, if_false]
    by_cases h : Loop.ppu_cc_now q gb ≥ LibPpu.ly_time gb.ppu
    · rw [if_pos h, decide_eq_true (UInt64.le_iff_toNat_le.mp h)]; rfl
    · have h' : ¬(LibPpu.ly_time gb.ppu).toNat ≤ (Loop.ppu_cc_now q gb).toNat :=
        fun c => h (UInt64.le_iff_toNat_le.mpr c)
      rw [if_neg h, decide_eq_false h']
      exact congrArg some (hv _)
  · rfl

/-- The PPU's event time is far from the end of the clock. -/
theorem vram_until_link [LibPpu P] (q : Loop.Quick) (gb : Gb P A)
    (hb : LibPpu.render gb.ppu = false → (Behind.QuickPpu.lcdc gb.ppu &&& 0x80 == 0) = false →
      (LibPpu.ly_time gb.ppu).toNat < 2 ^ 63) :
    (Loop.vram_until q gb).toNat = QuickLib.vram_until q.lag.synced.toNat gb.tick_phase.toNat
      (LibPpu.render gb.ppu) (Behind.QuickPpu.lcdc gb.ppu).toNat (LibPpu.ly gb.ppu).toNat
      (LibPpu.ly_time gb.ppu).toNat (DmaPpu.cc gb.ppu).toNat (Behind.QuickPpu.ds gb.ppu)
      (LibPpu.wake gb.ppu).toNat := by
  have hh : QuickLib.horizon (LibPpu.ly_time gb.ppu).toNat (LibPpu.wake gb.ppu).toNat
      = (if LibPpu.ly_time gb.ppu ≤ LibPpu.wake gb.ppu then LibPpu.ly_time gb.ppu
          else LibPpu.wake gb.ppu).toNat := by
    dsimp only [QuickLib.horizon]
    rw [ble_dec]
    by_cases c : LibPpu.ly_time gb.ppu ≤ LibPpu.wake gb.ppu
    · rw [if_pos c, decide_eq_true (UInt64.le_iff_toNat_le.mp c)]
    · have c' : ¬(LibPpu.ly_time gb.ppu).toNat ≤ (LibPpu.wake gb.ppu).toNat :=
        fun x => c (UInt64.le_iff_toNat_le.mpr x)
      rw [if_neg c, decide_eq_false c']
  have hle : (if LibPpu.ly_time gb.ppu ≤ LibPpu.wake gb.ppu then LibPpu.ly_time gb.ppu
      else LibPpu.wake gb.ppu).toNat ≤ (LibPpu.ly_time gb.ppu).toNat := by
    by_cases c : LibPpu.ly_time gb.ppu ≤ LibPpu.wake gb.ppu
    · rw [if_pos c]; exact Nat.le_refl _
    · rw [if_neg c]
      have x : ¬(LibPpu.ly_time gb.ppu).toNat ≤ (LibPpu.wake gb.ppu).toNat :=
        fun x => c (UInt64.le_iff_toNat_le.mpr x)
      omega
  dsimp only [QuickLib.vram_until, Loop.vram_until]
  generalize (if LibPpu.ly_time gb.ppu ≤ LibPpu.wake gb.ppu then LibPpu.ly_time gb.ppu
      else LibPpu.wake gb.ppu) = h at hh hle ⊢
  have z : (Behind.QuickPpu.lcdc gb.ppu &&& 0x80 == 0)
      = Nat.beq (Nat.land (Behind.QuickPpu.lcdc gb.ppu).toNat 128) 0 := by
    rw [← Ratboy.Gb.Hdma.beq8_nat, UInt8.toNat_and]; rfl
  have ly : decide ((LibPpu.ly gb.ppu).toUInt64 < Loop.VRES)
      = Nat.blt (LibPpu.ly gb.ppu).toNat 144 := by
    rw [blt_dec]
    apply decide_eq_decide.mpr
    rw [UInt64.lt_iff_toNat_lt]
    rfl
  have le : decide (h ≤ DmaPpu.cc gb.ppu)
      = Nat.ble h.toNat (DmaPpu.cc gb.ppu).toNat := by
    rw [ble_dec]; exact decide_eq_decide.mpr UInt64.le_iff_toNat_le
  rw [hh, z, ← ly, ← le]
  cases r : LibPpu.render gb.ppu
  · simp only [Bool.false_eq_true, if_false]
    cases l : Nat.beq (Nat.land (Behind.QuickPpu.lcdc gb.ppu).toNat 128) 0
    · simp only [Bool.false_eq_true, if_false]
      have hb := hb r (z.trans l)
      cases e : (decide ((LibPpu.ly gb.ppu).toUInt64 < Loop.VRES) ||
          decide (h ≤ DmaPpu.cc gb.ppu))
      · simp only [Bool.false_eq_true, if_false]
        have gt : (DmaPpu.cc gb.ppu).toNat < (h).toNat := by
          cases c : decide (h ≤ DmaPpu.cc gb.ppu)
          · have n := of_decide_eq_false c
            rw [UInt64.le_iff_toNat_le] at n
            omega
          · rw [c, Bool.or_true] at e; exact absurd e (by decide)
        have d : (h - DmaPpu.cc gb.ppu).toNat
            = (h).toNat - (DmaPpu.cc gb.ppu).toNat :=
          UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
        have step : ∀ s : UInt64, s.toNat = 1 ∨ s.toNat = 2 →
            (Behind.dot_tick q.lag.synced gb.tick_phase.toNat
              ((h - DmaPpu.cc gb.ppu + s - 1) / s)).toNat
            = QuickBehind.dot_tick q.lag.synced.toNat gb.tick_phase.toNat
              (QuickBehind.div2 ((h).toNat - (DmaPpu.cc gb.ppu).toNat
                + s.toNat - 1) s.toNat) := by
          intro s hs
          have add : (h - DmaPpu.cc gb.ppu + s).toNat
              = (h).toNat - (DmaPpu.cc gb.ppu).toNat + s.toNat := by
            rw [UInt64.toNat_add, d, Nat.mod_eq_of_lt (by omega)]
          have one : (1 : UInt64).toNat = 1 := rfl
          have num : (h - DmaPpu.cc gb.ppu + s - 1).toNat
              = (h).toNat - (DmaPpu.cc gb.ppu).toNat + s.toNat - 1 := by
            rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [add, one]; omega)),
              add, one]
          have k : ((h - DmaPpu.cc gb.ppu + s - 1) / s).toNat
              = ((h).toNat - (DmaPpu.cc gb.ppu).toNat + s.toNat - 1)
                  / s.toNat := by
            rw [UInt64.toNat_div, num]
          dsimp only [QuickBehind.div2]
          rw [← k]
          have kpos : 1 ≤ ((h - DmaPpu.cc gb.ppu + s - 1) / s).toNat := by
            rw [k]
            exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
          generalize (h - DmaPpu.cc gb.ppu + s - 1) / s = n at kpos ⊢
          have two : (2 : UInt64).toNat = 2 := rfl
          have n1 : (n - 1).toNat = n.toNat - 1 :=
            UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [one]; exact kpos))
          have first : (if gb.tick_phase.toNat % 2 == 0 then (2 : UInt64) else 1).toNat
              = (match Nat.beq (Nat.land gb.tick_phase.toNat 1) 0 with
                  | true => 2 | false => 1) := by
            have m : Nat.land gb.tick_phase.toNat 1 = gb.tick_phase.toNat % 2 :=
              Nat.and_one_is_mod _
            rw [m]
            have : gb.tick_phase.toNat % 2 = 0 ∨ gb.tick_phase.toNat % 2 = 1 := by omega
            rcases this with h | h <;> rw [h] <;> rfl
          show _ = (q.lag.synced.toNat
              + (match Nat.beq (Nat.land gb.tick_phase.toNat 1) 0 with | true => 2 | false => 1)
              + 2 * (n.toNat - 1)) % 18446744073709551616
          dsimp only [Behind.dot_tick]
          rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, first, n1, two,
            show (2 : Nat) ^ 64 = 18446744073709551616 from rfl, Nat.add_mod_mod, Nat.mod_add_mod]
        cases Behind.QuickPpu.ds gb.ppu
        · exact step 1 (Or.inl rfl)
        · exact step 2 (Or.inr rfl)
      · simp only [if_true]; rfl
    · rfl
  · rfl

/-! ## Whether the M-cycle may touch the APU -/

theorem touches_apu_link (gb : Gb P A) :
    Loop.touches_apu gb = QuickLibStep.touches_apu (absAccess gb.cpu.next) gb.cpu.opcode.toNat
      (absPhase gb.cpu.phase) gb.switch_pause.toNat := by
  have o : (gb.cpu.opcode == 0x10) = Nat.beq gb.cpu.opcode.toNat 16 :=
    (Ratboy.Gb.Hdma.beq8_nat _ 0x10).symm
  have p : (gb.switch_pause != 0) = !(Nat.beq gb.switch_pause.toNat 0) := by
    show (!(gb.switch_pause == 0)) = _
    rw [beq32]; rfl
  have io : ∀ a : UInt16, (decide (a ≥ 0xFF00) && decide (a < 0xFF80))
      = QuickLibStep.io_address a.toNat := by
    intro a
    have l : decide (a ≥ 0xFF00) = decide (65280 ≤ a.toNat) :=
      decide_eq_decide.mpr UInt16.le_iff_toNat_le
    have h : decide (a < 0xFF80) = decide (a.toNat < 65408) :=
      decide_eq_decide.mpr UInt16.lt_iff_toNat_lt
    dsimp only [QuickLibStep.io_address]
    rw [ble_dec, blt_dec, l, h]
  have ph : ∀ x : Bool, (x || gb.cpu.phase == .halted || gb.cpu.phase == .stopped)
      = (x || QuickLibStep.halted_or_stopped (absPhase gb.cpu.phase)) := by
    intro x
    rw [Bool.or_assoc]
    exact congrArg (x || ·) (by cases gb.cpu.phase <;> rfl)
  unfold Loop.touches_apu QuickLibStep.touches_apu
  dsimp only
  rw [o, p, ph]
  cases gb.cpu.next with
  | idle => rfl
  | read a =>
    dsimp only [absAccess, QuickLibStep.io_access]
    rw [io]
  | write a d =>
    dsimp only [absAccess, QuickLibStep.io_access]
    rw [io]

/-! ## Whether the M-cycle is plain -/

theorem plain_but_dma_link [LibPpu P] [DmaPpu P] (gb : Gb P A) (input : Input) :
    plain_but_dma gb input = QuickLibStep.plain_but_dma (absHdma gb.hdma)
      (LibPpu.hdma_request gb.ppu) (DmaPpu.hdma_enabled gb.ppu) gb.stop_mode gb.switch_pause.toNat
      gb.ppu_irq_hold.toNat (absJoypad gb.joypad) gb.cpu.joypad_held input.buttons.toNat := by
  have p : (gb.switch_pause != 0) = !(Nat.beq gb.switch_pause.toNat 0) := by
    show (!(gb.switch_pause == 0)) = _
    rw [beq32]; rfl
  have h : (gb.ppu_irq_hold != 0) = !(Nat.beq gb.ppu_irq_hold.toNat 0) := by
    show (!(gb.ppu_irq_hold == 0)) = _
    rw [← Ratboy.Gb.Hdma.beq8_nat]; rfl
  have b : (gb.joypad.buttons != input.buttons)
      = !(Nat.beq (absJoypad gb.joypad).buttons input.buttons.toNat) := by
    show (!(gb.joypad.buttons == input.buttons)) = _
    rw [← Ratboy.Gb.Hdma.beq8_nat]; rfl
  have l : (gb.joypad.lines_now == gb.joypad.lines)
      = Nat.beq (GbConsole.lines_now (absJoypad gb.joypad)) (absJoypad gb.joypad).lines := by
    rw [← lines_now_eq, ← Ratboy.Gb.Hdma.beq8_nat]; rfl
  have f : (gb.joypad.lines_now == 0x0F)
      = Nat.beq (GbConsole.lines_now (absJoypad gb.joypad)) 15 := by
    rw [← lines_now_eq, ← Ratboy.Gb.Hdma.beq8_nat]; rfl
  have held : ∀ x y : Bool, (x == !y) = (match x with | true => !y | false => y) := by
    intro x y; cases x <;> cases y <;> rfl
  have j : (gb.joypad.lines_now == gb.joypad.lines &&
        gb.cpu.joypad_held == (gb.joypad.lines_now != 0x0F))
      = QuickLibStep.joypad_current (absJoypad gb.joypad) gb.cpu.joypad_held := by
    show (_ && gb.cpu.joypad_held == !(gb.joypad.lines_now == 0x0F)) = _
    rw [l, f, held]
    rfl
  unfold plain_but_dma
  dsimp only [QuickLibStep.plain_but_dma, QuickLibStep.busy, QuickLibStep.unusual]
  rw [p, h, b, j, waiting_link]
  have e1 : (absHdma gb.hdma).copying = gb.hdma.copying := rfl
  have e2 : (absHdma gb.hdma).request = absReq gb.hdma.request := rfl
  have e3 : (absHdma gb.hdma).prefetched = gb.hdma.prefetched := rfl
  have e4 : (absHdma gb.hdma).short = gb.hdma.short := rfl
  have e5 : (absHdma gb.hdma).no_irq = gb.hdma.no_irq := rfl
  rw [e1, e2, e3, e4, e5]
  cases (gb.hdma.copying || QuickLibStep.waiting (absReq gb.hdma.request) ||
    LibPpu.hdma_request gb.ppu)
  · simp only [Bool.false_eq_true, if_false]
    cases (gb.hdma.prefetched || gb.hdma.short || gb.hdma.no_irq)
    · simp only [Bool.false_eq_true, if_false]
      cases (DmaPpu.hdma_enabled gb.ppu || gb.stop_mode || !Nat.beq gb.switch_pause.toNat 0)
      · simp only [Bool.false_eq_true, if_false]
        cases Nat.beq gb.ppu_irq_hold.toNat 0
        · rfl
        · simp only [Bool.not_true, Bool.false_eq_true, if_false]
          cases Nat.beq (absJoypad gb.joypad).buttons input.buttons.toNat <;> rfl
      · rfl
    · rfl
  · rfl

theorem plain_link [LibPpu P] [DmaPpu P] (gb : Gb P A) (input : Input) :
    plain gb input = (!gb.dma.running && QuickLibStep.plain_but_dma (absHdma gb.hdma)
      (LibPpu.hdma_request gb.ppu) (DmaPpu.hdma_enabled gb.ppu) gb.stop_mode gb.switch_pause.toNat
      gb.ppu_irq_hold.toNat (absJoypad gb.joypad) gb.cpu.joypad_held input.buttons.toNat) := by
  unfold plain
  rw [plain_but_dma_link]

/-! ## The memory map and the IF cache -/

theorem remap_link [LibPpu P] [Behind.QuickApu A] (q : Loop.Quick) (gb : Gb P A) :
    (Loop.remap q gb).boot = gb.boot_mapped ∧
    (Loop.remap q gb).rom_lo = CartBoard.rom_offset (Ratboy.Cart.absCart gb.cart) 0 ∧
    (Loop.remap q gb).rom_hi = CartBoard.rom_offset (Ratboy.Cart.absCart gb.cart) 16384 ∧
    (Loop.remap q gb).wram_hi
      = GbConsole.wram_index 53248 gb.cgb_mode gb.svbk.toNat gb.wram.size :=
  ⟨rfl, Ratboy.Cart.rom_offset_abs _ _, Ratboy.Cart.rom_offset_abs _ _, wram_index_eq gb 0xD000⟩

theorem if_exact_link [LibPpu P] [Behind.QuickApu A] (q : Loop.Quick) (gb : Gb P A) :
    (Loop.if_exact q gb).2.if_until.toNat = QuickLibStep.cached q.if_valid q.if_until.toNat
        (Behind.next_event_for gb q.lag 0x1F).toNat ∧
    (Loop.if_exact q gb).1
      = QuickLibStep.earlier_than gb.counters.ticks.toNat (Loop.if_exact q gb).2.if_until.toNat := by
  have lt : ∀ a b : UInt64, decide (a < b) = QuickLibStep.earlier_than a.toNat b.toNat := by
    intro a b
    show _ = Nat.blt a.toNat b.toNat
    rw [blt_dec]; exact decide_eq_decide.mpr UInt64.lt_iff_toNat_lt
  unfold Loop.if_exact
  refine ⟨?_, lt _ _⟩
  cases q.if_valid <;>
    rfl

/-! ## When the renderer wakes -/

theorem wake_link (p : Ratboy.Ppu.Core) :
    QuickLib.wake p.now.toNat p.cycles.toInt p.ds = (Ratboy.Ppu.wake p).toNat := by
  have lt : p.cycles < 0 ↔ p.cycles.toInt < 0 := Int64.lt_iff_toInt_lt
  have bits : p.cycles.toInt = p.cycles.toBitVec.toInt := rfl
  have size := p.cycles.toBitVec.isLt
  have cond := BitVec.toInt_eq_toNat_cond p.cycles.toBitVec
  unfold Ratboy.Ppu.wake
  cases c : p.cycles.toInt with
  | ofNat n =>
    have no : ¬p.cycles < 0 := fun h => by
      have := lt.mp h
      rw [c] at this
      exact absurd this (Int.not_lt.mpr (Int.natCast_nonneg n))
    rw [if_neg no]; rfl
  | negSucc n =>
    have yes : p.cycles < 0 := lt.mpr (by rw [c]; exact Int.negSucc_lt_zero n)
    rw [if_pos yes]
    have debt : (-p.cycles).toUInt64.toNat = n + 1 := by
      show (-p.cycles.toBitVec).toNat = n + 1
      rw [BitVec.toNat_neg]
      rw [← bits, c] at cond
      by_cases h : 2 * p.cycles.toBitVec.toNat < 2 ^ 64
      · rw [if_pos h] at cond; omega
      · rw [if_neg h] at cond
        rw [Nat.mod_eq_of_lt (by omega)]; omega
    have step : (if p.ds then (2 : UInt64) else 1).toNat = QuickLib.dot_step p.ds := by
      cases p.ds <;> rfl
    show (p.now.toNat + (QuickLib.dot_step p.ds * (n + 1)) % 18446744073709551616)
        % 18446744073709551616 = _
    rw [UInt64.toNat_add, UInt64.toNat_mul, step, debt]

/-! ## Near OAM -/

theorem near_oam_link (v : UInt16) :
    Ratboy.Quick.Block.near_oam v = QuickLib.near_oam v.toNat := by
  have e : (v - 0xFDFD).toNat = (v.toNat + 65536 - 65021) % 65536 := by
    have k : (0xFDFD : UInt16).toNat = 65021 := by decide
    have a : v.toNat + 65536 - 65021 = 2 ^ 16 - 65021 + v.toNat := by
      generalize v.toNat = x; omega
    rw [UInt16.toNat_sub, k, a]
  show decide (v - 0xFDFD < 0x105) = Nat.blt (((v.toNat + 65536) - 65021) % 65536) 261
  rw [blt_dec, ← e]
  exact decide_eq_decide.mpr UInt16.lt_iff_toNat_lt

/-! ## After a whole M-cycle -/

theorem resynced_link [LibPpu P] [Behind.QuickApu A] (q : Loop.Quick) (gb : Gb P A) :
    (Loop.resynced q gb).if_valid = false ∧
    (Loop.resynced q gb).lag
      = { synced := gb.counters.ticks, cart_at := gb.counters.ticks, apu_owed := 0 } ∧
    (Loop.resynced q gb).next_event = Behind.next_event gb
      { synced := gb.counters.ticks, cart_at := gb.counters.ticks, apu_owed := 0 } ∧
    (Loop.resynced q gb).boot = gb.boot_mapped ∧
    (Loop.resynced q gb).rom_lo = CartBoard.rom_offset (Ratboy.Cart.absCart gb.cart) 0 ∧
    (Loop.resynced q gb).rom_hi = CartBoard.rom_offset (Ratboy.Cart.absCart gb.cart) 16384 ∧
    (Loop.resynced q gb).wram_hi
      = GbConsole.wram_index 53248 gb.cgb_mode gb.svbk.toNat gb.wram.size :=
  ⟨rfl, rfl, rfl, rfl, Ratboy.Cart.rom_offset_abs _ _, Ratboy.Cart.rom_offset_abs _ _,
    wram_index_eq gb 0xD000⟩

end Ratboy.Quick.LinkLib
