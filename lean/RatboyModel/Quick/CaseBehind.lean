/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.Final
import RatboyModel.Quick.CaseCart
/-! # quick = cycle: the `behind_cycle` step

lib.rt `behind_cycle`: an M-cycle that quick runs with the reference's own `m_cycle_body`, after
catching everything up to its access, leaving its four T-cycles behind. -/

namespace Ratboy.Quick.CaseBehind

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Gb.Speed Ratboy.Quick.Behind Ratboy.Quick.Lib
open Ratboy.Quick.Loop Ratboy.Quick.Assembly Ratboy.Quick.CaseCart

variable {P A : Type} [LibPpu P] [QuickApu A]

/-! ## 1. `m_cycle_body` and the sound unit -/

/-- The console with another sound unit. -/
def Sa (a : A) (g : Gb P A) : Gb P A := { g with apu := a }

theorem take_Sa (a : A) (g : Gb P A) : take_ppu_irqs (Sa a g) = Sa a (take_ppu_irqs g) := by
  unfold take_ppu_irqs Sa; dsimp only; repeat' split
  all_goals rfl

theorem joypad_Sa (a : A) (g : Gb P A) : joypad_update (Sa a g) = Sa a (joypad_update g) := rfl

theorem stop_wake_Sa (a : A) (g : Gb P A) : stop_wake (Sa a g) = Sa a (stop_wake g) := by
  unfold stop_wake Sa; dsimp only; split <;> rfl

theorem poll_Sa (a : A) (g : Gb P A) : Ratboy.Gb.Hdma.poll (Sa a g) = Sa a (Ratboy.Gb.Hdma.poll g) := by
  unfold Ratboy.Gb.Hdma.poll Ratboy.Gb.Hdma.take_request Sa held; dsimp only; split <;> rfl

theorem halt_entry_Sa (a : A) (g : Gb P A) :
    Ratboy.Gb.Hdma.halt_entry (Sa a g) = Sa a (Ratboy.Gb.Hdma.halt_entry g) := rfl

theorem halt_exit_Sa (a : A) (g : Gb P A) :
    Ratboy.Gb.Hdma.halt_exit (Sa a g) = Sa a (Ratboy.Gb.Hdma.halt_exit g) := by
  unfold Ratboy.Gb.Hdma.halt_exit Ratboy.Gb.Hdma.hdma_period Sa; dsimp only; repeat' split
  all_goals rfl

theorem track_halt_Sa (a : A) (g : Gb P A) :
    Ratboy.Gb.Hdma.track_halt (Sa a g) = Sa a (Ratboy.Gb.Hdma.track_halt g) := by
  unfold Ratboy.Gb.Hdma.track_halt
  rw [poll_Sa]
  generalize Ratboy.Gb.Hdma.poll g = x
  dsimp only
  rw [show held (Sa a x) = held x from rfl, show (Sa a x).hdma = x.hdma from rfl, halt_entry_Sa, halt_exit_Sa]
  split
  · rfl
  · split <;> rfl

theorem prologue_Sa (a : A) (g : Gb P A) : prologue (Sa a g) = Sa a (prologue g) := by
  unfold prologue
  dsimp only
  rw [show ({ Sa a g with counters := { (Sa a g).counters with cycles := (Sa a g).counters.cycles + 1 } } : Gb P A)
      = Sa a { g with counters := { g.counters with cycles := g.counters.cycles + 1 } } from rfl,
    joypad_Sa, stop_wake_Sa, track_halt_Sa]

theorem step_Sa (a : A) (g : Gb P A) : Dma.step (Sa a g) = Sa a (Dma.step g) := by
  have adv : Dma.advance (Sa a g) = Sa a (Dma.advance g) := by
    unfold Dma.advance Sa; dsimp only; split <;> rfl
  have fin : ∀ x : Gb P A, Dma.finish_dma (Sa a x) = Sa a (Dma.finish_dma x) := by
    intro x; unfold Dma.finish_dma Sa; dsimp only; split <;> rfl
  have src : ∀ (x : Gb P A) i, Dma.source_byte (Sa a x) i = Dma.source_byte x i := fun _ _ => rfl
  unfold Dma.step
  rw [adv]
  generalize Dma.advance g = x
  dsimp only
  rw [show (Sa a x).dma = x.dma from rfl, src, fin]
  split
  · rfl
  · split <;> rfl

theorem begin_Sa (a : A) (g : Gb P A) : Dma.«begin» (Sa a g) = Sa a (Dma.«begin» g) := by
  have e : ∀ x : Gb P A, Dma.«begin» x =
      if (!x.dma.running || x.dma.halted_before) = true then
        { x with dma := { x.dma with halted_before := held x } }
      else Dma.step { x with dma := { x.dma with halted_before := held x } } := fun _ => rfl
  rw [e, e]
  show (if (!g.dma.running || g.dma.halted_before) = true then
      Sa a { g with dma := { g.dma with halted_before := held g } }
    else Dma.step (Sa a { g with dma := { g.dma with halted_before := held g } })) = _
  rw [step_Sa]
  split <;> rfl

theorem early_Sa (a : A) (g : Gb P A) : dmg_early_wake (Sa a g) = Sa a (dmg_early_wake g) := by
  unfold dmg_early_wake Sa; dsimp only; repeat' split
  all_goals rfl

theorem serves_Sa (a : A) (g : Gb P A) : serves (Sa a g) = serves g := rfl

/-- Not an I/O register ($FF00-$FF7F). -/
def NotIo (x : UInt16) : Prop := ¬ (x ≥ 0xFF00 ∧ x < 0xFF80)

theorem read_high_Sa (a : A) (g : Gb P A) (x : UInt16) (h : NotIo x) (hx : ¬ x < 0xFF00) :
    read_high (Sa a g) x = read_high g x := by
  have h80 : x ≥ 0xFF80 := by
    unfold NotIo at h
    simp only [ge_iff_le, UInt16.le_iff_toNat_le, UInt16.lt_iff_toNat_lt,
      show (0xFF00 : UInt16).toNat = 65280 from rfl, show (0xFF80 : UInt16).toNat = 65408 from rfl] at h hx ⊢
    omega
  unfold read_high
  by_cases c1 : (decide (x ≥ 0xFF80) && decide (x < 0xFFFF)) = true
  · rw [if_pos c1, if_pos c1]; rfl
  rw [if_neg c1, if_neg c1]
  by_cases c2 : (x == 0xFFFF) = true
  · rw [if_pos c2, if_pos c2]; rfl
  exfalso
  have ne : x ≠ 0xFFFF := fun e => c2 (beq_iff_eq.mpr e)
  have ne' : x.toNat ≠ 65535 := fun e => ne (UInt16.toNat_inj.mp e)
  apply c1
  have := x.toNat_lt
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  refine ⟨h80, ?_⟩
  rw [UInt16.lt_iff_toNat_lt, show (0xFFFF : UInt16).toNat = 65535 from rfl]
  omega

theorem read_other_Sa (a : A) (g : Gb P A) (x : UInt16) (h : NotIo x) :
    read_other (Sa a g) x = read_other g x := by
  unfold read_other
  by_cases c1 : x < 0x8000
  · rw [if_pos c1, if_pos c1]; rfl
  rw [if_neg c1, if_neg c1]
  by_cases c2 : x < 0xC000
  · rw [if_pos c2, if_pos c2]; rfl
  rw [if_neg c2, if_neg c2]
  by_cases c3 : x < 0xFE00
  · rw [if_pos c3, if_pos c3]; rfl
  rw [if_neg c3, if_neg c3]
  by_cases c4 : x < 0xFF00
  · rw [if_pos c4, if_pos c4]; rfl
  rw [if_neg c4, if_neg c4]
  exact read_high_Sa a g x h c4

theorem cpu_read_Sa (a : A) (g : Gb P A) (x : UInt16) (h : NotIo x) :
    cpu_read Ratboy.Gb.Hdma.hooks (Sa a g) x =
      (Sa a (cpu_read Ratboy.Gb.Hdma.hooks g x).1, (cpu_read Ratboy.Gb.Hdma.hooks g x).2) := by
  have cr : Dma.conflict_read (Sa a g) x =
      (Sa a (Dma.conflict_read g x).1, (Dma.conflict_read g x).2) := by
    unfold Dma.conflict_read Dma.set_oam_at Dma.cgb_conflict_wram Sa wram_index; dsimp only; repeat' split
    all_goals rfl
  have rp : read_plain (Sa a g) x = (Sa a (read_plain g x).1, (read_plain g x).2) := by
    unfold read_plain
    rw [show compat_hidden (Sa a g) x = compat_hidden g x from rfl]
    by_cases c1 : compat_hidden g x = true
    · rw [if_pos c1, if_pos c1]
    rw [if_neg c1, if_neg c1]
    by_cases c2 : ppu_owned x = true
    · rw [if_pos c2, if_pos c2]; rfl
    rw [if_neg c2, if_neg c2]
    by_cases c3 : (decide (x ≥ 0xFEA0) && decide (x < 0xFF00)) = true
    · rw [if_pos c3, if_pos c3]
      dsimp only
      rw [show (Sa a g).ppu = g.ppu from rfl]
      split
      · rfl
      · rw [show ({ Sa a g with ppu := (PpuPort.oam_read_blocked g.ppu).1 } : Gb P A)
            = Sa a { g with ppu := (PpuPort.oam_read_blocked g.ppu).1 } from rfl, read_other_Sa a _ x h]
    rw [if_neg c3, if_neg c3, read_other_Sa a g x h]
  unfold cpu_read
  rw [show (Sa a g).dma = g.dma from rfl, show (Sa a g).config = g.config from rfl]
  split
  · rfl
  split
  · exact cr
  · exact rp

/-- A write outside the I/O registers, whatever the OAM DMA does. -/
theorem cpu_write_Sa (a : A) (g : Gb P A) (x : UInt16) (v : UInt8) (out : Output) (h : NotIo x) :
    cpu_write Ratboy.Gb.Hdma.hooks (Sa a g) x v out =
      (Sa a (cpu_write Ratboy.Gb.Hdma.hooks g x v out).1, (cpu_write Ratboy.Gb.Hdma.hooks g x v out).2) := by
  have cw : Dma.conflict_write (Sa a g) x v = Sa a (Dma.conflict_write g x v) := by
    unfold Dma.conflict_write Dma.set_oam_at Dma.cgb_conflict_wram Sa wram_index; dsimp only; repeat' split
    all_goals rfl
  have wp : write_plain Ratboy.Gb.Hdma.hooks (Sa a g) x v out =
      (Sa a (write_plain Ratboy.Gb.Hdma.hooks g x v out).1, (write_plain Ratboy.Gb.Hdma.hooks g x v out).2) := by
    unfold write_plain
    by_cases c1 : x < 0x8000
    · rw [if_pos c1, if_pos c1]; rfl
    rw [if_neg c1, if_neg c1]
    by_cases c2 : x < 0xA000
    · rw [if_pos c2, if_pos c2]; rfl
    rw [if_neg c2, if_neg c2]
    by_cases c3 : x < 0xC000
    · rw [if_pos c3, if_pos c3]; rfl
    rw [if_neg c3, if_neg c3]
    by_cases c4 : x < 0xFE00
    · rw [if_pos c4, if_pos c4]; rfl
    rw [if_neg c4, if_neg c4]
    by_cases c5 : x < 0xFEA0
    · rw [if_pos c5, if_pos c5]; rfl
    rw [if_neg c5, if_neg c5]
    by_cases c6 : x < 0xFF00
    · rw [if_pos c6, if_pos c6]
      have : write_unusable (Sa a g) x v = Sa a (write_unusable g x v) := by
        unfold write_unusable Sa; dsimp only; repeat' split
        all_goals rfl
      rw [this]
    rw [if_neg c6, if_neg c6]
    by_cases c7 : (decide (x ≥ 0xFF80) && decide (x < 0xFFFF)) = true
    · rw [if_pos c7, if_pos c7]; rfl
    rw [if_neg c7, if_neg c7]
    by_cases c8 : (x == 0xFFFF) = true
    · rw [if_pos c8, if_pos c8]; rfl
    exfalso
    apply c7
    have ne : x ≠ 0xFFFF := fun e => c8 (beq_iff_eq.mpr e)
    have ne' : x.toNat ≠ 65535 := fun e => ne (UInt16.toNat_inj.mp e)
    have := x.toNat_lt
    unfold NotIo at h
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    simp only [ge_iff_le, UInt16.le_iff_toNat_le, UInt16.lt_iff_toNat_lt,
      show (0xFF00 : UInt16).toNat = 65280 from rfl, show (0xFF80 : UInt16).toNat = 65408 from rfl,
      show (0xFFFF : UInt16).toNat = 65535 from rfl] at h c6 ⊢
    omega
  unfold cpu_write
  rw [show (Sa a g).dma = g.dma from rfl, show (Sa a g).config = g.config from rfl]
  split
  · rfl
  split
  · show (Dma.conflict_write (Sa a g) x v, out) = (Sa a (Dma.conflict_write g x v), out)
    rw [cw]
  · exact wp

/-- The access reads or writes no I/O register. -/
def AccOk : Cpu.Access → Prop
  | .read x => NotIo x
  | .write x _ => NotIo x
  | .idle => True

theorem access_Sa (a : A) (g : Gb P A) (acc : Cpu.Access) (pre : Bool) (out : Output) (h : AccOk acc) :
    Clock.access (Sa a g) acc pre out =
      (Sa a (Clock.access g acc pre out).1, (Clock.access g acc pre out).2) := by
  unfold Clock.access
  cases acc with
  | read x =>
    dsimp only
    split
    · rfl
    · rw [cpu_read_Sa a g x h]
  | write x v =>
    dsimp only
    rw [cpu_write_Sa a g x v out h]
  | idle => rfl

theorem oam_bug_Sa (a : A) (g : Gb P A) (acc : Cpu.Access) : oam_bug (Sa a g) acc = Sa a (oam_bug g acc) := by
  have second : ∀ y : Gb P A,
      (match (Sa a y).cpu.idu_addr with
        | some x => if (decide (x ≥ 0xFE00) && decide (x ≤ 0xFEFF)) = true then
            { Sa a y with ppu := DmaPpu.oam_bug (Sa a y).ppu x 2 } else Sa a y
        | none => Sa a y) =
      Sa a (match y.cpu.idu_addr with
        | some x => if (decide (x ≥ 0xFE00) && decide (x ≤ 0xFEFF)) = true then
            { y with ppu := DmaPpu.oam_bug y.ppu x 2 } else y
        | none => y) := by
    intro y
    rw [show (Sa a y).cpu = y.cpu from rfl]
    cases y.cpu.idu_addr with
    | none => rfl
    | some x => dsimp only; split <;> rfl
  have full : oam_bug_access (Sa a g) acc = Sa a (oam_bug_access g acc) := by
    unfold oam_bug_access
    cases acc with
    | idle => exact second g
    | read x =>
      dsimp only
      by_cases c : (decide (x ≥ 0xFE00) && decide (x ≤ 0xFEFF)) = true
      · rw [if_pos c, if_pos c]; exact second { g with ppu := DmaPpu.oam_bug g.ppu x 0 }
      · rw [if_neg c, if_neg c]; exact second g
    | write x v =>
      dsimp only
      by_cases c : (decide (x ≥ 0xFE00) && decide (x ≤ 0xFEFF)) = true
      · rw [if_pos c, if_pos c]; exact second { g with ppu := DmaPpu.oam_bug g.ppu x 1 }
      · rw [if_neg c, if_neg c]; exact second g
  unfold oam_bug
  rw [show (Sa a g).dma = g.dma from rfl]
  split
  · rfl
  · exact full

theorem halt_check_Sa (a : A) (g : Gb P A) :
    Ratboy.Gb.Hdma.halt_check (Sa a g) = Sa a (Ratboy.Gb.Hdma.halt_check g) := by
  unfold Ratboy.Gb.Hdma.halt_check Ratboy.Gb.Hdma.enabled_in_period Ratboy.Gb.Hdma.hdma_period Sa
  dsimp only; repeat' split
  all_goals rfl

theorem cpu_irq_Sa (a : A) (g : Gb P A) : cpu_irq (Sa a g) = (Sa a (cpu_irq g).1, (cpu_irq g).2) := by
  have e : ∀ x : Gb P A, cpu_irq x =
      (fun (y : Gb P A) (lines : UInt8) => if halt_checking y.cpu = true then
          (Ratboy.Gb.Hdma.halt_check y, ({ pending := (Ratboy.Gb.Hdma.halt_check y).ie &&&
            (lines ||| (Ratboy.Gb.Hdma.halt_check y).ppu_irq_hold) &&& 0x1F } : Cpu.Irq))
        else (y, ({ pending := y.ie &&& lines &&& 0x1F } : Cpu.Irq)))
        { x with hdma := { x.hdma with no_irq := false } } (if x.hdma.no_irq = true then 0 else x.iflag) :=
    fun _ => rfl
  rw [e, e]
  dsimp only
  rw [show ({ Sa a g with hdma := { (Sa a g).hdma with no_irq := false } } : Gb P A)
      = Sa a { g with hdma := { g.hdma with no_irq := false } } from rfl,
    show (if (Sa a g).hdma.no_irq = true then 0 else (Sa a g).iflag)
      = (if g.hdma.no_irq = true then 0 else g.iflag) from rfl]
  generalize (if g.hdma.no_irq = true then (0 : UInt8) else g.iflag) = lines
  generalize ({ g with hdma := { g.hdma with no_irq := false } } : Gb P A) = y
  rw [halt_check_Sa, show halt_checking (Sa a g).cpu = halt_checking g.cpu from rfl]
  cases halt_checking g.cpu <;> rfl

theorem clock_cpu_Sa (a : A) (g : Gb P A) (d : UInt8) : clock_cpu (Sa a g) d = Sa a (clock_cpu g d) := by
  unfold clock_cpu
  rw [cpu_irq_Sa]
  rw [show (Sa a g).cpu = g.cpu from rfl]
  generalize cpu_irq g = r
  obtain ⟨x, irq⟩ := r
  dsimp only
  unfold halt_prefetched Sa
  dsimp only
  split <;> rfl

def ackSync (g : Gb P A) : Gb P A := take_ppu_irqs { g with ppu := PpuPort.sync_ahead g.ppu 2 }

def ackTail (m : UInt8) (w : Gb P A) : Gb P A :=
  let v := if w.ppu_irq_hold != 0 then { w with iflag := w.iflag ||| w.ppu_irq_hold, ppu_irq_hold := 0 } else w
  { v with iflag := v.iflag &&& ~~~m }

def cgbk (g : Gb P A) : UInt32 := if g.config.is_cgb then 1 else 0

theorem ack_irq_eq (g : Gb P A) (m : UInt8) :
    ack_irq g m = ackTail m (ackSync (ack_timer (ack_serial g (cgbk g)) (cgbk g))) := rfl

theorem ack_serial_Sa (a : A) (g : Gb P A) (k : UInt32) : ack_serial (Sa a g) k = Sa a (ack_serial g k) := by
  unfold ack_serial Sa; dsimp only; split <;> rfl

theorem ack_timer_Sa (a : A) (g : Gb P A) (k : UInt32) : ack_timer (Sa a g) k = Sa a (ack_timer g k) := by
  unfold ack_timer Sa; dsimp only; split <;> rfl

theorem ackSync_Sa (a : A) (g : Gb P A) : ackSync (Sa a g) = Sa a (ackSync g) := by
  show take_ppu_irqs (Sa a { g with ppu := PpuPort.sync_ahead g.ppu 2 }) = _
  rw [take_Sa]; rfl

theorem ackTail_Sa (a : A) (m : UInt8) (w : Gb P A) : ackTail m (Sa a w) = Sa a (ackTail m w) := by
  unfold ackTail Sa; dsimp only; split <;> rfl

theorem ack_Sa (a : A) (g : Gb P A) : acknowledge (Sa a g) = Sa a (acknowledge g) := by
  have irq : ∀ (y : Gb P A) m, ack_irq (Sa a y) m = Sa a (ack_irq y m) := by
    intro y m
    rw [ack_irq_eq, ack_irq_eq, show cgbk (Sa a y) = cgbk y from rfl, ack_serial_Sa, ack_timer_Sa,
      ackSync_Sa, ackTail_Sa]
  unfold acknowledge
  rw [show (Sa a g).cpu = g.cpu from rfl]
  generalize Cpu.ack g.cpu = r
  obtain ⟨m, c⟩ := r
  cases m with
  | none => rfl
  | some m => exact irq { g with cpu := c } m

/-- What `touches_apu = false` says, of the CPU and the speed switch. -/
structure Calm (g : Gb P A) : Prop where
  acc : AccOk g.cpu.next
  op : g.cpu.opcode ≠ 0x10
  ph : g.cpu.phase ≠ .stopped
  pause : g.switch_pause = 0

theorem calm_of_touches {g : Gb P A} (h : touches_apu g = false) : Calm g := by
  unfold touches_apu at h
  dsimp only at h
  simp only [Bool.or_eq_false_iff] at h
  obtain ⟨⟨⟨io, op⟩, ph⟩, sp⟩ := h
  have io' : ∀ x : UInt16, (decide (x ≥ 0xFF00) && decide (x < 0xFF80)) = false → NotIo x := by
    intro x e ⟨c1, c2⟩
    rw [decide_eq_true c1, decide_eq_true c2] at e
    cases e
  refine ⟨?_, ?_, ?_, ?_⟩
  · revert io
    cases g.cpu.next with
    | read x => exact io' x
    | write x v => exact io' x
    | idle => exact fun _ => True.intro
  · intro e; rw [e] at op; exact absurd op (by decide)
  · intro e; rw [e] at ph; exact absurd ph (by decide)
  · exact Decidable.byContradiction fun ne => by
      have : (g.switch_pause != 0) = true := bne_iff_ne.mpr ne
      rw [this] at sp; cases sp

/-! ## 2. Only STOP stops the CPU -/

section Stops
open Ratboy.Cpu (Cpu Irq)

/-- Not STOP mode. -/
local notation "NS " c => Cpu.phase c ≠ Ratboy.Cpu.Phase.stopped

theorem ns_set_rr (c : Cpu) (n : UInt8) (v : UInt16) : (Ratboy.Cpu.set_rr c n v).phase = c.phase := by
  unfold Ratboy.Cpu.set_rr; split <;> rfl
theorem ns_set_r (c : Cpu) (n v : UInt8) : (Ratboy.Cpu.set_r c n v).phase = c.phase := by
  unfold Ratboy.Cpu.set_r; split <;> rfl
theorem ns_arith (c : Cpu) (o v : UInt8) : (Ratboy.Cpu.arith c o v).phase = c.phase := by
  unfold Ratboy.Cpu.arith; split <;> rfl
theorem ns_shift (c : Cpu) (o v : UInt8) : (Ratboy.Cpu.shift c o v).1.phase = c.phase := rfl
theorem ns_step_value (c : Cpu) (v : UInt8) (d : Bool) : (Ratboy.Cpu.step_value c v d).1.phase = c.phase := by
  unfold Ratboy.Cpu.step_value; split <;> rfl
theorem ns_apply_cb (c : Cpu) (v : UInt8) : (Ratboy.Cpu.apply_cb c v).1.phase = c.phase := by
  unfold Ratboy.Cpu.apply_cb; dsimp only; split <;> rfl

local macro "ns" h:ident : tactic =>
  `(tactic| (repeat' (first | split | dsimp only))
    <;> (try simp only [Ratboy.Cpu.finish, Ratboy.Cpu.idle, Ratboy.Cpu.read, Ratboy.Cpu.write,
          Ratboy.Cpu.read_imm, Ratboy.Cpu.pop, Ratboy.Cpu.push, Ratboy.Cpu.lock, ns_set_r, ns_set_rr,
          ns_arith, ns_shift, ns_step_value, ns_apply_cb])
    <;> first | exact $h | (intro e; cases e; done) | skip)

theorem ns_cb (c : Cpu) (d : UInt8) (h : NS c) : NS (Ratboy.Cpu.exec_cb c d) := by
  unfold Ratboy.Cpu.exec_cb; ns h
theorem ns_load_rr (c : Cpu) (d : UInt8) (h : NS c) : NS (Ratboy.Cpu.load_rr c d) := by
  unfold Ratboy.Cpu.load_rr; ns h
theorem ns_add_hl (c : Cpu) (h : NS c) : NS (Ratboy.Cpu.add_hl c) := by
  unfold Ratboy.Cpu.add_hl Ratboy.Cpu.add_hl_alu; ns h
theorem ns_load_indirect (c : Cpu) (d : UInt8) (h : NS c) : NS (Ratboy.Cpu.load_indirect c d) := by
  unfold Ratboy.Cpu.load_indirect; ns h
theorem ns_inc_rr (c : Cpu) (h : NS c) : NS (Ratboy.Cpu.inc_rr c) := by
  unfold Ratboy.Cpu.inc_rr; ns h
theorem ns_inc_dec (c : Cpu) (d : UInt8) (b : Bool) (h : NS c) : NS (Ratboy.Cpu.inc_dec c d b) := by
  unfold Ratboy.Cpu.inc_dec; ns h
theorem ns_load_imm (c : Cpu) (d : UInt8) (h : NS c) : NS (Ratboy.Cpu.load_imm c d) := by
  unfold Ratboy.Cpu.load_imm; ns h
theorem ns_accumulator (c : Cpu) (h : NS c) : NS (Ratboy.Cpu.accumulator c) := by
  unfold Ratboy.Cpu.accumulator Ratboy.Cpu.daa; ns h
theorem ns_store_sp (c : Cpu) (d : UInt8) (h : NS c) : NS (Ratboy.Cpu.store_sp c d) := by
  unfold Ratboy.Cpu.store_sp; ns h
theorem ns_jr (c : Cpu) (d : UInt8) (h : NS c) : NS (Ratboy.Cpu.jr c d) := by
  unfold Ratboy.Cpu.jr; ns h

theorem ns_low (c : Cpu) (d : UInt8) (irq : Irq) (hop : c.opcode ≠ 0x10) (h : NS c) :
    NS (Ratboy.Cpu.exec_low c d irq) := by
  have hop' : c.opcode.toNat ≠ 0x10 := fun e => hop (UInt8.toNat_inj.mp e)
  unfold Ratboy.Cpu.exec_low
  dsimp only
  split
  · unfold Ratboy.Cpu.row0_low
    split
    · intro e; cases e
    · exact ns_store_sp c d h
    · rename_i e; exact absurd e hop'
    · exact ns_jr c d h
  · split
    · exact ns_load_rr c d h
    · exact ns_add_hl c h
  · exact ns_load_indirect c d h
  · exact ns_inc_rr c h
  · exact ns_inc_dec c d _ h
  · exact ns_inc_dec c d _ h
  · exact ns_load_imm c d h
  · exact ns_accumulator c h

theorem ns_ctl (c : Cpu) (d : UInt8) (h : NS c) : NS (Ratboy.Cpu.exec_ctl c d) := by
  have ret_cond : NS (Ratboy.Cpu.ret_cond c d) := by unfold Ratboy.Cpu.ret_cond; ns h
  have high_imm : ∀ b, NS (Ratboy.Cpu.high_imm c d b) := by
    intro b; unfold Ratboy.Cpu.high_imm; ns h
  have add_sp : NS (Ratboy.Cpu.add_sp c d) := by
    unfold Ratboy.Cpu.add_sp Ratboy.Cpu.sp_offset; ns h
  have load_hl_sp : NS (Ratboy.Cpu.load_hl_sp c d) := by
    unfold Ratboy.Cpu.load_hl_sp Ratboy.Cpu.sp_offset; ns h
  have ret : ∀ b, NS (Ratboy.Cpu.ret c d b) := by
    intro b; unfold Ratboy.Cpu.ret; ns h
  have pop_rr : NS (Ratboy.Cpu.pop_rr c d) := by unfold Ratboy.Cpu.pop_rr; ns h
  have high_c : ∀ b, NS (Ratboy.Cpu.high_c c d b) := by
    intro b; unfold Ratboy.Cpu.high_c; ns h
  have absolute : ∀ b, NS (Ratboy.Cpu.absolute c d b) := by
    intro b; unfold Ratboy.Cpu.absolute; ns h
  have jump : ∀ b, NS (Ratboy.Cpu.jump c d b) := by
    intro b; unfold Ratboy.Cpu.jump; ns h
  have lock : NS (Ratboy.Cpu.lock c) := by intro e; cases e
  have call : ∀ b, NS (Ratboy.Cpu.call c d b) := by
    intro b; unfold Ratboy.Cpu.call; ns h
  have push_rr : NS (Ratboy.Cpu.push_rr c) := by unfold Ratboy.Cpu.push_rr; ns h
  have alu_imm : NS (Ratboy.Cpu.alu_imm c d) := by unfold Ratboy.Cpu.alu_imm; ns h
  have rst : NS (Ratboy.Cpu.rst c) := by unfold Ratboy.Cpu.rst; ns h
  unfold Ratboy.Cpu.exec_ctl
  split
  · unfold Ratboy.Cpu.row0; split
    · exact high_imm _
    · exact high_imm _
    · exact add_sp
    · exact load_hl_sp
    · exact ret_cond
  · unfold Ratboy.Cpu.row1; split
    · exact ret _
    · exact ret _
    · intro e; cases e
    · split
      · exact h
      · intro e; cases e
    · exact pop_rr
  · unfold Ratboy.Cpu.row2; split
    · exact high_c _
    · exact high_c _
    · exact absolute _
    · exact absolute _
    · exact jump _
  · unfold Ratboy.Cpu.row3; split
    · exact jump _
    · exact ns_cb c d h
    · intro e; cases e
    · intro e; cases e
    · exact lock
  · unfold Ratboy.Cpu.call_cond; split
    · exact lock
    · exact call _
  · unfold Ratboy.Cpu.row5; split
    · exact push_rr
    · split
      · exact call _
      · exact lock
  · exact alu_imm
  · exact rst

theorem ns_int_begin (c : Cpu) : NS (Ratboy.Cpu.int_begin c) := by intro e; cases e

theorem ns_exec (again : Cpu → Cpu) (c : Cpu) (d : UInt8) (irq : Irq) (hop : c.opcode ≠ 0x10) (h : NS c)
    (hagain : ∀ x : Cpu, (NS x) → NS (again x)) : NS (Ratboy.Cpu.exec_with again c d irq) := by
  unfold Ratboy.Cpu.exec_with
  split
  · exact ns_low c d irq hop h
  · unfold Ratboy.Cpu.exec_load
    dsimp only
    split
    · unfold Ratboy.Cpu.halt Ratboy.Cpu.halt_hw
      split
      · ns h
      split
      · exact h
      split
      · intro e; cases e
      split
      · exact ns_int_begin _
      · exact hagain _ h
    · ns h
  · unfold Ratboy.Cpu.exec_arith; ns h
  · exact ns_ctl c d h

/-- A fetch starts an instruction at step 0, where nothing stops the CPU. -/
theorem ns_start (again : Cpu → Cpu) (c : Cpu) (d : UInt8) (irq : Irq) (h0 : c.step = 0) (h : NS c)
    (hagain : ∀ x : Cpu, (NS x) → NS (again x)) : NS (Ratboy.Cpu.exec_with again c d irq) := by
  by_cases hop : c.opcode = 0x10
  · unfold Ratboy.Cpu.exec_with Ratboy.Cpu.exec_low Ratboy.Cpu.row0_low Ratboy.Cpu.stop
    rw [hop]
    show NS (if (c.step == 0) = true then Ratboy.Cpu.idle c else _)
    rw [if_pos (by rw [h0]; rfl)]
    exact h
  · exact ns_exec again c d irq hop h hagain

theorem ns_fetch (again : Cpu → Cpu) (c : Cpu) (d : UInt8) (irq : Irq)
    (hagain : ∀ x : Cpu, (NS x) → NS (again x)) : NS (Ratboy.Cpu.fetch_with again c d irq) := by
  unfold Ratboy.Cpu.fetch_with
  split
  · exact ns_int_begin _
  · exact ns_start again _ d irq rfl (by intro e; cases e) hagain

/-- **Only opcode $10 stops the CPU.** -/
theorem clock_ns (c : Cpu) (d : UInt8) (irq : Irq) (hop : c.opcode ≠ 0x10) (h : NS c) :
    NS (Ratboy.Cpu.clock c d irq) := by
  have inner : ∀ x : Cpu, (NS x) → NS (Ratboy.Cpu.fetch_inner x d irq) :=
    fun x _ => ns_fetch _ x d irq (fun _ hx => hx)
  unfold Ratboy.Cpu.clock
  split
  · exact ns_fetch _ c d irq inner
  · exact ns_exec _ c d irq hop h inner
  · unfold Ratboy.Cpu.int_step Ratboy.Cpu.acknowledge; ns h
  · unfold Ratboy.Cpu.halted_done; ns h
  · exact h
  · exact h

end Stops

end Ratboy.Quick.CaseBehind
