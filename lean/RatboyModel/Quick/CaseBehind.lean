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

theorem notio_hi {x : UInt16} (h : NotIo x) (hx : ¬ x < 0xFF00) : x ≥ 0xFF80 := by
  rw [ge_iff_le, UInt16.le_iff_toNat_le]
  show 65408 ≤ x.toNat
  have a : ¬ x.toNat < 65280 := fun e => hx (UInt16.lt_iff_toNat_lt.mpr e)
  refine Nat.le_of_not_lt (fun c => h ⟨?_, UInt16.lt_iff_toNat_lt.mpr c⟩)
  rw [ge_iff_le, UInt16.le_iff_toNat_le]
  show 65280 ≤ x.toNat
  omega

theorem read_high_Sa (a : A) (g : Gb P A) (x : UInt16) (h : NotIo x) (hx : ¬ x < 0xFF00) :
    read_high (Sa a g) x = read_high g x := by
  have h80 : x ≥ 0xFF80 := notio_hi h hx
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
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    refine ⟨notio_hi h c6, ?_⟩
    rw [UInt16.lt_iff_toNat_lt, show (0xFFFF : UInt16).toNat = 65535 from rfl]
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
  hal : g.cpu.phase ≠ .halted

theorem calm_of_touches {g : Gb P A} (h : touches_apu g = false) : Calm g := by
  unfold touches_apu at h
  dsimp only at h
  simp only [Bool.or_eq_false_iff] at h
  obtain ⟨⟨⟨⟨io, op⟩, hl⟩, ph⟩, sp⟩ := h
  have io' : ∀ x : UInt16, (decide (x ≥ 0xFF00) && decide (x < 0xFF80)) = false → NotIo x := by
    intro x e ⟨c1, c2⟩
    rw [decide_eq_true c1, decide_eq_true c2] at e
    cases e
  refine { acc := ?_, op := ?_, ph := ?_, pause := ?_, hal := ?_ }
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
  · intro e; rw [e] at hl; exact absurd hl (by decide)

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

/-! ## 3. The body commutes with replacing the sound unit -/

/-- The CPU and the speed-switch pause are the same. -/
def CS (g g' : Gb P A) : Prop := g'.cpu = g.cpu ∧ g'.switch_pause = g.switch_pause

theorem CS.trans {x y z : Gb P A} (a : CS x y) (b : CS y z) : CS x z :=
  ⟨b.1.trans a.1, b.2.trans a.2⟩

theorem cs_take (g : Gb P A) : CS g (take_ppu_irqs g) := by
  unfold take_ppu_irqs; dsimp only; repeat' split
  all_goals exact ⟨rfl, rfl⟩

theorem cs_ack_irq (g : Gb P A) (m : UInt8) : CS g (ack_irq g m) := by
  rw [ack_irq_eq]
  have s : CS g (ack_serial g (cgbk g)) := by
    unfold ack_serial; dsimp only; split <;> exact ⟨rfl, rfl⟩
  have t : ∀ x : Gb P A, CS x (ack_timer x (cgbk g)) := by
    intro x; unfold ack_timer; dsimp only; split <;> exact ⟨rfl, rfl⟩
  have y : ∀ x : Gb P A, CS x (ackSync x) :=
    fun x => (show CS x { x with ppu := PpuPort.sync_ahead x.ppu 2 } from ⟨rfl, rfl⟩).trans (cs_take _)
  have z : ∀ x : Gb P A, CS x (ackTail m x) := by
    intro x; unfold ackTail; dsimp only; split <;> exact ⟨rfl, rfl⟩
  exact ((s.trans (t _)).trans (y _)).trans (z _)

theorem cs_halt_check (g : Gb P A) : CS g (Ratboy.Gb.Hdma.halt_check g) := by
  unfold Ratboy.Gb.Hdma.halt_check Ratboy.Gb.Hdma.enabled_in_period Ratboy.Gb.Hdma.hdma_period
  dsimp only; repeat' split
  all_goals exact ⟨rfl, rfl⟩

theorem cs_cpu_irq (g : Gb P A) : CS g (cpu_irq g).1 := by
  unfold cpu_irq
  dsimp only
  split
  · exact (show CS g { g with hdma := { g.hdma with no_irq := false } } from ⟨rfl, rfl⟩).trans (cs_halt_check _)
  · exact ⟨rfl, rfl⟩

theorem complete_Sa (a : A) (g : Gb P A) (d : UInt8) (hop : g.cpu.opcode ≠ 0x10)
    (hph : g.cpu.phase ≠ .stopped) (hsp : g.switch_pause = 0) :
    complete_cpu (Sa a g) d = Sa a (complete_cpu g d) := by
  unfold complete_cpu
  rw [clock_cpu_Sa, ack_Sa]
  have k : (clock_cpu g d).cpu.phase ≠ .stopped ∧ (clock_cpu g d).switch_pause = 0 := by
    have c := cs_cpu_irq g
    unfold clock_cpu
    generalize cpu_irq g = r at c ⊢
    obtain ⟨x, irq⟩ := r
    dsimp only at c ⊢
    have n : (Cpu.clock x.cpu d irq).phase ≠ .stopped := by
      rw [c.1]; exact clock_ns _ d irq hop hph
    unfold halt_prefetched
    dsimp only
    split
    · exact ⟨n, c.2.trans hsp⟩
    · exact ⟨n, c.2.trans hsp⟩
  generalize clock_cpu g d = y at k ⊢
  have k' : (acknowledge y).cpu.phase ≠ .stopped ∧ (acknowledge y).switch_pause = 0 := by
    unfold acknowledge
    have e : (Cpu.ack y.cpu).2.phase = y.cpu.phase := rfl
    generalize Cpu.ack y.cpu = r at e ⊢
    obtain ⟨m, c⟩ := r
    dsimp only at e ⊢
    cases m with
    | none => exact ⟨by show c.phase ≠ _; rw [e]; exact k.1, k.2⟩
    | some m =>
      have h := cs_ack_irq ({ y with cpu := c }) m
      exact ⟨by rw [h.1]; show c.phase ≠ _; rw [e]; exact k.1, h.2.trans k.2⟩
  generalize acknowledge y = z at k' ⊢
  obtain ⟨n, sp⟩ := k'
  have np : (!(z.cpu.phase == .stopped)) = true := by
    have : (z.cpu.phase == Cpu.Phase.stopped) = false := by
      revert n; cases z.cpu.phase <;> intro n <;> first | rfl | exact absurd rfl n
    rw [this]; rfl
  have run : ∀ x : Gb P A, x.switch_pause = 0 → after_running x = { x with switch_pause := 0 } := by
    intro x h
    unfold after_running
    rw [h, if_neg (by simp)]
  unfold after_clock
  rw [show (Sa a z).cpu = z.cpu from rfl, if_pos np, if_pos np, run z sp, run (Sa a z) sp]
  rfl

theorem cs_dma_begin (g : Gb P A) : CS g (Dma.«begin» g) := by
  unfold Dma.«begin» Dma.step Dma.advance Dma.finish_dma
  dsimp only; repeat' split
  all_goals exact ⟨rfl, rfl⟩

theorem cs_read (g : Gb P A) (x : UInt16) : CS g (cpu_read Ratboy.Gb.Hdma.hooks g x).1 := by
  have cr : CS g (Dma.conflict_read g x).1 := by
    unfold Dma.conflict_read Dma.set_oam_at; dsimp only; repeat' split
    all_goals exact ⟨rfl, rfl⟩
  have rp : CS g (read_plain g x).1 := by
    unfold read_plain; dsimp only; repeat' split
    all_goals exact ⟨rfl, rfl⟩
  unfold cpu_read
  split
  · exact ⟨rfl, rfl⟩
  split
  · exact cr
  · exact rp

theorem cs_write (g : Gb P A) (x : UInt16) (v : UInt8) (out : Output) (h : NotIo x) :
    CS g (cpu_write Ratboy.Gb.Hdma.hooks g x v out).1 := by
  have cw : CS g (Dma.conflict_write g x v) := by
    unfold Dma.conflict_write Dma.set_oam_at; dsimp only; repeat' split
    all_goals exact ⟨rfl, rfl⟩
  have wp : CS g (write_plain Ratboy.Gb.Hdma.hooks g x v out).1 := by
    unfold write_plain
    by_cases c1 : x < 0x8000
    · rw [if_pos c1]; exact ⟨rfl, rfl⟩
    rw [if_neg c1]
    by_cases c2 : x < 0xA000
    · rw [if_pos c2]; exact ⟨rfl, rfl⟩
    rw [if_neg c2]
    by_cases c3 : x < 0xC000
    · rw [if_pos c3]; exact ⟨rfl, rfl⟩
    rw [if_neg c3]
    by_cases c4 : x < 0xFE00
    · rw [if_pos c4]; exact ⟨rfl, rfl⟩
    rw [if_neg c4]
    by_cases c5 : x < 0xFEA0
    · rw [if_pos c5]; exact ⟨rfl, rfl⟩
    rw [if_neg c5]
    by_cases c6 : x < 0xFF00
    · rw [if_pos c6]
      unfold write_unusable; dsimp only; repeat' split
      all_goals exact ⟨rfl, rfl⟩
    rw [if_neg c6]
    by_cases c7 : (decide (x ≥ 0xFF80) && decide (x < 0xFFFF)) = true
    · rw [if_pos c7]; exact ⟨rfl, rfl⟩
    rw [if_neg c7]
    by_cases c8 : (x == 0xFFFF) = true
    · rw [if_pos c8]; exact ⟨rfl, rfl⟩
    exfalso
    apply c7
    have ne : x ≠ 0xFFFF := fun e => c8 (beq_iff_eq.mpr e)
    have ne' : x.toNat ≠ 65535 := fun e => ne (UInt16.toNat_inj.mp e)
    have := x.toNat_lt
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    refine ⟨notio_hi h c6, ?_⟩
    rw [UInt16.lt_iff_toNat_lt, show (0xFFFF : UInt16).toNat = 65535 from rfl]
    omega
  unfold cpu_write
  split
  · exact ⟨rfl, rfl⟩
  split
  · exact cw
  · exact wp

theorem cs_access (g : Gb P A) (acc : Cpu.Access) (pre : Bool) (out : Output) (h : AccOk acc) :
    CS g (Clock.access g acc pre out).1 := by
  unfold Clock.access
  cases acc with
  | read x =>
    dsimp only
    split
    · exact ⟨rfl, rfl⟩
    · exact cs_read g x
  | write x v => exact cs_write g x v out h
  | idle => exact ⟨rfl, rfl⟩

theorem cs_oam_bug (g : Gb P A) (acc : Cpu.Access) : CS g (oam_bug g acc) := by
  unfold oam_bug oam_bug_access
  cases acc <;> dsimp only <;> repeat' split
  all_goals exact ⟨rfl, rfl⟩

theorem cpu_access_Sa (a : A) (g : Gb P A) (out : Output) (h : Calm g) :
    cpu_access (Sa a g) out = (Sa a (cpu_access g out).1, (cpu_access g out).2) := by
  have cf : count_fetch (Sa a g) = Sa a (count_fetch g) := by
    unfold count_fetch Sa; dsimp only; split <;> rfl
  have cfs : CS g (count_fetch g) := by
    unfold count_fetch; split <;> exact ⟨rfl, rfl⟩
  have cs1 : CS g (Dma.«begin» (count_fetch g)) := cfs.trans (cs_dma_begin _)
  unfold cpu_access
  dsimp only
  rw [show Cpu.pins (Sa a g).cpu = Cpu.pins g.cpu from rfl, cf, begin_Sa]
  generalize Dma.«begin» (count_fetch g) = x at cs1 ⊢
  rw [show (Sa a x).hdma = x.hdma from rfl, show (Sa a x).cpu = x.cpu from rfl]
  generalize (x.hdma.prefetched && Cpu.at_fetch x.cpu) = pre
  have tp : (if pre = true then take_prefetch (Sa a x) else Sa a x) =
      Sa a (if pre = true then take_prefetch x else x) := by
    cases pre <;> rfl
  have cs2 : CS g (if pre = true then take_prefetch x else x) := by
    cases pre
    · exact cs1
    · exact cs1.trans ⟨rfl, rfl⟩
  rw [tp]
  generalize (if pre = true then take_prefetch x else x) = y at cs2 ⊢
  have acc : AccOk (Cpu.pins g.cpu) := h.acc
  rw [access_Sa a y _ pre out acc]
  have cs3 := cs2.trans (cs_access y (Cpu.pins g.cpu) pre out acc)
  generalize Clock.access y (Cpu.pins g.cpu) pre out = r at cs3 ⊢
  obtain ⟨z, d, o⟩ := r
  dsimp only at cs3 ⊢
  have ob : (if ((Sa a z).config.model == .Dmg) = true then oam_bug (Sa a z) (Cpu.pins g.cpu) else Sa a z) =
      Sa a (if (z.config.model == .Dmg) = true then oam_bug z (Cpu.pins g.cpu) else z) := by
    rw [show (Sa a z).config = z.config from rfl, oam_bug_Sa]
    split <;> rfl
  have cs4 : CS g (if (z.config.model == .Dmg) = true then oam_bug z (Cpu.pins g.cpu) else z) := by
    split
    · exact cs3.trans (cs_oam_bug _ _)
    · exact cs3
  rw [ob]
  generalize (if (z.config.model == .Dmg) = true then oam_bug z (Cpu.pins g.cpu) else z) = w at cs4 ⊢
  rw [complete_Sa a w d (by rw [cs4.1]; exact h.op) (by rw [cs4.1]; exact h.ph) (cs4.2.trans h.pause)]

theorem early_shape (g : Gb P A) : ∃ (n : UInt32) (c : Cpu.Cpu),
    dmg_early_wake g = { g with halt_cycles := n, cpu := c } ∧
      (c = g.cpu ∨ (g.config.is_cgb = false ∧ g.cpu.phase = .halted ∧ ∃ irq, c = Cpu.clock g.cpu 0xFF irq)) := by
  unfold dmg_early_wake
  split
  · exact ⟨0, g.cpu, rfl, Or.inl rfl⟩
  rename_i hh
  have hph : g.cpu.phase = .halted := by
    revert hh; cases g.cpu.phase <;> intro hh <;> first | rfl | exact absurd rfl hh
  dsimp only
  generalize (if (g.halt_cycles == 0xFFFFFFFF) = true then g.halt_cycles else g.halt_cycles + 1) = n
  split
  · exact ⟨n, g.cpu, rfl, Or.inl rfl⟩
  rename_i c
  have cgb : g.config.is_cgb = false := by
    cases e : g.config.is_cgb
    · rfl
    · exact absurd (by rw [e]; rfl) c
  split
  · exact ⟨n, _, rfl, Or.inr ⟨cgb, hph, _, rfl⟩⟩
  · exact ⟨n, g.cpu, rfl, Or.inl rfl⟩

/-- The early wake changes nothing of a calm console: a calm CPU is not halted (`touches_apu`
counts a halted CPU), so `dmg_early_wake` only resets `halt_cycles`. -/
theorem early_calm (g : Gb P A) (h : Calm g) : Calm (dmg_early_wake g) := by
  obtain ⟨n, c, e, k⟩ := early_shape g
  rw [e]
  rcases k with k | ⟨_, hph, _, _⟩
  · subst k
    exact { acc := h.acc, op := h.op, ph := h.ph, pause := h.pause, hal := h.hal }
  · exact absurd hph h.hal

theorem prologue_calm (g : Gb P A) (h : Calm g) : Calm (prologue g) := by
  have key : (prologue g).cpu = { g.cpu with joypad_held := g.joypad.lines_now != 0x0F } ∧
      (prologue g).switch_pause = g.switch_pause ∧ (prologue g).config = g.config := by
    have th : ∀ x : Gb P A, (Ratboy.Gb.Hdma.track_halt x).cpu = x.cpu ∧
        (Ratboy.Gb.Hdma.track_halt x).switch_pause = x.switch_pause ∧
        (Ratboy.Gb.Hdma.track_halt x).config = x.config := by
      intro x
      unfold Ratboy.Gb.Hdma.track_halt Ratboy.Gb.Hdma.poll Ratboy.Gb.Hdma.take_request
        Ratboy.Gb.Hdma.halt_entry Ratboy.Gb.Hdma.halt_exit Ratboy.Gb.Hdma.hdma_period
      dsimp only; repeat' split
      all_goals exact ⟨rfl, rfl, rfl⟩
    have sw : ∀ x : Gb P A, x.cpu.phase ≠ .stopped → (stop_wake x).cpu = x.cpu ∧
        (stop_wake x).switch_pause = x.switch_pause ∧ (stop_wake x).config = x.config := by
      intro x n
      unfold stop_wake
      split
      · refine ⟨?_, rfl, rfl⟩
        show Cpu.leave_stop x.cpu = x.cpu
        unfold Cpu.leave_stop
        rw [if_neg]
        intro e; apply n; revert e; cases x.cpu.phase <;> intro e <;> first | rfl | cases e
      · exact ⟨rfl, rfl, rfl⟩
    unfold prologue
    dsimp only
    obtain ⟨a1, a2, a3⟩ := th (stop_wake (joypad_update
      { g with counters := { g.counters with cycles := g.counters.cycles + 1 } }))
    obtain ⟨b1, b2, b3⟩ := sw (joypad_update
      { g with counters := { g.counters with cycles := g.counters.cycles + 1 } }) h.ph
    exact ⟨a1.trans b1, a2.trans b2, a3.trans b3⟩
  obtain ⟨k1, k2, k3⟩ := key
  refine { acc := ?_, op := ?_, ph := ?_, pause := k2.trans h.pause, hal := ?_ }
  · rw [k1]; exact h.acc
  · rw [k1]; exact h.op
  · rw [k1]; exact h.ph
  · rw [k1]; exact h.hal

/-- **The M-cycle body does not see the sound unit** when `touches_apu` is false: it computes the
same console with whatever sound unit it was given, and the same output and `ran`. -/
theorem body_Sa (a : A) (g : Gb P A) (out : Output) (ht : touches_apu g = false) :
    m_cycle_body (Sa a g) out = (Sa a (m_cycle_body g out).1, (m_cycle_body g out).2) := by
  have c := prologue_calm g (calm_of_touches ht)
  unfold m_cycle_body
  rw [prologue_Sa]
  generalize prologue g = x at c
  dsimp only
  rw [show (Sa a x).hdma = x.hdma from rfl, show (Sa a x).stall = x.stall from rfl]
  by_cases h1 : x.hdma.copying = true
  · rw [if_pos h1, if_pos h1]
  rw [if_neg h1, if_neg h1]
  by_cases h2 : x.stall > 0
  · rw [if_pos h2, if_pos h2, begin_Sa]; rfl
  rw [if_neg h2, if_neg h2]
  rw [early_Sa, serves_Sa]
  have c' := early_calm x c
  generalize dmg_early_wake x = y at c' ⊢
  by_cases h3 : serves y = true
  · rw [if_pos h3, if_pos h3]
  rw [if_neg h3, if_neg h3, cpu_access_Sa a y out c']

end Ratboy.Quick.CaseBehind
