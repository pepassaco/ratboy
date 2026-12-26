/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Load.Common
import RatboyModel.Quick.LoadState
import RatboyModel.Spec.GbLoad
/-! **The console's check of a loaded state is exactly its invariant**: crates/gb/specs/GbLoad.antt
`console_ok` (what `gb::reach::console_ok` computes, by its contract) on the specification's state of
a console holds exactly when the console has `Reach.Sane`, `ReachRun.RunInv`, `Reach.Start` if it is
powered, and at most 2^58 ticks. -/

namespace Ratboy.Load
open RatboyModel.Spec Ratboy.Gb Ratboy.Machine
open Ratboy.Cpu (absPhase absAccess HaltOk StepOk FetchOk)
open Ratboy.Machine.Reach

/-! ### Booleans -/

private theorem imp_b (a b : Bool) : (!a || b) = true ↔ (a = true → b = true) := by
  cases a <;> cases b <;> decide

private theorem not_b (a : Bool) : (!a) = true ↔ a = false := by
  cases a <;> decide

/-! ### Numbers -/

private theorem beq8 (x k : UInt8) : Nat.beq x.toNat k.toNat = true ↔ x = k := by
  rw [Nat.beq_eq]; exact UInt8.toNat_inj

private theorem beq16 (x k : UInt16) : Nat.beq x.toNat k.toNat = true ↔ x = k := by
  rw [Nat.beq_eq]; exact UInt16.toNat_inj

private theorem beq32 (x k : UInt32) : Nat.beq x.toNat k.toNat = true ↔ x = k := by
  rw [Nat.beq_eq]; exact UInt32.toNat_inj

/-! ### The CPU's enumerations -/

private theorem ph_fetch_iff (p : Cpu.Phase) : GbLoad.ph_fetch (absPhase p) = true ↔ p = .fetch := by
  cases p <;> constructor <;> intro h <;> first | rfl | cases h

private theorem ph_exec_iff (p : Cpu.Phase) : GbLoad.ph_exec (absPhase p) = true ↔ p = .exec := by
  cases p <;> constructor <;> intro h <;> first | rfl | cases h

private theorem ph_int_iff (p : Cpu.Phase) :
    GbLoad.ph_interrupt (absPhase p) = true ↔ p = .interrupt := by
  cases p <;> constructor <;> intro h <;> first | rfl | cases h

private theorem ph_halted_iff (p : Cpu.Phase) :
    GbLoad.ph_halted (absPhase p) = true ↔ p = .halted := by
  cases p <;> constructor <;> intro h <;> first | rfl | cases h

private theorem ph_stopped_iff (p : Cpu.Phase) :
    GbLoad.ph_stopped (absPhase p) = true ↔ p = .stopped := by
  cases p <;> constructor <;> intro h <;> first | rfl | cases h

private theorem acc_idle_iff (a : Cpu.Access) :
    GbLoad.acc_idle (absAccess a) = true ↔ a = .idle := by
  cases a <;> constructor <;> intro h <;> first | rfl | cases h

private theorem acc_nowrite_iff (a : Cpu.Access) :
    (!GbLoad.acc_write (absAccess a)) = true ↔ ∀ x v, a ≠ .write x v := by
  cases a with
  | read x => exact ⟨fun _ _ _ h => (nomatch h), fun _ => rfl⟩
  | write x v => exact ⟨fun h => (nomatch h), fun h => absurd rfl (h x v)⟩
  | idle => exact ⟨fun _ _ _ h => (nomatch h), fun _ => rfl⟩

private theorem acc_reads_iff (a : Cpu.Access) (x : UInt16) :
    GbLoad.acc_reads (absAccess a) x.toNat = true ↔ a = .read x := by
  cases a with
  | read y =>
    show Nat.beq y.toNat x.toNat = true ↔ _
    rw [beq16]
    exact ⟨fun h => by rw [h], fun h => by cases h; rfl⟩
  | write y v => exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | idle => exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩

private theorem opt_none_iff {α : Type} (f : α → Nat) (o : Option α) :
    GbLoad.opt_none (o.map f) = true ↔ o = none := by
  cases o <;> constructor <;> intro h <;> first | rfl | cases h

private theorem opt_is_iff (o : Option UInt16) (x : UInt16) :
    GbLoad.opt_is (o.map UInt16.toNat) x.toNat = true ↔ o = some x := by
  cases o with
  | none => exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | some y =>
    show Nat.beq y.toNat x.toNat = true ↔ _
    rw [beq16]
    exact ⟨fun h => by rw [h], fun h => by cases h; rfl⟩

private theorem src_rom_iff (s : DmaSrc) : GbLoad.src_rom (Dma.absSrc s) = true ↔ s = .Rom := by
  cases s <;> constructor <;> intro h <;> first | rfl | cases h

private theorem req_none_iff (r : Request) :
    GbLoad.req_none (Hdma.absReq r) = true ↔ r = .None := by
  cases r <;> constructor <;> intro h <;> first | rfl | cases h

/-! ### The CPU's facts -/

private theorem halt_ok_iff (c : Cpu.Cpu) : GbLoad.halt_ok (Cpu.abs c) = true ↔ HaltOk c := by
  show (!GbLoad.ph_halted (absPhase c.phase) ||
    (GbLoad.acc_idle (absAccess c.next) && GbLoad.opt_none (c.idu_addr.map UInt16.toNat))) = true ↔ _
  rw [imp_b, Bool.and_eq_true, ph_halted_iff, acc_idle_iff, opt_none_iff]
  exact Iff.rfl

private theorem step_ok_iff (c : Cpu.Cpu) : GbLoad.step_ok (Cpu.abs c) = true ↔ StepOk c := by
  show ((!GbLoad.ph_interrupt (absPhase c.phase) ||
      (Nat.ble 1 c.step.toNat && Nat.ble c.step.toNat 4)) &&
    (!(GbLoad.ph_exec (absPhase c.phase) && Nat.beq c.opcode.toNat (0x76 : UInt8).toNat) ||
      !GbLoad.acc_write (absAccess c.next)) &&
    (!(GbLoad.ph_stopped (absPhase c.phase) ||
        (GbLoad.ph_exec (absPhase c.phase) && Nat.beq c.opcode.toNat (0x10 : UInt8).toNat)) ||
      !GbLoad.acc_write (absAccess c.next))) = true ↔ _
  rw [Bool.and_eq_true, Bool.and_eq_true, imp_b, imp_b, imp_b, Bool.and_eq_true,
    Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true, ph_int_iff, ph_exec_iff, ph_stopped_iff,
    beq8, beq8, acc_nowrite_iff, Nat.ble_eq, Nat.ble_eq]
  constructor
  · intro h
    exact { int := h.1.1, wr := fun a b => h.1.2 ⟨a, b⟩, st := h.2 }
  · intro h
    exact ⟨⟨h.int, fun k => h.wr k.1 k.2⟩, h.st⟩

private theorem fetch_ok_iff (c : Cpu.Cpu) : GbLoad.fetch_ok (Cpu.abs c) = true ↔ FetchOk c := by
  show (!GbLoad.ph_fetch (absPhase c.phase) ||
    ((GbLoad.acc_reads (absAccess c.next) c.pc.toNat && Nat.beq c.step.toNat (0 : UInt8).toNat) &&
      (GbLoad.opt_is (c.idu_addr.map UInt16.toNat) c.pc.toNat ||
        (GbLoad.opt_none (c.idu_addr.map UInt16.toNat) &&
          Nat.beq c.pc.toNat (0 : UInt16).toNat)))) = true ↔ _
  rw [imp_b, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true,
    ph_fetch_iff, acc_reads_iff, beq8, opt_is_iff, opt_none_iff, beq16]
  constructor
  · intro h p
    have k := h p
    refine ⟨k.1.1, k.1.2, ?_⟩
    cases k.2 with
    | inl a => exact .inl a
    | inr a => exact .inr ⟨rfl, a.1, a.2⟩
  · intro h p
    have k := h p
    refine ⟨⟨k.1, k.2.1⟩, ?_⟩
    cases k.2.2 with
    | inl a => exact .inl a
    | inr a => exact .inr ⟨a.2.1, a.2.2⟩

private theorem fin_iff (c : Cpu.Cpu) : GbLoad.fin (Cpu.abs c) = true ↔ Reach.Fin c := by
  show (!GbLoad.ph_fetch (absPhase c.phase) ||
    GbLoad.opt_is (c.idu_addr.map UInt16.toNat) c.pc.toNat) = true ↔ _
  rw [imp_b, ph_fetch_iff, opt_is_iff]
  exact Iff.rfl

/-! ### The console -/

section
variable (g : Gb Ppu.Unit Ratboy.Apu.Apu)

private theorem inv_ok_iff : GbLoad.inv_ok (Machine.Link.Real.absGS g) = true ↔ Reach.Inv g := by
  show (GbLoad.halt_ok (Cpu.abs g.cpu) && GbLoad.opt_none (g.cpu.irq_ack.map UInt8.toNat) &&
    (!GbLoad.src_rom (Dma.absSrc g.dma.src) || Nat.blt g.dma.reg.toNat 128) &&
    GbLoad.step_ok (Cpu.abs g.cpu) && GbLoad.fetch_ok (Cpu.abs g.cpu)) = true ↔ _
  have r : Nat.blt g.dma.reg.toNat 128 = true ↔ g.dma.reg < 0x80 := by
    rw [Nat.blt_eq, UInt8.lt_iff_toNat_lt]; exact Iff.rfl
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, imp_b,
    halt_ok_iff, step_ok_iff, fetch_ok_iff, opt_none_iff, src_rom_iff, r]
  constructor
  · intro h
    exact { halted := h.1.1.1.1, ack := h.1.1.1.2, rom := h.1.1.2, step := h.1.2, fetch := h.2 }
  · intro h
    exact ⟨⟨⟨⟨h.halted, h.ack⟩, h.rom⟩, h.step⟩, h.fetch⟩

private theorem held_eq : GbLoad.held_now (Machine.Link.Real.absGS g) = held g := by
  show (GbLoad.ph_halted (absPhase g.cpu.phase) ||
    (GbLoad.ph_stopped (absPhase g.cpu.phase) &&
      (!Nat.beq g.switch_pause.toNat 0 || g.stop_mode))) = held g
  have p : (!Nat.beq g.switch_pause.toNat 0) = decide (g.switch_pause > 0) := by
    cases e : Nat.beq g.switch_pause.toNat 0
    · have n : g.switch_pause.toNat ≠ 0 := Nat.ne_of_beq_eq_false e
      have l : g.switch_pause > 0 := by
        show (0 : UInt32) < g.switch_pause
        rw [UInt32.lt_iff_toNat_lt]
        exact Nat.pos_of_ne_zero n
      rw [decide_eq_true l]; rfl
    · have n : g.switch_pause.toNat = 0 := Nat.eq_of_beq_eq_true e
      have l : ¬ g.switch_pause > 0 := by
        intro l
        have l' : (0 : UInt32) < g.switch_pause := l
        rw [UInt32.lt_iff_toNat_lt, n] at l'
        exact Nat.lt_irrefl 0 l'
      rw [decide_eq_false l]; rfl
  rw [p]
  unfold held
  cases g.cpu.phase <;> rfl

private theorem sane_ok_iff : GbLoad.sane_ok (Machine.Link.Real.absGS g) = true ↔ Reach.Sane g := by
  have flag : (match g.ppu.ppu.cpu_halted with
      | true => GbLoad.held_now (Machine.Link.Real.absGS g)
      | false => !GbLoad.held_now (Machine.Link.Real.absGS g)) = true ↔ FlagOk g := by
    rw [held_eq]
    show _ ↔ g.ppu.ppu.cpu_halted = held g
    cases g.ppu.ppu.cpu_halted <;> cases held g <;> decide
  have idle : (g.dma.running || !g.ppu.ppu.oam_dma) = true ↔
      (g.dma.running = false → g.ppu.ppu.oam_dma = false) := by
    cases g.dma.running <;> cases g.ppu.ppu.oam_dma <;> decide
  have pend : ((!(g.dma.running && !g.ppu.ppu.oam_dma) ||
        !Nat.beq g.dma.start_pos.toNat (0 : UInt8).toNat) || Nat.ble 254 g.dma.pos.toNat) = true ↔
      (g.dma.running = true → g.ppu.ppu.oam_dma = false →
        g.dma.start_pos ≠ 0 ∨ g.dma.pos ≥ 0xFE) := by
    have a : (!Nat.beq g.dma.start_pos.toNat (0 : UInt8).toNat) = true ↔ g.dma.start_pos ≠ 0 := by
      rw [not_b]
      constructor
      · intro h e
        rw [(beq8 _ _).mpr e] at h
        cases h
      · intro h
        cases e : Nat.beq g.dma.start_pos.toNat (0 : UInt8).toNat
        · rfl
        · exact absurd ((beq8 _ _).mp e) h
    have b : Nat.ble 254 g.dma.pos.toNat = true ↔ g.dma.pos ≥ 0xFE := by
      show _ ↔ (0xFE : UInt8) ≤ g.dma.pos
      rw [Nat.ble_eq, UInt8.le_iff_toNat_le]; exact Iff.rfl
    rw [Bool.or_eq_true, Bool.or_eq_true, a, b]
    cases g.dma.running <;> cases g.ppu.ppu.oam_dma
    · exact ⟨fun _ h => (nomatch h), fun _ => .inl (.inl rfl)⟩
    · exact ⟨fun _ h => (nomatch h), fun _ => .inl (.inl rfl)⟩
    · constructor
      · intro h _ _
        cases h with
        | inl h =>
          cases h with
          | inl h => cases h
          | inr h => exact .inl h
        | inr h => exact .inr h
      · intro h
        cases h rfl rfl with
        | inl h => exact .inl (.inr h)
        | inr h => exact .inr h
    · exact ⟨fun _ _ h => (nomatch h), fun _ => .inl (.inl rfl)⟩
  have ser : (!g.serial.active ||
        (Nat.blt 0 g.serial.left.toNat && Nat.ble g.serial.left.toNat 4096)) = true ↔
      SerialBound g.serial := by
    rw [imp_b, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]
    exact Iff.rfl
  have clk : Nat.ble g.ppu.ppu.cc.toNat (2 * g.counters.ticks.toNat + 300000) = true ↔
      ClockOk g := by
    rw [Nat.ble_eq]; exact Iff.rfl
  show (GbLoad.inv_ok (Machine.Link.Real.absGS g) &&
    (match g.ppu.ppu.cpu_halted with
      | true => GbLoad.held_now (Machine.Link.Real.absGS g)
      | false => !GbLoad.held_now (Machine.Link.Real.absGS g)) &&
    (g.dma.running || !g.ppu.ppu.oam_dma) &&
    ((!(g.dma.running && !g.ppu.ppu.oam_dma) ||
        !Nat.beq g.dma.start_pos.toNat (0 : UInt8).toNat) || Nat.ble 254 g.dma.pos.toNat) &&
    (!g.serial.active ||
      (Nat.blt 0 g.serial.left.toNat && Nat.ble g.serial.left.toNat 4096)) &&
    Nat.ble g.ppu.ppu.cc.toNat (2 * g.counters.ticks.toNat + 300000)) = true ↔ _
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    inv_ok_iff, flag, idle, pend, ser, clk]
  constructor
  · intro h
    exact { inv := h.1.1.1.1.1, flag := h.1.1.1.1.2, idle := h.1.1.1.2, pending := h.1.1.2,
            serial := h.1.2, clock := h.2 }
  · intro h
    exact ⟨⟨⟨⟨⟨h.inv, h.flag⟩, h.idle⟩, h.pending⟩, h.serial⟩, h.clock⟩

end

private theorem hdma_fresh_iff (h : Ratboy.Gb.Hdma) :
    GbLoad.hdma_fresh (Hdma.absHdma h) = true ↔ h = { src := h.src, dst := h.dst } := by
  have back : ∀ (k : Ratboy.Gb.Hdma) (s d : UInt16), k = { src := s, dst := d } →
      GbLoad.hdma_fresh (Hdma.absHdma k) = true := by
    intro k s d e; subst e; rfl
  refine ⟨?_, back h _ _⟩
  obtain ⟨src, dst, ff55, request, copying, bytes_left, after_len, tail, resume, fetched,
    was_halted, halt_state, halt_snapshot, short, no_irq, halt_opcode, prefetched, off_active⟩ := h
  show (Nat.beq ff55.toNat (0xFF : UInt8).toNat && GbLoad.req_none (Hdma.absReq request) &&
    !copying && Nat.beq bytes_left.toNat (0 : UInt16).toNat &&
    Nat.beq after_len.toNat (0 : UInt16).toNat && !tail && !resume &&
    Nat.beq fetched.toNat (0 : UInt8).toNat && !was_halted &&
    Nat.beq halt_state.toNat (0 : UInt8).toNat && Nat.beq halt_snapshot.toNat (0 : UInt8).toNat &&
    !short && !no_irq && Nat.beq halt_opcode.toNat (0 : UInt8).toNat && !prefetched &&
    !off_active) = true → _
  intro k
  simp only [Bool.and_eq_true] at k
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, k9⟩, k10⟩, k11⟩, k12⟩, k13⟩,
    k14⟩, k15⟩, k16⟩ := k
  rw [beq8] at k1 k8 k10 k11 k14
  rw [beq16] at k4 k5
  rw [req_none_iff] at k2
  rw [not_b] at k3 k6 k7 k9 k12 k13 k15 k16
  subst k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 k14 k15 k16
  rfl

section
variable (g : Gb Ppu.Unit Ratboy.Apu.Apu)

private theorem young_iff : GbLoad.young (Machine.Link.Real.absGS g) = true ↔ ReachRun.Young g := by
  show (GbLoad.ph_fetch (absPhase g.cpu.phase) &&
    GbLoad.opt_none (g.cpu.irq_ack.map UInt8.toNat) &&
    Nat.beq g.stall.toNat 0 && GbLoad.hdma_fresh (Hdma.absHdma g.hdma) && !g.stop_mode &&
    !g.ppu.ppu.hdma_request) = true ↔ _
  have s : Nat.beq g.stall.toNat 0 = true ↔ g.stall = 0 := by
    rw [Nat.beq_eq]
    constructor
    · intro h; exact UInt32.toNat_inj.mp h
    · intro h; rw [h]; rfl
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    ph_fetch_iff, opt_none_iff, s, hdma_fresh_iff, not_b, not_b]
  constructor
  · intro h
    exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  · intro h
    exact ⟨⟨⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2.1⟩, h.2.2.2.2.1⟩, h.2.2.2.2.2⟩

private theorem run_ok_iff :
    GbLoad.run_ok (Machine.Link.Real.absGS g) = true ↔ ReachRun.RunInv g := by
  have stp : (((!GbLoad.ph_stopped (absPhase g.cpu.phase) || Nat.blt 0 g.switch_pause.toNat) ||
      g.stop_mode) || !(g.cgb_mode && g.speed_armed)) = true ↔ ReachRun.StopOk g := by
    have p : Nat.blt 0 g.switch_pause.toNat = true ↔ 0 < g.switch_pause := by
      rw [Nat.blt_eq, UInt32.lt_iff_toNat_lt]; exact Iff.rfl
    have q : (!(g.cgb_mode && g.speed_armed)) = true ↔
        ¬(g.cgb_mode = true ∧ g.speed_armed = true) := by
      cases g.cgb_mode <;> cases g.speed_armed <;> decide
    unfold ReachRun.StopOk
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, p, q, not_b, ← ph_stopped_iff]
    cases GbLoad.ph_stopped (absPhase g.cpu.phase)
    · exact ⟨fun _ h => (nomatch h), fun _ => .inl (.inl (.inl rfl))⟩
    · constructor
      · intro h _
        cases h with
        | inl h =>
          cases h with
          | inl h =>
            cases h with
            | inl h => cases h
            | inr h => exact .inl h
          | inr h => exact .inr (.inl h)
        | inr h => exact .inr (.inr h)
      · intro h
        cases h rfl with
        | inl h => exact .inl (.inl (.inr h))
        | inr h =>
          cases h with
          | inl h => exact .inl (.inr h)
          | inr h => exact .inr h
  have ex : (GbLoad.ph_exec (absPhase g.cpu.phase) &&
      Nat.beq g.cpu.opcode.toNat (0x10 : UInt8).toNat) = true ↔
      g.cpu.phase = .exec ∧ g.cpu.opcode = 0x10 := by
    rw [Bool.and_eq_true, ph_exec_iff, beq8]
  have cpy : (!g.hdma.copying || !(GbLoad.ph_exec (absPhase g.cpu.phase) &&
      Nat.beq g.cpu.opcode.toNat (0x10 : UInt8).toNat)) = true ↔ ReachRun.CopyOk g := by
    unfold ReachRun.CopyOk
    rw [← ex, imp_b, not_b]
    cases (GbLoad.ph_exec (absPhase g.cpu.phase) &&
        Nat.beq g.cpu.opcode.toNat (0x10 : UInt8).toNat)
    · exact ⟨fun _ _ h => (nomatch h), fun _ _ => rfl⟩
    · exact ⟨fun h c _ => (nomatch h c), fun h c => absurd rfl (h c)⟩
  have yng : (!Nat.blt g.ppu.ppu.cc.toNat 2 || GbLoad.young (Machine.Link.Real.absGS g)) = true ↔
      (g.ppu.ppu.cc.toNat < 2 → ReachRun.Young g) := by
    rw [imp_b, Nat.blt_eq, young_iff]
  have hst : (!(GbLoad.ph_exec (absPhase g.cpu.phase) &&
        Nat.beq g.cpu.opcode.toNat (0x10 : UInt8).toNat) ||
      (PpuLoad.ly_near (Ratboy.Ppu.PortLink.absCore g.ppu.ppu.toCore) 0 &&
        Nat.ble 2 g.ppu.ppu.cc.toNat)) = true ↔ ReachRun.StopG g := by
    unfold ReachRun.StopG
    rw [imp_b, ex, Bool.and_eq_true, ly_near_iff, Nat.ble_eq]
  show ((((!GbLoad.ph_stopped (absPhase g.cpu.phase) || Nat.blt 0 g.switch_pause.toNat) ||
      g.stop_mode) || !(g.cgb_mode && g.speed_armed)) &&
    (!g.hdma.copying || !(GbLoad.ph_exec (absPhase g.cpu.phase) &&
      Nat.beq g.cpu.opcode.toNat (0x10 : UInt8).toNat)) &&
    (!Nat.blt g.ppu.ppu.cc.toNat 2 || GbLoad.young (Machine.Link.Real.absGS g)) &&
    (!(GbLoad.ph_exec (absPhase g.cpu.phase) &&
        Nat.beq g.cpu.opcode.toNat (0x10 : UInt8).toNat) ||
      (PpuLoad.ly_near (Ratboy.Ppu.PortLink.absCore g.ppu.ppu.toCore) 0 &&
        Nat.ble 2 g.ppu.ppu.cc.toNat))) = true ↔ _
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, stp, cpy, yng, hst]
  constructor
  · intro h
    exact { stp := h.1.1.1, cpy := h.1.1.2, yng := h.1.2, hst := h.2 }
  · intro h
    exact ⟨⟨⟨h.stp, h.cpy⟩, h.yng⟩, h.hst⟩

private theorem start_ok_iff :
    GbLoad.start_ok (Machine.Link.Real.absGS g) = true ↔ Reach.Start g := by
  show (GbLoad.fin (Cpu.abs g.cpu) ||
    (Nat.beq g.stall.toNat 0 && Nat.beq g.hdma.src.toNat (0 : UInt16).toNat &&
      Nat.beq g.hdma.dst.toNat (0 : UInt16).toNat && GbLoad.hdma_fresh (Hdma.absHdma g.hdma) &&
      !g.stop_mode && GbLoad.ph_fetch (absPhase g.cpu.phase) && !g.ppu.ppu.hdma_request)) = true ↔
    Reach.Fin g.cpu ∨ (g.stall = 0 ∧ g.hdma = {} ∧ g.stop_mode = false ∧ g.cpu.phase = .fetch ∧
      g.ppu.ppu.hdma_request = false)
  have s : Nat.beq g.stall.toNat 0 = true ↔ g.stall = 0 := by
    rw [Nat.beq_eq]
    constructor
    · intro h; exact UInt32.toNat_inj.mp h
    · intro h; rw [h]; rfl
  have fresh : (g.hdma.src = 0 ∧ g.hdma.dst = 0 ∧ g.hdma = { src := g.hdma.src, dst := g.hdma.dst })
      ↔ g.hdma = {} := by
    constructor
    · intro h
      have e := h.2.2
      rw [h.1, h.2.1] at e
      exact e
    · intro h
      rw [h]
      exact ⟨rfl, rfl, rfl⟩
  rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true, Bool.and_eq_true, fin_iff, s, beq16, beq16, hdma_fresh_iff, not_b, not_b,
    ph_fetch_iff, ← fresh]
  constructor
  · intro h
    cases h with
    | inl h => exact .inl h
    | inr h =>
      exact .inr ⟨h.1.1.1.1.1.1, ⟨h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2⟩, h.1.1.2, h.1.2, h.2⟩
  · intro h
    cases h with
    | inl h => exact .inl h
    | inr h =>
      exact .inr ⟨⟨⟨⟨⟨⟨h.1, h.2.1.1⟩, h.2.1.2.1⟩, h.2.1.2.2⟩, h.2.2.1⟩, h.2.2.2.1⟩, h.2.2.2.2⟩

end

theorem console_ok_iff (g : Gb Ppu.Unit Ratboy.Apu.Apu) :
    GbLoad.console_ok (Machine.Link.Real.absGS g) = true ↔
      Reach.Sane g ∧ ReachRun.RunInv g ∧ (g.powered = true → Reach.Start g) ∧
        g.counters.ticks.toNat ≤ 2 ^ 58 := by
  show (GbLoad.sane_ok (Machine.Link.Real.absGS g) && GbLoad.run_ok (Machine.Link.Real.absGS g) &&
    (!g.powered || GbLoad.start_ok (Machine.Link.Real.absGS g)) &&
    Nat.ble g.counters.ticks.toNat 288230376151711744) = true ↔ _
  have t : Nat.ble g.counters.ticks.toNat 288230376151711744 = true ↔
      g.counters.ticks.toNat ≤ 2 ^ 58 := by
    rw [Nat.ble_eq, show (2 : Nat) ^ 58 = 288230376151711744 from rfl]
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, imp_b, sane_ok_iff, run_ok_iff,
    start_ok_iff, t]
  constructor
  · intro h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  · intro h
    exact ⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2⟩

end Ratboy.Load

#print axioms Ratboy.Load.console_ok_iff
