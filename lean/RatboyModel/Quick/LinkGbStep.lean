/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.LinkLemmas
import RatboyModel.Spec.QuickGbStep
import RatboyModel.Quick.LinkStep
import RatboyModel.Quick.LinkBlockRun
import RatboyModel.Apu.Invariant
import RatboyModel.Ppu.QuickAssembly
import RatboyModel.Ppu.LinkLcd
/-! The loop's jumps (`Quick/Lib.lean` `skip_halt`, `skip_stall`, `halted_cycle`, `leave_halt`) and
`block::run` (`Quick/CaseBlock.lean` `blk`) are the specification
`crates/quick/specs/QuickGbStep.antt` over the whole console's record, which lib.rt and block.rt
are proved equal to, for the real display and sound units (`Machine.Link.Real.absGS`). -/

namespace Ratboy.Quick.LinkGbStep

open Ratboy.Gb Ratboy.Machine.Link Ratboy.Quick.Lib Ratboy.Quick.LinkLib
open Ratboy.Machine.Link.Real (toPpu portS coreS absGS)
open Ratboy.Quick.LinkStep (U absQA set_halted_link ticked_abs)
open Ratboy.Cpu (absPhase absAccess)
open Ratboy.Gb.Hdma (absHdma)
open RatboyModel.Spec

/-- lib.rt `Stop`, as `specs.qabs.qstop` sees it. -/
def absStop (s : Lib.Stop) : QuickStep.QStop :=
  { ticks := s.ticks.toNat, cycles := s.cycles.toNat, on_frame := s.on_frame,
    on_serial := s.on_serial, pc := s.pc.toNat, opcode := s.opcode.toNat }

/-- What the model's `Option` is in the specification: whether it ran, and the console after. -/
def absTaken (gb : U) (r : Option U) : QuickMachine.Taken PpuState.PpuState ApuState.ApuCore :=
  { ok := r.isSome, gb := absGS (r.getD gb) }

theorem jump_length_link (gb : U) («until» : UInt64) (stop : Lib.Stop) :
    QuickGbStep.jump_length (absGS gb) «until».toNat (absStop stop) = cycles_to gb «until» stop :=
  (cycles_to_link gb «until» stop).symm

theorem ne_zero8 (x : UInt8) : (x != 0) = !(Nat.beq x.toNat 0) := by
  show (!(x == (0 : UInt8))) = _
  rw [← Ratboy.nbeq8]; rfl

theorem pending_ne (gb : U) :
    (gb.ie &&& gb.iflag &&& 0x1F != 0)
      = !(Nat.beq (QuickLibStep.pending gb.ie.toNat gb.iflag.toNat) 0) := by
  rw [← pending_link]; exact ne_zero8 _

/-! ## `skip_halt` -/

theorem skip_halt_g_link (gb : U) («until» : UInt64) (stop : Lib.Stop) :
    QuickGbStep.skip_halt_g (absGS gb) «until».toNat (absStop stop)
      = absTaken gb (Lib.skip_halt gb «until» stop) := by
  have p := pending_ne gb
  unfold QuickGbStep.skip_halt_g Lib.skip_halt
  dsimp only
  rw [jump_length_link]
  show (match (!gb.hdma.was_halted || !gb.dma.halted_before
      || !(Nat.beq (QuickLibStep.pending gb.ie.toNat gb.iflag.toNat) 0)) with
    | true => _
    | false => _) = _
  rw [← p]
  cases (!gb.hdma.was_halted || !gb.dma.halted_before || gb.ie &&& gb.iflag &&& 0x1F != 0)
  · simp only [Bool.false_eq_true, if_false]
    generalize cycles_to gb «until» stop = n
    cases n with
    | zero => rfl
    | succ n =>
      rw [if_neg (Nat.succ_ne_zero n)]
      have c := cycles_add gb.counters.cycles (n + 1)
      have t := m_ticks_mul gb (n + 1)
      have h := sat_add_link gb.halt_cycles (n + 1)
      show _ = ({ ok := true, gb := { absGS gb with
          counters := { (absGS gb).counters with
            cycles := (gb.counters.cycles + (n + 1).toUInt64).toNat,
            ticks := (gb.counters.ticks + (n + 1).toUInt64 * m_ticks gb).toNat },
          halt_cycles := (sat_add gb.halt_cycles
            (if n + 1 > 0xFFFFFFFF then 0xFFFFFFFF else (n + 1).toUInt32)).toNat } } :
        QuickMachine.Taken PpuState.PpuState ApuState.ApuCore)
      rw [c, t, h]
      rfl
  · rfl

/-! ## `skip_stall` -/

theorem skip_stall_g_link (gb : U) («until» : UInt64) (stop : Lib.Stop) :
    QuickGbStep.skip_stall_g (absGS gb) «until».toNat (absStop stop)
      = absTaken gb (Lib.skip_stall gb «until» stop) := by
  have ph : Step.is_halted (absPhase gb.cpu.phase) = (gb.cpu.phase == .halted) :=
    (Ratboy.Cpu.halted_link _).symm
  have cond_eq : (Step.is_halted (absGS gb).cpu.phase || (absGS gb).hdma.was_halted
        || (absGS gb).dma.halted_before)
      = (gb.cpu.phase == .halted || gb.hdma.was_halted || gb.dma.halted_before) := by
    show (Step.is_halted (absPhase gb.cpu.phase) || gb.hdma.was_halted || gb.dma.halted_before) = _
    rw [ph]
  have mn : QuickLibStep.stall_n (cycles_to gb «until» stop) gb.stall.toNat
      = (if cycles_to gb «until» stop > gb.stall.toNat then gb.stall.toNat
          else cycles_to gb «until» stop) := by
    dsimp only [QuickLibStep.stall_n]
    rw [blt_dec]
    by_cases c : cycles_to gb «until» stop > gb.stall.toNat
    · rw [if_pos c, decide_eq_true c]
    · rw [if_neg c, decide_eq_false c]
  unfold QuickGbStep.skip_stall_g Lib.skip_stall
  dsimp only
  rw [jump_length_link, cond_eq]
  show (match (gb.cpu.phase == .halted || gb.hdma.was_halted || gb.dma.halted_before) with
    | true => _
    | false => QuickGbStep.stall_jumped (absGS gb)
        (QuickLibStep.stall_n (cycles_to gb «until» stop) gb.stall.toNat)) = _
  rw [mn]
  cases (gb.cpu.phase == .halted || gb.hdma.was_halted || gb.dma.halted_before)
  · simp only [Bool.false_eq_true, if_false]
    have le : (if cycles_to gb «until» stop > gb.stall.toNat then gb.stall.toNat
        else cycles_to gb «until» stop) ≤ gb.stall.toNat := by split <;> omega
    revert le
    generalize (if cycles_to gb «until» stop > gb.stall.toNat then gb.stall.toNat
      else cycles_to gb «until» stop) = n
    intro le
    cases n with
    | zero => rfl
    | succ n =>
      rw [if_neg (Nat.succ_ne_zero n)]
      have c := cycles_add gb.counters.cycles (n + 1)
      have t := m_ticks_mul gb (n + 1)
      have s : (gb.stall - (n + 1).toUInt32).toNat = gb.stall.toNat - (n + 1) := by
        have lt := gb.stall.toNat_lt
        have e : (n + 1).toUInt32.toNat = n + 1 := by
          have e' : (n + 1).toUInt32.toNat = (n + 1) % 2 ^ 32 := by exact UInt32.toNat_ofNat'
          rw [e', Nat.mod_eq_of_lt (by omega)]
        have l : (n + 1).toUInt32 ≤ gb.stall := by
          rw [UInt32.le_iff_toNat_le, e]; exact le
        rw [UInt32.toNat_sub_of_le _ _ l, e]
      show _ = ({ ok := true, gb := { absGS gb with
          counters := { (absGS gb).counters with
            cycles := (gb.counters.cycles + (n + 1).toUInt64).toNat,
            ticks := (gb.counters.ticks + (n + 1).toUInt64 * m_ticks gb).toNat },
          stall := (gb.stall - (n + 1).toUInt32).toNat } } :
        QuickMachine.Taken PpuState.PpuState ApuState.ApuCore)
      rw [c, t, s]
      rfl
  · rfl

/-! ## `leave_halt` -/

theorem leave_halt_g_link (gb : U) :
    QuickGbStep.leave_halt_g (absGS gb) = absTaken gb (Lib.leave_halt gb) := by
  have h : held gb = GbClock.held_g (absGS gb) := held_link gb
  have en : PpuPort.ppu_hdma_enabled (absGS gb).ppu.core = DmaPpu.hdma_enabled gb.ppu :=
    (Ratboy.Ppu.PortLink.hdma_enabled_abs gb.ppu.ppu).symm
  have l := leave_halt_link gb
  unfold QuickGbStep.leave_halt_g
  dsimp only
  rw [← h, en]
  show QuickGbStep.left_halt (absGS gb) (QuickLibStep.leave_halt (absPhase gb.cpu.phase)
      gb.cpu.step.toNat (held gb) (absHdma gb.hdma) (DmaPpu.hdma_enabled gb.ppu)
      gb.halt_cycles.toNat (Ratboy.Gb.Dma.absDma gb.dma)) = _
  rw [l]
  have shape : ∀ g, Lib.leave_halt gb = some g →
      g = { gb with hdma := g.hdma, halt_cycles := g.halt_cycles, dma := g.dma } := by
    intro g e
    unfold Lib.leave_halt at e
    split at e
    · cases e
    split at e
    · cases e
    dsimp only at e
    rw [Option.some.injEq] at e
    subst e
    cases gb.hdma.was_halted <;> rfl
  cases e : Lib.leave_halt gb with
  | none => rfl
  | some g =>
    show _ = ({ ok := true, gb := absGS g } :
      QuickMachine.Taken PpuState.PpuState ApuState.ApuCore)
    conv => rhs; rw [shape g e]
    rfl

/-! ## `halted_cycle`

Away from HALT's check M-cycle: the check reads the PPU, and `halted_cycle` runs with the CPU
halted, where it is not due. -/

theorem complete_quiet {P A : Type} (port : GbMachine.GbPpuPort P) (core : GbMachine.GbPpuCore P)
    (g : GbMachine.GbCore P A) (d : Nat) (h : QuickMachine.due_now g = false) :
    QuickMachine.complete port core g d = QuickMachine.clocked g d := by
  unfold QuickMachine.complete
  dsimp only
  rw [h]
  rfl

theorem halted_cycle_g_link (gb : U)
    (c : QuickLibStep.halt_check_due (absPhase gb.cpu.phase) gb.cpu.opcode.toNat gb.cpu.step.toNat
      = false) :
    QuickGbStep.halted_cycle_g portS coreS (absGS gb) = absTaken gb (Lib.halted_cycle gb) := by
  have r := refused_link gb
  unfold QuickGbStep.halted_cycle_g Lib.halted_cycle
  show (match QuickLibStep.halted_refused gb.hdma.no_irq gb.config.is_cgb
      (QuickLibStep.pending gb.ie.toNat gb.iflag.toNat) (absAccess gb.cpu.next) with
    | true => _
    | false => QuickGbStep.halted_done portS coreS (absGS gb)) = _
  rw [← r]
  dsimp only
  cases (gb.hdma.no_irq || (!gb.config.is_cgb && gb.ie &&& gb.iflag &&& 0x1F != 0)
    || gb.cpu.next != .idle)
  case true => rfl
  simp only [Bool.false_eq_true, if_false]
  -- the console after the M-cycle's notes
  let g1 : U := { gb with
    counters := { gb.counters with cycles := gb.counters.cycles + 1 }
    hdma := { (if !gb.hdma.was_halted then { gb.hdma with halt_state := gb.hdma.halt_snapshot }
      else gb.hdma) with was_halted := true }
    halt_cycles := sat_add gb.halt_cycles 1
    dma := { gb.dma with halted_before := true } }
  have noted : QuickGbStep.halt_noted (absGS gb) = absGS g1 := by
    have cy : QuickLibStep.skipped_cycles gb.counters.cycles.toNat 1
        = (gb.counters.cycles + 1).toNat := (cycles_add gb.counters.cycles 1).symm
    have hd : QuickLibStep.halted_hdma (absHdma gb.hdma) = absHdma g1.hdma := by
      show _ = absHdma { (if !gb.hdma.was_halted then
          { gb.hdma with halt_state := gb.hdma.halt_snapshot } else gb.hdma)
          with was_halted := true }
      cases w : gb.hdma.was_halted
      · have w' : (absHdma gb.hdma).was_halted = false := w
        unfold QuickLibStep.halted_hdma
        dsimp only
        rw [w']
        rfl
      · have w' : (absHdma gb.hdma).was_halted = true := w
        unfold QuickLibStep.halted_hdma
        dsimp only
        rw [w']
        rfl
    have hc : QuickLibStep.sat32 gb.halt_cycles.toNat 1 = (sat_add gb.halt_cycles 1).toNat :=
      (sat_add_link gb.halt_cycles 1).symm
    show ({ absGS gb with
        counters := { (absGS gb).counters with
          cycles := QuickLibStep.skipped_cycles gb.counters.cycles.toNat 1 }
        hdma := QuickLibStep.halted_hdma (absHdma gb.hdma)
        halt_cycles := QuickLibStep.sat32 gb.halt_cycles.toNat 1
        dma := { (absGS gb).dma with halted_before := true } } : Real.GS) = _
    rw [cy, hd, hc]
    rfl
  have e1 : (if !gb.hdma.was_halted then
        { gb with
          counters := { gb.counters with cycles := gb.counters.cycles + 1 }
          hdma := { gb.hdma with halt_state := gb.hdma.halt_snapshot } }
        else { gb with counters := { gb.counters with cycles := gb.counters.cycles + 1 } })
      = { gb with
          counters := { gb.counters with cycles := gb.counters.cycles + 1 }
          hdma := if !gb.hdma.was_halted then
            { gb.hdma with halt_state := gb.hdma.halt_snapshot } else gb.hdma } := by
    cases gb.hdma.was_halted <;> rfl
  have due : (g1.cpu.phase == .exec && g1.cpu.opcode == 0x76 && g1.cpu.step == 1) = false :=
    (halt_check_due_link gb.cpu).trans c
  let g2 : U := { g1 with
    cpu := Ratboy.Cpu.clock g1.cpu 0xFF { pending := g1.ie &&& g1.iflag &&& 0x1F } }
  have done : Lib.complete g1 0xFF = g2 := complete_nocheck g1 0xFF due
  have clocked : QuickMachine.clocked (absGS g1) 255 = absGS g2 := by
    have e := Ratboy.Cpu.clock_eq g1.cpu 0xFF { pending := g1.ie &&& g1.iflag &&& 0x1F }
    rw [pending_link] at e
    show ({ absGS g1 with cpu := Step.clock (Ratboy.Cpu.abs g1.cpu) 255 (QuickLibStep.pending g1.ie.toNat g1.iflag.toNat) } : Real.GS)
      = { absGS g1 with cpu := Ratboy.Cpu.abs g2.cpu }
    exact congrArg (fun x => ({ absGS g1 with cpu := x } : Real.GS)) e.symm
  have spec : QuickGbStep.halted_done portS coreS (absGS gb)
      = { ok := true, gb := QuickMachine.ticked (QuickGbStep.ppu_told portS (absGS g2)) } := by
    have d : QuickMachine.due_now (absGS g1) = false := c
    unfold QuickGbStep.halted_done
    dsimp only
    rw [noted, complete_quiet portS coreS (absGS g1) 255 d, clocked]
  rw [spec]
  have model : ∀ x : U, x = g1 →
      (let y := Lib.complete x 0xFF
       let z := { y with ppu := DmaPpu.set_halted y.ppu (held y) }
       some { z with counters := { z.counters with ticks := z.counters.ticks + m_ticks z } })
      = some { g2 with
          ppu := DmaPpu.set_halted g2.ppu (held g2)
          counters := { g2.counters with ticks := g2.counters.ticks + m_ticks g2 } } := by
    intro x ex
    subst ex
    dsimp only
    rw [done]
    rfl
  refine Eq.trans ?_ (congrArg (absTaken gb) (model _ ?_).symm)
  · have told : QuickGbStep.ppu_told portS (absGS g2)
        = absGS { g2 with ppu := DmaPpu.set_halted g2.ppu (held g2) } :=
      (set_halted_link g2).symm
    rw [told]
    show ({ ok := true, gb := _ } : QuickMachine.Taken PpuState.PpuState ApuState.ApuCore) = _
    exact congrArg (fun x => ({ ok := true, gb := x } :
        QuickMachine.Taken PpuState.PpuState ApuState.ApuCore))
      (ticked_abs { g2 with ppu := DmaPpu.set_halted g2.ppu (held g2) })
  · rw [e1]

/-- The case the loop runs: the CPU halted. -/
theorem halted_cycle_g_halted (gb : U) (h : gb.cpu.phase = .halted) :
    QuickGbStep.halted_cycle_g portS coreS (absGS gb) = absTaken gb (Lib.halted_cycle gb) :=
  halted_cycle_g_link gb (by rw [h]; rfl)

/-! ## `block::run` -/

theorem vramPut_unit : LinkBlock.VramPut Ppu.Unit := fun _ _ => rfl

/-- `g1` differs from `g` only in the memory `block::run` writes. -/
def Wrote (g g1 : U) : Prop :=
  g1 = { g with
    ppu := PpuPort.set_vram g.ppu g1.ppu.ppu.vram
    wram := g1.wram
    hram := g1.hram }

theorem wrote_wr (q : Loop.Quick) (vbase : Nat) (g g1 : U) (w : Wrote g g1) (a : UInt16)
    (v : UInt8) : Wrote g (CaseBlock.wr q vbase g1 a v) := by
  unfold Wrote at w ⊢
  unfold CaseBlock.wr
  split
  · rw [w]; rfl
  split
  · rw [w]; rfl
  · rw [w]; rfl

theorem wrote_apply (q : Loop.Quick) (vbase : Nat) (g : U) (l : List (UInt16 × UInt8)) (g1 : U)
    (w : Wrote g g1) : Wrote g (Block.apply_writes (CaseBlock.bus q vbase) g1 l) := by
  induction l generalizing g1 with
  | nil => exact w
  | cons x l ih => exact ih _ (wrote_wr q vbase g g1 w x.1 x.2)

theorem wrote_loop (q : Loop.Quick) (vbase : Nat) (e : CaseBlock.Env) (g : U) :
    ∀ (fuel : Nat) (st : CaseBlock.St Ppu.Unit Ratboy.Apu.Apu), Wrote g st.g →
      Wrote g (CaseBlock.run_loop q vbase e fuel st).g := by
  intro fuel
  induction fuel with
  | zero => intro st w; exact w
  | succ fuel ih =>
    intro st w
    have a : ∀ c p, Wrote g (st.accept q vbase e c p).g :=
      fun c p => wrote_apply q vbase g p.writes st.g w
    unfold CaseBlock.run_loop
    repeat' (first | split | (dsimp only))
    all_goals first | exact w | exact a _ _ | exact ih _ (a _ _)

theorem ctx_link (q : Loop.Quick) (gb : U) (mt limit room : UInt64) (pending : UInt8)
    (single : Bool) (hly : Lib.LibPpu.render gb.ppu = false →
      (Behind.QuickPpu.lcdc gb.ppu &&& 0x80 == 0) = false → gb.ppu.ppu.ly_time.toNat < 2 ^ 63) :
    QuickGbStep.blk_ctx (absQA q) (absGS gb) mt.toNat limit.toNat room.toNat pending.toNat single
      = LinkBlock.absX (CaseBlock.env q gb mt limit room pending single) := by
  have v : QuickGbStep.blk_vram_until (absQA q) (absGS gb) = (Loop.vram_until q gb).toNat := by
    rw [vram_until_link q gb hly]
    have w : QuickLib.wake (absGS gb).ppu.core.now (absGS gb).ppu.core.cycles
        (absGS gb).ppu.core.ds = (Lib.LibPpu.wake gb.ppu).toNat :=
      wake_link gb.ppu.ppu.toCore
    unfold QuickGbStep.blk_vram_until
    dsimp only
    rw [w]
    rfl
  unfold QuickGbStep.blk_ctx
  dsimp only
  rw [v]
  rfl

theorem st_link (q : Loop.Quick) (gb : U) :
    QuickGbStep.blk_st (absQA q) (absGS gb)
      = LinkBlock.absS q (CaseBlock.vram_base gb) ⟨gb.cpu, gb, gb.counters.ticks, 0, 0⟩ := by
  have vb : PpuLcd.vram_index (absGS gb).ppu.core 32768 = CaseBlock.vram_base gb :=
    (Ratboy.Ppu.LinkLcd.vram_index_link gb.ppu.ppu.toCore 0x8000).symm
  have split : Nat.blt 256 (List.length (absGS gb).boot) = decide (0x100 < gb.boot.size) := by
    show Nat.blt 256 (List.length (LinkBlock.bytes gb.boot)) = _
    rw [LinkBlock.length_bytes, blt_dec]
  unfold QuickGbStep.blk_st QuickGbStep.blk_mem LinkBlock.absS LinkBlock.absMem
  dsimp only
  rw [vb, split, show (absQA q).boot = q.boot from rfl]
  cases b : q.boot <;> rfl

theorem blk_run_g_link (q : Loop.Quick) (gb : U) (mt limit room : UInt64) (pending : UInt8)
    (single : Bool) (s : LinkBlock.Small q (CaseBlock.vram_base gb))
    (hlim : limit.toNat + 5 * mt.toNat < 18446744073709551616)
    (hly : Lib.LibPpu.render gb.ppu = false →
      (Behind.QuickPpu.lcdc gb.ppu &&& 0x80 == 0) = false → gb.ppu.ppu.ly_time.toNat < 2 ^ 63) :
    QuickGbStep.blk_run_g (absQA q) (absGS gb) mt.toNat limit.toNat room.toNat pending.toNat single
      = { cycles := (CaseBlock.blk q gb mt limit room pending single).1,
          gb := absGS (CaseBlock.blk q gb mt limit room pending single).2 } := by
  have link := LinkBlock.blk_link vramPut_unit q gb mt limit room pending single s hlim
  dsimp only at link
  obtain ⟨hblk, habs, hcpu, hcyc⟩ := link
  have flag : (!(absGS gb).cpu.halt_bug && Step.is_fetch (absGS gb).cpu.phase)
      = LinkBlock.enters gb.cpu := by
    show (!gb.cpu.halt_bug && Step.is_fetch (absPhase gb.cpu.phase)) = _
    unfold LinkBlock.enters
    cases gb.cpu.halt_bug <;> cases gb.cpu.phase <;> rfl
  unfold QuickGbStep.blk_run_g
  dsimp only
  rw [flag, ctx_link q gb mt limit room pending single hly, st_link, ← habs]
  generalize out_def : (if LinkBlock.enters gb.cpu = true then
      CaseBlock.run_loop q (CaseBlock.vram_base gb)
        (CaseBlock.env q gb mt limit room pending single) 100000
        ⟨gb.cpu, gb, gb.counters.ticks, 0, 0⟩
    else ⟨gb.cpu, gb, gb.counters.ticks, 0, 0⟩) = out at hblk habs hcpu hcyc ⊢
  have w : Wrote gb out.g := by
    have w0 : Wrote gb gb := by unfold Wrote; rfl
    rw [← out_def]
    split
    · exact wrote_loop q _ _ gb 100000 _ w0
    · exact w0
  have k : out.g.counters = gb.counters := by
    rw [← out_def]
    split
    · exact LinkBlock.run_loop_counters q _ _ 100000 _
    · rfl
  have full : CaseBlock.blk q gb mt limit room pending single = CaseBlock.finish_run gb out := by
    rw [hblk]
    cases e : LinkBlock.enters gb.cpu
    · have : out = ⟨gb.cpu, gb, gb.counters.ticks, 0, 0⟩ := by
        rw [← out_def, e]; rfl
      rw [this]; rfl
    · rfl
  rw [full]
  have n : (CaseBlock.finish_run gb out).1 = out.cycles.toNat := by
    unfold CaseBlock.finish_run; split <;> rfl
  have pos : (0 < out.count) ↔ 0 < out.count.toNat := UInt64.lt_iff_toNat_lt
  have shape : (CaseBlock.finish_run gb out).2
      = { gb with
          ppu := PpuPort.set_vram gb.ppu out.g.ppu.ppu.vram
          wram := out.g.wram
          hram := out.g.hram
          cpu := (CaseBlock.finish_run gb out).2.cpu
          counters := (CaseBlock.finish_run gb out).2.counters } := by
    have e : ∀ (c : Cpu.Cpu) (k : Counters), ({ out.g with cpu := c, counters := k } : U)
        = { gb with
            ppu := PpuPort.set_vram gb.ppu out.g.ppu.ppu.vram
            wram := out.g.wram
            hram := out.g.hram
            cpu := c
            counters := k } :=
      fun c k => congrArg (fun x : U => ({ x with cpu := c, counters := k } : U)) w
    unfold CaseBlock.finish_run
    split
    · exact e _ _
    · exact e _ out.g.counters
  have counters : absCounters (CaseBlock.finish_run gb out).2.counters
      = { absCounters gb.counters with
          ticks := QuickBlockRun.pick out.count.toNat out.ticks.toNat gb.counters.ticks.toNat
          cycles := QuickBlockRun.added_to out.count.toNat gb.counters.cycles.toNat out.cycles.toNat
          instructions := QuickBlockRun.added_to out.count.toNat gb.counters.instructions.toNat
            out.count.toNat } := by
    unfold CaseBlock.finish_run QuickBlockRun.pick QuickBlockRun.added_to
    by_cases h : 0 < out.count
    · rw [if_pos h]
      dsimp only
      rw [show Nat.blt 0 out.count.toNat = true by
        rw [blt_dec]; exact decide_eq_true (pos.1 h)]
      show ({ absCounters out.g.counters with
          ticks := out.ticks.toNat
          cycles := (gb.counters.cycles + out.cycles).toNat
          instructions := (gb.counters.instructions + out.count).toNat }
        : GbMachine.GbCounters) = _
      rw [k, UInt64.toNat_add, UInt64.toNat_add]
      rfl
    · rw [if_neg h]
      dsimp only
      rw [show Nat.blt 0 out.count.toNat = false by
        rw [blt_dec]; exact decide_eq_false (fun c => h (pos.2 c))]
      show absCounters out.g.counters = _
      rw [k]
      rfl
  have after : absGS (CaseBlock.finish_run gb out).2
      = QuickGbStep.blk_left (absGS gb)
          (LinkBlock.absS q (CaseBlock.vram_base gb) out) := by
    conv => lhs; rw [shape]
    show ({ absGS gb with
        cpu := Ratboy.Cpu.abs (CaseBlock.finish_run gb out).2.cpu
        wram := LinkBlock.bytes out.g.wram
        hram := LinkBlock.bytes out.g.hram
        ppu := toPpu (PpuPort.set_vram gb.ppu out.g.ppu.ppu.vram)
        counters := absCounters (CaseBlock.finish_run gb out).2.counters } : Real.GS) = _
    rw [hcpu, counters]
    rfl
  rw [n, after]
  rfl

end Ratboy.Quick.LinkGbStep
