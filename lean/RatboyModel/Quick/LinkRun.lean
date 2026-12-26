/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Spec.QuickRun
import RatboyModel.Quick.LinkGbStep
import RatboyModel.Quick.CaseBlock
import RatboyModel.Quick.LinkQCycle
import RatboyModel.Quick.LinkStop
import RatboyModel.Quick.LinkSent
import RatboyModel.Quick.LinkSentAny
/-! # The top of crates/quick: lib.rt `quick_run`, `step`, `run`, `slow_run` are the loop model

`crates/quick/specs/QuickRun.antt` states lib.rt's top functions over the whole console's record;
the Rattle contracts prove the code equal to it. This file proves the specification equal to the
Lean model of the loop (`Quick/Loop.lean`, `Quick/Final.lean`) over the real display and sound units
(`Machine.Link.Real.absGS`), so that the quick = cycle theorem (`Quick/QuickUnit.lean`) is about the
code that runs.

## `quick_run`'s loop

`qloop_link` is generic in the per-pass links (`PassLinks`): the M-cycle (`quick_cycle`), the block
(`block::run`), the stop test, and an invariant `B` they keep. -/

namespace Ratboy.Quick.LinkRun

open Ratboy.Gb Ratboy.Quick.Lib Ratboy.Machine.Link
open Ratboy.Machine.Link.Real (toPpu portS coreS absGS oA g4)
open Ratboy.Quick.LinkStep (U absQA)
open Ratboy.Quick.LinkGbStep (absStop)
open RatboyModel.Spec

/-- What `quick_run` reads besides the state, as the specification's `RunCx`. -/
def absCx (stop : Stop) (limit : UInt64) (look : Bool) (m : UInt64) (pending : UInt8) : QuickRun.RunCx :=
  { limit := limit.toNat, look := look, m := m.toNat, pending := pending.toNat, stop := absStop stop }

/-- The per-pass links `qloop_link` rests on, under an invariant `B` of the loop's states. -/
structure PassLinks (stop : Stop) (limit : UInt64) (look : Bool) (m : UInt64) (pending : UInt8)
    (B : Loop.Quick → U → Prop) : Prop where
  /-- The stop test, where `quick_run` looks at it (a plain PC, or no opcode watched). -/
  stp : ∀ q g, B q g → g.cpu.phase = .fetch → (stop.opcode ≤ 0xFF → plain_pc g.cpu.pc = true) →
    QuickStep.at_stop_pc coreS oA (absGS g) (absStop stop).pc (absStop stop).opcode = at_stop_pc g stop
  /-- `block::run`. -/
  blk : ∀ q g, B q g → g.cpu.phase = .fetch →
    QuickRun.blocked (absCx stop limit look m pending) (absQA q) (absGS g) =
      { cycles := (CaseBlock.blk q g m limit (stop.cycles - g.counters.cycles) pending look).1,
        gb := absGS (CaseBlock.blk q g m limit (stop.cycles - g.counters.cycles) pending look).2 }
  blk_keep : ∀ q g, B q g → g.cpu.phase = .fetch →
    B q (CaseBlock.blk q g m limit (stop.cycles - g.counters.cycles) pending look).2
  /-- `quick_cycle`, its quick state merged back into the whole one. -/
  cyc : ∀ q g, B q g →
    QuickRun.cycled portS coreS oA (absCx stop limit look m pending) (absQA q) (absGS g) =
      { ok := (Loop.quick_cycle q g m).1, q := QuickRun.qstate_of (absQA (Loop.quick_cycle q g m).2.1),
        gb := absGS (Loop.quick_cycle q g m).2.2 } ∧
    QuickRun.merged (absQA q) (QuickRun.qstate_of (absQA (Loop.quick_cycle q g m).2.1)) =
      absQA (Loop.quick_cycle q g m).2.1
  cyc_keep : ∀ q g, B q g → B (Loop.quick_cycle q g m).2.1 (Loop.quick_cycle q g m).2.2

theorem not_lt64 (a b : UInt64) : Nat.blt a.toNat b.toNat = decide (a < b) := by
  rw [LinkLib.blt_dec]
  exact decide_eq_decide.mpr UInt64.lt_iff_toNat_lt.symm

theorem le_ff (x : UInt32) : Nat.ble x.toNat 255 = decide (x ≤ 0xFF) := by
  rw [LinkLib.ble_dec]
  exact decide_eq_decide.mpr (UInt32.le_iff_toNat_le (a := x) (b := 255)).symm

theorem fetch_abs (g : U) : Step.is_fetch (absGS g).cpu.phase = (g.cpu.phase == .fetch) :=
  (Ratboy.Cpu.at_fetch_link g.cpu).symm

theorem keeps_abs (p : Cpu.Phase) :
    QuickRun.keeps_running (Ratboy.Cpu.absPhase p) = (p == .fetch || p == .exec || p == .interrupt) := by
  cases p <;> rfl

theorem watched_abs (look : Bool) (stop : Stop) (limit m : UInt64) (pending : UInt8) (passes : Nat) :
    QuickRun.watched_stop (absCx stop limit look m pending) passes = (look && decide (passes + 1 > 1)) := by
  show (look && Nat.blt 0 passes) = _
  rw [LinkLib.blt_dec]
  congr 1
  exact decide_eq_decide.mpr ⟨fun h => Nat.succ_lt_succ h, fun h => Nat.lt_of_succ_lt_succ h⟩

section Loop

variable {stop : Stop} {limit : UInt64} {look : Bool} {m : UInt64} {pending : UInt8}
  {B : Loop.Quick → U → Prop}

/-- **lib.rt `quick_run`'s loop is the model's**, pass for pass. -/
theorem qloop_link (L : PassLinks stop limit look m pending B) :
    ∀ (left passes : Nat) (q : Loop.Quick) (g : U), B q g →
      QuickRun.qloop portS coreS oA (absCx stop limit look m pending) left passes (absQA q) (absGS g) =
        QuickStep.both (absQA (Loop.quick_loop CaseBlock.blk stop limit look m pending left passes q g).1)
          (absGS (Loop.quick_loop CaseBlock.blk stop limit look m pending left passes q g).2)
  | 0, _, _, _, _ => rfl
  | left + 1, passes, q, g, hb => by
    have ih := qloop_link L left (passes + 1)
    have guard : (Nat.blt (absGS g).counters.ticks (absCx stop limit look m pending).limit &&
        Nat.blt (absGS g).counters.cycles (absCx stop limit look m pending).stop.cycles) =
        (decide (g.counters.ticks < limit) && decide (g.counters.cycles < stop.cycles)) := by
      show (Nat.blt g.counters.ticks.toNat limit.toNat && Nat.blt g.counters.cycles.toNat stop.cycles.toNat) = _
      rw [not_lt64, not_lt64]
    have hpc : QuickLibStep.plain_pc (absGS g).cpu.pc = plain_pc g.cpu.pc := (LinkLib.plain_pc_link _).symm
    have hop : Nat.ble (absCx stop limit look m pending).stop.opcode 255 = decide (stop.opcode ≤ 0xFF) :=
      le_ff stop.opcode
    have hcyc := L.cyc q g hb
    obtain ⟨⟨ok, q', g'⟩, hq⟩ : ∃ p, Loop.quick_cycle q g m = p := ⟨_, rfl⟩
    rw [hq] at hcyc
    obtain ⟨c1, c2⟩ := hcyc
    have hk : B q' g' := by have := L.cyc_keep q g hb; rw [hq] at this; exact this
    -- the M-cycle branch, both sides
    have cyc_branch :
        QuickRun.after_cycle (absQA q) (QuickRun.cycled portS coreS oA (absCx stop limit look m pending) (absQA q) (absGS g))
          (QuickRun.qloop portS coreS oA (absCx stop limit look m pending) left (passes + 1)
            (QuickRun.merged (absQA q) (QuickRun.cycled portS coreS oA (absCx stop limit look m pending) (absQA q) (absGS g)).q)
            (QuickRun.cycled portS coreS oA (absCx stop limit look m pending) (absQA q) (absGS g)).gb) =
        QuickStep.both
          (absQA (if !ok then (q', g') else
            if !(g'.cpu.phase == .fetch || g'.cpu.phase == .exec || g'.cpu.phase == .interrupt) then (q', g')
            else Loop.quick_loop CaseBlock.blk stop limit look m pending left (passes + 1) q' g').1)
          (absGS (if !ok then (q', g') else
            if !(g'.cpu.phase == .fetch || g'.cpu.phase == .exec || g'.cpu.phase == .interrupt) then (q', g')
            else Loop.quick_loop CaseBlock.blk stop limit look m pending left (passes + 1) q' g').2) := by
      rw [c1]
      show (match ok with
        | true => (match QuickRun.keeps_running (Ratboy.Cpu.absPhase g'.cpu.phase) with
          | true => _ | false => QuickStep.both (QuickRun.merged (absQA q) (QuickRun.qstate_of (absQA q'))) (absGS g'))
        | false => QuickStep.both (QuickRun.merged (absQA q) (QuickRun.qstate_of (absQA q'))) (absGS g')) = _
      rw [c2, keeps_abs]
      cases ok
      · rfl
      · cases (g'.cpu.phase == .fetch || g'.cpu.phase == .exec || g'.cpu.phase == .interrupt)
        · rfl
        · exact ih q' g' hk
    unfold QuickRun.qloop Loop.quick_loop
    rw [guard]
    cases hg : (decide (g.counters.ticks < limit) && decide (g.counters.cycles < stop.cycles))
    · rfl
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    rw [fetch_abs g, watched_abs, hop, hpc]
    cases hf : (g.cpu.phase == .fetch)
    · simp only [Bool.false_and, Bool.false_eq_true, if_false]
      rw [hq]
      exact cyc_branch
    have hph : g.cpu.phase = .fetch := by
      cases h : g.cpu.phase <;> rw [h] at hf <;> first | rfl | exact absurd hf (by decide)
    simp only [Bool.true_and]
    cases hw : (look && decide (passes + 1 > 1) && decide (stop.opcode ≤ 0xFF) && !plain_pc g.cpu.pc)
    · simp only [Bool.false_eq_true, if_false]
      have hs : QuickStep.at_stop_pc coreS oA (absGS g) (absStop stop).pc (absStop stop).opcode
          = at_stop_pc g stop ∨ (look && decide (passes + 1 > 1)) = false := by
        cases hl : (look && decide (passes + 1 > 1))
        · exact Or.inr rfl
        · refine Or.inl (L.stp q g hb hph fun ho => ?_)
          rw [hl, decide_eq_true ho, Bool.true_and, Bool.true_and] at hw
          cases hp : plain_pc g.cpu.pc
          · rw [hp] at hw; exact absurd hw (by decide)
          · rfl
      have hstop : (look && decide (passes + 1 > 1) &&
          QuickStep.at_stop_pc coreS oA (absGS g) (absStop stop).pc (absStop stop).opcode) =
          (look && decide (passes + 1 > 1) && at_stop_pc g stop) := by
        rcases hs with e | e
        · rw [e]
        · rw [e, Bool.false_and, Bool.false_and]
      show (match (look && decide (passes + 1 > 1) &&
          QuickStep.at_stop_pc coreS oA (absGS g) (absStop stop).pc (absStop stop).opcode) with
        | true => _ | false => _) = _
      rw [hstop]
      cases (look && decide (passes + 1 > 1) && at_stop_pc g stop)
      · simp only [Bool.false_eq_true, if_false]
        rw [L.blk q g hb hph]
        show (match Nat.blt 0 (CaseBlock.blk q g m limit (stop.cycles - g.counters.cycles) pending look).1 with
          | true => _ | false => _) = _
        rw [LinkLib.blt_dec]
        obtain ⟨⟨n, gb'⟩, hbk⟩ : ∃ p, CaseBlock.blk q g m limit (stop.cycles - g.counters.cycles) pending look = p :=
          ⟨_, rfl⟩
        have hbk' : B q gb' := by have := L.blk_keep q g hb hph; rw [hbk] at this; exact this
        rw [hbk]
        dsimp only
        by_cases hn : 0 < n
        · rw [decide_eq_true hn, if_pos hn]
          exact ih q gb' hbk'
        · rw [decide_eq_false hn, if_neg hn]
          rw [hq]
          exact cyc_branch
      · rfl
    · rfl

end Loop

/-! ## `quick_run` -/

/-- `quick_run`'s limit. -/
def limitOf (q : Loop.Quick) (stop : Stop) : UInt64 :=
  if stop.ticks < q.next_event then stop.ticks else q.next_event

/-- Whether `quick_run` looks at the stop PC or opcode. -/
def lookOf (stop : Stop) : Bool := decide (stop.pc ≤ 0xFFFF) || decide (stop.opcode ≤ 0xFF)

def pendingOf (g : U) : UInt8 := g.ie &&& g.iflag &&& 0x1F

theorem run_limit_abs (q : Loop.Quick) (stop : Stop) :
    QuickRun.run_limit (absQA q) (absStop stop) = (limitOf q stop).toNat := by
  show (match Nat.blt stop.ticks.toNat q.next_event.toNat with
    | true => stop.ticks.toNat | false => q.next_event.toNat) = _
  rw [not_lt64]
  unfold limitOf
  cases h : decide (stop.ticks < q.next_event)
  · rw [if_neg (of_decide_eq_false h)]
  · rw [if_pos (of_decide_eq_true h)]

theorem run_cx_abs (q : Loop.Quick) (g : U) (stop : Stop) :
    QuickRun.run_cx (absQA q) (absGS g) (absStop stop) =
      absCx stop (limitOf q stop) (lookOf stop) (m_ticks g) (pendingOf g) := by
  have hl : (Nat.ble stop.pc.toNat 65535 || Nat.ble stop.opcode.toNat 255) = lookOf stop := by
    unfold lookOf
    rw [le_ff, LinkLib.ble_dec]
    congr 1
    all_goals exact decide_eq_decide.mpr (UInt32.le_iff_toNat_le (a := stop.pc) (b := 0xFFFF)).symm
  show ({ limit := QuickRun.run_limit (absQA q) (absStop stop),
          look := (Nat.ble stop.pc.toNat 65535 || Nat.ble stop.opcode.toNat 255),
          m := QuickLibStep.m_ticks g.double_speed,
          pending := QuickLibStep.pending g.ie.toNat g.iflag.toNat, stop := absStop stop } : QuickRun.RunCx) = _
  rw [run_limit_abs, hl, ← LinkLib.m_ticks_link, ← LinkLib.pending_link]
  rfl

/-- **lib.rt `quick_run` is the model's**, given the per-pass links for its loop. -/
theorem quick_run_link (q : Loop.Quick) (g : U) (stop : Stop) {B : Loop.Quick → U → Prop}
    (L : PassLinks stop (limitOf q stop) (lookOf stop) (m_ticks g) (pendingOf g) B) (hb : B q g) :
    QuickRun.quick_run portS coreS oA (absQA q) (absGS g) (absStop stop) =
      QuickStep.both (absQA (Loop.quick_run CaseBlock.blk q g stop).1)
        (absGS (Loop.quick_run CaseBlock.blk q g stop).2) := by
  unfold QuickRun.quick_run
  dsimp only
  rw [run_cx_abs, run_limit_abs]
  have hc : QuickLibStep.cycles_to (absGS g).counters.ticks (absGS g).counters.cycles (absGS g).double_speed
      (limitOf q stop).toNat (absStop stop).ticks (absStop stop).cycles = cycles_to g (limitOf q stop) stop :=
    (LinkLib.cycles_to_link g (limitOf q stop) stop).symm
  rw [hc]
  exact qloop_link L _ 0 q g hb

/-! ## `step`'s fast paths -/

theorem plain_but_dma_abs (g : U) (input : Input) :
    QuickRun.plain_but_dma_g (absGS g) input.buttons.toNat = plain_but_dma g input := by
  have en : PpuPort.ppu_hdma_enabled (absGS g).ppu.core = DmaPpu.hdma_enabled g.ppu :=
    (Ratboy.Ppu.PortLink.hdma_enabled_abs g.ppu.ppu).symm
  rw [LinkLib.plain_but_dma_link]
  unfold QuickRun.plain_but_dma_g
  dsimp only
  rw [en]
  rfl

theorem plain_abs (g : U) (input : Input) :
    QuickRun.plain_g (absGS g) input.buttons.toNat = plain g input := by
  rw [LinkLib.plain_link]
  unfold QuickRun.plain_g QuickLibStep.without_dma
  dsimp only
  rw [plain_but_dma_abs, LinkLib.plain_but_dma_link]
  rfl

theorem runnable_abs (g : U) : QuickRun.runnable_g (absGS g) = runnable g :=
  (LinkLib.runnable_link g).symm

theorem beq64_nat (x y : UInt64) : Nat.beq x.toNat y.toNat = (x == y) := by
  rw [LinkLib.beq_dec]
  by_cases h : x = y
  · rw [h, decide_eq_true rfl]; exact (beq_iff_eq.mpr rfl).symm
  · have m : x.toNat ≠ y.toNat := fun c => h (UInt64.toNat_inj.mp c)
    rw [beq_false_of_ne h, decide_eq_false m]

/-- The hypothesis `fast_link` takes for `quick_run`: its link from wherever `step` calls it. -/
def QuickRunLink (q : Loop.Quick) (g : U) (input : Input) (stop : Stop) : Prop :=
  ∀ g0, (if runnable g then some g else leave_halt g) = some g0 → plain g input = true →
    input.power = true → g.powered = true →
    QuickRun.quick_run portS coreS oA (absQA q) (absGS g0) (absStop stop) =
      QuickStep.both (absQA (Loop.quick_run CaseBlock.blk q g0 stop).1)
        (absGS (Loop.quick_run CaseBlock.blk q g0 stop).2)

/-- **lib.rt `step`'s fast paths are the model's** (`Loop.fast`). -/
theorem fast_link (q : Loop.Quick) (g : U) (input : Input) (stop : Stop)
    (hqr : QuickRunLink q g input stop) :
    QuickRun.fast portS coreS oA (absQA q) (absGS g) input.buttons.toNat input.power (absStop stop) =
      { go := (Loop.fast CaseBlock.blk q g input stop).1, q := absQA (Loop.fast CaseBlock.blk q g input stop).2.1,
        gb := absGS (Loop.fast CaseBlock.blk q g input stop).2.2 } := by
  have hdf : QuickRun.dma_first input.power (absGS g) input.buttons.toNat =
      (input.power && g.powered && g.dma.running && plain_but_dma g input) := by
    show (input.power && g.powered && g.dma.running && QuickRun.plain_but_dma_g (absGS g) input.buttons.toNat) = _
    rw [plain_but_dma_abs]
  have hfr : (input.power && (absGS g).powered && QuickRun.plain_g (absGS g) input.buttons.toNat) =
      (input.power && g.powered && plain g input) := by
    rw [plain_abs]; rfl
  unfold QuickRun.fast Loop.fast
  dsimp only
  unfold QuickRun.dma_tried
  dsimp only
  rw [hdf]
  cases hd1 : (input.power && g.powered && g.dma.running && plain_but_dma g input)
  · -- no DMA path
    simp only [Bool.false_eq_true, if_false]
    show QuickRun.fast_from portS coreS oA (absQA q) (absGS g) input.buttons.toNat input.power (absStop stop) = _
    unfold QuickRun.fast_from
    dsimp only
    rw [hfr]
    cases hp : (input.power && g.powered && plain g input)
    · rfl
    simp only [if_true]
    have hpw : input.power = true := by cases h1 : input.power <;> simp_all
    have hgp : g.powered = true := by cases h1 : g.powered <;> simp_all
    have hpl : plain g input = true := by cases h1 : plain g input <;> simp_all
    unfold QuickRun.plain_path
    dsimp only
    have hst : Nat.blt 0 (absGS g).stall = decide (g.stall > 0) := by
      show Nat.blt 0 g.stall.toNat = _
      rw [LinkLib.blt_dec]
      exact decide_eq_decide.mpr (UInt32.lt_iff_toNat_lt (a := 0) (b := g.stall)).symm
    rw [hst]
    cases hs : decide (g.stall > 0)
    · have hs' : ¬ g.stall > 0 := of_decide_eq_false hs
      rw [if_neg hs']
      dsimp only
      rw [show Step.is_halted (absGS g).cpu.phase = (g.cpu.phase == .halted) from (Ratboy.Cpu.halted_link g.cpu).symm]
      cases hh : (g.cpu.phase == .halted)
      · simp only [Bool.false_eq_true, if_false]
        unfold QuickRun.quick_path QuickRun.left_halt
        dsimp only
        rw [runnable_abs]
        cases hr : runnable g
        · simp only [Bool.false_eq_true, if_false]
          rw [LinkGbStep.leave_halt_g_link]
          cases hl : leave_halt g with
          | none => rfl
          | some g0 =>
            show QuickRun.ran_quick (absGS g) (QuickRun.quick_run portS coreS oA (absQA q) (absGS g0) (absStop stop)) = _
            have e := hqr g0 (by rw [hr]; exact hl) hpl hpw hgp
            rw [e]
            show ({ go := !(Nat.beq (Loop.quick_run CaseBlock.blk q g0 stop).2.counters.cycles.toNat g.counters.cycles.toNat), .. } : QuickRun.Fast) = _
            rw [beq64_nat]
            rfl
        · simp only [if_true]
          show QuickRun.ran_quick (absGS g) (QuickRun.quick_run portS coreS oA (absQA q) (absGS g) (absStop stop)) = _
          have e := hqr g (by rw [hr]; rfl) hpl hpw hgp
          rw [e]
          show ({ go := !(Nat.beq (Loop.quick_run CaseBlock.blk q g stop).2.counters.cycles.toNat g.counters.cycles.toNat), .. } : QuickRun.Fast) = _
          rw [beq64_nat]
          rfl
      · simp only [if_true]
        have hph : g.cpu.phase = .halted := by
          cases h : g.cpu.phase <;> rw [h] at hh <;> first | rfl | exact absurd hh (by decide)
        unfold QuickRun.halted_path
        dsimp only
        rw [show (absQA q).next_event = q.next_event.toNat from rfl, LinkGbStep.skip_halt_g_link]
        cases hk : skip_halt g q.next_event stop with
        | some g1 => rfl
        | none =>
          show QuickRun.fast_of (absQA q) (QuickGbStep.halted_cycle_g portS coreS (absGS g)) = _
          rw [LinkGbStep.halted_cycle_g_halted g hph]
          cases halted_cycle g <;> rfl
    · rw [if_pos (of_decide_eq_true hs)]
      show QuickRun.fast_of (absQA q) (QuickGbStep.skip_stall_g (absGS g) q.next_event.toNat (absStop stop)) = _
      rw [LinkGbStep.skip_stall_g_link]
      cases skip_stall g q.next_event stop <;> rfl
  · -- the DMA path
    simp only [if_true]
    have hpd : plain_but_dma g input = true := by cases h1 : plain_but_dma g input <;> simp_all
    have hd : DmaPpu.hdma_enabled g.ppu = false := by
      cases h : DmaPpu.hdma_enabled g.ppu
      · rfl
      · unfold plain_but_dma at hpd; rw [h] at hpd; simp at hpd
    rw [LinkQCycle.dma_cycle_gs g hd]
    cases hc : Loop.dma_cycle g with
    | some g1 => rfl
    | none =>
      show QuickRun.fast_from portS coreS oA (absQA q) (absGS g) input.buttons.toNat input.power (absStop stop) = _
      unfold QuickRun.fast_from
      dsimp only
      rw [hfr]
      have hr : g.dma.running = true := by cases h1 : g.dma.running <;> simp_all
      have hp : plain g input = false := by unfold plain; rw [hr]; rfl
      rw [hp, Bool.and_false]
      rfl

/-! ## `step` -/

open Ratboy.Machine.Link.Real (Ready upS) in
open Ratboy.Machine.Link.Any (InvR) in
/-- What the slow paths need of the state the fast part left (the picture switch `chunk` is the
display unit's `render`). -/
structure SlowHyps (chunk : Bool) (q : Loop.Quick) (g : U) (input : Input) : Prop where
  ser : SerialBound g.serial
  good : Ratboy.Ppu.GoodPpu.Good g.ppu
  room : g.ppu.ppu.cc.toNat + 2 * (g.counters.ticks - q.lag.synced).toNat < Behind.ROOM
  behind : ∃ c, @InvR g4 chunk c (LinkStep.pre chunk q g).ppu ∧ c + 24 < Behind.ROOM ∧ Ready (LinkStep.pre chunk q g)
  whole : ∃ c c0, @Ratboy.Machine.Link.Any.Inv g4 c (Loop.settle chunk q g).2.ppu ∧ c + 24 < Behind.ROOM ∧
    SerialBound (Loop.settle chunk q g).2.serial ∧
    ((Loop.settle chunk q g).2.powered = false → input.power = true →
      @Ratboy.Machine.Link.Any.Inv g4 c0 (Ratboy.Gb.power_up (pressed (Loop.settle chunk q g).2 input)).ppu ∧
        c0 + 24 < Behind.ROOM) ∧
    (input.power = true → Ready (Ratboy.Gb.settle (pressed (Loop.settle chunk q g).2 input) input.power).1)
  wr : (Loop.settle chunk q g).2.ppu.ppu.render = chunk
  pw : input.power = true → (Loop.settle chunk q g).2.powered = true

/-- Without a power-up, `Gb::cycle`'s specification does not read its power-up function. -/
theorem settled_up {P' X : Type} (u u' : GbMachine.GbCore P' X → GbMachine.GbCore P' X) (g : GbMachine.GbCore P' X)
    (pw : Bool) (h : pw = true → g.powered = true) :
    GbCycle.settled u g pw = GbCycle.settled u' g pw := by
  unfold GbCycle.settled
  dsimp only
  cases hp : g.powered
  · cases pw
    · rfl
    · exact absurd (h rfl) (by rw [hp]; decide)
  · rfl

theorem cycle_video_up {P' X : Type} (port : GbMachine.GbPpuPort P') (core : GbMachine.GbPpuCore P')
    (apu : GbMachine.GbApuOps X) (u u' : GbMachine.GbCore P' X → GbMachine.GbCore P' X)
    (g : GbMachine.GbCore P' X) (b : Nat) (pw w : Bool) (h : pw = true → g.powered = true) :
    GbCycle.cycle_video port core apu u g b pw w = GbCycle.cycle_video port core apu u' g b pw w ∧
    GbCycle.cycle_video_sent port core u g b pw w = GbCycle.cycle_video_sent port core u' g b pw w := by
  have e := settled_up u u' (GbCycle.buttons_set g b) pw h
  constructor
  · show GbCycle.powered_cycle port core apu pw (GbCycle.switched port core (GbCycle.settled u (GbCycle.buttons_set g b) pw) pw w) =
      GbCycle.powered_cycle port core apu pw (GbCycle.switched port core (GbCycle.settled u' (GbCycle.buttons_set g b) pw) pw w)
    rw [e]
  · unfold GbCycle.cycle_video_sent
    dsimp only
    rw [e]

/-- The state of `Gb::cycle` does not depend on the output it appends to. -/
theorem whole_state (i : Input) (g : U) (out : Output) :
    (Loop.whole i g out).1 = (Ratboy.Machine.cycle g i).1 := by
  show (Ratboy.Gb.cycle Clock.m_cycle g i out).1 = (Ratboy.Gb.cycle Clock.m_cycle g i {}).1
  unfold Ratboy.Gb.cycle
  dsimp only
  split
  · exact Ratboy.Gb.m_cycle_state _ _ _
  · rfl

theorem hdma_on_abs (g : U) : QuickRun.hdma_on_g (absGS g) = hdma_on g := by
  have en : PpuPort.ppu_hdma_enabled (absGS g).ppu.core = DmaPpu.hdma_enabled g.ppu :=
    (Ratboy.Ppu.PortLink.hdma_enabled_abs g.ppu.ppu).symm
  rw [LinkLib.hdma_on_link]
  unfold QuickRun.hdma_on_g
  dsimp only
  rw [en]
  rfl

theorem behind_ok_abs (g : U) (input : Input) :
    QuickRun.behind_ok input.power (absGS g) input.buttons.toNat =
      (input.power && g.powered && g.joypad.buttons == input.buttons && !hdma_on g) := by
  unfold QuickRun.behind_ok
  dsimp only
  rw [hdma_on_abs, show Nat.beq (absGS g).joypad.buttons input.buttons.toNat = (g.joypad.buttons == input.buttons) from
    Ratboy.Gb.Hdma.beq8_nat _ _]
  rfl

open Ratboy.Machine.Link.Real (Inv Ready upS) in
/-- **lib.rt `step`'s slow paths are the model's**, from the state the fast part left. -/
theorem slow_link (chunk : Bool) (q : Loop.Quick) (g : U) (input : Input) (out : Output)
    (up : GbMachine.GbCore PpuState.PpuState ApuState.ApuCore → GbMachine.GbCore PpuState.PpuState ApuState.ApuCore)
    (H : SlowHyps chunk q g input) :
    let r : Loop.Quick × U × Output :=
      if input.power && g.powered && g.joypad.buttons == input.buttons && !hdma_on g then
        Loop.behind_cycle chunk q g out
      else
        let (q, gb) := Loop.settle chunk q g
        let (gb, out) := Loop.whole input gb out
        (Loop.resynced q gb, gb, out)
    (QuickRun.slow portS coreS oA up chunk (absQA q) (absGS g) input.buttons.toNat input.power).h =
      QuickStep.both (absQA r.1) (absGS r.2.1) ∧
    Sent out r.2.2 (QuickRun.slow portS coreS oA up chunk (absQA q) (absGS g) input.buttons.toNat input.power).sent := by
  intro r
  have L := Ratboy.Machine.Link.Real.laws
  unfold QuickRun.slow
  dsimp only
  rw [behind_ok_abs]
  unfold r
  cases hb : (input.power && g.powered && g.joypad.buttons == input.buttons && !hdma_on g)
  · simp only [Bool.false_eq_true, if_false]
    rw [LinkStep.settle_link chunk q g H.ser H.good H.room]
    obtain ⟨⟨q2, g2⟩, hs⟩ : ∃ p, Loop.settle chunk q g = p := ⟨_, rfl⟩
    have hw := H.whole
    have hpw := H.pw
    rw [hs] at hw hpw
    have hwr := H.wr
    rw [hs] at hwr
    obtain ⟨c, c0, hi, hc, hser, hup, hrd⟩ := hw
    rw [hs]
    try dsimp only
    have cv := cycle_video_up portS coreS oA up (upS (pressed g2 input)) (absGS g2) input.buttons.toNat input.power chunk
      (fun p => hpw p)
    have cr := LinkSentAny.cycle_video_any g2 input chunk hwr
      (fun hp hq => absurd (hpw hq) (by rw [show g2.powered = false from hp]; decide))
    have cl := Ratboy.Machine.Link.Any.cycle_link_any L g2 input c c0 hi hc hser hup hrd
    have sl := LinkSentAny.whole_sent_link_any g2 input out c c0 hi hc hser hup hrd
    have e1 : GbCycle.cycle_video portS coreS oA up (absGS g2) input.buttons.toNat input.power chunk =
        absGS (Loop.whole input g2 out).1 := by
      rw [cv.1, cr.1, whole_state, cl.1]
    have e2 : GbCycle.cycle_video_sent portS coreS up (absGS g2) input.buttons.toNat input.power chunk =
        GbCycle.cycle_sent portS coreS (upS (pressed g2 input)) (absGS g2) input.buttons.toNat input.power := by
      rw [cv.2, cr.2]
    refine ⟨?_, ?_⟩
    · show QuickStep.both (QuickStep.resynced_q (absQA q2) (GbCycle.cycle_video portS coreS oA up (absGS g2) input.buttons.toNat input.power chunk))
          (GbCycle.cycle_video portS coreS oA up (absGS g2) input.buttons.toNat input.power chunk) = _
      rw [e1, ← LinkStep.resynced_abs]
    · show Sent out (Loop.whole input g2 out).2 (GbCycle.cycle_video_sent portS coreS up (absGS g2) input.buttons.toNat input.power chunk)
      rw [e2]; exact sl
  · simp only [if_true]
    obtain ⟨c, hi, hc, hrd⟩ := H.behind
    exact ⟨LinkStepAny.behind_cycle_link_any chunk q g out H.ser H.good H.room c hi hc hrd,
      LinkSentAny.behind_sent_link_any chunk q g out H.ser H.good H.room c hi hc hrd⟩

/-- **lib.rt `step` is the model's** (`Loop.step`): the state, and the byte it starts to send. -/
theorem step_link (chunk : Bool) (q : Loop.Quick) (g : U) (input : Input) (out : Output) (stop : Stop)
    (up : GbMachine.GbCore PpuState.PpuState ApuState.ApuCore → GbMachine.GbCore PpuState.PpuState ApuState.ApuCore)
    (hqr : QuickRunLink q g input stop)
    (H : (Loop.fast CaseBlock.blk q g input stop).1 = false →
      SlowHyps chunk (Loop.fast CaseBlock.blk q g input stop).2.1 (Loop.fast CaseBlock.blk q g input stop).2.2 input) :
    (QuickRun.step portS coreS oA up chunk (absQA q) (absGS g) input.buttons.toNat input.power (absStop stop)).h =
      QuickStep.both (absQA (Loop.step chunk CaseBlock.blk q g input out stop).1)
        (absGS (Loop.step chunk CaseBlock.blk q g input out stop).2.1) ∧
    Sent out (Loop.step chunk CaseBlock.blk q g input out stop).2.2
      (QuickRun.step portS coreS oA up chunk (absQA q) (absGS g) input.buttons.toNat input.power (absStop stop)).sent := by
  have f := fast_link q g input stop hqr
  have sl := fun hf => slow_link chunk (Loop.fast CaseBlock.blk q g input stop).2.1
    (Loop.fast CaseBlock.blk q g input stop).2.2 input out up (H hf)
  unfold QuickRun.step Loop.step
  dsimp only
  rw [f]
  dsimp only
  cases hf : (Loop.fast CaseBlock.blk q g input stop).1
  · simp only [Bool.false_eq_true, if_false]
    have sl2 := sl hf
    exact sl2
  · simp only [if_true]
    exact ⟨trivial, sent_none out⟩

/-! ## `run`'s loop -/

/-- What `run` reads besides the state, as the specification's `RunIn`. -/
def absIn (chunk : Bool) (input : Input) (stop : Stop) (f0 : UInt64) (s0 : Nat) : QuickRun.RunIn :=
  { buttons := input.buttons.toNat, power := input.power, want := chunk, stop := absStop stop,
    frame0 := f0.toNat, serial0 := s0 }

/-- A lagging state as the specification's `Held`. -/
def absL (l : Final.L Ppu.Unit Ratboy.Apu.Apu) : QuickStep.Held := QuickStep.both (absQA l.1) (absGS l.2.1)

/-- The serial output as the specification's list. -/
def ser (out : Output) : List Nat := out.serial.map UInt8.toNat

theorem sent_after_eq (l : List Nat) (s : Option Nat) : GbBusMachine.sent_after l s = l ++ s.toList := by
  cases s
  · exact (List.append_nil l).symm
  · rfl

/-- The per-turn links `rloop_link` rests on, under an invariant `I` of the loop's states. -/
structure TurnLinks (chunk : Bool) (input : Input) (stop : Stop) (f0 : UInt64) (s0 : Nat)
    (I : Final.L Ppu.Unit Ratboy.Apu.Apu → Prop) : Prop where
  obs : ∀ l, I l → QuickRun.headed portS coreS chunk (absStop stop) (absL l) = absL (Final.obs chunk stop l)
  stp : ∀ l, I l → QuickStep.should_stop coreS oA (absGS (Final.obs chunk stop l).2.1)
      (Final.obs chunk stop l).2.2.serial.length (absStop stop) f0.toNat s0 =
    should_stop (Final.obs chunk stop l).2.1 (Final.obs chunk stop l).2.2 stop f0 s0
  step : ∀ l, I l → should_stop (Final.obs chunk stop l).2.1 (Final.obs chunk stop l).2.2 stop f0 s0 = false →
    (QuickRun.step portS coreS oA (fun x => x) chunk (absQA (Final.obs chunk stop l).1)
        (absGS (Final.obs chunk stop l).2.1) input.buttons.toNat input.power (absStop stop)).h =
      absL (Loop.step chunk CaseBlock.blk (Final.obs chunk stop l).1 (Final.obs chunk stop l).2.1 input
        (Final.obs chunk stop l).2.2 stop) ∧
    Sent (Final.obs chunk stop l).2.2 (Loop.step chunk CaseBlock.blk (Final.obs chunk stop l).1
        (Final.obs chunk stop l).2.1 input (Final.obs chunk stop l).2.2 stop).2.2
      (QuickRun.step portS coreS oA (fun x => x) chunk (absQA (Final.obs chunk stop l).1)
        (absGS (Final.obs chunk stop l).2.1) input.buttons.toNat input.power (absStop stop)).sent
  keep : ∀ l, I l → should_stop (Final.obs chunk stop l).2.1 (Final.obs chunk stop l).2.2 stop f0 s0 = false →
    I (Loop.step chunk CaseBlock.blk (Final.obs chunk stop l).1 (Final.obs chunk stop l).2.1 input
        (Final.obs chunk stop l).2.2 stop)
  obs_out : ∀ l, I l → (Final.obs chunk stop l).2.2 = l.2.2

/-- **lib.rt `run`'s loop is the model's** (`Final.engine`'s loop), wherever the model's loop stops
within its fuel. -/
theorem rloop_link {chunk : Bool} {input : Input} {stop : Stop} {f0 : UInt64} {s0 : Nat}
    {I : Final.L Ppu.Unit Ratboy.Apu.Apu → Prop} (T : TurnLinks chunk input stop f0 s0 I)
    (J : Final.L Ppu.Unit Ratboy.Apu.Apu → Prop) :
    ∀ (n : Nat) (l r : Final.L Ppu.Unit Ratboy.Apu.Apu), I l →
      (Final.engine chunk CaseBlock.blk input stop f0 s0 J).loop n l = some r →
      ∀ fuel, n ≤ fuel →
        QuickRun.rloop portS coreS oA (fun x => x) (absIn chunk input stop f0 s0) fuel (ser l.2.2) (absL l) =
          { h := absL r, serial := ser r.2.2 }
  | 0, _, _, _, h, _, _ => by cases h
  | n + 1, l, r, hl, h, fuel, hf => by
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have ho := T.obs l hl
    have hoo := T.obs_out l hl
    have hs := T.stp l hl
    unfold QuickRun.rloop
    show (match QuickStep.should_stop coreS oA (QuickRun.headed portS coreS chunk (absStop stop) (absL l)).gb
        (ser l.2.2).length (absStop stop) f0.toNat s0 with
      | true => _ | false => _) = _
    rw [ho]
    have hlen : (ser l.2.2).length = (Final.obs chunk stop l).2.2.serial.length := by
      rw [hoo]; exact List.length_map _
    rw [show (absL (Final.obs chunk stop l)).gb = absGS (Final.obs chunk stop l).2.1 from rfl, hlen, hs]
    simp only [Sim.Lag.loop, Final.engine] at h
    cases hq : should_stop (Final.obs chunk stop l).2.1 (Final.obs chunk stop l).2.2 stop f0 s0
    · rw [hq] at h
      simp only [Bool.false_eq_true, if_false] at h
      obtain ⟨e1, e2⟩ := T.step l hl hq
      have ih := rloop_link T J n _ r (T.keep l hl hq) h f (by omega)
      show QuickRun.rloop portS coreS oA (fun x => x) (absIn chunk input stop f0 s0) f
        (GbBusMachine.sent_after (ser l.2.2) (QuickRun.stepped_ran portS coreS oA (fun x => x)
          (absIn chunk input stop f0 s0) (absL l)).sent)
        (QuickRun.stepped_ran portS coreS oA (fun x => x) (absIn chunk input stop f0 s0) (absL l)).h = _
      have hst : QuickRun.stepped_ran portS coreS oA (fun x => x) (absIn chunk input stop f0 s0) (absL l) =
          QuickRun.step portS coreS oA (fun x => x) chunk (absQA (Final.obs chunk stop l).1)
            (absGS (Final.obs chunk stop l).2.1) input.buttons.toNat input.power (absStop stop) := by
        unfold QuickRun.stepped_ran
        dsimp only
        rw [show QuickRun.headed portS coreS (absIn chunk input stop f0 s0).want (absIn chunk input stop f0 s0).stop (absL l)
          = absL (Final.obs chunk stop l) from ho]
        rfl
      rw [hst, e1, sent_after_eq]
      have es : ser l.2.2 ++ (QuickRun.step portS coreS oA (fun x => x) chunk (absQA (Final.obs chunk stop l).1)
            (absGS (Final.obs chunk stop l).2.1) input.buttons.toNat input.power (absStop stop)).sent.toList =
          ser (Loop.step chunk CaseBlock.blk (Final.obs chunk stop l).1 (Final.obs chunk stop l).2.1 input
            (Final.obs chunk stop l).2.2 stop).2.2 := by
        unfold ser; rw [e2, hoo]
      rw [es]
      exact ih
    · rw [hq] at h
      simp only [if_true, Option.some.injEq] at h
      subst h
      show ({ h := QuickRun.headed portS coreS chunk (absStop stop) (absL l), serial := ser l.2.2 } : QuickRun.Ran) = _
      rw [ho, hoo]

/-- Where the model's loop stops: the loop head of a state of the invariant. -/
theorem loop_result {chunk : Bool} {input : Input} {stop : Stop} {f0 : UInt64} {s0 : Nat}
    {I : Final.L Ppu.Unit Ratboy.Apu.Apu → Prop} (T : TurnLinks chunk input stop f0 s0 I)
    (J : Final.L Ppu.Unit Ratboy.Apu.Apu → Prop) :
    ∀ (n : Nat) (l r : Final.L Ppu.Unit Ratboy.Apu.Apu), I l →
      (Final.engine chunk CaseBlock.blk input stop f0 s0 J).loop n l = some r →
      ∃ l', I l' ∧ r = Final.obs chunk stop l'
  | 0, _, _, _, h => by cases h
  | n + 1, l, r, hl, h => by
    simp only [Sim.Lag.loop, Final.engine] at h
    cases hq : should_stop (Final.obs chunk stop l).2.1 (Final.obs chunk stop l).2.2 stop f0 s0
    · rw [hq] at h
      simp only [Bool.false_eq_true, if_false] at h
      exact loop_result T J n _ r (T.keep l hl hq) h
    · rw [hq] at h
      simp only [if_true, Option.some.injEq] at h
      exact ⟨l, hl, h.symm⟩

/-- **lib.rt `run` without sound (`quick_whole`) is the model's `quick::run`** (`Final.quick_run_model`):
the first whole cycle, the loop, `settle`. -/
theorem quick_whole_link {chunk : Bool} {input : Input} {stop : Stop} {I : Final.L Ppu.Unit Ratboy.Apu.Apu → Prop}
    (q0 : Loop.Quick) (g : U) (out : Output)
    (up : GbMachine.GbCore PpuState.PpuState ApuState.ApuCore → GbMachine.GbCore PpuState.PpuState ApuState.ApuCore)
    (T : TurnLinks chunk input stop g.counters.frames out.serial.length I)
    (fin : ∀ l, I l → QuickStep.settle portS coreS chunk (absQA (Final.obs chunk stop l).1)
        (absGS (Final.obs chunk stop l).2.1) =
      QuickStep.both (absQA (Loop.settle chunk (Final.obs chunk stop l).1 (Final.obs chunk stop l).2.1).1)
        (absGS (Loop.settle chunk (Final.obs chunk stop l).1 (Final.obs chunk stop l).2.1).2))
    (h1 : GbCycle.cycle_video portS coreS oA up (absGS g) input.buttons.toNat input.power chunk =
      absGS (Loop.whole input g out).1)
    (h2 : Sent out (Loop.whole input g out).2
      (GbCycle.cycle_video_sent portS coreS up (absGS g) input.buttons.toNat input.power chunk))
    (hI : I (Loop.resynced q0 (Loop.whole input g out).1, (Loop.whole input g out).1, (Loop.whole input g out).2))
    (fuel : Nat) (hf : fuel ≤ 18446744073709551615) (t : U × Output)
    (hq : Final.quick_run_model chunk CaseBlock.blk (fun _ => True) q0 g input out stop fuel = some t) :
    (QuickRun.quick_whole portS coreS oA up (absIn chunk input stop g.counters.frames out.serial.length)
        (absQA q0) (absGS g) (ser out)).h.gb = absGS t.1 ∧
    (QuickRun.quick_whole portS coreS oA up (absIn chunk input stop g.counters.frames out.serial.length)
        (absQA q0) (absGS g) (ser out)).serial = ser t.2 := by
  unfold Final.quick_run_model at hq
  dsimp only at hq
  obtain ⟨r, hr⟩ : ∃ r, (Final.engine chunk CaseBlock.blk input stop g.counters.frames out.serial.length
      (fun _ => True)).loop fuel (Loop.resynced q0 (Loop.whole input g out).1, (Loop.whole input g out).1,
        (Loop.whole input g out).2) = some r := by
    cases e : (Final.engine chunk CaseBlock.blk input stop g.counters.frames out.serial.length
      (fun _ => True)).loop fuel (Loop.resynced q0 (Loop.whole input g out).1, (Loop.whole input g out).1,
        (Loop.whole input g out).2) with
    | none => rw [e] at hq; cases hq
    | some r => exact ⟨r, rfl⟩
  rw [hr] at hq
  simp only [Option.some.injEq] at hq
  subst hq
  have rl := rloop_link T (fun _ => True) fuel _ r hI hr 18446744073709551615 hf
  obtain ⟨l', hl', rfl⟩ := loop_result T (fun _ => True) fuel _ r hI hr
  have hfirst : QuickRun.first portS coreS oA up (absIn chunk input stop g.counters.frames out.serial.length)
      (absQA q0) (absGS g) = absL (Loop.resynced q0 (Loop.whole input g out).1, (Loop.whole input g out).1,
        (Loop.whole input g out).2) := by
    show QuickStep.both (QuickStep.resynced_q (absQA q0) (GbCycle.cycle_video portS coreS oA up (absGS g) input.buttons.toNat input.power chunk))
      (GbCycle.cycle_video portS coreS oA up (absGS g) input.buttons.toNat input.power chunk) = _
    rw [h1, ← LinkStep.resynced_abs]
    rfl
  have hser : GbBusMachine.sent_after (ser out)
      (GbCycle.cycle_video_sent portS coreS up (absGS g) input.buttons.toNat input.power chunk) =
      ser (Loop.whole input g out).2 := by
    rw [sent_after_eq]; unfold ser; rw [h2]
  have e : QuickRun.quick_whole portS coreS oA up (absIn chunk input stop g.counters.frames out.serial.length)
        (absQA q0) (absGS g) (ser out) =
      QuickRun.settled_ran portS coreS chunk (QuickRun.rloop portS coreS oA (fun x => x)
        (absIn chunk input stop g.counters.frames out.serial.length) 18446744073709551615
        (ser (Loop.whole input g out).2) (absL (Loop.resynced q0 (Loop.whole input g out).1,
          (Loop.whole input g out).1, (Loop.whole input g out).2))) := by
    unfold QuickRun.quick_whole
    rw [← hser, ← hfirst]
    rfl
  rw [e, rl]
  refine ⟨?_, rfl⟩
  show (QuickStep.settle portS coreS chunk (absQA (Final.obs chunk stop l').1) (absGS (Final.obs chunk stop l').2.1)).gb = _
  rw [fin l' hl']
  rfl

/-! ## `slow_run` -/

/-- The per-cycle links `sloop_link` rests on, under an invariant `R` of the reference states. -/
structure RefLinks (chunk : Bool) (input : Input) (stop : Stop) (f0 : UInt64) (s0 : Nat)
    (R : U × Output → Prop) : Prop where
  stp : ∀ s, R s → QuickStep.should_stop coreS oA (absGS s.1) s.2.serial.length (absStop stop) f0.toNat s0 =
    should_stop s.1 s.2 stop f0 s0
  step : ∀ s, R s → should_stop s.1 s.2 stop f0 s0 = false →
    GbCycle.cycle_video portS coreS oA (fun x => x) (absGS s.1) input.buttons.toNat input.power chunk =
      absGS (Loop.whole input s.1 s.2).1 ∧
    Sent s.2 (Loop.whole input s.1 s.2).2
      (GbCycle.cycle_video_sent portS coreS (fun x => x) (absGS s.1) input.buttons.toNat input.power chunk)
  keep : ∀ s, R s → should_stop s.1 s.2 stop f0 s0 = false → R (Final.ref input s)

/-- **lib.rt `slow_run`'s loop is `Gb::cycle` until the stop condition** (`Sim.refLoop`). -/
theorem sloop_link {chunk : Bool} {input : Input} {stop : Stop} {f0 : UInt64} {s0 : Nat}
    {R : U × Output → Prop} (K : RefLinks chunk input stop f0 s0 R) :
    ∀ (n : Nat) (s t : U × Output), R s →
      Sim.refLoop (Final.ref input) (Final.refStop stop f0 s0) n s = some t →
      ∀ fuel, n ≤ fuel →
        QuickRun.sloop portS coreS oA (fun x => x) (absIn chunk input stop f0 s0) fuel (ser s.2) (absGS s.1) =
          { gb := absGS t.1, serial := ser t.2 }
  | 0, _, _, _, h, _, _ => by cases h
  | n + 1, s, t, hs, h, fuel, hf => by
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hst := K.stp s hs
    unfold QuickRun.sloop
    show (match QuickStep.should_stop coreS oA (absGS s.1) (ser s.2).length (absStop stop) f0.toNat s0 with
      | true => _ | false => _) = _
    rw [show (ser s.2).length = s.2.serial.length from List.length_map _, hst]
    simp only [Sim.refLoop, Final.refStop] at h
    cases hq : should_stop s.1 s.2 stop f0 s0
    · simp only [hq, Bool.false_eq_true, if_false] at h
      obtain ⟨e1, e2⟩ := K.step s hs hq
      have ih := sloop_link K n _ t (K.keep s hs hq) h f (by omega)
      show QuickRun.sloop portS coreS oA (fun x => x) (absIn chunk input stop f0 s0) f
        (GbBusMachine.sent_after (ser s.2) (GbCycle.cycle_video_sent portS coreS (fun x => x) (absGS s.1)
          input.buttons.toNat input.power chunk))
        (GbCycle.cycle_video portS coreS oA (fun x => x) (absGS s.1) input.buttons.toNat input.power chunk) = _
      rw [e1, sent_after_eq]
      have es : ser s.2 ++ (GbCycle.cycle_video_sent portS coreS (fun x => x) (absGS s.1)
          input.buttons.toNat input.power chunk).toList = ser (Loop.whole input s.1 s.2).2 := by
        unfold ser; rw [e2]
      rw [es]
      exact ih
    · simp only [hq, if_true, Option.some.injEq] at h
      subst h
      rfl

/-- **lib.rt `slow_run` is the model's** (`Final.slow_run_model`). -/
theorem slow_run_link {chunk : Bool} {input : Input} {stop : Stop} {R : U × Output → Prop}
    (g : U) (out : Output)
    (up : GbMachine.GbCore PpuState.PpuState ApuState.ApuCore → GbMachine.GbCore PpuState.PpuState ApuState.ApuCore)
    (K : RefLinks chunk input stop g.counters.frames out.serial.length R)
    (h1 : GbCycle.cycle_video portS coreS oA up (absGS g) input.buttons.toNat input.power chunk =
      absGS (Loop.whole input g out).1)
    (h2 : Sent out (Loop.whole input g out).2
      (GbCycle.cycle_video_sent portS coreS up (absGS g) input.buttons.toNat input.power chunk))
    (hR : R (Loop.whole input g out))
    (fuel : Nat) (hf : fuel ≤ 18446744073709551615) (t : U × Output)
    (hq : Final.slow_run_model g input out stop fuel = some t) :
    QuickRun.slow_run portS coreS oA up (absIn chunk input stop g.counters.frames out.serial.length) (absGS g) (ser out) =
      { gb := absGS t.1, serial := ser t.2 } := by
  unfold Final.slow_run_model at hq
  dsimp only at hq
  have hser : GbBusMachine.sent_after (ser out)
      (GbCycle.cycle_video_sent portS coreS up (absGS g) input.buttons.toNat input.power chunk) =
      ser (Loop.whole input g out).2 := by
    rw [sent_after_eq]; unfold ser; rw [h2]
  have e : QuickRun.slow_run portS coreS oA up (absIn chunk input stop g.counters.frames out.serial.length) (absGS g) (ser out) =
      QuickRun.sloop portS coreS oA (fun x => x) (absIn chunk input stop g.counters.frames out.serial.length)
        18446744073709551615 (ser (Loop.whole input g out).2) (absGS (Loop.whole input g out).1) := by
    unfold QuickRun.slow_run
    rw [← hser, ← h1]
    rfl
  rw [e]
  exact sloop_link K fuel _ t hR hq _ hf

/-! ## `slow_run`'s sound samples -/

/-- The sound sample list a whole `Gb::cycle` leaves (`QuickRun.sampled`), on the model's state. -/
def sampledL (input : Input) (g : U) (a : List ApuState.ApuLevels) : List ApuState.ApuLevels :=
  if input.power then a ++ [ApuIface.apu_levels (Ratboy.Apu.absApu g.apu)] else a

/-- The samples along the reference loop (`Sim.refLoop`), one per whole cycle with the power on. -/
def refAudio (input : Input) (stop : Stop) (f0 : UInt64) (s0 : Nat) :
    Nat → U × Output → List ApuState.ApuLevels → List ApuState.ApuLevels
  | 0, _, a => a
  | n + 1, s, a =>
    if Final.refStop stop f0 s0 s then a
    else refAudio input stop f0 s0 n (Final.ref input s) (sampledL input (Final.ref input s).1 a)

theorem sampled_abs (input : Input) (g : U) (a : List ApuState.ApuLevels) :
    QuickRun.sampled input.power (absGS g) a = sampledL input g a := by
  unfold QuickRun.sampled sampledL
  cases input.power <;> rfl

/-- **lib.rt `slow_run`'s sound samples are the reference loop's.** -/
theorem sloop_audio_link {chunk : Bool} {input : Input} {stop : Stop} {f0 : UInt64} {s0 : Nat}
    {R : U × Output → Prop} (K : RefLinks chunk input stop f0 s0 R) :
    ∀ (n : Nat) (s t : U × Output), R s →
      Sim.refLoop (Final.ref input) (Final.refStop stop f0 s0) n s = some t →
      ∀ fuel, n ≤ fuel → ∀ a,
        QuickRun.sloop_audio portS coreS oA (fun x => x) (absIn chunk input stop f0 s0) fuel (ser s.2) (absGS s.1) a =
          refAudio input stop f0 s0 n s a
  | 0, _, _, _, h, _, _, _ => by cases h
  | n + 1, s, t, hs, h, fuel, hf, a => by
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hst := K.stp s hs
    unfold QuickRun.sloop_audio
    show (match QuickStep.should_stop coreS oA (absGS s.1) (ser s.2).length (absStop stop) f0.toNat s0 with
      | true => _ | false => _) = _
    rw [show (ser s.2).length = s.2.serial.length from List.length_map _, hst]
    simp only [Sim.refLoop, Final.refStop] at h
    cases hq : should_stop s.1 s.2 stop f0 s0
    · simp only [hq, Bool.false_eq_true, if_false] at h
      have er : refAudio input stop f0 s0 (n + 1) s a =
          refAudio input stop f0 s0 n (Final.ref input s) (sampledL input (Final.ref input s).1 a) := by
        show (if Final.refStop stop f0 s0 s then a else _) = _
        simp only [Final.refStop, hq, Bool.false_eq_true, if_false]
      rw [er]
      obtain ⟨e1, e2⟩ := K.step s hs hq
      have ih := sloop_audio_link K n _ t (K.keep s hs hq) h f (by omega)
      show QuickRun.sloop_audio portS coreS oA (fun x => x) (absIn chunk input stop f0 s0) f
        (GbBusMachine.sent_after (ser s.2) (GbCycle.cycle_video_sent portS coreS (fun x => x) (absGS s.1)
          input.buttons.toNat input.power chunk))
        (GbCycle.cycle_video portS coreS oA (fun x => x) (absGS s.1) input.buttons.toNat input.power chunk)
        (QuickRun.sampled input.power
          (GbCycle.cycle_video portS coreS oA (fun x => x) (absGS s.1) input.buttons.toNat input.power chunk) a) = _
      rw [e1, sent_after_eq, sampled_abs]
      have es : ser s.2 ++ (GbCycle.cycle_video_sent portS coreS (fun x => x) (absGS s.1)
          input.buttons.toNat input.power chunk).toList = ser (Loop.whole input s.1 s.2).2 := by
        unfold ser; rw [e2]
      rw [es]
      exact ih _
    · show a = (if Final.refStop stop f0 s0 s then a else _)
      simp only [Final.refStop, hq, if_true]

/-- **lib.rt `slow_run`'s sound samples, from its start**: the first cycle's, then the loop's. -/
theorem slow_audio_link {chunk : Bool} {input : Input} {stop : Stop} {R : U × Output → Prop}
    (g : U) (out : Output)
    (up : GbMachine.GbCore PpuState.PpuState ApuState.ApuCore → GbMachine.GbCore PpuState.PpuState ApuState.ApuCore)
    (K : RefLinks chunk input stop g.counters.frames out.serial.length R)
    (h1 : GbCycle.cycle_video portS coreS oA up (absGS g) input.buttons.toNat input.power chunk =
      absGS (Loop.whole input g out).1)
    (h2 : Sent out (Loop.whole input g out).2
      (GbCycle.cycle_video_sent portS coreS up (absGS g) input.buttons.toNat input.power chunk))
    (hR : R (Loop.whole input g out))
    (fuel : Nat) (hf : fuel ≤ 18446744073709551615) (t : U × Output)
    (hq : Final.slow_run_model g input out stop fuel = some t) (a : List ApuState.ApuLevels) :
    QuickRun.slow_audio portS coreS oA up (absIn chunk input stop g.counters.frames out.serial.length) (absGS g)
        (ser out) a =
      refAudio input stop g.counters.frames out.serial.length fuel (Loop.whole input g out)
        (sampledL input (Loop.whole input g out).1 a) := by
  unfold Final.slow_run_model at hq
  dsimp only at hq
  have hser : GbBusMachine.sent_after (ser out)
      (GbCycle.cycle_video_sent portS coreS up (absGS g) input.buttons.toNat input.power chunk) =
      ser (Loop.whole input g out).2 := by
    rw [sent_after_eq]; unfold ser; rw [h2]
  unfold QuickRun.slow_audio
  show QuickRun.sloop_audio portS coreS oA (fun x => x) _ 18446744073709551615
    (GbBusMachine.sent_after (ser out) (GbCycle.cycle_video_sent portS coreS up (absGS g)
      input.buttons.toNat input.power chunk))
    (GbCycle.cycle_video portS coreS oA up (absGS g) input.buttons.toNat input.power chunk)
    (QuickRun.sampled input.power (GbCycle.cycle_video portS coreS oA up (absGS g) input.buttons.toNat input.power chunk) a) = _
  rw [hser, h1, sampled_abs]
  exact sloop_audio_link K fuel _ t hR hq _ hf _

end Ratboy.Quick.LinkRun
