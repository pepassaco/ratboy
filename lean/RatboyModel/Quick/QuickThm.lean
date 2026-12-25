/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.AssembleRun
/-! # quick = cycle, generic in the PPU and APU

`quick_eq_cycle_x`: `quick::run` (`Final.quick_run_model` over `CaseBlock.blk`, the model of
block.rt `run`) returns exactly what `slow_run` returns, for any PPU and APU satisfying quick's
laws (`Cases.Env`, `BehindCase.BodyLaws`, `CaseIo.IoLaws`, ...) and any start state whose first
`Gb::cycle` ends in a state of the reference invariant `Sane`. `slow_of_quick_x` is the converse.
The loop invariant is `Cases.InvX`; the cases are `AssembleRun.casesL`; this file proves the
invariant after the first whole cycle (`init_x`).

`quick_run_model` does not read its `Inv` argument (it is a ghost for `Sim`), so the theorems are
stated for `quick_run`, the model with the trivial invariant. -/

namespace Ratboy.Quick.QuickThm

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Quick.Behind Ratboy.Quick.Lib Ratboy.Quick.Loop
  Ratboy.Quick.Assembly

variable {P A : Type} [LibPpu P] [QuickApu A]

/-- lib.rt `run` (with block.rt `run`), bounded by `fuel` loop turns. -/
def quick_run (chunk : Bool) (q0 : Quick) (gb : Gb P A) (input : Input) (out : Output) (stop : Stop)
    (fuel : Nat) : Option (Gb P A × Output) :=
  Final.quick_run_model chunk CaseBlock.blk (fun _ => True) q0 gb input out stop fuel

/-- A lagging engine's loop reads only `obs`, `qstop` and `qstep`. -/
theorem loop_congr {S L : Type} (q q' : Sim.Lag S L) (h1 : q.obs = q'.obs) (h2 : q.qstop = q'.qstop)
    (h3 : q.qstep = q'.qstep) : ∀ (fuel : Nat) (l : L), q.loop fuel l = q'.loop fuel l
  | 0, _ => rfl
  | fuel + 1, l => by
    simp only [Sim.Lag.loop, h1, h2, h3]
    split
    · rfl
    · exact loop_congr q q' h1 h2 h3 fuel _

/-- The ghost invariant of `quick_run_model` is not read. -/
theorem quick_run_model_inv (chunk : Bool) (blk : Blk P A) (I J : Final.L P A → Prop) (q0 : Quick)
    (gb : Gb P A) (input : Input) (out : Output) (stop : Stop) (fuel : Nat) :
    Final.quick_run_model chunk blk I q0 gb input out stop fuel =
      Final.quick_run_model chunk blk J q0 gb input out stop fuel := by
  unfold Final.quick_run_model
  dsimp only
  rw [loop_congr (Final.engine chunk blk input stop gb.counters.frames out.serial.length I)
    (Final.engine chunk blk input stop gb.counters.frames out.serial.length J) rfl rfl rfl]

/-- Everything the cases take from the PPU, the APU and the reachable machine, in one place. -/
structure Hyps (chunk : Bool) (input : Input) (stop : Stop) (Good Idle Owned Sane : Gb P A → Prop)
    (Caught : P → Prop) (Pre : Gb P A → Prop) : Prop where
  env : Cases.Env chunk input stop Good Idle Owned Sane
  body : BehindCase.BodyLaws Good Pre
  /-- The behind M-cycle's premise holds on the reachable consoles (sound unit and tick phase swapped). -/
  pre_ok : ∀ (g : Gb P A) (a : A) (ph : UInt8), Sane g → g.counters.ticks.toNat < 2 ^ 59 - 2 ^ 18 →
    Pre (Assembly.tail { g with apu := a, tick_phase := ph })
  io : CaseIo.IoLaws Good Idle Caught
  /-- Reachable consoles are caught up at lag 0. -/
  hcs : ∀ g : Gb P A, Sane g → g.counters.ticks.toNat < 2 ^ 59 - 2 ^ 18 → Caught g.ppu
  put : CaseBlockW.PutLaws P
  stall : CaseStallDma.StallLaws Good Idle
  dma : CaseStallDma.DmaLaws Good Owned
  vs : ∀ p : P, PpuPort.set_vram p (PpuPort.vram p) = p
  sc : ∀ g : Gb P A, Sane g → g.cpu.phase ≠ .halted → Sane (LeaveHalt.cleared g)
  peek : ∀ (p : P) (b : Bool) (a : UInt16), PpuPort.peek (DmaPpu.set_halted p b) a = PpuPort.peek p a

theorem Hyps.casesL {chunk : Bool} {input : Input} {stop : Stop} {Good Idle Owned Sane : Gb P A → Prop}
    {Caught : P → Prop} {Pre : Gb P A → Prop} (H : Hyps chunk input stop Good Idle Owned Sane Caught Pre)
    (f0 : UInt64) (s0 : Nat) :
    Assemble.CasesL chunk CaseBlock.blk input stop f0 s0 (Cases.InvX chunk Good Sane) :=
  AssembleRun.casesL chunk H.env H.body H.pre_ok H.io H.hcs H.put H.stall H.dma H.vs H.sc H.peek f0 s0

/-- **The invariant after the first whole cycle**: the console is caught up (`resynced`), so the
lagging state is the reference state. -/
theorem init_x (chunk : Bool) {input : Input} {stop : Stop} {Good Idle Owned Sane : Gb P A → Prop}
    (E : Cases.Env chunk input stop Good Idle Owned Sane) (q0 : Quick) (g : Gb P A) (out : Output)
    (hs : Sane g) (ht : g.counters.ticks.toNat < 2 ^ 59 - 2 ^ 18) :
    Cases.InvX chunk Good Sane (resynced q0 g, g, out) := by
  have sf := E.facts _ hs
  have hreal := Final.real_resynced chunk q0 g sf.flag
  exact { inv := CaseObs.resynced_inv E.quiet E.obs q0 g out sf.good ht sf.clock sf.apu,
          sane := by show Sane (real chunk _ _); rw [hreal]; exact hs,
          serial := sf.serial,
          owed := by show (0 : UInt64).toNat ≤ _; exact Nat.zero_le _ }

/-- **quick::run = slow_run** (generic). If the first `Gb::cycle` from `gb` ends in a state of the
reference invariant `Sane` below the tick bound, and `slow_run` stops within `fuel` M-cycles at `t`,
then `quick::run` returns `t`. -/
theorem quick_eq_cycle_x (chunk : Bool) {input : Input} {stop : Stop}
    {Good Idle Owned Sane : Gb P A → Prop} {Caught : P → Prop} {Pre : Gb P A → Prop}
    (H : Hyps chunk input stop Good Idle Owned Sane Caught Pre) (q0 : Quick) (gb : Gb P A) (out : Output)
    (fuel : Nat) (hs : Sane (whole input gb out).1)
    (ht : (whole input gb out).1.counters.ticks.toNat < 2 ^ 59 - 2 ^ 18)
    (t : Gb P A × Output) (href : Final.slow_run_model gb input out stop fuel = some t) :
    quick_run chunk q0 gb input out stop fuel = some t := by
  unfold quick_run
  rw [quick_run_model_inv chunk CaseBlock.blk _ (Cases.InvX chunk Good Sane)]
  exact Assemble.quick_eq_cycle_of_casesL chunk CaseBlock.blk (Cases.InvX chunk Good Sane) q0 gb input out stop
    fuel (H.casesL _ _) (init_x chunk H.env q0 _ _ hs ht) (H.env.facts _ hs).flag
    (fun _ hl => Sound.bounds hl.inv) t href

/-- **Conversely** (generic): whatever `quick::run` returns is `slow_run`'s result, for some fuel. -/
theorem slow_of_quick_x (chunk : Bool) {input : Input} {stop : Stop}
    {Good Idle Owned Sane : Gb P A → Prop} {Caught : P → Prop} {Pre : Gb P A → Prop}
    (H : Hyps chunk input stop Good Idle Owned Sane Caught Pre) (q0 : Quick) (gb : Gb P A) (out : Output)
    (fuel : Nat) (hs : Sane (whole input gb out).1)
    (ht : (whole input gb out).1.counters.ticks.toNat < 2 ^ 59 - 2 ^ 18)
    (t : Gb P A × Output) (hq : quick_run chunk q0 gb input out stop fuel = some t) :
    ∃ n, Final.slow_run_model gb input out stop (n + 1) = some t := by
  unfold quick_run at hq
  rw [quick_run_model_inv chunk CaseBlock.blk _ (Cases.InvX chunk Good Sane)] at hq
  exact Final.slow_run_of_quick_run chunk CaseBlock.blk (Cases.InvX chunk Good Sane) q0 gb input out stop fuel
    (Assemble.sound_of_casesL chunk CaseBlock.blk input stop _ _ _ (H.casesL _ _))
    (init_x chunk H.env q0 _ _ hs ht) (H.env.facts _ hs).flag
    (fun _ hl => Sound.bounds hl.inv) t hq

/-- The same from a start state of the invariant: its first cycle keeps it (`SaneRef`) and moves the
tick count by at most 8. -/
theorem quick_eq_cycle_sane (chunk : Bool) {input : Input} {stop : Stop}
    {Good Idle Owned Sane : Gb P A → Prop} {Caught : P → Prop} {Pre : Gb P A → Prop}
    (H : Hyps chunk input stop Good Idle Owned Sane Caught Pre) (q0 : Quick) (gb : Gb P A) (out : Output)
    (fuel : Nat) (hs : Sane gb) (ht : gb.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18)
    (t : Gb P A × Output) (href : Final.slow_run_model gb input out stop fuel = some t) :
    quick_run chunk q0 gb input out stop fuel = some t := by
  have h62 : gb.counters.ticks.toNat < 2 ^ 62 := by omega
  have := H.env.step_ticks gb out h62
  exact quick_eq_cycle_x chunk H q0 gb out fuel (H.env.sane gb out hs (by omega)) (by
    show (Final.ref input (gb, out)).1.counters.ticks.toNat < _; omega) t href

theorem slow_of_quick_sane (chunk : Bool) {input : Input} {stop : Stop}
    {Good Idle Owned Sane : Gb P A → Prop} {Caught : P → Prop} {Pre : Gb P A → Prop}
    (H : Hyps chunk input stop Good Idle Owned Sane Caught Pre) (q0 : Quick) (gb : Gb P A) (out : Output)
    (fuel : Nat) (hs : Sane gb) (ht : gb.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18)
    (t : Gb P A × Output) (hq : quick_run chunk q0 gb input out stop fuel = some t) :
    ∃ n, Final.slow_run_model gb input out stop (n + 1) = some t := by
  have h62 : gb.counters.ticks.toNat < 2 ^ 62 := by omega
  have := H.env.step_ticks gb out h62
  exact slow_of_quick_x chunk H q0 gb out fuel (H.env.sane gb out hs (by omega)) (by
    show (Final.ref input (gb, out)).1.counters.ticks.toNat < _; omega) t hq

end Ratboy.Quick.QuickThm
