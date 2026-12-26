/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.QuickThm
import RatboyModel.Machine.ReachLeave
import RatboyModel.Ppu.QuickBundle
import RatboyModel.Ppu.GoodOps
import RatboyModel.Ppu.GoodQuiet
import RatboyModel.Ppu.GoodObs
import RatboyModel.Ppu.GoodPower
import RatboyModel.Apu.Invariant
import RatboyModel.Machine.ReachApu
import RatboyModel.Quick.QuickPre
import RatboyModel.Quick.QuickStart
import RatboyModel.Machine.ReachPowerUp
import RatboyModel.Machine.ReachCaught
import RatboyModel.Ppu.GoodCaughtOn
import RatboyModel.Machine.ReachKeep
import RatboyModel.Ppu.GoodWrite
import RatboyModel.Ppu.GoodFlip
import RatboyModel.Ppu.GoodHdma
import RatboyModel.Ppu.GoodOam
import RatboyModel.Ppu.GoodWriteLaw
import RatboyModel.Ppu.GoodIoLaws
/-! # quick = cycle for the concrete PPU, from power-on

The generic theorem (`QuickThm`) instantiated with the display unit `Ppu.Unit`:

* `Good` is lean-ppu's `GoodPpu.Good` of the PPU, `Idle`/`Owned`/`Caught` are `Ppu.Idle`, `Ppu.Owned`,
  `Ppu.Caught`;
* the reference invariant is `SaneU input g`: machine-link's reachable-state facts `Reach.Sane`, the
  fetch boundary `Reach.FinOk`, the PPU invariant `Good`, the sound unit's `Apu.WF`, the LY event
  near at double speed (`GoodLy.G 4`) and run-thm's `ReachRun.RunInv`;
* the start is `start cart boot init config r`: `Machine.power_on` with the picture switched on
  (`r = true`, the console as built) or off (`r = false`, headless).

`quick_eq_cycle_power_on`: for every cartridge, boot ROM, power-on data, model, render setting,
input, stop condition below 2^58 ticks and fuel, `quick::run` from power-on returns what `slow_run`
returns. `quick_eq_cycle_sane` is the same from any start state satisfying `SaneU` below 2^58 ticks.

No PPU, APU or machine fact is a hypothesis: every law quick needs is proved for these units. -/

/-! ## The fetch boundary with any output so far

machine-link's `fin_first`/`fin_cycle` are stated for `Machine.cycle`, which starts the M-cycle with
an empty `Output`; quick's first cycle continues the caller's output. The same proofs, with `out`. -/

namespace Ratboy.Machine.Reach

open Ratboy.Gb Ratboy.Machine.FlipKeep

section Out
variable {P A : Type} [MachinePpu P] [MachineApu A]

theorem first_fin_out (g : Gb P A) (out : Gb.Output) (h1 : g.stall = 0) (h2 : g.hdma = {}) (h3 : g.stop_mode = false)
    (h4 : g.cpu.phase = .fetch) (h5 : (DmaPpu.take_hdma_request g.ppu).2 = false) :
    Fin (Clock.m_cycle g out).1.cpu := by
  let x : Gb P A := { g with counters := { g.counters with cycles := g.counters.cycles + 1 } }
  have j : (joypad_update x).stall = 0 ∧ (joypad_update x).hdma = {} ∧
      (joypad_update x).stop_mode = false ∧ (joypad_update x).cpu.phase = .fetch ∧
      (joypad_update x).ppu = g.ppu := by
    unfold joypad_update
    dsimp only
    repeat' split
    all_goals exact ⟨h1, h2, h3, h4, rfl⟩
  have pr : (Clock.prologue g).stall = 0 ∧ (Clock.prologue g).hdma.copying = false ∧
      (Clock.prologue g).hdma.request = .None ∧ (Clock.prologue g).cpu.phase = .fetch := by
    have e : Clock.prologue g = Gb.Hdma.track_halt (joypad_update x) := by
      show Gb.Hdma.track_halt (Gb.Speed.stop_wake (joypad_update x)) = _
      unfold Gb.Speed.stop_wake
      rw [j.2.2.1]
      rfl
    rw [e]
    generalize joypad_update x = y at j ⊢
    obtain ⟨a, b, _, d, f⟩ := j
    have r : (DmaPpu.take_hdma_request y.ppu).2 = false := f ▸ h5
    have po : Gb.Hdma.poll y = { y with ppu := (DmaPpu.take_hdma_request y.ppu).1 } := by
      unfold Gb.Hdma.poll Gb.Hdma.take_request
      dsimp only
      rw [r]
      rfl
    have nh : held ({ y with ppu := (DmaPpu.take_hdma_request y.ppu).1 } : Gb P A) = false := by
      unfold held
      show (y.cpu.phase == .halted || (y.cpu.phase == .stopped && _)) = false
      rw [d]
      rfl
    have w : y.hdma.was_halted = false := by rw [b]
    unfold Gb.Hdma.track_halt
    dsimp only
    rw [po, nh]
    simp only [w, Bool.false_and, Bool.and_false, Bool.not_false, Bool.false_eq_true, if_false]
    refine ⟨a, ?_, ?_, d⟩
    · show y.hdma.copying = false
      rw [b]
    · show y.hdma.request = .None
      rw [b]
  have body : Fin (Clock.m_cycle_body g out).1.cpu ∧ (Clock.m_cycle_body g out).2.2 = true := by
    unfold Clock.m_cycle_body
    dsimp only
    generalize Clock.prologue g = h at pr ⊢
    obtain ⟨a, b, c, d⟩ := pr
    have early : (Clock.dmg_early_wake h).hdma = h.hdma ∧ (Clock.dmg_early_wake h).cpu = h.cpu := by
      unfold Clock.dmg_early_wake
      have n : (!(h.cpu.phase == .halted)) = true := by rw [d]; rfl
      rw [if_pos n]
      exact ⟨rfl, rfl⟩
    have ns : Clock.serves (Clock.dmg_early_wake h) = false := by
      unfold Clock.serves
      rw [early.1, c]
      rfl
    rw [b, a]
    simp only [Bool.false_eq_true, if_false, UInt32.lt_irrefl, gt_iff_lt, ns]
    exact ⟨access_fin _ _, trivial⟩
  unfold Clock.m_cycle
  generalize Clock.m_cycle_body g out = q at body ⊢
  obtain ⟨h, o, ran⟩ := q
  dsimp only at body ⊢
  show Fin (if ran then Clock.run_t Clock.M_T h else Clock.m_cycle_hdma h).cpu
  rw [body.2, if_pos rfl, (Clock.ticked_run_t _ _).cpu]
  exact body.1

theorem start_fin_out (g : Gb P A) (out : Gb.Output) (h : Start g) : Fin (Clock.m_cycle g out).1.cpu := by
  rcases h with h | ⟨a, b, c, d, e⟩
  · exact m_cycle_fin g _ h
  · exact first_fin_out g out a b c d e

end Out

section OutUnit
variable {A : Type} [MachineApu A]

/-- `fin_cycle_start` with any output so far. -/
theorem fin_cycle_start_out (g : Gb Ppu.Unit A) (i : Input) (out : Gb.Output)
    (h : g.powered = true → Start g) (hi : i.power = true) :
    (Gb.cycle Clock.m_cycle g i out).1.powered = true ∧ Fin (Gb.cycle Clock.m_cycle g i out).1.cpu := by
  let y : Gb Ppu.Unit A := { g with joypad := { g.joypad with buttons := i.buttons } }
  have r : (settle y i.power).2 = true := by
    unfold settle
    rw [hi]
    split <;> rfl
  have e : (Gb.cycle Clock.m_cycle g i out).1 = (Clock.m_cycle (settle y i.power).1 out).1 := by
    unfold Ratboy.Gb.cycle
    dsimp only
    show (match settle y i.power with
      | (gb, run) => if run = true then Clock.m_cycle gb out else (off_cycle gb, out)).1 = _
    generalize settle y i.power = q at r ⊢
    obtain ⟨k, run⟩ := q
    dsimp only at r ⊢
    rw [r]
    rfl
  have q : (settle y i.power).1 = if y.powered then y else power_up y := by
    unfold settle
    rw [hi]
    cases y.powered <;> rfl
  rw [e]
  refine ⟨?_, ?_⟩
  · rw [Ratboy.Machine.m_cycle_powered, Ratboy.Machine.settle_powered, hi]
  · apply start_fin_out
    rw [q]
    show Start (if g.powered then y else power_up y)
    cases p : g.powered
    · exact power_up_start y
    · exact h p

/-- **`FinOk` is kept by every cycle**, with any output so far. -/
theorem fin_cycle_out (g : Gb Ppu.Unit A) (i : Input) (out : Gb.Output) (h : FinOk i g) :
    FinOk i (Gb.cycle Clock.m_cycle g i out).1 :=
  fun hi => fin_cycle_start_out g i out (fun _ => .inl (h hi).2) hi

end OutUnit

end Ratboy.Machine.Reach

/-! ## The concrete instantiation -/

namespace Ratboy.Quick.QuickUnit

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Quick.Behind Ratboy.Quick.Lib Ratboy.Quick.Loop Ratboy.Ppu
open Ratboy.Machine hiding Output

/-- The sound unit: lean-apu's `Apu` (its `QuickApu` instance runs `Apu::run`). -/
abbrev A := Ratboy.Apu.Apu

/-- The sound unit's invariant is closed under the console's operations (lean-apu). -/
theorem apu_closed : Reach.ApuClosed (A := A) Ratboy.Apu.Apu.WF where
  power_on _ _ := Ratboy.Apu.Apu.WF_with_model _ _
  handover _ e c h := Ratboy.Apu.Apu.WF_boot_handover_after h e c
  write _ addr v h := Ratboy.Apu.Apu.WF_write h addr v
  div_reset _ h := Ratboy.Apu.Apu.WF_div_reset h
  tick _ h := Ratboy.Apu.Apu.WF_tick h
  speed _ b h := Ratboy.Apu.Apu.WF_set_double_speed h b

/-- The PPU invariant on the console. -/
abbrev G (gb : Gb Ppu.Unit A) : Prop := GoodPpu.Good gb.ppu

/-- **The reference invariant**: machine-link's reachable-state facts, the fetch boundary (with the
power on), and lean-ppu's display-unit invariant. -/
structure SaneU (input : Input) (g : Gb Ppu.Unit A) : Prop where
  sane : Reach.Sane g
  fin : Reach.FinOk input g
  good : GoodPpu.Good g.ppu
  wf : g.apu.WF
  ly : GoodLy.G 4 g.ppu
  run : ReachRun.RunInv g
  caught : Caught g.ppu

/-- The start: `Gb::power_on`, with the picture on (`r = true`) or off (`r = false`, headless). -/
def start (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn) (r : Bool) : Gb Ppu.Unit A :=
  let g : Gb Ppu.Unit A := Ratboy.Gb.power_on cart boot init config
  { g with ppu := g.ppu.map (Ppu.set_render · r) }

/-- `Machine.power_on` is `Gb::power_on`. -/
theorem start_eq (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn) (r : Bool) :
    start cart boot init config r =
      let g : Gb Ppu.Unit A := Machine.power_on cart boot init config
      { g with ppu := g.ppu.map (Ppu.set_render · r) } := rfl

/-- The four LCD-register operations keep `Good` (lcd-good, good-dma). -/
theorem real_laws : Link.Real.Laws where
  write u a v g room h2 hG := GoodPpu.good_write u a v g room (fun _ => h2) hG
  enable_hdma := GoodPpu.good_enable_hdma
  set_oam_dma := GoodPpu.good_set_oam_dma
  set_double_speed := GoodPpu.good_set_double_speed

/-- `Apu::run` is that many ticks on well-formed units (lean-apu). -/
theorem apu_bulk : Behind.BulkApu A where
  run a n w := Ratboy.Apu.Apu.bulk a w n
  tick _ w := Ratboy.Apu.Apu.WF_tick w

/-- **The M-cycle body's laws** (good-body). -/
theorem body_laws : BehindCase.BodyLaws (P := Ppu.Unit) (A := A) G BodyLaws.Pre where
  keep_flag := BodyLaws.keep_flag
  good_body g out hg hp := BodyLaws.good_body real_laws g out hg hp
  cc_body := BodyLaws.cc_body
  serial_body g out h := BodyLaws.serial_body g out h
  map_body g out w := by
    obtain ⟨b, c, m, v, wr⟩ := BodyLaws.map_body g out w
    exact ⟨b, fun a => by rw [c], by unfold wram_index; rw [m, v, wr]⟩
  apu_body g out h := Reach.body_apu apu_closed g out h

/-- `Good` at the start, picture on or off. -/
theorem good_start (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn)
    (r : Bool) : GoodPpu.Good (start cart boot init config r).ppu :=
  GoodPpu.good_set_render _ r (GoodPpu.good_power_on (A := A) GoodPpu.write_law cart boot init config)

/-! ### The reachable machine gives the cases' facts -/

theorem facts (input : Input) (g : Gb Ppu.Unit A) (h : SaneU input g) : Cases.SaneFacts G Idle Owned g where
  halted_pins := h.sane.inv.halted
  ack := h.sane.inv.ack
  idle := h.sane.idle
  rom := h.sane.inv.rom
  own := fun hr hs hp hrend => by
    refine ⟨hrend, ?_⟩
    cases ho : g.ppu.ppu.oam_dma
    · rcases h.sane.pending hr ho with h1 | h1
      · exact absurd hs h1
      · exact absurd hp (by have := UInt8.le_iff_toNat_le.mp h1; simp only [UInt8.toNat_ofNat] at this; omega)
    · rfl
  istep := fun hp => by have := (h.sane.inv.step.int hp).1; omega
  wrchk := fun a v hn => by
    cases hc : halt_checking g.cpu
    · rfl
    · unfold halt_checking at hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact absurd hn (h.sane.inv.step.wr hc.1.1 hc.1.2 a v)
  good := h.good
  clock := by have := h.sane.clock; unfold Reach.ClockOk at this; omega
  serial := fun a => (h.sane.serial a).1
  flag := by
    show { g with ppu := DmaPpu.set_halted g.ppu (held g) } = g
    have e : held g = g.ppu.ppu.cpu_halted := h.sane.flag.symm
    rw [e]
    rfl
  apu := h.wf

/-- **`Gb::cycle` keeps `SaneU`** below the tick bound. -/
theorem sane_ref (input : Input) : Cases.SaneRef input (SaneU input) :=
  fun g out h room =>
    have c := ReachRun.cycle_keeps g input out h.sane h.run h.good h.ly room
    { sane := Reach.cycle_sane input g out (by omega) h.sane, fin := Reach.fin_cycle_out g input out h.fin,
      good := c.2.1, wf := Reach.cycle_apu apu_closed g input out h.sane.serial h.wf, ly := c.2.2.1,
      run := c.2.2.2, caught := Reach.cycle_caught g input out h.sane h.caught c.1 room }

/-- `leave_halt`'s clearing keeps `SaneU`. -/
theorem sane_cleared (input : Input) (g : Gb Ppu.Unit A) (h : SaneU input g) :
    SaneU input (LeaveHalt.cleared g) := by
  have e1 : (LeaveHalt.cleared g).ppu = g.ppu := by
    unfold LeaveHalt.cleared; cases g.hdma.was_halted <;> rfl
  have e2 : (LeaveHalt.cleared g).apu = g.apu := by
    unfold LeaveHalt.cleared; cases g.hdma.was_halted <;> rfl
  have hg : GoodPpu.Good (LeaveHalt.cleared g).ppu := by rw [e1]; exact h.good
  have hw : (LeaveHalt.cleared g).apu.WF := by rw [e2]; exact h.wf
  have hl : GoodLy.G 4 (LeaveHalt.cleared g).ppu := by rw [e1]; exact h.ly
  have hc : Caught (LeaveHalt.cleared g).ppu := by rw [e1]; exact h.caught
  exact ⟨Reach.sane_cleared g h.sane, Reach.finOk_cleared input g h.fin, hg, hw, hl, QuickPre.run_cleared g h.run, hc⟩

/-- HBlank DMA stays off behind (as in `Ppu.quick_laws`). -/
theorem hdma_laws : Laws.HdmaLaws Ppu.Unit A :=
  { en_run_t := en_run_t, en_halted := en_halted, rq_run_t := rq_run_t, rq_halted := rq_halted,
    rq_flag := fun u h => by
      have h' : u.ppu.hdma_request = false := h
      refine Prod.ext ?_ h'
      show ({ u with ppu := { u.ppu with hdma_request := false } } : Ppu.Unit) = u
      rw [← h'] }

/-- **The cases' environment** for the concrete PPU. -/
theorem env (chunk : Bool) (input : Input) (stop : Stop) (hst : stop.ticks.toNat ≤ 2 ^ 58) :
    Cases.Env chunk input stop G Idle Owned (SaneU input) where
  law := Ppu.laws GoodPpu.Good GoodPpu.good_set_halted GoodBulk.bulk' apu_bulk
  hdma := hdma_laws
  back := back_laws
  quiet := Ppu.quiets
  obs := GoodPpu.obs_laws_good
  facts := facts input
  sane := sane_ref input
  ticks23 := by omega
  vidle _ _ h := h
  vown _ _ h := h
  step_ticks g out h := Reach.step_ticks input g out h
  vrq _ _ := rfl
  lyt g hg hcc hlcd := by
    change g.ppu.ppu.ly_time.toNat ≤ g.ppu.ppu.cc.toNat + 1000
    have := ((hg.2 hcc).tm hlcd).soon
    unfold CatchUp.stepN at this
    split at this <;> omega
  fin g hs hi _ hph := by
    obtain ⟨_, hf⟩ := hs.fin hi
    obtain ⟨a, b, c⟩ := Reach.fin_boundary hs.sane.inv hf hph
    show { g.cpu with next := .read g.cpu.pc, idu_addr := some g.cpu.pc, phase := .fetch, step := 0 } = g.cpu
    rw [← a, ← b, ← c, ← hph]

/-- **All of quick's hypotheses** for the concrete PPU. -/
theorem hyps (chunk : Bool) (input : Input) (stop : Stop) (hst : stop.ticks.toNat ≤ 2 ^ 58) :
    QuickThm.Hyps chunk input stop G Idle Owned (SaneU input) Caught BodyLaws.Pre where
  env := env chunk input stop hst
  body := body_laws
  pre_ok g a ph h ht := QuickPre.pre_ok g a ph h.sane h.run h.ly ht
  io := GoodPpu.io_laws_good
  hcs g h _ := h.caught
  put := put_laws
  stall := stall_laws GoodPpu.Good (fun u => u.ppu.oam_dma = false)
  dma := dma_laws G (fun gb i v h => GoodPpu.good_dma_write gb.ppu i v h)
  vs _ := rfl
  sc g h _ := sane_cleared input g h
  peek := peek_halted_unit

/-! ### Power-on -/

theorem set_render_keeps (p : Ppu) (r : Bool) :
    (Ppu.set_render p r).cpu_halted = p.cpu_halted ∧ (Ppu.set_render p r).oam_dma = p.oam_dma ∧
      (Ppu.set_render p r).cc = p.cc ∧ (Ppu.set_render p r).hdma_request = p.hdma_request := by
  unfold Ppu.set_render
  dsimp only
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- `Sane` at the start, picture on or off. -/
theorem sane_start (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn) (r : Bool) :
    Reach.Sane (start cart boot init config r) := by
  have s := Reach.power_on_sane (A := A) cart boot init config
  obtain ⟨a, b, c, _⟩ := set_render_keeps (Ratboy.Gb.power_on cart boot init config : Gb Ppu.Unit A).ppu.ppu r
  exact { inv := ⟨s.inv.halted, s.inv.ack, s.inv.rom, s.inv.step, s.inv.fetch⟩
          flag := by show (Ppu.set_render _ r).cpu_halted = _; rw [a]; exact s.flag
          idle := fun h => by show (Ppu.set_render _ r).oam_dma = false; rw [b]; exact s.idle h
          pending := fun h1 h2 => s.pending h1 (by rw [← b]; exact h2)
          serial := s.serial
          clock := by
            unfold Reach.ClockOk
            show (Ppu.set_render _ r).cc.toNat ≤ _
            rw [c]; exact s.clock }

/-- `RunInv` at the start, picture on or off: the console is as power came up (run-thm's `Young`). -/
theorem run_start (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn) (r : Bool) :
    ReachRun.RunInv (start cart boot init config r) := by
  have k := ReachRun.young_power_on (A := A) cart boot init config
  obtain ⟨_, _, _, d⟩ := set_render_keeps (Ratboy.Gb.power_on cart boot init config : Gb Ppu.Unit A).ppu.ppu r
  have y : ReachRun.Young (start cart boot init config r) :=
    ReachRun.young_power_on_with cart boot init config _ (by
      show (Ppu.set_render _ r).hdma_request = false
      rw [d]; exact k.2.2.2.2.2)
  exact { stp := fun e => absurd (y.1.symm.trans e) (by decide),
          cpy := fun _ e => absurd (y.1.symm.trans e.1) (by decide),
          yng := fun _ => y,
          hst := fun x => absurd (y.1.symm.trans x.1) (by decide) }

/-- The start is at a fetch boundary or as power came up (`Start`). -/
theorem start_start (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn) (r : Bool) :
    Reach.Start (start cart boot init config r) := by
  have s : Reach.Start (Ratboy.Gb.power_on cart boot init config : Gb Ppu.Unit A) :=
    Reach.fresh_start cart (prepare_boot boot config) init config {}
  obtain ⟨_, _, _, d⟩ := set_render_keeps (Ratboy.Gb.power_on cart boot init config : Gb Ppu.Unit A).ppu.ppu r
  rcases s with s | ⟨a, b, c, e, f⟩
  · exact .inl s
  · refine .inr ⟨a, b, c, e, ?_⟩
    show (Ppu.set_render _ r).hdma_request = false
    rw [d]; exact f

theorem fresh_counters (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn)
    (c : Counters) : (fresh cart boot init config c : Gb Ppu.Unit A).counters = c := by
  have io : ∀ (h : Gb Ppu.Unit A) (i : InitData), (apply_io h i).counters = h.counters :=
    fun h i => by unfold apply_io apply_io_ppu; rfl
  have pb : ∀ h : Gb Ppu.Unit A, (post_boot h).counters = h.counters := by
    intro h
    have s : ∀ (x : Gb Ppu.Unit A) (b : Bool) (c : BootChoice), (boot_start x b c).counters = x.counters :=
      fun x b c => by unfold boot_start; dsimp only; repeat' split
                      all_goals rfl
    have cl : ∀ x : Gb Ppu.Unit A, (boot_clear x).counters = x.counters := fun x => by
      unfold boot_clear; dsimp only
    have m : ∀ (x : Gb Ppu.Unit A) (b : Bool) (t : UInt8), (boot_memory x b t).counters = x.counters :=
      fun x b t => by unfold boot_memory; dsimp only; repeat' split
                      all_goals rfl
    have v : ∀ (x : Gb Ppu.Unit A) (c : BootChoice) (b : Bool), (boot_ppu x c b).counters = x.counters :=
      fun x c b => by unfold boot_ppu; dsimp only; repeat' split
                      all_goals rfl
    have f : ∀ (x : Gb Ppu.Unit A) (b : Bool) (c : BootChoice), (boot_finish x b c).counters = x.counters :=
      fun x b c => by unfold boot_finish; dsimp only; repeat' split
                      all_goals rfl
    unfold post_boot
    dsimp only
    rw [f, v, m]
    split
    · rw [cl, s]
    · rw [s]
  unfold fresh
  dsimp only
  split
  · rw [pb, io]
  · rw [io]

theorem start_ticks (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn) (r : Bool) :
    (start cart boot init config r).counters.ticks = 0 := by
  show (fresh cart (prepare_boot boot config) init config {} : Gb Ppu.Unit A).counters.ticks = 0
  rw [fresh_counters]

/-- Single speed at the start, so the LY grade holds. -/
theorem ly_start (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn) (r : Bool) :
    GoodLy.G 4 (start cart boot init config r).ppu := fun h => by
  have e : (start cart boot init config r).ppu.ppu.ds =
      (Ratboy.Gb.power_on cart boot init config : Gb Ppu.Unit A).ppu.ppu.ds := GoodPpu.set_render_ds _ r
  rw [e, GoodPpu.ds_power_on GoodPpu.write_law] at h
  cases h

/-- `SaneU` after the first cycle from power-on, picture on or off. -/
theorem sane_first (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn)
    (r : Bool) (input : Input) (out : Output) :
    SaneU input (whole input (start cart boot init config r) out).1 := by
  have room : (start cart boot init config r).counters.ticks.toNat < 2 ^ 62 := by
    rw [start_ticks]; decide
  have c := ReachRun.cycle_keeps _ input out (sane_start cart boot init config r) (run_start cart boot init config r)
    (good_start cart boot init config r) (ly_start cart boot init config r) (by rw [start_ticks]; decide)
  exact { sane := Reach.cycle_sane input _ out room (sane_start cart boot init config r),
          fin := fun hi => Reach.fin_cycle_start_out _ input out (fun _ => start_start cart boot init config r) hi,
          good := c.2.1,
          wf := Reach.cycle_apu apu_closed _ input out (sane_start cart boot init config r).serial
            (Reach.power_on_apu apu_closed cart boot init config),
          ly := c.2.2.1, run := c.2.2.2,
          caught := Reach.cycle_caught _ input out (sane_start cart boot init config r)
            (GoodPpu.caught_start cart boot init config r) c.1 (by rw [start_ticks]; decide) }

theorem ticks_first (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn)
    (r : Bool) (input : Input) (out : Output) :
    (whole input (start cart boot init config r) out).1.counters.ticks.toNat < 2 ^ 59 - 2 ^ 18 := by
  have := Reach.step_ticks input (start cart boot init config r) out (by rw [start_ticks]; decide)
  rw [start_ticks] at this
  show (Gb.cycle Clock.m_cycle _ input out).1.counters.ticks.toNat < _
  simp only [UInt64.toNat_zero] at this
  omega

/-- The loop's cases for the concrete units (for the link of lib.rt `run`). -/
theorem casesL_unit (chunk : Bool) (input : Input) (stop : Stop) (hst : stop.ticks.toNat ≤ 2 ^ 58)
    (f0 : UInt64) (s0 : Nat) :
    Assemble.CasesL chunk CaseBlock.blk input stop f0 s0 (Cases.InvX chunk G (SaneU input)) :=
  (hyps chunk input stop hst).casesL f0 s0

/-- The loop invariant after the first whole cycle from power-on. -/
theorem inv_first (chunk : Bool) (cart : Cart.Cart) (boot : ByteArray) (init : InitData)
    (config : PowerOn) (r : Bool) (q0 : Quick) (input : Input) (out : Output) (stop : Stop)
    (hst : stop.ticks.toNat ≤ 2 ^ 58) :
    Cases.InvX chunk G (SaneU input)
      (resynced q0 (whole input (start cart boot init config r) out).1,
        (whole input (start cart boot init config r) out).1, (whole input (start cart boot init config r) out).2) :=
  QuickThm.init_x chunk (env chunk input stop hst) q0 _ _ (sane_first cart boot init config r input out)
    (ticks_first cart boot init config r input out)

/-! ## The theorems -/

/-- **quick = cycle from power-on.** For every cartridge, boot ROM (or none), power-on data and
model, picture on or off (headless), input, stop condition below 2^58 ticks and fuel: if `slow_run`
(one `Gb::cycle`, then `Gb::cycle` until the stop condition) stops within `fuel` M-cycles at `t`,
then `quick::run` returns `t`. -/
theorem quick_eq_cycle (chunk : Bool) (cart : Cart.Cart) (boot : ByteArray) (init : InitData)
    (config : PowerOn) (r : Bool) (q0 : Quick) (input : Input) (out : Output) (stop : Stop)
    (hst : stop.ticks.toNat ≤ 2 ^ 58) (fuel : Nat) (t : Gb Ppu.Unit A × Output)
    (href : Final.slow_run_model (start cart boot init config r) input out stop fuel = some t) :
    QuickThm.quick_run chunk q0 (start cart boot init config r) input out stop fuel = some t :=
  QuickThm.quick_eq_cycle_x chunk (hyps chunk input stop hst) q0 _ out fuel
    (sane_first cart boot init config r input out) (ticks_first cart boot init config r input out) t href

/-- **Conversely, from power-on**: whatever `quick::run` returns is `slow_run`'s result. -/
theorem cycle_eq_quick (chunk : Bool) (cart : Cart.Cart) (boot : ByteArray) (init : InitData)
    (config : PowerOn) (r : Bool) (q0 : Quick) (input : Input) (out : Output) (stop : Stop)
    (hst : stop.ticks.toNat ≤ 2 ^ 58) (fuel : Nat) (t : Gb Ppu.Unit A × Output)
    (hq : QuickThm.quick_run chunk q0 (start cart boot init config r) input out stop fuel = some t) :
    ∃ n, Final.slow_run_model (start cart boot init config r) input out stop (n + 1) = some t :=
  QuickThm.slow_of_quick_x chunk (hyps chunk input stop hst) q0 _ out fuel
    (sane_first cart boot init config r input out) (ticks_first cart boot init config r input out) t hq

/-- **quick = cycle from any start state of the reachable invariant** `SaneU` (below 2^58 ticks). -/
theorem quick_eq_cycle_sane (chunk : Bool) (q0 : Quick) (gb : Gb Ppu.Unit A) (input : Input)
    (out : Output) (stop : Stop) (hst : stop.ticks.toNat ≤ 2 ^ 58) (hs : SaneU input gb)
    (ht : gb.counters.ticks.toNat ≤ 2 ^ 58) (fuel : Nat) (t : Gb Ppu.Unit A × Output)
    (href : Final.slow_run_model gb input out stop fuel = some t) :
    QuickThm.quick_run chunk q0 gb input out stop fuel = some t :=
  QuickThm.quick_eq_cycle_sane chunk (hyps chunk input stop hst) q0 gb out fuel hs (by omega) t href

theorem cycle_eq_quick_sane (chunk : Bool) (q0 : Quick) (gb : Gb Ppu.Unit A) (input : Input)
    (out : Output) (stop : Stop) (hst : stop.ticks.toNat ≤ 2 ^ 58) (hs : SaneU input gb)
    (ht : gb.counters.ticks.toNat ≤ 2 ^ 58) (fuel : Nat) (t : Gb Ppu.Unit A × Output)
    (hq : QuickThm.quick_run chunk q0 gb input out stop fuel = some t) :
    ∃ n, Final.slow_run_model gb input out stop (n + 1) = some t :=
  QuickThm.slow_of_quick_sane chunk (hyps chunk input stop hst) q0 gb out fuel hs (by omega) t hq

end Ratboy.Quick.QuickUnit
