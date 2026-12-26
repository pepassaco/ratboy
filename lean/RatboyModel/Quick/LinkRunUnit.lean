/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.LinkRun
import RatboyModel.Quick.LinkFrame
import RatboyModel.Quick.LinkFrame2
import RatboyModel.Quick.QuickUnit
import RatboyModel.Machine.ReachLink
import RatboyModel.Cart.NewBounds
import RatboyModel.Machine.RenderKeep
import RatboyModel.Machine.HeadlessSpec
/-! # The top of crates/quick, for the real display and sound units

`Quick/LinkRun.lean` proves lib.rt's `quick_run`, `step`, `run` and `slow_run` specifications equal
to the loop model given per-step link facts. This file derives those facts from the invariants the
quick = cycle proof already carries (`QuickUnit.SaneU` on the reference states, `Cases.InvX` on the
lagging ones), for the drawing console (`Output::want_video`, the picture on). -/

namespace Ratboy.Quick.LinkRunUnit

open Ratboy.Gb Ratboy.Quick.Lib Ratboy.Machine Ratboy.Machine.Link Ratboy.Machine.ReachRun
open Ratboy.Machine.Link.Real (toPpu portS coreS absGS oA g4 Inv Ready upS)
open Ratboy.Quick.LinkStep (U absQA)
open Ratboy.Quick.LinkGbStep (absStop)
open Ratboy.Quick.LinkRun
open RatboyModel.Spec
open Ratboy.Quick.Behind (ROOM)

abbrev SaneU := @QuickUnit.SaneU

variable (chunk : Bool)

/-! ## One whole `Gb::cycle` from a reachable state -/

/-- The clock room of a reachable state below the tick bound. -/
theorem cc_room (g : U) (s : Reach.Sane g) (ht : g.counters.ticks.toNat < 2 ^ 59 - 2 ^ 18) :
    g.ppu.ppu.cc.toNat + 40 < ROOM := by
  have c := s.clock
  unfold Reach.ClockOk at c
  show _ < 2 ^ 60
  have e : (DmaPpu.cc g.ppu).toNat = g.ppu.ppu.cc.toNat := rfl
  omega

/-- **`cycle_link_any`'s hypotheses on a reachable state.** -/
theorem cycle_hyps (i : Input) (g : U) (hs : Reach.Sane g) (hrn : RunInv g) (hg : Ratboy.Ppu.GoodPpu.Good g.ppu)
    (hl : Ratboy.Ppu.GoodLy.G 4 g.ppu)
    (ht : g.counters.ticks.toNat < 2 ^ 59 - 2 ^ 18) :
    @Ratboy.Machine.Link.Any.Inv g4 g.ppu.ppu.cc.toNat g.ppu ∧ g.ppu.ppu.cc.toNat + 24 < ROOM ∧ SerialBound g.serial ∧
    (g.powered = false → i.power = true →
      @Ratboy.Machine.Link.Any.Inv g4 (Ratboy.Gb.power_up (pressed g i)).ppu.ppu.cc.toNat (Ratboy.Gb.power_up (pressed g i)).ppu ∧
        (Ratboy.Gb.power_up (pressed g i)).ppu.ppu.cc.toNat + 24 < ROOM) ∧
    (i.power = true → Ready (Ratboy.Gb.settle (pressed g i) i.power).1) := by
  have room := cc_room g hs ht
  have hc0 : (Ratboy.Gb.power_up (pressed g i)).ppu.ppu.cc.toNat ≤ Reach.BOOT := Reach.power_up_cc _
  have iy : Reach.Inv (pressed g i) :=
    { halted := hs.inv.halted, ack := hs.inv.ack, rom := hs.inv.rom, step := hs.inv.step,
      fetch := hs.inv.fetch }
  have hy : RunInv (pressed g i) :=
    { stp := hrn.stp, cpy := hrn.cpy, yng := hrn.yng, hst := hrn.hst }
  refine ⟨⟨hg, hl, rfl⟩, by omega, hs.serial,
    fun _ _ => ⟨Ratboy.Machine.Link.Any.inv_of_real
      (Ratboy.Machine.Link.Real.power_up_inv4 Ratboy.Machine.Link.Real.write_law _), by
      show _ < 2 ^ 60
      have : Reach.BOOT = 300000 := rfl
      omega⟩, fun hq => ?_⟩
  unfold Ratboy.Gb.settle
  cases hp : (pressed g i).powered
  · simp only [hq, Bool.false_eq_true, if_false, Bool.not_true, if_true]
    exact Ratboy.Machine.Link.Real.ready_of' _ (Reach.power_up_inv _) (power_up_bounded _)
      (Ratboy.Machine.Link.Real.run_inv_power_up _)
  · simp only [hq, if_true]
    exact Ratboy.Machine.Link.Real.ready_of' _ iy hs.serial hy

/-- **A whole `Gb::cycle` from a reachable state with the picture switch `chunk`, powered as the
input says or with the model's power-up, is the specification's `cycle_video`**, state and serial
byte; the picture switch stays as it was. -/
theorem whole_link (chunk : Bool) (i : Input) (g : U) (out : Gb.Output) (hs : Reach.Sane g) (hrn : RunInv g)
    (hg : Ratboy.Ppu.GoodPpu.Good g.ppu) (hl : Ratboy.Ppu.GoodLy.G 4 g.ppu) (hr : g.ppu.ppu.render = chunk)
    (ht : g.counters.ticks.toNat < 2 ^ 59 - 2 ^ 18)
    (up : GbMachine.GbCore PpuState.PpuState ApuState.ApuCore → GbMachine.GbCore PpuState.PpuState ApuState.ApuCore)
    (hpw : i.power = true → g.powered = true) (hup : up = (fun x => x) ∨ up = upS (pressed g i)) :
    GbCycle.cycle_video portS coreS oA up (absGS g) i.buttons.toNat i.power chunk = absGS (Loop.whole i g out).1 ∧
    Sent out (Loop.whole i g out).2 (GbCycle.cycle_video_sent portS coreS up (absGS g) i.buttons.toNat i.power chunk) ∧
    (Loop.whole i g out).1.ppu.ppu.render = chunk := by
  obtain ⟨hi, hc, hser, hu, hrd⟩ := cycle_hyps i g hs hrn hg hl ht
  have cv : GbCycle.cycle_video portS coreS oA up (absGS g) i.buttons.toNat i.power chunk =
        GbCycle.cycle_video portS coreS oA (upS (pressed g i)) (absGS g) i.buttons.toNat i.power chunk ∧
      GbCycle.cycle_video_sent portS coreS up (absGS g) i.buttons.toNat i.power chunk =
        GbCycle.cycle_video_sent portS coreS (upS (pressed g i)) (absGS g) i.buttons.toNat i.power chunk := by
    rcases hup with h | h
    · rw [h]; exact cycle_video_up portS coreS oA _ _ (absGS g) _ _ chunk (fun p => hpw p)
    · rw [h]; exact ⟨rfl, rfl⟩
  have cr := LinkSentAny.cycle_video_any g i chunk hr
    (fun hp hq => absurd (hpw hq) (by rw [show g.powered = false from hp]; decide))
  have cl := Ratboy.Machine.Link.Any.cycle_link_any Ratboy.Machine.Link.Real.laws g i _ _ hi hc hser hu hrd
  have sl := LinkSentAny.whole_sent_link_any g i out _ _ hi hc hser hu hrd
  refine ⟨?_, ?_, ?_⟩
  · rw [cv.1, cr.1, whole_state, cl.1]
  · rw [cv.2, cr.2]; exact sl
  · rw [whole_state, Reach.machine_cycle_render g i hpw]; exact hr

/-! ## `slow_run` -/

/-- The reference invariant `slow_run`'s loop keeps. -/
structure RefI (input : Input) (s : U × Gb.Output) : Prop where
  sane : SaneU input s.1
  render : s.1.ppu.ppu.render = chunk
  ticks : s.1.counters.ticks.toNat ≤ 2 ^ 58 + 8
  pw : input.power = true → s.1.powered = true

theorem not_stopped_ticks {g : U} {out : Gb.Output} {stop : Stop} {f0 : UInt64} {s0 : Nat}
    (h : should_stop g out stop f0 s0 = false) : g.counters.ticks.toNat < stop.ticks.toNat := by
  unfold should_stop at h
  cases hc : decide (g.counters.ticks ≥ stop.ticks)
  · have : ¬ g.counters.ticks ≥ stop.ticks := of_decide_eq_false hc
    have := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp this)
    exact this
  · rw [hc, Bool.true_or, if_pos rfl] at h; cases h

theorem ref_links (input : Input) (stop : Stop) (hst : stop.ticks.toNat ≤ 2 ^ 58) (f0 : UInt64) (s0 : Nat) :
    RefLinks chunk input stop f0 s0 (RefI chunk input) where
  stp s h := LinkStop.should_stop_gs_good s.1 s.2 stop f0 s0 h.sane.good (by
    have := cc_room s.1 h.sane.sane (by have := h.ticks; omega); omega)
  step s h hq := by
    have ht := not_stopped_ticks hq
    have w := whole_link chunk input s.1 s.2 h.sane.sane h.sane.run h.sane.good h.sane.ly h.render (by omega) (fun x => x) h.pw (Or.inl rfl)
    exact ⟨w.1, w.2.1⟩
  keep s h hq := by
    have ht := not_stopped_ticks hq
    have w := whole_link chunk input s.1 s.2 h.sane.sane h.sane.run h.sane.good h.sane.ly h.render (by omega) (fun x => x) h.pw (Or.inl rfl)
    refine { sane := QuickUnit.sane_ref input s.1 s.2 h.sane (by omega), render := w.2.2, ticks := ?_, pw := ?_ }
    · have := Reach.step_ticks input s.1 s.2 (by omega)
      show (Ratboy.Gb.cycle Clock.m_cycle s.1 input s.2).1.counters.ticks.toNat ≤ _
      omega
    · intro hp
      show (Loop.whole input s.1 s.2).1.powered = true
      rw [whole_state, Ratboy.Machine.cycle_powered]; exact hp

/-- The start with the picture on. -/
abbrev start (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn) : U :=
  QuickUnit.start cart boot init config chunk

theorem start_render (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn) :
    (start chunk cart boot init config).ppu.ppu.render = chunk := rfl

/-- **The first whole cycle from power-on** is the specification's, with the power-up `upS`. -/
theorem first_link (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn) (i : Input)
    (out : Gb.Output) :
    GbCycle.cycle_video portS coreS oA (upS (pressed (start chunk cart boot init config) i))
        (absGS (start chunk cart boot init config)) i.buttons.toNat i.power chunk =
      absGS (Loop.whole i (start chunk cart boot init config) out).1 ∧
    Sent out (Loop.whole i (start chunk cart boot init config) out).2
      (GbCycle.cycle_video_sent portS coreS (upS (pressed (start chunk cart boot init config) i))
        (absGS (start chunk cart boot init config)) i.buttons.toNat i.power chunk) ∧
    (Loop.whole i (start chunk cart boot init config) out).1.ppu.ppu.render = chunk :=
  whole_link chunk i _ out (QuickUnit.sane_start cart boot init config chunk) (QuickUnit.run_start cart boot init config chunk)
    (QuickUnit.good_start cart boot init config chunk) (QuickUnit.ly_start cart boot init config chunk)
    (start_render chunk cart boot init config) (by rw [QuickUnit.start_ticks]; decide) _
    (fun _ => Ratboy.Gb.fresh_powered cart (prepare_boot boot config) init config {}) (Or.inr rfl)

/-- The reference invariant after the first cycle. -/
theorem refI_first (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn) (i : Input)
    (out : Gb.Output) : RefI chunk i (Loop.whole i (start chunk cart boot init config) out) where
  sane := QuickUnit.sane_first cart boot init config chunk i out
  render := (first_link chunk cart boot init config i out).2.2
  ticks := by
    have := Reach.step_ticks i (start chunk cart boot init config) out (by rw [QuickUnit.start_ticks]; decide)
    rw [QuickUnit.start_ticks, UInt64.toNat_zero] at this
    show (Ratboy.Gb.cycle Clock.m_cycle (start chunk cart boot init config) i out).1.counters.ticks.toNat ≤ _
    omega
  pw hp := by
    show (Loop.whole i (start chunk cart boot init config) out).1.powered = true
    rw [whole_state, Ratboy.Machine.cycle_powered]; exact hp

/-- **lib.rt `slow_run` from power-on is the model's `slow_run`** (picture on): whenever the model
stops within `fuel ≤ 2^64 - 1` turns, the specification (which the Rattle contract proves the code
equal to) returns the same console and serial output. -/
theorem slow_run_power_on (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn)
    (input : Input) (out : Gb.Output) (stop : Stop) (hst : stop.ticks.toNat ≤ 2 ^ 58) (fuel : Nat)
    (hf : fuel ≤ 18446744073709551615) (t : U × Gb.Output)
    (h : Final.slow_run_model (start chunk cart boot init config) input out stop fuel = some t) :
    QuickRun.slow_run portS coreS oA (upS (pressed (start chunk cart boot init config) input))
        (absIn chunk input stop (start chunk cart boot init config).counters.frames out.serial.length)
        (absGS (start chunk cart boot init config)) (ser out) =
      { gb := absGS t.1, serial := ser t.2 } :=
  have f := first_link chunk cart boot init config input out
  slow_run_link _ out _ (ref_links chunk input stop hst _ _) f.1 f.2.1 (refI_first chunk cart boot init config input out)
    fuel hf t h

/-! ## `run`'s loop head -/

theorem le64 (a b : UInt64) : Nat.ble a.toNat b.toNat = decide (b ≥ a) := by
  rw [LinkLib.ble_dec]
  exact decide_eq_decide.mpr UInt64.le_iff_toNat_le.symm

/-- The catch-up keeps the catch-up links' hypotheses. -/
theorem catch_up_keeps {I0 : U → Prop} (law : Assembly.Laws QuickUnit.G I0) (ol : CaseObs.ObsLaws QuickUnit.G)
    (chunk : Bool) (q : Loop.Quick) (g : U) (ser : SerialBound g.serial) (good : QuickUnit.G g)
    (room : g.ppu.ppu.cc.toNat + 2 * (g.counters.ticks - q.lag.synced).toNat < ROOM)
    (hc : q.lag.synced.toNat ≤ q.lag.cart_at.toNat ∧ q.lag.cart_at.toNat ≤ g.counters.ticks.toNat) :
    let r := Loop.catch_up chunk q g
    SerialBound r.2.serial ∧ QuickUnit.G r.2 ∧
      r.2.ppu.ppu.cc.toNat + 2 * (r.2.counters.ticks - r.1.lag.synced).toNat < ROOM ∧
      (r.1.lag.synced.toNat ≤ r.1.lag.cart_at.toNat ∧ r.1.lag.cart_at.toNat ≤ r.2.counters.ticks.toNat) := by
  intro r
  have k := CaseObs.sync_keeps chunk law ol q.lag g good room
  have b := Final.sync_bounds chunk q.lag g hc
  have e1 : r.2 = (Behind.sync chunk q.lag g).2 := rfl
  have e2 : r.1.lag = (Behind.sync chunk q.lag g).1 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1]; exact Ratboy.Quick.Behind.sync_serial_bound chunk q.lag g ser
  · rw [e1]; exact k.1
  · rw [e1, e2, b.1, UInt64.sub_self, UInt64.toNat_zero]
    have := k.2.2
    have e : (DmaPpu.cc g.ppu).toNat = g.ppu.ppu.cc.toNat := rfl
    show (DmaPpu.cc (Behind.sync chunk q.lag g).2.ppu).toNat + 2 * 0 < ROOM
    omega
  · rw [e1, e2, b.1, b.2]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩

/-- **lib.rt `run`'s loop head is the model's** (`Final.obs`). -/
theorem headed_link {I0 : U → Prop} (law : Assembly.Laws QuickUnit.G I0) (ol : CaseObs.ObsLaws QuickUnit.G)
    (chunk : Bool) (stop : Stop) (l : Final.L Ppu.Unit Ratboy.Apu.Apu) (ser : SerialBound l.2.1.serial)
    (good : QuickUnit.G l.2.1)
    (room : l.2.1.ppu.ppu.cc.toNat + 2 * (l.2.1.counters.ticks - l.1.lag.synced).toNat < ROOM)
    (hc : l.1.lag.synced.toNat ≤ l.1.lag.cart_at.toNat ∧ l.1.lag.cart_at.toNat ≤ l.2.1.counters.ticks.toNat) :
    QuickRun.headed portS coreS chunk (absStop stop) (absL l) = absL (Final.obs chunk stop l) := by
  obtain ⟨q, g, out⟩ := l
  dsimp only at ser good room hc
  -- the catch-up at an event
  obtain ⟨⟨q1, g1⟩, h1⟩ : ∃ p, (if decide (g.counters.ticks ≥ q.next_event) then Loop.catch_up chunk q g else (q, g)) = p :=
    ⟨_, rfl⟩
  have a1 : QuickRun.at_event portS coreS chunk (absL (q, g, out)) = QuickStep.both (absQA q1) (absGS g1) ∧
      SerialBound g1.serial ∧ QuickUnit.G g1 ∧
      g1.ppu.ppu.cc.toNat + 2 * (g1.counters.ticks - q1.lag.synced).toNat < ROOM ∧
      (q1.lag.synced.toNat ≤ q1.lag.cart_at.toNat ∧ q1.lag.cart_at.toNat ≤ g1.counters.ticks.toNat) := by
    unfold QuickRun.at_event
    show (match Nat.ble q.next_event.toNat g.counters.ticks.toNat with
      | true => QuickStep.catch_up portS coreS chunk (absQA q) (absGS g) | false => absL (q, g, out)) = _ ∧ _
    rw [le64]
    cases hd : decide (g.counters.ticks ≥ q.next_event)
    · rw [hd] at h1
      simp only [Bool.false_eq_true, if_false, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      exact ⟨rfl, ser, good, room, hc⟩
    · rw [hd] at h1
      simp only [if_true] at h1
      rw [LinkStep.catch_up_link chunk q g ser good room, h1]
      have k := catch_up_keeps law ol chunk q g ser good room hc
      rw [h1] at k
      exact ⟨rfl, k⟩
  obtain ⟨e1, s1, g1g, r1, c1⟩ := a1
  unfold QuickRun.headed Final.obs
  dsimp only
  rw [e1, h1]
  unfold QuickRun.before_peek
  dsimp only
  rw [show QuickLibStep.plain_pc (QuickStep.both (absQA q1) (absGS g1)).gb.cpu.pc = plain_pc g1.cpu.pc from
    (LinkLib.plain_pc_link _).symm, show Nat.ble (absStop stop).opcode 255 = decide (stop.opcode ≤ 0xFF) from le_ff _]
  cases hp : (decide (stop.opcode ≤ 0xFF) && !plain_pc g1.cpu.pc)
  · rfl
  · simp only [if_true]
    show QuickStep.flushed (QuickStep.cart_synced (QuickStep.catch_up portS coreS chunk (absQA q1) (absGS g1))) = _
    rw [LinkStep.catch_up_link chunk q1 g1 s1 g1g r1]
    obtain ⟨⟨q2, g2⟩, h2⟩ : ∃ p, Loop.catch_up chunk q1 g1 = p := ⟨_, rfl⟩
    rw [h2]
    dsimp only
    have c2 : QuickStep.cart_synced (QuickStep.both (absQA q2) (absGS g2)) =
        QuickStep.both (absQA { q2 with lag := (Behind.cart_sync q2.lag g2).1 }) (absGS (Behind.cart_sync q2.lag g2).2) :=
      LinkStep.cart_link q2 q2.lag g2
    rw [c2]
    obtain ⟨⟨l3, g3⟩, h3⟩ : ∃ p, Behind.cart_sync q2.lag g2 = p := ⟨_, rfl⟩
    rw [h3]
    dsimp only
    rw [LinkStep.flush_link]
    rfl

/-! ## Facts of the lagging invariant -/

theorem lagw_room {Good : U → Prop} {q : Behind.Lag} {gb : U} {n : Nat} (h : CaseCart.LagW Good q gb n) :
    gb.ppu.ppu.cc.toNat + 2 * (gb.counters.ticks - q.synced).toNat < ROOM ∧
    (q.synced.toNat ≤ q.cart_at.toNat ∧ q.cart_at.toNat ≤ gb.counters.ticks.toNat) := by
  have hc := h.clock
  have ht := h.tick
  have hs := h.sync
  have hca := h.cart
  have e : (DmaPpu.cc gb.ppu).toNat = gb.ppu.ppu.cc.toNat := rfl
  have le : q.synced ≤ gb.counters.ticks := UInt64.le_iff_toNat_le.mpr (by omega)
  have es : (gb.counters.ticks - q.synced).toNat = gb.counters.ticks.toNat - q.synced.toNat :=
    UInt64.toNat_sub_of_le _ _ le
  refine ⟨?_, hs, hca⟩
  rw [es]
  show _ < 2 ^ 60
  omega

theorem invx_lag {I : U → Prop} {chunk : Bool} {l : Final.L Ppu.Unit Ratboy.Apu.Apu}
    (h : Cases.InvX chunk QuickUnit.G I l) :
    QuickUnit.G l.2.1 ∧ l.2.1.ppu.ppu.cc.toNat + 2 * (l.2.1.counters.ticks - l.1.lag.synced).toNat < ROOM ∧
    (l.1.lag.synced.toNat ≤ l.1.lag.cart_at.toNat ∧ l.1.lag.cart_at.toNat ≤ l.2.1.counters.ticks.toNat) ∧
    l.2.1.ppu.ppu.cc.toNat < 2 ^ 60 := by
  obtain ⟨n, w⟩ := h.inv.lag
  have r := lagw_room w
  exact ⟨w.good, r.1, r.2, by have := r.1; show _ < 2 ^ 60; unfold ROOM at this; omega⟩

/-! ## The reference invariant with the picture on -/

/-- `SaneU`, the picture on, and powered as the input says. -/
def SaneR (input : Input) (g : U) : Prop :=
  SaneU input g ∧ g.ppu.ppu.render = chunk ∧ (input.power = true → g.powered = true)

theorem saneR_ref (input : Input) : Cases.SaneRef input (SaneR chunk input) := fun g out h room => by
  have w := whole_link chunk input g out h.1.sane h.1.run h.1.good h.1.ly h.2.1 room (fun x => x) h.2.2 (Or.inl rfl)
  refine ⟨QuickUnit.sane_ref input g out h.1 room, w.2.2, fun hp => ?_⟩
  show (Loop.whole input g out).1.powered = true
  rw [whole_state, Ratboy.Machine.cycle_powered]; exact hp

/-- **A step keeps `SaneR` of the real state.** -/
theorem step_saneR (input : Input) (stop : Stop) (hst : stop.ticks.toNat ≤ 2 ^ 58) (f0 : UInt64) (s0 : Nat)
    (l : Final.L Ppu.Unit Ratboy.Apu.Apu) (hl : Cases.InvX chunk QuickUnit.G (SaneU input) l)
    (hr : SaneR chunk input (Assembly.real chunk l.1.lag l.2.1))
    (hs : should_stop (Final.obs chunk stop l).2.1 (Final.obs chunk stop l).2.2 stop f0 s0 = false) :
    let r := Loop.step chunk CaseBlock.blk (Final.obs chunk stop l).1 (Final.obs chunk stop l).2.1 input
      (Final.obs chunk stop l).2.2 stop
    Cases.InvX chunk QuickUnit.G (SaneU input) r ∧ SaneR chunk input (Assembly.real chunk r.1.lag r.2.1) := by
  intro r
  obtain ⟨k, hk, hre, hb, hi⟩ := Assemble.step_caseL chunk CaseBlock.blk input stop f0 s0 _
    (QuickUnit.casesL_unit chunk input stop hst f0 s0) l hl hs
  refine ⟨hi, ?_⟩
  have := Cases.sane_iter (saneR_ref chunk input) k (Assembly.real chunk l.1.lag l.2.1, l.2.2) hr (fun j hj => by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0
      show (Assembly.real chunk l.1.lag l.2.1).counters.ticks.toNat < _
      rw [Stop.real_ticks]; have := hl.inv.room; omega
    · have := (CaseHalt.not_stopped (hb j h0 hj)).1; omega)
  have e := congrArg Prod.fst hre
  dsimp only at e
  rw [← e] at this
  exact this

/-! ## `quick_run`'s loop: the bounds it keeps -/

/-- The bounds under which the quick loop's links hold, kept by every pass. -/
structure Bnd (q : Loop.Quick) (g : U) : Prop where
  lo : q.rom_lo < 2 ^ 62
  hi : q.rom_hi < 2 ^ 62
  wr : q.wram_hi < 2 ^ 62
  rom : Cart.BANK ≤ g.cart.rom.size ∧ g.cart.rom.size < 2 ^ 62
  ly : LibPpu.render g.ppu = false → (Behind.QuickPpu.lcdc g.ppu &&& 0x80 == 0) = false →
    (LibPpu.ly_time g.ppu).toNat < 2 ^ 63
  hd : DmaPpu.hdma_enabled g.ppu = false

theorem bnd_ppu {q : Loop.Quick} {g g' : U} (b : Bnd q g) (hp : LinkFrame2.SamePpu g.ppu g'.ppu)
    (hr : g'.cart.rom = g.cart.rom) (q' : Loop.Quick) (h1 : q'.rom_lo < 2 ^ 62) (h2 : q'.rom_hi < 2 ^ 62)
    (h3 : q'.wram_hi < 2 ^ 62) : Bnd q' g' := by
  obtain ⟨er, el, et, eh, _⟩ := hp
  refine ⟨h1, h2, h3, by rw [hr]; exact b.rom, fun a c => ?_, by rw [eh]; exact b.hd⟩
  rw [er] at a; rw [el] at c; rw [et]; exact b.ly a c

theorem wsub64_eq (a b : UInt64) : QuickRun.wsub64 a.toNat b.toNat = (a - b).toNat := by
  unfold QuickRun.wsub64
  dsimp only
  rw [UInt64.toNat_sub]
  have hb := b.toNat_lt
  have : a.toNat + 18446744073709551616 - b.toNat = 2 ^ 64 - b.toNat + a.toNat := by
    show _ = 18446744073709551616 - b.toNat + a.toNat
    omega
  rw [this]

theorem limit_le (q : Loop.Quick) (stop : Stop) : (limitOf q stop).toNat ≤ stop.ticks.toNat := by
  unfold limitOf
  by_cases h : stop.ticks < q.next_event
  · rw [if_pos h]; exact Nat.le_refl _
  · rw [if_neg h]
    exact UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp h)

theorem m_ticks_le (g : U) : (m_ticks g).toNat ≤ 8 := by
  unfold m_ticks
  cases g.double_speed <;> decide

/-- **The per-pass links of `quick_run`'s loop**, under `Bnd`. -/
theorem pass_links (stop : Stop) (hst : stop.ticks.toNat ≤ 2 ^ 58) (q0 : Loop.Quick) (g0 : U) :
    PassLinks stop (limitOf q0 stop) (lookOf stop) (m_ticks g0) (pendingOf g0) Bnd where
  stp q g _ _ hpl := by
    by_cases ho : stop.opcode ≤ 0xFF
    · exact LinkStop.at_stop_pc_gs_plain g stop (hpl ho)
    · exact LinkStop.at_stop_pc_gs_no_opcode g stop (UInt32.not_le.mp ho)
  blk q g b _ := by
    have hlim : (limitOf q0 stop).toNat + 5 * (m_ticks g0).toNat < 18446744073709551616 := by
      have := limit_le q0 stop; have := m_ticks_le g0; omega
    have sm : LinkBlock.Small q (CaseBlock.vram_base g) :=
      { lo := by have := b.lo; omega, hi := by have := b.hi; omega, wram := by have := b.wr; omega,
        vram := by have := LinkFrame.vram_base_lt g; omega }
    have e := LinkGbStep.blk_run_g_link q g (m_ticks g0) (limitOf q0 stop) (stop.cycles - g.counters.cycles)
      (pendingOf g0) (lookOf stop) sm hlim b.ly
    rw [← e, ← wsub64_eq]
    rfl
  blk_keep q g b _ := by
    obtain ⟨hr, _, _, _⟩ := LinkFrame.blk_frame q g (m_ticks g0) (limitOf q0 stop)
      (stop.cycles - g.counters.cycles) (pendingOf g0) (lookOf stop)
    exact bnd_ppu b (LinkFrame2.blk_same_ppu _ _ _ _ _ _ _) hr q b.lo b.hi b.wr
  cyc q g b := by
    have fits : LinkMachine.Fits q g :=
      { rom_lo := by have := b.lo; omega, rom_hi := by have := b.hi; omega,
        wram_hi := by have := b.wr; omega, ly_time := b.ly }
    have e := LinkQCycle.quick_cycle_gs q g (m_ticks g0) fits b.hd
    obtain ⟨hn, ho, _, _, _⟩ := LinkFrame.qc_frame q g (m_ticks g0)
    refine ⟨e, ?_⟩
    unfold QuickRun.merged QuickRun.qstate_of
    dsimp only
    unfold absQA
    rw [hn, ho]
  cyc_keep q g b := by
    obtain ⟨_, _, hr, _, hm⟩ := LinkFrame.qc_frame q g (m_ticks g0)
    have hp := LinkFrame2.qc_same_ppu q g (m_ticks g0) b.hd
    have rom' : Cart.BANK ≤ (Loop.quick_cycle q g (m_ticks g0)).2.2.cart.rom.size ∧
        (Loop.quick_cycle q g (m_ticks g0)).2.2.cart.rom.size < 2 ^ 62 := by rw [hr]; exact b.rom
    rcases hm with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
    · exact bnd_ppu b hp hr _ (by rw [e1]; exact b.lo) (by rw [e2]; exact b.hi) (by rw [e3]; exact b.wr)
    · refine bnd_ppu b hp hr _ ?_ ?_ ?_
      · rw [e1]; have := LinkFrame.rom_offset_lt _ 0 rom'.1; omega
      · rw [e2]; have := LinkFrame.rom_offset_lt _ 0x4000 rom'.1; omega
      · rw [e3]; have := LinkFrame.wram_index_lt (Loop.quick_cycle q g (m_ticks g0)).2.2 0xD000; omega

/-! ## `run`'s loop: the invariant of its turns -/

/-- What every turn of `run`'s loop keeps: qfinal's `InvX`, and on the lagging console the picture on,
the power as the input says, the serial bound and the ROM size. -/
structure TI (input : Input) (l : Final.L Ppu.Unit Ratboy.Apu.Apu) : Prop where
  x : Cases.InvX chunk QuickUnit.G (SaneU input) l
  render : l.2.1.ppu.ppu.render = chunk
  pw : input.power = true → l.2.1.powered = true
  ser : SerialBound l.2.1.serial
  rom : Cart.BANK ≤ l.2.1.cart.rom.size ∧ l.2.1.cart.rom.size < 2 ^ 62

theorem leave_halt_ppu (g g' : U) (h : leave_halt g = some g') : g'.ppu = g.ppu := by
  unfold Lib.leave_halt at h
  split at h
  · cases h
  split at h
  · cases h
  dsimp only at h
  rw [Option.some.injEq] at h
  subst h
  cases g.hdma.was_halted <;> rfl

theorem plain_hd {g : U} {input : Input} (h : plain g input = true) : DmaPpu.hdma_enabled g.ppu = false := by
  cases e : DmaPpu.hdma_enabled g.ppu
  · rfl
  · unfold plain plain_but_dma at h; simp [e] at h

/-- **`quick_run`'s link from a loop head of the invariant.** -/
theorem quick_run_link_at (input : Input) (stop : Stop) (hst : stop.ticks.toNat ≤ 2 ^ 58)
    (q : Loop.Quick) (g : U)
    (map : q.rom_lo = g.cart.rom_offset 0 ∧ q.rom_hi = g.cart.rom_offset 0x4000 ∧ q.wram_hi = wram_index g 0xD000)
    (good : QuickUnit.G g) (cc : g.ppu.ppu.cc.toNat < 2 ^ 60)
    (rom : Cart.BANK ≤ g.cart.rom.size ∧ g.cart.rom.size < 2 ^ 62) :
    QuickRunLink q g input stop := by
  intro g0 hg0 hpl _ _
  have same : g0.ppu = g.ppu ∧ g0.cart.rom = g.cart.rom := by
    by_cases hr : runnable g = true
    · rw [if_pos hr, Option.some.injEq] at hg0; subst hg0; exact ⟨rfl, rfl⟩
    · rw [if_neg hr] at hg0
      exact ⟨leave_halt_ppu g g0 hg0, (LinkFrame.leave_halt_keeps g g0 hg0).2⟩
  have b : Bnd q g0 :=
    { lo := by rw [map.1]; have := LinkFrame.rom_offset_lt g.cart 0 rom.1; omega
      hi := by rw [map.2.1]; have := LinkFrame.rom_offset_lt g.cart 0x4000 rom.1; omega
      wr := by rw [map.2.2]; have := LinkFrame.wram_index_lt g 0xD000; omega
      rom := by rw [same.2]; exact rom
      ly := by rw [same.1]; exact LinkFrame2.ly_bound_fits g.ppu good cc
      hd := by rw [same.1]; exact plain_hd hpl }
  exact quick_run_link q g0 stop (pass_links stop hst q g0) b

/-- **The slow paths' hypotheses at a state of `InvX` with the picture on.** -/
theorem slow_hyps (input : Input) (q : Loop.Quick) (g : U) (out : Gb.Output)
    (hx : Cases.InvX chunk QuickUnit.G (SaneU input) (q, g, out)) (hr : g.ppu.ppu.render = chunk)
    (hpw : input.power = true → g.powered = true) (ser : SerialBound g.serial) :
    SlowHyps chunk q g input := by
  obtain ⟨good, room, hc, _⟩ := invx_lag hx
  have hs : SaneU input (Assembly.real chunk q.lag g) := hx.sane
  have rr : (Assembly.real chunk q.lag g).ppu.ppu.render = chunk := by rw [LinkFrame2.real_render]; exact hr
  have rt : (Assembly.real chunk q.lag g).counters.ticks.toNat < 2 ^ 59 - 2 ^ 18 := by
    rw [Stop.real_ticks]; exact hx.inv.room
  have ch := cycle_hyps input (Assembly.real chunk q.lag g) hs.sane hs.run hs.good hs.ly rt
  have st : (Loop.settle chunk q g).2 = Assembly.real chunk q.lag g := Final.settle_real chunk q g hc
  refine { ser := ser, good := good, room := room, behind := ?_, whole := ?_, wr := ?_, pw := ?_ }
  · have pr := LinkFrame2.pre_real chunk q g hc
    refine ⟨(Assembly.real chunk q.lag g).ppu.ppu.cc.toNat, ?_, ch.2.1, ?_⟩
    · rw [pr]; exact ⟨hs.good, hs.ly, rr, rfl⟩
    · rw [pr]
      exact Ratboy.Machine.Link.Real.ready_of' _
        (QuickPre.sane_swap _ (LinkStep.pre chunk q g).apu (Assembly.real chunk q.lag g).tick_phase hs.sane).inv
        hs.sane.serial
        (QuickPre.run_swap _ (LinkStep.pre chunk q g).apu (Assembly.real chunk q.lag g).tick_phase hs.run)
  · rw [st]; exact ⟨_, _, ch⟩
  · rw [st]; exact rr
  · intro hp; rw [st, LinkFrame2.real_powered]; exact hpw hp

/-- The facts at a loop head after the catch-up (`Final.obs`). -/
theorem ti_obs (input : Input) (stop : Stop) (hst : stop.ticks.toNat ≤ 2 ^ 58) (f0 : UInt64) (s0 : Nat)
    (l : Final.L Ppu.Unit Ratboy.Apu.Apu) (h : TI chunk input l) : TI chunk input (Final.obs chunk stop l) :=
  { x := (QuickUnit.casesL_unit chunk input stop hst f0 s0).obs_inv l h.x
    render := by rw [LinkFrame2.obs_render]; exact h.render
    pw := fun hp => by rw [LinkFrame2.obs_powered]; exact h.pw hp
    ser := (LinkFrame2.obs_k chunk stop l).1 h.ser
    rom := by rw [(LinkFrame2.obs_k chunk stop l).2]; exact h.rom }

/-- **The slow paths' hypotheses where the fast part gave up.** -/
theorem fall_hyps (input : Input) (stop : Stop) (hst : stop.ticks.toNat ≤ 2 ^ 58) (f0 : UInt64) (s0 : Nat)
    (o : Final.L Ppu.Unit Ratboy.Apu.Apu) (h : TI chunk input o) (hs : should_stop o.2.1 o.2.2 stop f0 s0 = false)
    (hf : (Loop.fast CaseBlock.blk o.1 o.2.1 input stop).1 = false) :
    SlowHyps chunk (Loop.fast CaseBlock.blk o.1 o.2.1 input stop).2.1 (Loop.fast CaseBlock.blk o.1 o.2.1 input stop).2.2
      input := by
  have hr := LinkFrame2.fast_render o.1 o.2.1 input stop
  have hp := LinkFrame2.fast_powered o.1 o.2.1 input stop
  have hk := LinkFrame2.fast_k o.1 o.2.1 input stop
  have H := QuickUnit.hyps chunk input stop hst
  obtain ⟨⟨b, q', g'⟩, hfe⟩ : ∃ p, Loop.fast CaseBlock.blk o.1 o.2.1 input stop = p := ⟨_, rfl⟩
  rw [hfe] at hr hp hk hf ⊢
  dsimp only at hr hp hk hf ⊢
  have hx : Cases.InvX chunk QuickUnit.G (SaneU input) (q', g', o.2.2) := by
    rcases Sound.fast_cases chunk CaseBlock.blk o.1 o.2.1 input o.2.2 stop _ hfe with ⟨h1, _⟩ | ⟨_, hfall⟩
    · dsimp only at h1; rw [hf] at h1; cases h1
    · dsimp only at hfall
      cases hfall with
      | same => exact h.x
      | run g0 _ _ a1 a2 a3 a4 a5 a6 a7 a8 =>
        exact (AssembleRun.fall_run chunk H.env H.io H.hcs H.put H.vs H.sc f0 s0 o g0 q' g' h.x hs
          a1 a2 a3 a4 a5 a6 a7 a8).1
  exact slow_hyps chunk input q' g' o.2.2 hx (by rw [hr]; exact h.render) (fun x => by rw [hp]; exact h.pw x)
    (hk.1 h.ser)

/-- **The per-turn links of `run`'s loop**, under `TI`. -/
theorem turn_links (input : Input) (stop : Stop) (hst : stop.ticks.toNat ≤ 2 ^ 58) (f0 : UInt64) (s0 : Nat) :
    TurnLinks chunk input stop f0 s0 (TI chunk input) where
  obs l h := by
    obtain ⟨good, room, hc, _⟩ := invx_lag h.x
    exact headed_link (QuickUnit.hyps chunk input stop hst).env.law (QuickUnit.hyps chunk input stop hst).env.obs
      chunk stop l h.ser good room hc
  stp l h := by
    have ho := ti_obs chunk input stop hst f0 s0 l h
    obtain ⟨good, _, _, cc⟩ := invx_lag ho.x
    exact LinkStop.should_stop_gs_good _ _ stop f0 s0 good (by show _ < 2 ^ 60; omega)
  step l h hs := by
    have ho := ti_obs chunk input stop hst f0 s0 l h
    obtain ⟨good, _, _, cc⟩ := invx_lag ho.x
    have hqr := quick_run_link_at input stop hst (Final.obs chunk stop l).1 (Final.obs chunk stop l).2.1
      ho.x.inv.map.2 good cc ho.rom
    exact step_link chunk (Final.obs chunk stop l).1 (Final.obs chunk stop l).2.1 input (Final.obs chunk stop l).2.2 stop
      (fun x => x) hqr (fall_hyps chunk input stop hst f0 s0 _ ho hs)
  keep l h hs := by
    have hR : SaneR chunk input (Assembly.real chunk l.1.lag l.2.1) :=
      ⟨h.x.sane, by rw [LinkFrame2.real_render]; exact h.render, fun hp => by rw [LinkFrame2.real_powered]; exact h.pw hp⟩
    obtain ⟨hx, hr⟩ := step_saneR chunk input stop hst f0 s0 l h.x hR hs
    have k := (LinkFrame2.obs_k chunk stop l).trans (LinkFrame2.step_k chunk (Final.obs chunk stop l).1
      (Final.obs chunk stop l).2.1 input (Final.obs chunk stop l).2.2 stop)
    exact { x := hx
            render := by rw [← LinkFrame2.real_render chunk]; exact hr.2.1
            pw := fun hp => by rw [← LinkFrame2.real_powered chunk]; exact hr.2.2 hp
            ser := k.1 h.ser
            rom := by rw [k.2]; exact h.rom }
  obs_out l h := ((QuickUnit.casesL_unit chunk input stop hst f0 s0).obs_real l h.x).2

/-! ## The theorems -/

theorem start_cart (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn) :
    (start chunk cart boot init config).cart = cart :=
  Ratboy.Gb.fresh_cart cart (prepare_boot boot config) init config {}

/-- The turn invariant after the first whole cycle. -/
theorem ti_first (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn)
    (hrom : Cart.BANK ≤ cart.rom.size ∧ cart.rom.size < 2 ^ 62)
    (q0 : Loop.Quick) (input : Input) (out : Gb.Output) (stop : Stop) (hst : stop.ticks.toNat ≤ 2 ^ 58) :
    TI chunk input (Loop.resynced q0 (Loop.whole input (start chunk cart boot init config) out).1,
      (Loop.whole input (start chunk cart boot init config) out).1, (Loop.whole input (start chunk cart boot init config) out).2) :=
  { x := QuickUnit.inv_first chunk cart boot init config chunk q0 input out stop hst
    render := (first_link chunk cart boot init config input out).2.2
    pw := fun hp => by
      show (Loop.whole input (start chunk cart boot init config) out).1.powered = true
      rw [whole_state, Ratboy.Machine.cycle_powered]; exact hp
    ser := (QuickUnit.sane_first cart boot init config chunk input out).sane.serial
    rom := by
      show Cart.BANK ≤ (Loop.whole input (start chunk cart boot init config) out).1.cart.rom.size ∧ _
      rw [(LinkFrame.whole_k input (start chunk cart boot init config) out).2, start_cart]; exact hrom }

/-- **lib.rt `run` without sound (`quick_whole`) from power-on is the model's `quick::run`**
(picture on): whenever `Final.quick_run_model` returns `t` within `fuel ≤ 2^64 - 1` turns, the
specification (which the Rattle contract proves the code equal to) returns `t`'s console and serial
output. -/
theorem quick_whole_power_on (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn)
    (hrom : Cart.BANK ≤ cart.rom.size ∧ cart.rom.size < 2 ^ 62)
    (q0 : Loop.Quick) (input : Input) (out : Gb.Output) (stop : Stop) (hst : stop.ticks.toNat ≤ 2 ^ 58)
    (fuel : Nat) (hf : fuel ≤ 18446744073709551615) (t : U × Gb.Output)
    (hq : Final.quick_run_model chunk CaseBlock.blk (fun _ => True) q0 (start chunk cart boot init config) input out stop
      fuel = some t) :
    (QuickRun.quick_whole portS coreS oA (upS (pressed (start chunk cart boot init config) input))
        (absIn chunk input stop (start chunk cart boot init config).counters.frames out.serial.length)
        (absQA q0) (absGS (start chunk cart boot init config)) (ser out)).h.gb = absGS t.1 ∧
    (QuickRun.quick_whole portS coreS oA (upS (pressed (start chunk cart boot init config) input))
        (absIn chunk input stop (start chunk cart boot init config).counters.frames out.serial.length)
        (absQA q0) (absGS (start chunk cart boot init config)) (ser out)).serial = ser t.2 := by
  have f := first_link chunk cart boot init config input out
  refine quick_whole_link q0 _ out _ (turn_links chunk input stop hst _ _) (fun l h => ?_) f.1 f.2.1
    (ti_first chunk cart boot init config hrom q0 input out stop hst) fuel hf t hq
  have ho := ti_obs chunk input stop hst (start chunk cart boot init config).counters.frames out.serial.length l h
  obtain ⟨good, room, _, _⟩ := invx_lag ho.x
  exact LinkStep.settle_link chunk _ _ ho.ser good room

/-- **The end-to-end statement** (picture on): from power-on, lib.rt `run` without sound
(`quick_whole`, the code's fast run, by its Rattle contract) and lib.rt `slow_run` (the code's
reference run, `Gb::cycle` until the stop condition) return the same console and serial output, and
that is what the specification's `Gb::cycle` loop returns (run-thm: `Machine.run` is that loop),
whenever the reference run stops within `fuel ≤ 2^64 - 1` cycles. -/
theorem run_eq_slow_run (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn)
    (hrom : Cart.BANK ≤ cart.rom.size ∧ cart.rom.size < 2 ^ 62)
    (q0 : Loop.Quick) (input : Input) (out : Gb.Output) (stop : Stop) (hst : stop.ticks.toNat ≤ 2 ^ 58)
    (fuel : Nat) (hf : fuel ≤ 18446744073709551615) (t : U × Gb.Output)
    (href : Final.slow_run_model (start chunk cart boot init config) input out stop fuel = some t) :
    let i := absIn chunk input stop (start chunk cart boot init config).counters.frames out.serial.length
    let up := upS (pressed (start chunk cart boot init config) input)
    (QuickRun.quick_whole portS coreS oA up i (absQA q0) (absGS (start chunk cart boot init config)) (ser out)).h.gb =
        absGS t.1 ∧
    (QuickRun.quick_whole portS coreS oA up i (absQA q0) (absGS (start chunk cart boot init config)) (ser out)).serial =
        ser t.2 ∧
    QuickRun.slow_run portS coreS oA up i (absGS (start chunk cart boot init config)) (ser out) =
      { gb := absGS t.1, serial := ser t.2 } := by
  intro i up
  have hq := QuickUnit.quick_eq_cycle chunk cart boot init config chunk q0 input out stop hst fuel t href
  have e := quick_whole_power_on chunk cart boot init config hrom q0 input out stop hst fuel hf t hq
  exact ⟨e.1, e.2, slow_run_power_on chunk cart boot init config input out stop hst fuel hf t href⟩

theorem start_powered (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn) :
    (start chunk cart boot init config).powered = true :=
  Ratboy.Gb.fresh_powered cart (prepare_boot boot config) init config {}

/-- **lib.rt `run` from power-on**, as its Rattle contract's `machine` clause states it (the power-up
function `λ g. g`: the console starts powered), with or without sound: whenever the reference run
(`Final.slow_run_model`, which `QuickUnit.quick_eq_cycle` shows `quick::run` equals) stops within
`fuel ≤ 2^64 - 1` cycles at `t`, the specification of `run` returns `t`'s console and serial output. -/
theorem run_power_on (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn)
    (hrom : Cart.BANK ≤ cart.rom.size ∧ cart.rom.size < 2 ^ 62) (audio : Bool)
    (q0 : Loop.Quick) (input : Input) (out : Gb.Output) (stop : Stop) (hst : stop.ticks.toNat ≤ 2 ^ 58)
    (fuel : Nat) (hf : fuel ≤ 18446744073709551615) (t : U × Gb.Output)
    (href : Final.slow_run_model (start chunk cart boot init config) input out stop fuel = some t) :
    let r := QuickRun.run portS coreS oA (fun g => g) audio
      (absIn chunk input stop (start chunk cart boot init config).counters.frames out.serial.length)
      (absQA q0) (absGS (start chunk cart boot init config)) (ser out)
    r.h.gb = absGS t.1 ∧ r.serial = ser t.2 := by
  intro r
  have e := run_eq_slow_run chunk cart boot init config hrom q0 input out stop hst fuel hf t href
  have hp : input.power = true → (absGS (start chunk cart boot init config)).powered = true :=
    fun _ => start_powered chunk cart boot init config
  have cv := cycle_video_up portS coreS oA (fun g => g) (upS (pressed (start chunk cart boot init config) input))
    (absGS (start chunk cart boot init config)) input.buttons.toNat input.power chunk hp
  have qw : QuickRun.quick_whole portS coreS oA (fun g => g)
      (absIn chunk input stop (start chunk cart boot init config).counters.frames out.serial.length)
      (absQA q0) (absGS (start chunk cart boot init config)) (ser out) =
      QuickRun.quick_whole portS coreS oA (upS (pressed (start chunk cart boot init config) input))
      (absIn chunk input stop (start chunk cart boot init config).counters.frames out.serial.length)
      (absQA q0) (absGS (start chunk cart boot init config)) (ser out) := by
    unfold QuickRun.quick_whole QuickRun.first
    show QuickRun.settled_ran portS coreS chunk (QuickRun.rloop portS coreS oA (fun x => x) _ _
        (GbBusMachine.sent_after (ser out) (GbCycle.cycle_video_sent portS coreS (fun g => g)
          (absGS (start chunk cart boot init config)) input.buttons.toNat input.power chunk))
        (QuickStep.both (QuickStep.resynced_q (absQA q0) (GbCycle.cycle_video portS coreS oA (fun g => g)
          (absGS (start chunk cart boot init config)) input.buttons.toNat input.power chunk))
          (GbCycle.cycle_video portS coreS oA (fun g => g)
          (absGS (start chunk cart boot init config)) input.buttons.toNat input.power chunk))) = _
    rw [cv.1, cv.2]
    rfl
  have sr : QuickRun.slow_run portS coreS oA (fun g => g)
      (absIn chunk input stop (start chunk cart boot init config).counters.frames out.serial.length)
      (absGS (start chunk cart boot init config)) (ser out) =
      QuickRun.slow_run portS coreS oA (upS (pressed (start chunk cart boot init config) input))
      (absIn chunk input stop (start chunk cart boot init config).counters.frames out.serial.length)
      (absGS (start chunk cart boot init config)) (ser out) := by
    unfold QuickRun.slow_run
    show QuickRun.sloop portS coreS oA (fun x => x) _ _
        (GbBusMachine.sent_after (ser out) (GbCycle.cycle_video_sent portS coreS (fun g => g)
          (absGS (start chunk cart boot init config)) input.buttons.toNat input.power chunk))
        (GbCycle.cycle_video portS coreS oA (fun g => g)
          (absGS (start chunk cart boot init config)) input.buttons.toNat input.power chunk) = _
    rw [cv.1, cv.2]
    rfl
  cases audio
  · show (QuickRun.quick_whole portS coreS oA (fun g => g) _ (absQA q0) (absGS (start chunk cart boot init config)) (ser out)).h.gb = _ ∧
      (QuickRun.quick_whole portS coreS oA (fun g => g) _ (absQA q0) (absGS (start chunk cart boot init config)) (ser out)).serial = _
    rw [qw]; exact ⟨e.1, e.2.1⟩
  · show (QuickRun.slow_run portS coreS oA (fun g => g) _ (absGS (start chunk cart boot init config)) (ser out)).gb = _ ∧
      (QuickRun.slow_run portS coreS oA (fun g => g) _ (absGS (start chunk cart boot init config)) (ser out)).serial = _
    rw [sr, e.2.2]; exact ⟨rfl, rfl⟩

/-- **`run_power_on` for every cartridge the emulator accepts** (`Cart::new`). -/
theorem run_power_on_new (image : ByteArray) (cart : Cart.Cart) (hc : Cart.Cart.new image = .ok cart)
    (boot : ByteArray) (init : InitData) (config : PowerOn) (audio : Bool)
    (q0 : Loop.Quick) (input : Input) (out : Gb.Output) (stop : Stop) (hst : stop.ticks.toNat ≤ 2 ^ 58)
    (fuel : Nat) (hf : fuel ≤ 18446744073709551615) (t : U × Gb.Output)
    (href : Final.slow_run_model (start chunk cart boot init config) input out stop fuel = some t) :
    let r := QuickRun.run portS coreS oA (fun g => g) audio
      (absIn chunk input stop (start chunk cart boot init config).counters.frames out.serial.length)
      (absQA q0) (absGS (start chunk cart boot init config)) (ser out)
    r.h.gb = absGS t.1 ∧ r.serial = ser t.2 :=
  run_power_on chunk cart boot init config (Ratboy.Cart.new_rom_bounds image cart hc) audio q0 input out stop hst
    fuel hf t href

/-- **lib.rt `slow_run`'s sound samples from power-on** (the contract's `audio` clause, up = `λ g. g`):
one sample of the specification's APU levels per whole `Gb::cycle` with the power on, along the
reference run — the same states `Final.slow_run_model` (and so `quick::run`) passes through. -/
theorem slow_audio_power_on (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn)
    (input : Input) (out : Gb.Output) (stop : Stop) (hst : stop.ticks.toNat ≤ 2 ^ 58) (fuel : Nat)
    (hf : fuel ≤ 18446744073709551615) (t : U × Gb.Output)
    (h : Final.slow_run_model (start chunk cart boot init config) input out stop fuel = some t)
    (a : List ApuState.ApuLevels) :
    QuickRun.slow_audio portS coreS oA (fun g => g)
        (absIn chunk input stop (start chunk cart boot init config).counters.frames out.serial.length)
        (absGS (start chunk cart boot init config)) (ser out) a =
      refAudio input stop (start chunk cart boot init config).counters.frames out.serial.length fuel
        (Loop.whole input (start chunk cart boot init config) out)
        (sampledL input (Loop.whole input (start chunk cart boot init config) out).1 a) := by
  have f := first_link chunk cart boot init config input out
  have cv := cycle_video_up portS coreS oA (fun g => g) (upS (pressed (start chunk cart boot init config) input))
    (absGS (start chunk cart boot init config)) input.buttons.toNat input.power chunk
    (fun _ => start_powered chunk cart boot init config)
  exact slow_audio_link _ out (fun g => g) (ref_links chunk input stop hst _ _) (cv.1.trans f.1)
    (by rw [cv.2]; exact f.2.1) (refI_first chunk cart boot init config input out) fuel hf t h a

/-! ## From the console as `Gb::power_on` leaves it -/

/-- The first whole cycle of the specification from `Gb::power_on` is the one from `start` (the
picture switch set as wanted), when the power stays on or the picture is wanted. -/
theorem first_raw (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn) (input : Input)
    (hpc : input.power = true ∨ chunk = true) :
    GbCycle.cycle_video portS coreS oA (fun g => g) (absGS (Ratboy.Gb.power_on cart boot init config : U))
        input.buttons.toNat input.power chunk =
      GbCycle.cycle_video portS coreS oA (fun g => g) (absGS (start chunk cart boot init config))
        input.buttons.toNat input.power chunk ∧
    GbCycle.cycle_video_sent portS coreS (fun g => g) (absGS (Ratboy.Gb.power_on cart boot init config : U))
        input.buttons.toNat input.power chunk =
      GbCycle.cycle_video_sent portS coreS (fun g => g) (absGS (start chunk cart boot init config))
        input.buttons.toNat input.power chunk := by
  rcases hpc with hp | hc
  · rw [hp]
    have := Ratboy.Machine.HeadlessSpec.first_cycle_video (Ratboy.Gb.power_on cart boot init config : U) (fun g => g)
      input.buttons.toNat chunk (Ratboy.Gb.fresh_powered cart (prepare_boot boot config) init config {})
    exact ⟨this.1.symm, this.2.symm⟩
  · subst hc
    have e : absGS (start true cart boot init config) = absGS (Ratboy.Gb.power_on cart boot init config : U) := by
      show absGS { (Ratboy.Gb.power_on cart boot init config : U) with
        ppu := (Ratboy.Gb.power_on cart boot init config : U).ppu.map (Ratboy.Ppu.Ppu.set_render · true) } = _
      rw [Ratboy.Machine.HeadlessSpec.absGS_set_render, Ratboy.Machine.HeadlessSpec.rendered_eq,
        Ratboy.Machine.HeadlessSpec.set_render_same _ true (Reach.power_on_render cart boot init config)]
    rw [e]; exact ⟨rfl, rfl⟩

/-- **lib.rt `run` from the console as `Gb::power_on` leaves it** (the contract's `machine` clause),
with or without sound, the picture wanted or not (with the power on when it is not wanted): it
returns the reference run's console and serial output. -/
theorem run_power_on_raw (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn)
    (hrom : Cart.BANK ≤ cart.rom.size ∧ cart.rom.size < 2 ^ 62) (audio : Bool)
    (q0 : Loop.Quick) (input : Input) (out : Gb.Output) (stop : Stop) (hst : stop.ticks.toNat ≤ 2 ^ 58)
    (hpc : input.power = true ∨ chunk = true)
    (fuel : Nat) (hf : fuel ≤ 18446744073709551615) (t : U × Gb.Output)
    (href : Final.slow_run_model (start chunk cart boot init config) input out stop fuel = some t) :
    let r := QuickRun.run portS coreS oA (fun g => g) audio
      (absIn chunk input stop (Ratboy.Gb.power_on cart boot init config : U).counters.frames out.serial.length)
      (absQA q0) (absGS (Ratboy.Gb.power_on cart boot init config : U)) (ser out)
    r.h.gb = absGS t.1 ∧ r.serial = ser t.2 := by
  intro r
  have e := run_power_on chunk cart boot init config hrom audio q0 input out stop hst fuel hf t href
  have fr := first_raw chunk cart boot init config input hpc
  have hr : r = QuickRun.run portS coreS oA (fun g => g) audio
      (absIn chunk input stop (start chunk cart boot init config).counters.frames out.serial.length)
      (absQA q0) (absGS (start chunk cart boot init config)) (ser out) := by
    show QuickRun.run portS coreS oA (fun g => g) audio
      (absIn chunk input stop (start chunk cart boot init config).counters.frames out.serial.length)
      (absQA q0) (absGS (Ratboy.Gb.power_on cart boot init config : U)) (ser out) = _
    cases audio
    · show QuickRun.quick_whole portS coreS oA (fun g => g) _ (absQA q0) (absGS (Ratboy.Gb.power_on cart boot init config : U)) (ser out) =
        QuickRun.quick_whole portS coreS oA (fun g => g) _ (absQA q0) (absGS (start chunk cart boot init config)) (ser out)
      unfold QuickRun.quick_whole QuickRun.first
      show QuickRun.settled_ran portS coreS chunk (QuickRun.rloop portS coreS oA (fun x => x) _ _
          (GbBusMachine.sent_after (ser out) (GbCycle.cycle_video_sent portS coreS (fun g => g)
            (absGS (Ratboy.Gb.power_on cart boot init config : U)) input.buttons.toNat input.power chunk))
          (QuickStep.both (QuickStep.resynced_q (absQA q0) (GbCycle.cycle_video portS coreS oA (fun g => g)
            (absGS (Ratboy.Gb.power_on cart boot init config : U)) input.buttons.toNat input.power chunk))
            (GbCycle.cycle_video portS coreS oA (fun g => g)
            (absGS (Ratboy.Gb.power_on cart boot init config : U)) input.buttons.toNat input.power chunk))) = _
      rw [fr.1, fr.2]
      rfl
    · unfold QuickRun.run
      dsimp only
      have es : QuickRun.slow_run portS coreS oA (fun g => g)
          (absIn chunk input stop (start chunk cart boot init config).counters.frames out.serial.length)
          (absGS (Ratboy.Gb.power_on cart boot init config : U)) (ser out) =
          QuickRun.slow_run portS coreS oA (fun g => g)
          (absIn chunk input stop (start chunk cart boot init config).counters.frames out.serial.length)
          (absGS (start chunk cart boot init config)) (ser out) := by
        unfold QuickRun.slow_run
        show QuickRun.sloop portS coreS oA (fun x => x) _ _
            (GbBusMachine.sent_after (ser out) (GbCycle.cycle_video_sent portS coreS (fun g => g)
              (absGS (Ratboy.Gb.power_on cart boot init config : U)) input.buttons.toNat input.power chunk))
            (GbCycle.cycle_video portS coreS oA (fun g => g)
              (absGS (Ratboy.Gb.power_on cart boot init config : U)) input.buttons.toNat input.power chunk) = _
        rw [fr.1, fr.2]
        rfl
      rw [es]
  rw [hr]; exact e

end Ratboy.Quick.LinkRunUnit
