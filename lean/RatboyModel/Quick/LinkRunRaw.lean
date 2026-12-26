/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.LinkRunUnit
/-! # lib.rt `run` from `Gb::power_on`, for every input

`LinkRunUnit.run_power_on_raw` needs the power on or the picture wanted: `Gb::power_on` has the
render switch on, and an unpowered first cycle does not switch it. With the power off the whole run
is unpowered (the input is the same for every cycle), no dot is run, and `run` does not depend on
`Output::want_video` at all (`run_want_off`). So the missing case is the picture-wanted one, and the
reference run is the model's from `Gb::power_on` itself (`run_power_on_off`). `run_power_on_any`
is the statement for every input. -/

namespace Ratboy.Quick.LinkRunRaw

open Ratboy.Gb Ratboy.Quick.Lib Ratboy.Machine Ratboy.Machine.Link
open Ratboy.Machine.Link.Real (portS coreS absGS oA)
open Ratboy.Quick.LinkStep (U absQA)
open Ratboy.Quick.LinkRun
open Ratboy.Quick.LinkRunUnit (start)
open RatboyModel.Spec
open RatboyModel.Spec.QuickStep (Held QAll)

/-! ## With the power off, the specification's `run` does not read `want` -/

section Spec

variable (port : GbMachine.GbPpuPort PpuState.PpuState) (core : GbMachine.GbPpuCore PpuState.PpuState)
  (apu : GbMachine.GbApuOps ApuState.ApuCore)
  (up : GbMachine.GbCore PpuState.PpuState ApuState.ApuCore → GbMachine.GbCore PpuState.PpuState ApuState.ApuCore)

/-- Between cycles of an unpowered run: nothing is owed to the display unit. -/
def Off (h : Held) : Prop := h.q.synced = h.gb.counters.ticks ∧ h.gb.powered = false

theorem synced_all_off (w : Bool) (q : QAll) (g : GbMachine.GbCore PpuState.PpuState ApuState.ApuCore)
    (e : q.synced = g.counters.ticks) :
    QuickStep.synced_all port core w (QuickStep.both q g) = QuickStep.both q g := by
  have b : Nat.beq g.counters.ticks q.synced = true := by rw [e]; exact Nat.beq_refl _
  unfold QuickStep.synced_all QuickStep.synced_q QuickSync.sync_gb QuickStep.cart_of QuickStep.both
  dsimp only
  simp only [b]
  rw [← e]

theorem catch_up_off (w : Bool) (q : QAll) (g : GbMachine.GbCore PpuState.PpuState ApuState.ApuCore)
    (e : q.synced = g.counters.ticks) :
    QuickStep.catch_up port core w q g = QuickStep.requeued (QuickStep.both (QuickStep.unvalid q) g) :=
  congrArg QuickStep.requeued (synced_all_off port core w (QuickStep.unvalid q) g e)

theorem settle_off (w : Bool) (q : QAll) (g : GbMachine.GbCore PpuState.PpuState ApuState.ApuCore)
    (e : q.synced = g.counters.ticks) :
    QuickStep.settle port core w q g =
      QuickStep.told_held port (QuickStep.flushed (QuickStep.cart_synced (QuickStep.both q g))) :=
  congrArg (fun h => QuickStep.told_held port (QuickStep.flushed (QuickStep.cart_synced h)))
    (synced_all_off port core w q g e)

theorem at_event_off (w1 w2 : Bool) (h : Held) (o : Off h) :
    QuickRun.at_event port core w1 h = QuickRun.at_event port core w2 h ∧
      Off (QuickRun.at_event port core w1 h) := by
  have k : ∀ w, QuickRun.at_event port core w h =
      (match Nat.ble h.q.next_event h.gb.counters.ticks with
        | true => QuickStep.catch_up port core w h.q h.gb
        | false => h) := fun _ => rfl
  rw [k w1, k w2]
  cases Nat.ble h.q.next_event h.gb.counters.ticks
  · exact ⟨rfl, o⟩
  · show QuickStep.catch_up port core w1 h.q h.gb = QuickStep.catch_up port core w2 h.q h.gb ∧
      Off (QuickStep.catch_up port core w1 h.q h.gb)
    rw [catch_up_off port core w1 _ _ o.1, catch_up_off port core w2 _ _ o.1]
    exact ⟨rfl, o⟩

theorem headed_off (w1 w2 : Bool) (stop : QuickStep.QStop) (h : Held) (o : Off h) :
    QuickRun.headed port core w1 stop h = QuickRun.headed port core w2 stop h ∧
      Off (QuickRun.headed port core w1 stop h) := by
  obtain ⟨a, oa⟩ := at_event_off port core w1 w2 h o
  have k : ∀ w, QuickRun.headed port core w stop h =
      (match (Nat.ble stop.opcode 255 && !QuickLibStep.plain_pc (QuickRun.at_event port core w h).gb.cpu.pc) with
        | true => QuickStep.flushed (QuickStep.cart_synced (QuickStep.catch_up port core w
            (QuickRun.at_event port core w h).q (QuickRun.at_event port core w h).gb))
        | false => QuickRun.at_event port core w h) := fun _ => rfl
  rw [k w1, k w2, ← a]
  generalize QuickRun.at_event port core w1 h = e at oa ⊢
  cases (Nat.ble stop.opcode 255 && !QuickLibStep.plain_pc e.gb.cpu.pc)
  · exact ⟨rfl, oa⟩
  · show QuickStep.flushed (QuickStep.cart_synced (QuickStep.catch_up port core w1 e.q e.gb)) =
        QuickStep.flushed (QuickStep.cart_synced (QuickStep.catch_up port core w2 e.q e.gb)) ∧
      Off (QuickStep.flushed (QuickStep.cart_synced (QuickStep.catch_up port core w1 e.q e.gb)))
    rw [catch_up_off port core w1 _ _ oa.1, catch_up_off port core w2 _ _ oa.1]
    exact ⟨rfl, oa⟩

/-- An unpowered input's cycle leaves the console unpowered. -/
theorem cycle_off (g : GbMachine.GbCore PpuState.PpuState ApuState.ApuCore) (b : Nat) (w : Bool) :
    (GbCycle.cycle_video port core apu up g b false w).powered = false := by
  show (GbCycle.settled up (GbCycle.buttons_set g b) false).powered = false
  have k : GbCycle.settled up (GbCycle.buttons_set g b) false =
      (match g.powered with
        | true => GbCycle.cut (GbCycle.buttons_set g b)
        | false => GbCycle.buttons_set g b) := rfl
  rw [k]
  cases h : g.powered
  · exact h
  · rfl

/-- The two inputs differ in `want` only, with the power off. -/
abbrev offIn (b : Nat) (w : Bool) (stop : QuickStep.QStop) (f0 s0 : Nat) : QuickRun.RunIn :=
  { buttons := b, power := false, want := w, stop := stop, frame0 := f0, serial0 := s0 }

theorem rloop_off (b : Nat) (w1 w2 : Bool) (stop : QuickStep.QStop) (f0 s0 : Nat) :
    ∀ (fuel : Nat) (serial : List Nat) (h : Held), Off h →
      QuickRun.rloop port core apu up (offIn b w1 stop f0 s0) fuel serial h =
        QuickRun.rloop port core apu up (offIn b w2 stop f0 s0) fuel serial h ∧
      Off (QuickRun.rloop port core apu up (offIn b w1 stop f0 s0) fuel serial h).h
  | 0, _, _, o => ⟨rfl, o⟩
  | fuel + 1, serial, h, o => by
    obtain ⟨a, oa⟩ := headed_off port core w1 w2 stop h o
    have st : QuickRun.stepped_ran port core apu up (offIn b w1 stop f0 s0) h =
        QuickRun.stepped_ran port core apu up (offIn b w2 stop f0 s0) h := by
      show QuickRun.whole port core apu up w1
          (QuickStep.settle port core w1 (QuickRun.headed port core w1 stop h).q
            (QuickRun.headed port core w1 stop h).gb) b false =
        QuickRun.whole port core apu up w2
          (QuickStep.settle port core w2 (QuickRun.headed port core w2 stop h).q
            (QuickRun.headed port core w2 stop h).gb) b false
      rw [← a, settle_off port core w1 _ _ oa.1, settle_off port core w2 _ _ oa.1]
      rfl
    have so : Off (QuickRun.stepped_ran port core apu up (offIn b w1 stop f0 s0) h).h :=
      ⟨rfl, cycle_off port core apu up _ b w1⟩
    have ih := rloop_off b w1 w2 stop f0 s0 fuel
      (GbBusMachine.sent_after serial (QuickRun.stepped_ran port core apu up (offIn b w1 stop f0 s0) h).sent) _ so
    unfold QuickRun.rloop
    dsimp only
    rw [← a, ← st]
    cases QuickStep.should_stop core apu (QuickRun.headed port core w1 stop h).gb serial.length stop f0 s0
    · exact ih
    · exact ⟨rfl, oa⟩

theorem sloop_off (b : Nat) (w1 w2 : Bool) (stop : QuickStep.QStop) (f0 s0 : Nat) :
    ∀ (fuel : Nat) (serial : List Nat) (g : GbMachine.GbCore PpuState.PpuState ApuState.ApuCore),
      QuickRun.sloop port core apu up (offIn b w1 stop f0 s0) fuel serial g =
        QuickRun.sloop port core apu up (offIn b w2 stop f0 s0) fuel serial g
  | 0, _, _ => rfl
  | fuel + 1, serial, g => by
    unfold QuickRun.sloop
    dsimp only
    cases QuickStep.should_stop core apu g serial.length stop f0 s0
    · exact sloop_off b w1 w2 stop f0 s0 fuel _ _
    · rfl

/-- **With the power off, `run` does not depend on `want`**, with or without sound. -/
theorem run_want_off (audio : Bool) (b : Nat) (w1 w2 : Bool) (stop : QuickStep.QStop) (f0 s0 : Nat)
    (q : QAll) (g : GbMachine.GbCore PpuState.PpuState ApuState.ApuCore) (serial : List Nat) :
    QuickRun.run port core apu up audio (offIn b w1 stop f0 s0) q g serial =
      QuickRun.run port core apu up audio (offIn b w2 stop f0 s0) q g serial := by
  cases audio
  · show QuickRun.quick_whole port core apu up (offIn b w1 stop f0 s0) q g serial =
      QuickRun.quick_whole port core apu up (offIn b w2 stop f0 s0) q g serial
    have o : Off (QuickRun.first port core apu up (offIn b w1 stop f0 s0) q g) :=
      ⟨rfl, cycle_off port core apu up g b w1⟩
    have r := rloop_off port core apu (fun x => x) b w1 w2 stop f0 s0 18446744073709551615
      (GbBusMachine.sent_after serial (GbCycle.cycle_video_sent port core up g b false w1)) _ o
    have e1 : QuickRun.first port core apu up (offIn b w1 stop f0 s0) q g =
        QuickRun.first port core apu up (offIn b w2 stop f0 s0) q g := rfl
    have e2 : GbCycle.cycle_video_sent port core up g b false w1 =
        GbCycle.cycle_video_sent port core up g b false w2 := rfl
    unfold QuickRun.quick_whole
    dsimp only
    rw [← e1, ← e2, ← r.1]
    have sr : ∀ (w : Bool) (x : QuickRun.Ran), QuickRun.settled_ran port core w x =
        { h := QuickStep.settle port core w x.h.q x.h.gb, serial := x.serial } := fun _ _ => rfl
    rw [sr, sr]
    show ({ h := QuickStep.settle port core w1 _ _, serial := _ } : QuickRun.Ran) =
      { h := QuickStep.settle port core w2 _ _, serial := _ }
    rw [settle_off port core w1 _ _ r.2.1, settle_off port core w2 _ _ r.2.1]
  · have s : QuickRun.slow_run port core apu up (offIn b w1 stop f0 s0) g serial =
        QuickRun.slow_run port core apu up (offIn b w2 stop f0 s0) g serial :=
      sloop_off port core apu (fun x => x) b w1 w2 stop f0 s0 _ _ _
    unfold QuickRun.run
    dsimp only
    rw [s]

end Spec

/-! ## From `Gb::power_on` -/

/-- `Gb::power_on` has the picture on already. -/
theorem start_true (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn) :
    start true cart boot init config = (Ratboy.Gb.power_on cart boot init config : U) := by
  have r : (Ratboy.Gb.power_on cart boot init config : U).ppu.ppu.render = true :=
    Reach.power_on_render cart boot init config
  have e : (Ratboy.Gb.power_on cart boot init config : U).ppu.map (Ratboy.Ppu.Ppu.set_render · true) =
      (Ratboy.Gb.power_on cart boot init config : U).ppu := by
    generalize (Ratboy.Gb.power_on cart boot init config : U).ppu = u at r ⊢
    obtain ⟨p, v⟩ := u
    have : Ratboy.Ppu.Ppu.set_render p true = p := by
      have r' : p.render = true := r
      unfold Ratboy.Ppu.Ppu.set_render
      rw [r']
      show { p with render := true } = p
      rw [← r']
    exact congrArg (fun x => ({ ppu := x, video := v } : Ratboy.Ppu.Unit)) this
  show { (Ratboy.Gb.power_on cart boot init config : U) with
    ppu := (Ratboy.Gb.power_on cart boot init config : U).ppu.map (Ratboy.Ppu.Ppu.set_render · true) } = _
  rw [e]

/-- **lib.rt `run` from the console as `Gb::power_on` leaves it, with the power off**, with or
without sound, the picture wanted or not: it returns the console and serial output of the reference
run from that same console. -/
theorem run_power_on_off (chunk : Bool) (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn)
    (hrom : Cart.BANK ≤ cart.rom.size ∧ cart.rom.size < 2 ^ 62) (audio : Bool)
    (q0 : Loop.Quick) (input : Input) (out : Gb.Output) (stop : Stop) (hst : stop.ticks.toNat ≤ 2 ^ 58)
    (hp : input.power = false)
    (fuel : Nat) (hf : fuel ≤ 18446744073709551615) (t : U × Gb.Output)
    (href : Final.slow_run_model (Ratboy.Gb.power_on cart boot init config : U) input out stop fuel = some t) :
    let r := QuickRun.run portS coreS oA (fun g => g) audio
      (absIn chunk input stop (Ratboy.Gb.power_on cart boot init config : U).counters.frames out.serial.length)
      (absQA q0) (absGS (Ratboy.Gb.power_on cart boot init config : U)) (ser out)
    r.h.gb = absGS t.1 ∧ r.serial = ser t.2 := by
  intro r
  rw [← start_true] at href
  have e := LinkRunUnit.run_power_on_raw true cart boot init config hrom audio q0 input out stop hst
    (Or.inr rfl) fuel hf t href
  have w : ∀ c : Bool, absIn c input stop (Ratboy.Gb.power_on cart boot init config : U).counters.frames out.serial.length =
      offIn input.buttons.toNat c (LinkGbStep.absStop stop)
        (Ratboy.Gb.power_on cart boot init config : U).counters.frames.toNat out.serial.length := by
    intro c
    unfold absIn offIn
    rw [hp]
  have same := run_want_off portS coreS oA (fun g => g) audio input.buttons.toNat chunk true
    (LinkGbStep.absStop stop) (Ratboy.Gb.power_on cart boot init config : U).counters.frames.toNat out.serial.length
    (absQA q0) (absGS (Ratboy.Gb.power_on cart boot init config : U)) (ser out)
  rw [← w, ← w] at same
  show (QuickRun.run _ _ _ _ _ _ _ _ _).h.gb = _ ∧ (QuickRun.run _ _ _ _ _ _ _ _ _).serial = _
  rw [same]
  exact e

/-- **lib.rt `run` from the console as `Gb::power_on` leaves it, for every input**: the reference
run starts with the render switch as `Output::want_video` asks, or, with the power off, on (as
`Gb::power_on` leaves it, `start_true`). -/
theorem run_power_on_any (chunk : Bool) (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn)
    (hrom : Cart.BANK ≤ cart.rom.size ∧ cart.rom.size < 2 ^ 62) (audio : Bool)
    (q0 : Loop.Quick) (input : Input) (out : Gb.Output) (stop : Stop) (hst : stop.ticks.toNat ≤ 2 ^ 58)
    (fuel : Nat) (hf : fuel ≤ 18446744073709551615) (t : U × Gb.Output)
    (href : Final.slow_run_model (start (chunk || !input.power) cart boot init config) input out stop fuel = some t) :
    let r := QuickRun.run portS coreS oA (fun g => g) audio
      (absIn chunk input stop (Ratboy.Gb.power_on cart boot init config : U).counters.frames out.serial.length)
      (absQA q0) (absGS (Ratboy.Gb.power_on cart boot init config : U)) (ser out)
    r.h.gb = absGS t.1 ∧ r.serial = ser t.2 := by
  cases hp : input.power
  · rw [hp, Bool.not_false, Bool.or_true, start_true] at href
    exact run_power_on_off chunk cart boot init config hrom audio q0 input out stop hst hp fuel hf t href
  · rw [hp, Bool.not_true, Bool.or_false] at href
    exact LinkRunUnit.run_power_on_raw chunk cart boot init config hrom audio q0 input out stop hst
      (Or.inl hp) fuel hf t href

end Ratboy.Quick.LinkRunRaw
