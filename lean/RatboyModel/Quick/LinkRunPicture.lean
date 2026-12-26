/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.LinkRun
import RatboyModel.Quick.LinkPicture
/-! # The picture of lib.rt `run` and `slow_run`

`crates/quick/specs/QuickRun.antt` states the picture a run leaves (`Output::video`) by
`sloop_picture`, `slow_run_picture`, `rloop_picture` and `run_picture`, beside the state functions.
The model keeps the picture in the display unit, so a run's picture is the display unit's at the end.
These are the loop links of `Quick/LinkRun.lean` for the picture: given the per-step links (`RefPic`,
`TurnPic`), the specification's picture of the loop is the model's. The model draws, so the picture
is wanted (`want_video` = `true`). -/

namespace Ratboy.Quick.LinkRun

open Ratboy.Gb Ratboy.Quick.Lib Ratboy.Machine.Link
open Ratboy.Quick.LinkGbStep (absStop)
open Ratboy.Machine.Link.Real (portS coreS absGS oA)
open Ratboy.Machine.Link.Video (picS)
open Ratboy.Quick.LinkStep (U absQA)
open Ratboy.Quick.Behind (vid)
open RatboyModel.Spec

/-- On a powered console the power-up function does not matter to the picture either. -/
theorem cycle_picture_up {P' X V : Type} (port : GbMachine.GbPpuPort P') (core : GbMachine.GbPpuCore P')
    (apu : GbMachine.GbApuOps X) (pic : GbMachine.GbPpuPicture P' V)
    (u u' : GbMachine.GbCore P' X → GbMachine.GbCore P' X)
    (g : GbMachine.GbCore P' X) (b : Nat) (pw w : Bool) (h : pw = true → g.powered = true) (v : V) :
    GbCycle.cycle_picture port core apu pic u g b pw w v = GbCycle.cycle_picture port core apu pic u' g b pw w v := by
  have e := settled_up u u' (GbCycle.buttons_set g b) pw h
  unfold GbCycle.cycle_picture
  dsimp only
  rw [e]

/-- What the picture link of `slow_run`'s loop needs of each whole cycle. -/
def RefPic (input : Input) (stop : Stop) (f0 : UInt64) (s0 : Nat) (R : U × Output → Prop) : Prop :=
  ∀ s, R s → should_stop s.1 s.2 stop f0 s0 = false →
    GbCycle.cycle_picture portS coreS oA picS (fun x => x) (absGS s.1) input.buttons.toNat input.power true
        (vid s.1) = vid (Loop.whole input s.1 s.2).1

/-- **The picture of lib.rt `slow_run`'s loop is the reference loop's** (`Sim.refLoop`). -/
theorem sloop_picture_link {input : Input} {stop : Stop} {f0 : UInt64} {s0 : Nat}
    {R : U × Output → Prop} (K : RefLinks true input stop f0 s0 R) (P : RefPic input stop f0 s0 R) :
    ∀ (n : Nat) (s t : U × Output), R s →
      Sim.refLoop (Final.ref input) (Final.refStop stop f0 s0) n s = some t →
      ∀ fuel, n ≤ fuel →
        QuickRun.sloop_picture portS coreS oA picS (fun x => x) (absIn true input stop f0 s0) fuel (ser s.2)
          (absGS s.1) (vid s.1) = vid t.1
  | 0, _, _, _, h, _, _ => by cases h
  | n + 1, s, t, hs, h, fuel, hf => by
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hst := K.stp s hs
    unfold QuickRun.sloop_picture
    show (match QuickStep.should_stop coreS oA (absGS s.1) (ser s.2).length (absStop stop) f0.toNat s0 with
      | true => _ | false => _) = _
    rw [show (ser s.2).length = s.2.serial.length from List.length_map _, hst]
    simp only [Sim.refLoop, Final.refStop] at h
    cases hq : should_stop s.1 s.2 stop f0 s0
    · simp only [hq, Bool.false_eq_true, if_false] at h
      obtain ⟨e1, e2⟩ := K.step s hs hq
      have ih := sloop_picture_link K P n _ t (K.keep s hs hq) h f (by omega)
      show QuickRun.sloop_picture portS coreS oA picS (fun x => x) (absIn true input stop f0 s0) f
        (GbBusMachine.sent_after (ser s.2) (GbCycle.cycle_video_sent portS coreS (fun x => x) (absGS s.1)
          input.buttons.toNat input.power true))
        (GbCycle.cycle_video portS coreS oA (fun x => x) (absGS s.1) input.buttons.toNat input.power true)
        (GbCycle.cycle_picture portS coreS oA picS (fun x => x) (absGS s.1) input.buttons.toNat input.power
          true (vid s.1)) = _
      rw [e1, sent_after_eq, P s hs hq]
      have es : ser s.2 ++ (GbCycle.cycle_video_sent portS coreS (fun x => x) (absGS s.1)
          input.buttons.toNat input.power true).toList = ser (Loop.whole input s.1 s.2).2 := by
        unfold ser; rw [e2]
      rw [es]
      exact ih
    · simp only [hq, if_true, Option.some.injEq] at h
      subst h
      rfl

/-- **The picture of lib.rt `slow_run`, from its start**: the first cycle's, then the loop's. -/
theorem slow_run_picture_link {input : Input} {stop : Stop} {R : U × Output → Prop}
    (g : U) (out : Output)
    (up : GbMachine.GbCore PpuState.PpuState ApuState.ApuCore → GbMachine.GbCore PpuState.PpuState ApuState.ApuCore)
    (K : RefLinks true input stop g.counters.frames out.serial.length R)
    (P : RefPic input stop g.counters.frames out.serial.length R)
    (h1 : GbCycle.cycle_video portS coreS oA up (absGS g) input.buttons.toNat input.power true =
      absGS (Loop.whole input g out).1)
    (h2 : Sent out (Loop.whole input g out).2
      (GbCycle.cycle_video_sent portS coreS up (absGS g) input.buttons.toNat input.power true))
    (h3 : GbCycle.cycle_picture portS coreS oA picS up (absGS g) input.buttons.toNat input.power true (vid g) =
      vid (Loop.whole input g out).1)
    (hR : R (Loop.whole input g out))
    (fuel : Nat) (hf : fuel ≤ 18446744073709551615) (t : U × Output)
    (hq : Final.slow_run_model g input out stop fuel = some t) :
    QuickRun.slow_run_picture portS coreS oA picS up (absIn true input stop g.counters.frames out.serial.length)
        (absGS g) (ser out) (vid g) = vid t.1 := by
  unfold Final.slow_run_model at hq
  dsimp only at hq
  have hser : GbBusMachine.sent_after (ser out)
      (GbCycle.cycle_video_sent portS coreS up (absGS g) input.buttons.toNat input.power true) =
      ser (Loop.whole input g out).2 := by
    rw [sent_after_eq]; unfold ser; rw [h2]
  unfold QuickRun.slow_run_picture
  show QuickRun.sloop_picture portS coreS oA picS (fun x => x) _ 18446744073709551615
    (GbBusMachine.sent_after (ser out) (GbCycle.cycle_video_sent portS coreS up (absGS g)
      input.buttons.toNat input.power true))
    (GbCycle.cycle_video portS coreS oA up (absGS g) input.buttons.toNat input.power true)
    (GbCycle.cycle_picture portS coreS oA picS up (absGS g) input.buttons.toNat input.power true (vid g)) = _
  rw [hser, h1, h3]
  exact sloop_picture_link K P fuel _ t hR hq _ hf

/-! ## `run` -/

/-- The picture of a state of the model's quick loop. -/
abbrev vidL (l : Final.L Ppu.Unit Ratboy.Apu.Apu) : PpuVideo.PpuVideo := vid l.2.1

/-- What the picture link of `run`'s loop needs of each turn: the loop head's catch-ups and the
step draw the specification's picture. -/
structure TurnPic (input : Input) (stop : Stop) (f0 : UInt64) (s0 : Nat)
    (I : Final.L Ppu.Unit Ratboy.Apu.Apu → Prop) : Prop where
  obs : ∀ l, I l → QuickRun.headed_picture portS coreS picS true (absStop stop) (absL l) (vidL l) =
    vidL (Final.obs true stop l)
  step : ∀ l, I l → should_stop (Final.obs true stop l).2.1 (Final.obs true stop l).2.2 stop f0 s0 = false →
    QuickRun.step_picture portS coreS oA picS (fun x => x) true (absQA (Final.obs true stop l).1)
        (absGS (Final.obs true stop l).2.1) input.buttons.toNat input.power (absStop stop)
        (vidL (Final.obs true stop l)) =
      vidL (Loop.step true CaseBlock.blk (Final.obs true stop l).1 (Final.obs true stop l).2.1 input
        (Final.obs true stop l).2.2 stop)

/-- **The picture of lib.rt `run`'s loop is the model's**, wherever the model's loop stops. -/
theorem rloop_picture_link {input : Input} {stop : Stop} {f0 : UInt64} {s0 : Nat}
    {I : Final.L Ppu.Unit Ratboy.Apu.Apu → Prop} (T : TurnLinks true input stop f0 s0 I)
    (P : TurnPic input stop f0 s0 I) (J : Final.L Ppu.Unit Ratboy.Apu.Apu → Prop) :
    ∀ (n : Nat) (l r : Final.L Ppu.Unit Ratboy.Apu.Apu), I l →
      (Final.engine true CaseBlock.blk input stop f0 s0 J).loop n l = some r →
      ∀ fuel, n ≤ fuel →
        QuickRun.rloop_picture portS coreS oA picS (fun x => x) (absIn true input stop f0 s0) fuel (ser l.2.2)
          (absL l) (vidL l) = vidL r
  | 0, _, _, _, h, _, _ => by cases h
  | n + 1, l, r, hl, h, fuel, hf => by
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have ho := T.obs l hl
    have hoo := T.obs_out l hl
    have hs := T.stp l hl
    have hp := P.obs l hl
    unfold QuickRun.rloop_picture
    show (match QuickStep.should_stop coreS oA (QuickRun.headed portS coreS true (absStop stop) (absL l)).gb
        (ser l.2.2).length (absStop stop) f0.toNat s0 with
      | true => _ | false => _) = _
    rw [ho]
    have hlen : (ser l.2.2).length = (Final.obs true stop l).2.2.serial.length := by
      rw [hoo]; exact List.length_map _
    rw [show (absL (Final.obs true stop l)).gb = absGS (Final.obs true stop l).2.1 from rfl, hlen, hs]
    simp only [Sim.Lag.loop, Final.engine] at h
    cases hq : should_stop (Final.obs true stop l).2.1 (Final.obs true stop l).2.2 stop f0 s0
    · rw [hq] at h
      simp only [Bool.false_eq_true, if_false] at h
      obtain ⟨e1, e2⟩ := T.step l hl hq
      have ih := rloop_picture_link T P J n _ r (T.keep l hl hq) h f (by omega)
      show QuickRun.rloop_picture portS coreS oA picS (fun x => x) (absIn true input stop f0 s0) f
        (GbBusMachine.sent_after (ser l.2.2) (QuickRun.stepped_ran portS coreS oA (fun x => x)
          (absIn true input stop f0 s0) (absL l)).sent)
        (QuickRun.stepped_ran portS coreS oA (fun x => x) (absIn true input stop f0 s0) (absL l)).h
        (QuickRun.stepped_ran_picture portS coreS oA picS (fun x => x) (absIn true input stop f0 s0) (absL l)
          (vidL l)) = _
      have hst : QuickRun.stepped_ran portS coreS oA (fun x => x) (absIn true input stop f0 s0) (absL l) =
          QuickRun.step portS coreS oA (fun x => x) true (absQA (Final.obs true stop l).1)
            (absGS (Final.obs true stop l).2.1) input.buttons.toNat input.power (absStop stop) := by
        unfold QuickRun.stepped_ran
        dsimp only
        rw [show QuickRun.headed portS coreS (absIn true input stop f0 s0).want (absIn true input stop f0 s0).stop (absL l)
          = absL (Final.obs true stop l) from ho]
        rfl
      have hsp : QuickRun.stepped_ran_picture portS coreS oA picS (fun x => x) (absIn true input stop f0 s0)
          (absL l) (vidL l) =
          QuickRun.step_picture portS coreS oA picS (fun x => x) true (absQA (Final.obs true stop l).1)
            (absGS (Final.obs true stop l).2.1) input.buttons.toNat input.power (absStop stop)
            (vidL (Final.obs true stop l)) := by
        unfold QuickRun.stepped_ran_picture
        dsimp only
        rw [show QuickRun.headed portS coreS (absIn true input stop f0 s0).want (absIn true input stop f0 s0).stop (absL l)
          = absL (Final.obs true stop l) from ho]
        rw [show QuickRun.headed_picture portS coreS picS (absIn true input stop f0 s0).want
            (absIn true input stop f0 s0).stop (absL l) (vidL l) = vidL (Final.obs true stop l) from hp]
        rfl
      rw [hst, hsp, e1, P.step l hl hq, sent_after_eq]
      have es : ser l.2.2 ++ (QuickRun.step portS coreS oA (fun x => x) true (absQA (Final.obs true stop l).1)
            (absGS (Final.obs true stop l).2.1) input.buttons.toNat input.power (absStop stop)).sent.toList =
          ser (Loop.step true CaseBlock.blk (Final.obs true stop l).1 (Final.obs true stop l).2.1 input
            (Final.obs true stop l).2.2 stop).2.2 := by
        unfold ser; rw [e2, hoo]
      rw [es]
      exact ih
    · rw [hq] at h
      simp only [if_true, Option.some.injEq] at h
      subst h
      exact hp

/-- **The picture of lib.rt `run` without sound (`quick_whole_picture`) is the model's
`quick::run`'s** (`Final.quick_run_model`): the first whole cycle, the loop, `settle`. -/
theorem quick_whole_picture_link {input : Input} {stop : Stop} {I : Final.L Ppu.Unit Ratboy.Apu.Apu → Prop}
    (q0 : Loop.Quick) (g : U) (out : Output)
    (up : GbMachine.GbCore PpuState.PpuState ApuState.ApuCore → GbMachine.GbCore PpuState.PpuState ApuState.ApuCore)
    (T : TurnLinks true input stop g.counters.frames out.serial.length I)
    (P : TurnPic input stop g.counters.frames out.serial.length I)
    (fin : ∀ l, I l → QuickStep.settle portS coreS true (absQA (Final.obs true stop l).1)
        (absGS (Final.obs true stop l).2.1) =
      QuickStep.both (absQA (Loop.settle true (Final.obs true stop l).1 (Final.obs true stop l).2.1).1)
        (absGS (Loop.settle true (Final.obs true stop l).1 (Final.obs true stop l).2.1).2))
    (finp : ∀ l, I l → QuickStep.settle_picture portS coreS picS true (absQA (Final.obs true stop l).1)
        (absGS (Final.obs true stop l).2.1) (vidL (Final.obs true stop l)) =
      vid (Loop.settle true (Final.obs true stop l).1 (Final.obs true stop l).2.1).2)
    (h1 : GbCycle.cycle_video portS coreS oA up (absGS g) input.buttons.toNat input.power true =
      absGS (Loop.whole input g out).1)
    (h2 : Sent out (Loop.whole input g out).2
      (GbCycle.cycle_video_sent portS coreS up (absGS g) input.buttons.toNat input.power true))
    (h3 : GbCycle.cycle_picture portS coreS oA picS up (absGS g) input.buttons.toNat input.power true (vid g) =
      vid (Loop.whole input g out).1)
    (hI : I (Loop.resynced q0 (Loop.whole input g out).1, (Loop.whole input g out).1, (Loop.whole input g out).2))
    (fuel : Nat) (hf : fuel ≤ 18446744073709551615) (t : U × Output)
    (hq : Final.quick_run_model true CaseBlock.blk (fun _ => True) q0 g input out stop fuel = some t) :
    QuickRun.quick_whole_picture portS coreS oA picS up (absIn true input stop g.counters.frames out.serial.length)
        (absQA q0) (absGS g) (ser out) (vid g) = vid t.1 := by
  unfold Final.quick_run_model at hq
  dsimp only at hq
  obtain ⟨r, hr⟩ : ∃ r, (Final.engine true CaseBlock.blk input stop g.counters.frames out.serial.length
      (fun _ => True)).loop fuel (Loop.resynced q0 (Loop.whole input g out).1, (Loop.whole input g out).1,
        (Loop.whole input g out).2) = some r := by
    cases e : (Final.engine true CaseBlock.blk input stop g.counters.frames out.serial.length
      (fun _ => True)).loop fuel (Loop.resynced q0 (Loop.whole input g out).1, (Loop.whole input g out).1,
        (Loop.whole input g out).2) with
    | none => rw [e] at hq; cases hq
    | some r => exact ⟨r, rfl⟩
  rw [hr] at hq
  simp only [Option.some.injEq] at hq
  subst hq
  have rl := rloop_link T (fun _ => True) fuel _ r hI hr 18446744073709551615 hf
  have rp := rloop_picture_link T P (fun _ => True) fuel _ r hI hr 18446744073709551615 hf
  obtain ⟨l', hl', rfl⟩ := loop_result T (fun _ => True) fuel _ r hI hr
  have hfirst : QuickRun.first portS coreS oA up (absIn true input stop g.counters.frames out.serial.length)
      (absQA q0) (absGS g) = absL (Loop.resynced q0 (Loop.whole input g out).1, (Loop.whole input g out).1,
        (Loop.whole input g out).2) := by
    show QuickStep.both (QuickStep.resynced_q (absQA q0) (GbCycle.cycle_video portS coreS oA up (absGS g) input.buttons.toNat input.power true))
      (GbCycle.cycle_video portS coreS oA up (absGS g) input.buttons.toNat input.power true) = _
    rw [h1, ← LinkStep.resynced_abs]
    rfl
  have hser : GbBusMachine.sent_after (ser out)
      (GbCycle.cycle_video_sent portS coreS up (absGS g) input.buttons.toNat input.power true) =
      ser (Loop.whole input g out).2 := by
    rw [sent_after_eq]; unfold ser; rw [h2]
  have e : QuickRun.quick_whole_picture portS coreS oA picS up
        (absIn true input stop g.counters.frames out.serial.length) (absQA q0) (absGS g) (ser out) (vid g) =
      QuickRun.settled_ran_picture portS coreS picS true (QuickRun.rloop portS coreS oA (fun x => x)
        (absIn true input stop g.counters.frames out.serial.length) 18446744073709551615
        (ser (Loop.whole input g out).2) (absL (Loop.resynced q0 (Loop.whole input g out).1,
          (Loop.whole input g out).1, (Loop.whole input g out).2)))
        (QuickRun.rloop_picture portS coreS oA picS (fun x => x)
        (absIn true input stop g.counters.frames out.serial.length) 18446744073709551615
        (ser (Loop.whole input g out).2) (absL (Loop.resynced q0 (Loop.whole input g out).1,
          (Loop.whole input g out).1, (Loop.whole input g out).2))
        (vidL (Loop.resynced q0 (Loop.whole input g out).1, (Loop.whole input g out).1,
          (Loop.whole input g out).2))) := by
    unfold QuickRun.quick_whole_picture
    show QuickRun.settled_ran_picture portS coreS picS true
        (QuickRun.rloop portS coreS oA (fun x => x) (absIn true input stop g.counters.frames out.serial.length)
          18446744073709551615
          (GbBusMachine.sent_after (ser out) (GbCycle.cycle_video_sent portS coreS up (absGS g)
            input.buttons.toNat input.power true))
          (QuickRun.first portS coreS oA up (absIn true input stop g.counters.frames out.serial.length)
            (absQA q0) (absGS g)))
        (QuickRun.rloop_picture portS coreS oA picS (fun x => x)
          (absIn true input stop g.counters.frames out.serial.length) 18446744073709551615
          (GbBusMachine.sent_after (ser out) (GbCycle.cycle_video_sent portS coreS up (absGS g)
            input.buttons.toNat input.power true))
          (QuickRun.first portS coreS oA up (absIn true input stop g.counters.frames out.serial.length)
            (absQA q0) (absGS g))
          (GbCycle.cycle_picture portS coreS oA picS up (absGS g) input.buttons.toNat input.power true
            (vid g))) = _
    rw [hser, hfirst, h3]
  rw [e, rl, rp]
  exact finp l' hl'

end Ratboy.Quick.LinkRun
