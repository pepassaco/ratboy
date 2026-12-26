/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Spec.QuickRun
import RatboyModel.Quick.LinkStepAny
/-! # The slow paths' serial byte and the picture switch, at either render setting

The serial byte of lib.rt `step`'s slow paths (`QuickRun.behind_sent`, `whole`) and the picture
switch of `cycle_video`, for the real display and sound units with the render switch at the
setting asked (`Output::want_video`), on top of `Machine/LinkPpuAny.lean`. At the end, the same for a rendering unit (`namespace LinkSent`). -/

namespace Ratboy.Quick.LinkSentAny

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Quick.Behind Ratboy.Machine.Link Ratboy.Quick.LinkStep
open Ratboy.Machine.Link.Real (toPpu portS coreS absGS M upS Ready Laws g4 PA CA oA)
open Ratboy.Machine.Link.Any (InvR)
open RatboyModel.Spec
open RatboyModel.Spec.GbMachine (GbCore)
open RatboyModel.Spec.GbCycle (body_sent m_cycle_sent cycle_sent rendered)

/-! ### `behind_cycle`'s byte -/

section Behind

attribute [local irreducible] sync cart_sync apu_flush m_cycle_body m_cycle_hdma m_cycle_tail next_event held
  Loop.remap Loop.resynced Loop.touches_apu

/-- The output of the rest of lib.rt `behind_cycle` is the body's, whether it ran or not. -/
theorem body_part_out (chunk : Bool) (q : Loop.Quick) (gb : U) (out : Output) :
    (bodyPart chunk q gb out).2.2 = (m_cycle_body (pre_of gb) out).2.1 := by
  obtain ⟨⟨g5, o5, ran⟩, hb⟩ : ∃ p, m_cycle_body (pre_of gb) out = p := ⟨_, rfl⟩
  rw [hb]
  unfold bodyPart
  simp only [show m_cycle_body { gb with ppu := DmaPpu.set_halted gb.ppu (held gb) } out =
    (g5, o5, ran) from hb]
  cases ran <;> rfl

theorem behind_out (chunk : Bool) (q : Loop.Quick) (gb : U) (out : Output) :
    (Loop.behind_cycle chunk q gb out).2.2 = (m_cycle_body (pre chunk q gb) out).2.1 := by
  rw [behind_split]
  unfold pre
  generalize flushPart chunk q gb = fp
  obtain ⟨q3, g3⟩ := fp
  exact body_part_out chunk q3 g3 out

end Behind

/-- The body's byte, on the specifications' states, with any running output, rendering or not. -/
theorem body_sent_any (g : U) (out : Output) (c : Nat)
    (h : @Any.Inv g4 c g.ppu) (hi : c + 8 < ROOM) :
    Sent out (m_cycle_body g out).2.1 (body_sent portS coreS (absGS g)) := by
  have L : Laws := Ratboy.Machine.Link.Real.laws
  have k := m_cycle_sent_link g out
  have o : (Clock.m_cycle g out).2 = (m_cycle_body g out).2.1 := by
    unfold Clock.m_cycle
    dsimp only
  rw [o] at k
  have a : m_cycle_sent PA CA (absGA g) =
      m_cycle_sent (portOf Ppu.Unit) (coreOf Ppu.Unit) (absG g) :=
    Ratboy.Machine.Link.Nat.GbCycle_m_cycle_sent (f := _root_.id) (h := Ratboy.Apu.absApu) (absG g)
  have e : body_sent portS coreS (absGS g) =
      m_cycle_sent (portOf Ppu.Unit) (coreOf Ppu.Unit) (absG g) :=
    ((RNat.m_cycle_sent_irr portS (fun _ => true) coreS (absGS g)).symm.trans
      (Ratboy.Machine.Link.Any.sent_eq L c (absGA g) h hi)).trans a
  rw [e]
  exact k

/-- **lib.rt `behind_cycle`'s serial byte** is `QuickRun.behind_sent`, under the hypotheses of
`LinkStepAny.behind_cycle_link_any`. -/
theorem behind_sent_link_any (chunk : Bool) (q : Loop.Quick) (gb : U) (out : Output)
    (ok : SerialBound gb.serial) (good : Ratboy.Ppu.GoodPpu.Good gb.ppu)
    (room : gb.ppu.ppu.cc.toNat + 2 * (gb.counters.ticks - q.lag.synced).toNat < ROOM)
    (c : Nat) (h : @InvR g4 chunk c (pre chunk q gb).ppu) (hi : c + 24 < ROOM)
    (_rd : Ready (pre chunk q gb)) :
    Sent out (Loop.behind_cycle chunk q gb out).2.2
      (QuickRun.behind_sent portS coreS chunk (absQA q) (absGS gb)) := by
  rw [behind_out]
  have e : QuickRun.behind_sent portS coreS chunk (absQA q) (absGS gb) =
      body_sent portS coreS (rendered portS coreS (QuickStep.told_held portS
        (QuickStep.flushed_if (QuickStep.touches (QuickStep.caught portS coreS chunk (absQA q) (absGS gb)).gb)
          (QuickStep.caught portS coreS chunk (absQA q) (absGS gb)))).gb chunk) := rfl
  have told : (QuickStep.told_held portS
      (QuickStep.both (absQA (flushPart chunk q gb).1) (absGS (flushPart chunk q gb).2))).gb =
        absGS (pre chunk q gb) :=
    (set_halted_link (flushPart chunk q gb).2).symm
  rw [e, flush_part_link chunk q gb ok good room, told,
    rendered_same _ chunk h.2.2.1]
  exact body_sent_any _ out c h.inv (by omega)

/-! ### The whole cycle's byte -/

/-- A whole cycle appends to the running output what it sends from an empty one. -/
theorem whole_serial (g : U) (i : Input) (out : Output) :
    (Loop.whole i g out).2.serial.map UInt8.toNat =
      out.serial.map UInt8.toNat ++ (Ratboy.Machine.cycle g i).2.serial.map UInt8.toNat := by
  let g0 : U := { g with joypad := { g.joypad with buttons := i.buttons } }
  have a : Loop.whole i g out =
      (if (Ratboy.Gb.settle g0 i.power).2 then Clock.m_cycle (Ratboy.Gb.settle g0 i.power).1 out
        else (Ratboy.Gb.off_cycle (Ratboy.Gb.settle g0 i.power).1, out)) := by
    unfold Loop.whole Ratboy.Gb.cycle
    rfl
  have b : (Ratboy.Machine.cycle g i).2.serial =
      (if (Ratboy.Gb.settle g0 i.power).2 then Clock.m_cycle (Ratboy.Gb.settle g0 i.power).1 {}
        else (Ratboy.Gb.off_cycle (Ratboy.Gb.settle g0 i.power).1, {})).2.serial := by
    have m : (Ratboy.Machine.cycle g i).2.serial = (Ratboy.Gb.cycle Clock.m_cycle g i {}).2.serial := rfl
    rw [m]
    unfold Ratboy.Gb.cycle
    rfl
  rw [a, b]
  generalize Ratboy.Gb.settle g0 i.power = s
  obtain ⟨g1, run⟩ := s
  cases run
  · exact (List.append_nil _).symm
  · have x := m_cycle_sent_link g1 out
    have y := m_cycle_sent_link g1 {}
    unfold Sent at x y
    simp only [if_true]
    rw [x, y]
    rfl

/-- **The whole cycle's serial byte**, with a running output, under the hypotheses of
`Any.cycle_link_any` (rendering or not). -/
theorem whole_sent_link_any (g : U) (i : Input) (out : Output) (c c0 : Nat)
    (h : @Any.Inv g4 c g.ppu) (hi : c + 24 < ROOM) (serial : SerialBound g.serial)
    (up : g.powered = false → i.power = true →
      @Any.Inv g4 c0 (Ratboy.Gb.power_up (pressed g i)).ppu ∧ c0 + 24 < ROOM)
    (rd : i.power = true → Ready (Ratboy.Gb.settle (pressed g i) i.power).1) :
    Sent out (Loop.whole i g out).2
      (cycle_sent portS coreS (upS (pressed g i)) (absGS g) i.buttons.toNat i.power) := by
  have L : Laws := Ratboy.Machine.Link.Real.laws
  have k := (Ratboy.Machine.Link.Any.cycle_link_any L g i c c0 h hi serial up rd).2.1
  unfold Sent
  rw [whole_serial, k]

/-! ### The picture switch -/

section Video
open RatboyModel.Spec.GbCycle (cycle cycle_video cycle_video_sent settled buttons_set switched)
open RatboyModel.Spec.PpuState (PpuState)
open RatboyModel.Spec.ApuState (ApuCore)

theorem rendered_of_render (g : GbCore PpuState ApuCore) (w : Bool) (r : g.ppu.render = w) :
    rendered portS coreS g w = g := by
  show (match ((g.ppu.render && w) || (!g.ppu.render && !w)) with
    | true => g | false => _) = _
  rw [r]
  cases w <;> rfl

theorem switched_same (g : GbCore PpuState ApuCore) (pw w : Bool) (r : pw = true → g.ppu.render = w) :
    switched portS coreS g pw w = g := by
  cases pw
  · rfl
  · exact rendered_of_render g w (r rfl)

/-- `cycle_video` with the picture wanted or not is `cycle` if the display unit's switch is where
it is asked to be once the power line has been acted on. -/
theorem cycle_video_same (g : GbCore PpuState ApuCore) (up : GbCore PpuState ApuCore → GbCore PpuState ApuCore)
    (b : Nat) (pw w : Bool) (hr : pw = true → (settled up (buttons_set g b) pw).ppu.render = w) :
    cycle_video portS coreS oA up g b pw w = cycle portS coreS oA up g b pw := by
  have e : cycle_video portS coreS oA up g b pw w =
      RatboyModel.Spec.GbCycle.powered_cycle portS coreS oA pw
        (switched portS coreS (settled up (buttons_set g b) pw) pw w) := rfl
  rw [e, switched_same _ _ _ hr]
  rfl

theorem cycle_video_sent_same (g : GbCore PpuState ApuCore)
    (up : GbCore PpuState ApuCore → GbCore PpuState ApuCore)
    (b : Nat) (pw w : Bool) (hr : pw = true → (settled up (buttons_set g b) pw).ppu.render = w) :
    cycle_video_sent portS coreS up g b pw w = cycle_sent portS coreS up g b pw := by
  cases pw
  · rfl
  · show m_cycle_sent portS coreS (rendered portS coreS (settled up (buttons_set g b) true) w) =
      m_cycle_sent portS coreS (settled up (buttons_set g b) true)
    rw [rendered_of_render _ w (hr rfl)]

/-- The specification's power-up of the real units renders: so does the model's fresh unit. -/
theorem upS_render (g : U) (s : GbCore PpuState ApuCore) : (upS g s).ppu.render = true := by
  show (Ratboy.Gb.power_up g).ppu.ppu.render = true
  unfold Ratboy.Gb.power_up
  exact Ratboy.Machine.Reach.fresh_render _ _ _ _ _

/-- **`cycle_video` is `cycle`** for the console of the model whose display unit's switch is at
`want`, unless the power comes back with no picture wanted (power-up turns rendering on, and the
switch would then turn it off again). -/
theorem cycle_video_any (g : U) (i : Input) (want : Bool) (hr : g.ppu.ppu.render = want)
    (pu : g.powered = false → i.power = true → want = true) :
    cycle_video portS coreS oA (upS (pressed g i)) (absGS g) i.buttons.toNat i.power want =
        cycle portS coreS oA (upS (pressed g i)) (absGS g) i.buttons.toNat i.power ∧
      cycle_video_sent portS coreS (upS (pressed g i)) (absGS g) i.buttons.toNat i.power want =
        cycle_sent portS coreS (upS (pressed g i)) (absGS g) i.buttons.toNat i.power := by
  have r : i.power = true →
      (settled (upS (pressed g i)) (buttons_set (absGS g) i.buttons.toNat) i.power).ppu.render = want := by
    intro p
    have e : settled (upS (pressed g i)) (buttons_set (absGS g) i.buttons.toNat) i.power =
        (match g.powered with
          | true => buttons_set (absGS g) i.buttons.toNat
          | false => upS (pressed g i) (buttons_set (absGS g) i.buttons.toNat)) := by
      show (match g.powered with
        | true => (match i.power with | true => _ | false => _)
        | false => (match i.power with | true => _ | false => _)) = _
      rw [p]
    rw [e]
    cases hp : g.powered
    · exact (upS_render _ _).trans (pu hp p).symm
    · exact hr
  exact ⟨cycle_video_same _ _ _ _ _ r, cycle_video_sent_same _ _ _ _ _ r⟩

end Video

end Ratboy.Quick.LinkSentAny

/-! The statements for a rendering display unit and the picture wanted. -/
namespace Ratboy.Quick.LinkSent

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Quick.Behind Ratboy.Machine.Link Ratboy.Quick.LinkStep
open Ratboy.Machine.Link.Real (portS coreS absGS upS Inv Ready g4 oA)
open RatboyModel.Spec
open RatboyModel.Spec.GbCycle (cycle cycle_video cycle_video_sent cycle_sent buttons_set)

/-- **lib.rt `behind_cycle`'s serial byte** is `QuickRun.behind_sent`, under the hypotheses of
`LinkStep.behind_cycle_link`. -/
theorem behind_sent_link (chunk : Bool) (q : Loop.Quick) (gb : U) (out : Output)
    (ok : SerialBound gb.serial) (good : Ratboy.Ppu.GoodPpu.Good gb.ppu)
    (room : gb.ppu.ppu.cc.toNat + 2 * (gb.counters.ticks - q.lag.synced).toNat < ROOM)
    (c : Nat) (rv : chunk = true) (h : @Inv g4 c (pre chunk q gb).ppu) (hi : c + 24 < ROOM)
    (_rd : Ready (pre chunk q gb)) :
    Sent out (Loop.behind_cycle chunk q gb out).2.2
      (QuickRun.behind_sent portS coreS chunk (absQA q) (absGS gb)) := by
  subst rv
  exact LinkSentAny.behind_sent_link_any true q gb out ok good room c h hi _rd

/-- **The whole cycle's serial byte**, with a running output, under the hypotheses of
`cycle_link_real`. -/
theorem whole_sent_link (g : U) (i : Input) (out : Output) (c c0 : Nat)
    (h : @Inv g4 c g.ppu) (hi : c + 24 < ROOM) (serial : SerialBound g.serial)
    (up : g.powered = false → i.power = true →
      @Inv g4 c0 (Ratboy.Gb.power_up (pressed g i)).ppu ∧ c0 + 24 < ROOM)
    (rd : i.power = true → Ready (Ratboy.Gb.settle (pressed g i) i.power).1) :
    Sent out (Loop.whole i g out).2
      (cycle_sent portS coreS (upS (pressed g i)) (absGS g) i.buttons.toNat i.power) :=
  LinkSentAny.whole_sent_link_any g i out c c0 (((Any.invR_true (γ := g4) c g.ppu).1 h).inv) hi serial
    (fun a b => ⟨((Any.invR_true (γ := g4) c0 _).1 (up a b).1).inv, (up a b).2⟩) rd

/-- `LinkSentAny.cycle_video_any` with the picture wanted, under the hypotheses of
`cycle_link_real`. -/
theorem cycle_video_real (g : U) (i : Input) (c c0 : Nat) (h : @Inv g4 c g.ppu)
    (_up : g.powered = false → i.power = true →
      @Inv g4 c0 (Ratboy.Gb.power_up (pressed g i)).ppu ∧ c0 + 24 < ROOM) :
    cycle_video portS coreS Ratboy.Machine.Link.Real.oA (upS (pressed g i)) (absGS g) i.buttons.toNat i.power true =
        cycle portS coreS Ratboy.Machine.Link.Real.oA (upS (pressed g i)) (absGS g) i.buttons.toNat i.power ∧
      cycle_video_sent portS coreS (upS (pressed g i)) (absGS g) i.buttons.toNat i.power true =
        cycle_sent portS coreS (upS (pressed g i)) (absGS g) i.buttons.toNat i.power :=
  LinkSentAny.cycle_video_any g i true h.2.2.1 (fun _ _ => rfl)

end Ratboy.Quick.LinkSent

#print axioms Ratboy.Quick.LinkSentAny.behind_sent_link_any
#print axioms Ratboy.Quick.LinkSentAny.whole_sent_link_any
#print axioms Ratboy.Quick.LinkSentAny.cycle_video_any
