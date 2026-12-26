/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Spec.QuickRun
import RatboyModel.Quick.LinkStep
/-! The serial byte of lib.rt `step`'s slow paths (`crates/quick/specs/QuickRun.antt`,
`behind_sent` and `whole`), for the loop's running `Output` and the real display and sound units;
and the picture switch of `cycle_video` when the display unit already renders. -/

namespace Ratboy.Quick.LinkSent

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Quick.Behind Ratboy.Machine.Link
open Ratboy.Machine.Link.Real (toPpu portS coreS absGS M upS Inv Ready Laws g4 PA CA oA)
open RatboyModel.Spec
open RatboyModel.Spec.GbMachine (GbCore)
open RatboyModel.Spec.GbCycle (body_sent m_cycle_sent cycle_sent rendered)
open Ratboy.Quick.LinkStep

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

/-- The body's byte, on the specifications' states, with any running output. -/
theorem body_sent_real (g : U) (out : Output) (c : Nat)
    (h : @Inv g4 c g.ppu) (hi : c + 8 < ROOM) :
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
    (Ratboy.Machine.Link.Real.sent_eq L c (absGA g) h hi).trans a
  rw [e]
  exact k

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
  rw [behind_out]
  have e : QuickRun.behind_sent portS coreS true (absQA q) (absGS gb) =
      body_sent portS coreS (rendered portS coreS (QuickStep.told_held portS
        (QuickStep.flushed_if (QuickStep.touches (QuickStep.caught portS coreS true (absQA q) (absGS gb)).gb)
          (QuickStep.caught portS coreS true (absQA q) (absGS gb)))).gb true) := rfl
  have told : (QuickStep.told_held portS
      (QuickStep.both (absQA (flushPart true q gb).1) (absGS (flushPart true q gb).2))).gb =
        absGS (pre true q gb) :=
    (set_halted_link (flushPart true q gb).2).symm
  rw [e, flush_part_link true q gb ok good room, told, rendered_true _ h.2.2.1]
  exact body_sent_real _ out c h (by omega)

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
`cycle_link_real`. -/
theorem whole_sent_link (g : U) (i : Input) (out : Output) (c c0 : Nat)
    (h : @Inv g4 c g.ppu) (hi : c + 24 < ROOM) (serial : SerialBound g.serial)
    (up : g.powered = false → i.power = true →
      @Inv g4 c0 (Ratboy.Gb.power_up (pressed g i)).ppu ∧ c0 + 24 < ROOM)
    (rd : i.power = true → Ready (Ratboy.Gb.settle (pressed g i) i.power).1) :
    Sent out (Loop.whole i g out).2
      (cycle_sent portS coreS (upS (pressed g i)) (absGS g) i.buttons.toNat i.power) := by
  have L : Laws := Ratboy.Machine.Link.Real.laws
  have k := (Ratboy.Machine.Link.Real.cycle_link_real L g i c c0 h hi serial up rd).2.1
  unfold Sent
  rw [whole_serial, k]

/-! ### The picture switch -/

section Video
open RatboyModel.Spec.GbCycle (cycle cycle_video cycle_video_sent settled buttons_set switched)
open RatboyModel.Spec.PpuState (PpuState)
open RatboyModel.Spec.ApuState (ApuCore)

theorem rendered_of_render (g : GbCore PpuState ApuCore) (r : g.ppu.render = true) :
    rendered portS coreS g true = g := by
  show (match ((g.ppu.render && true) || (!g.ppu.render && !true)) with
    | true => g | false => _) = _
  rw [r]
  rfl

theorem switched_true (g : GbCore PpuState ApuCore) (pw : Bool) (r : pw = true → g.ppu.render = true) :
    switched portS coreS g pw true = g := by
  cases pw
  · rfl
  · exact rendered_of_render g (r rfl)

/-- With the picture wanted, `cycle_video` is `cycle` if the display unit renders once the power
line has been acted on. -/
theorem cycle_video_true (g : GbCore PpuState ApuCore) (up : GbCore PpuState ApuCore → GbCore PpuState ApuCore)
    (b : Nat) (pw : Bool) (hr : pw = true → (settled up (buttons_set g b) pw).ppu.render = true) :
    cycle_video portS coreS Ratboy.Machine.Link.Real.oA up g b pw true =
      cycle portS coreS Ratboy.Machine.Link.Real.oA up g b pw := by
  have e : cycle_video portS coreS Ratboy.Machine.Link.Real.oA up g b pw true =
      RatboyModel.Spec.GbCycle.powered_cycle portS coreS Ratboy.Machine.Link.Real.oA pw
        (switched portS coreS (settled up (buttons_set g b) pw) pw true) := rfl
  rw [e, switched_true _ _ hr]
  rfl

theorem cycle_video_sent_true (g : GbCore PpuState ApuCore)
    (up : GbCore PpuState ApuCore → GbCore PpuState ApuCore)
    (b : Nat) (pw : Bool) (hr : pw = true → (settled up (buttons_set g b) pw).ppu.render = true) :
    cycle_video_sent portS coreS up g b pw true = cycle_sent portS coreS up g b pw := by
  cases pw
  · rfl
  · show m_cycle_sent portS coreS (rendered portS coreS (settled up (buttons_set g b) true) true) =
      m_cycle_sent portS coreS (settled up (buttons_set g b) true)
    rw [rendered_of_render _ (hr rfl)]

/-- The settled console renders: it did before, and power-up (if this is one) leaves it so. -/
theorem settled_render (g : GbCore PpuState ApuCore) (up : GbCore PpuState ApuCore → GbCore PpuState ApuCore)
    (b : Nat) (pw : Bool) (hr : g.ppu.render = true)
    (hup : g.powered = false → pw = true → (up (buttons_set g b)).ppu.render = true) :
    pw = true → (settled up (buttons_set g b) pw).ppu.render = true := by
  intro p
  subst p
  have e : settled up (buttons_set g b) true =
      (match g.powered with | true => buttons_set g b | false => up (buttons_set g b)) := rfl
  rw [e]
  cases hp : g.powered
  · exact hup hp rfl
  · exact hr

/-- The specification's power-up of the real units renders, if the model's powered-up unit does
(part of `Inv`, as `cycle_link_real`'s `up` hypothesis gives it). -/
theorem upS_render (g : U) (s : GbCore PpuState ApuCore) (c0 : Nat)
    (h : @Inv g4 c0 (Ratboy.Gb.power_up g).ppu) : (upS g s).ppu.render = true :=
  h.2.2.1

/-- `cycle_video_true` and `cycle_video_sent_true` for the console of the model, under the
hypotheses of `cycle_link_real`. -/
theorem cycle_video_real (g : U) (i : Input) (c c0 : Nat) (h : @Inv g4 c g.ppu)
    (up : g.powered = false → i.power = true →
      @Inv g4 c0 (Ratboy.Gb.power_up (pressed g i)).ppu ∧ c0 + 24 < ROOM) :
    cycle_video portS coreS Ratboy.Machine.Link.Real.oA (upS (pressed g i)) (absGS g) i.buttons.toNat i.power true =
        cycle portS coreS Ratboy.Machine.Link.Real.oA (upS (pressed g i)) (absGS g) i.buttons.toNat i.power ∧
      cycle_video_sent portS coreS (upS (pressed g i)) (absGS g) i.buttons.toNat i.power true =
        cycle_sent portS coreS (upS (pressed g i)) (absGS g) i.buttons.toNat i.power := by
  have r : i.power = true →
      (settled (upS (pressed g i)) (buttons_set (absGS g) i.buttons.toNat) i.power).ppu.render = true :=
    settled_render (absGS g) _ _ _ h.2.2.1 (fun a b => upS_render _ _ c0 (up a b).1)
  exact ⟨cycle_video_true _ _ _ _ r, cycle_video_sent_true _ _ _ _ r⟩

end Video

end Ratboy.Quick.LinkSent
