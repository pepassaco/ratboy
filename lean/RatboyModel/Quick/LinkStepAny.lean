/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.LinkStep
import RatboyModel.Machine.LinkPpuAny
/-! # `behind_cycle` at either render setting

`LinkStep.behind_cycle_link` asks for `chunk = true` (lib.rt run with the picture wanted) and a
rendering display unit. Here the display unit's switch is at `chunk`, whatever it is: through
`Machine/LinkPpuAny.lean` (the display link without `render = true`). -/

namespace Ratboy.Quick.LinkStepAny

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Quick.Behind Ratboy.Machine.Link Ratboy.Quick.LinkStep
open Ratboy.Machine.Link.Real (toPpu portS coreS absGS M Ready Laws g4 PA CA oA Resumes body_after_ds)
open Ratboy.Machine.Link.Any (InvR At at_body body_runs_eq at_m_cycle_hdma portST)
open RatboyModel.Spec
open RatboyModel.Spec.GbMachine (GbCore)
open RatboyModel.Spec.GbCycle (body_after body_runs rendered)

attribute [local irreducible] sync cart_sync apu_flush m_cycle_body m_cycle_hdma m_cycle_tail next_event held
  Loop.remap Loop.resynced Loop.touches_apu

set_option maxHeartbeats 1000000 in
/-- The rest of **lib.rt `behind_cycle`** (`behind_finish`, `behind_serve`), from a console caught
up but for the sound unit, its display unit's render switch at `chunk`. -/
theorem bodied_link_any (chunk : Bool) (q : Loop.Quick) (gb : U) (out : Output) (c : Nat)
    (h : @InvR g4 chunk c (pre_of gb).ppu) (hi : c + 24 < ROOM) (rd : Ready (pre_of gb))
    (hsy : q.lag.synced = gb.counters.ticks) :
    QuickStep.bodied portS coreS oA chunk (QuickStep.both (absQA q) (absGS gb)) =
      QuickStep.both (absQA (bodyPart chunk q gb out).1) (absGS (bodyPart chunk q gb out).2.1) := by
  letI : Ratboy.Machine.Link.Real.Grade := g4
  have L : Laws := Ratboy.Machine.Link.Real.laws
  have cc : (pre_of gb).ppu.ppu.cc.toNat = c := h.2.2.2
  obtain ⟨⟨g5, o5, ran⟩, hb⟩ : ∃ p, m_cycle_body (pre_of gb) out = p := ⟨_, rfl⟩
  -- the body, on the specification's states
  obtain ⟨γ', hγ, e, c', l, u, inv⟩ := at_body L c (pre_of gb) h.inv (by omega) rd
  have c'c : c' = c := by omega
  subst c'c
  have br := body_real (pre_of gb) out
  rw [hb] at br
  have rr := runs_real (pre_of gb) out
  rw [hb] at rr
  have body : body_after portS coreS oA (absGS (pre_of gb)) = absGS g5 := by
    have e' := e
    rw [br] at e'
    exact (RNat.body_after_irr portS (fun _ => true) coreS oA _).symm.trans e'
  have runs : body_runs portS coreS (absGS (pre_of gb)) = ran :=
    (RNat.body_runs_irr portS (fun _ => true) coreS _).symm.trans
      ((body_runs_eq (γ := g4) L c' (absGA (pre_of gb)) h.inv (by omega)).trans rr)
  have told : (QuickStep.told_held portS (QuickStep.both (absQA q) (absGS gb))).gb = absGS (pre_of gb) :=
    (set_halted_link gb).symm
  have rnd : rendered portS coreS (absGS (pre_of gb)) chunk = absGS (pre_of gb) :=
    rendered_same _ chunk h.2.2.1
  have hl : GbClock.held_g (absGS gb) = held gb := (held_link gb).symm
  have spec : QuickStep.bodied portS coreS oA chunk (QuickStep.both (absQA q) (absGS gb)) =
      QuickStep.after_body portS coreS oA chunk (held gb)
        (match gb.cpu.next with
          | .write _ _ => gb.stall == 0
          | _ => false) ran (QuickStep.both (absQA q) (absGS g5)) := by
    show QuickStep.after_body portS coreS oA chunk (GbClock.held_g (absGS gb)) (QuickStep.wrote_bank (absGS gb))
      (body_runs portS coreS (rendered portS coreS
        (QuickStep.told_held portS (QuickStep.both (absQA q) (absGS gb))).gb chunk))
      (QuickStep.both (absQA q) (body_after portS coreS oA (rendered portS coreS
        (QuickStep.told_held portS (QuickStep.both (absQA q) (absGS gb))).gb chunk))) = _
    rw [told, rnd, body, runs, hl, wrote_abs]
    rfl
  rw [spec]
  have model : bodyPart chunk q gb out = (if ran then
      (let g6 := { g5 with counters := { g5.counters with ticks := g5.counters.ticks + Lib.m_ticks g5 } }
       let r := if held g6 != held gb then sync chunk q.lag g6 else (q.lag, g6)
       let q7 := { q with lag := r.1 }
       let g8 := m_cycle_tail r.2
       let q8 := { q7 with next_event := next_event g8 q7.lag }
       (if (match gb.cpu.next with
          | .write _ _ => gb.stall == 0
          | _ => false) then Loop.remap q8 g8 else q8, g8, o5))
    else
      (let r := apu_flush q.lag g5
       let q' := { q with lag := r.1 }
       let g' := m_cycle_tail (Clock.m_cycle_hdma r.2)
       (Loop.resynced q' g', g', o5))) := by
    unfold bodyPart
    simp only [show m_cycle_body { gb with ppu := DmaPpu.set_halted gb.ppu (held gb) } out = (g5, o5, ran) from hb]
    try rfl
  rw [model]
  have br' : body_after PA CA oA (absGA (pre_of gb)) = absGA g5 := br
  rw [br'] at inv
  cases ran
  · -- an HDMA/GDMA service: `behind_serve`
    have hbr : body_runs PA CA (absGA (pre_of gb)) = false := rr
    have g' : γ' = g4 := hγ (body_after_ds (absGA (pre_of gb)) hbr)
    subst g'
    have only := apu_flush_only q.lag g5
    have inv' : @Any.Inv g4 c' (absGA (apu_flush q.lag g5).2).ppu := by
      show @Any.Inv g4 c' (apu_flush q.lag g5).2.ppu
      rw [only]
      exact inv
    have two : 2 ≤ c' := cc ▸ rd.hdma hbr
    have res0 : Resumes c' (absGA g5) := by
      have r := rd.resume
      rw [cc, br'] at r
      exact r
    have res : Resumes c' (absGA (apu_flush q.lag g5).2) := by
      have e : absGA (apu_flush q.lag g5).2 =
          { absGA g5 with apu := Ratboy.Apu.absApu (apu_flush q.lag g5).2.apu } := by
        conv => lhs; rw [only]
        rfl
      rw [e]
      exact resumes_apu c' _ _ res0
    have sb5 : SerialBound g5.serial := by
      have b := body_bounded (pre_of gb) out rd.serial
      rw [hb] at b
      exact b
    have sb : SerialBound (apu_flush q.lag g5).2.serial := by rw [only]; exact sb5
    have k := at_m_cycle_hdma (γ := g4) L (by decide) c' _ inv' (by omega) two res
    have hd : GbCycle.m_cycle_hdma portS coreS oA (absGS (apu_flush q.lag g5).2) =
        absGS (Clock.m_cycle_hdma (apu_flush q.lag g5).2) := by
      have k1 := k.1
      rw [hdma_real _ sb] at k1
      exact (RNat.m_cycle_hdma_irr portS (fun _ => true) coreS oA _).symm.trans k1
    show QuickStep.served portS coreS oA (QuickStep.both (absQA q) (absGS g5)) = _
    rw [serve_link q g5 hd]
    rfl
  · -- the body ran: `behind_finish`
    dsimp only [↓reduceIte]
    show QuickStep.finished portS _ (QuickStep.caught_up portS coreS chunk (held gb)
      (QuickStep.both (absQA q) (QuickStep.ticked_m (absGS g5)))) = _
    rw [ticked_abs]
    generalize hg6 : ({ g5 with counters := { g5.counters with
      ticks := g5.counters.ticks + Lib.m_ticks g5 } } : U) = g6
    have hl6 : GbClock.held_g (absGS g6) = held g6 := (held_link g6).symm
    have cu : QuickStep.caught_up portS coreS chunk (held gb) (QuickStep.both (absQA q) (absGS g6)) =
        (match QuickStep.same_held (GbClock.held_g (absGS g6)) (held gb) with
          | true => QuickStep.both (absQA q) (absGS g6)
          | false => QuickStep.synced_all portS coreS chunk (QuickStep.both (absQA q) (absGS g6))) := rfl
    rw [cu, hl6, same_held_eq]
    cases hh : (held g6 != held gb)
    · show QuickStep.finished portS _ (QuickStep.both (absQA q) (absGS g6)) = _
      rw [finish_link]
      rfl
    · have sb : SerialBound g6.serial := by
        have b := body_bounded (pre_of gb) out rd.serial
        rw [hb] at b
        rw [← hg6]
        exact b
      have good : Ratboy.Ppu.GoodPpu.Good g6.ppu := by rw [← hg6]; exact inv.1
      have room : g6.ppu.ppu.cc.toNat + 2 * (g6.counters.ticks - q.lag.synced).toNat < ROOM := by
        have c6 : g6.ppu.ppu.cc.toNat = c' := by rw [← hg6]; exact inv.2.2
        have t5 : g5.counters.ticks = gb.counters.ticks := by
          have t := BodyTicks.body_ticks (pre_of gb) out
          rw [hb] at t
          exact t
        have d : (g6.counters.ticks - q.lag.synced).toNat ≤ 8 := by
          rw [← hg6, hsy]
          show (g5.counters.ticks + Lib.m_ticks g5 - gb.counters.ticks).toNat ≤ 8
          rw [t5, add_sub_self]
          exact m_ticks_le g5
        omega
      show QuickStep.finished portS _ (QuickStep.synced_all portS coreS chunk
        (QuickStep.both (absQA q) (absGS g6))) = _
      rw [sync_link chunk q g6 sb good room, finish_link]
      rfl

set_option maxHeartbeats 1000000 in
/-- **lib.rt `behind_cycle`** is the loop's, for the real display and sound units, with or without
the picture: the console before the M-cycle's body (`pre`) must have its display unit at grade 4,
clock `c` and the render switch at `chunk` (`Output::want_video`), and be `Ready`. `LinkStep.behind_cycle_link` below is
the case `chunk = true`. -/
theorem behind_cycle_link_any (chunk : Bool) (q : Loop.Quick) (gb : U) (out : Output)
    (ok : SerialBound gb.serial) (good : Ratboy.Ppu.GoodPpu.Good gb.ppu)
    (room : gb.ppu.ppu.cc.toNat + 2 * (gb.counters.ticks - q.lag.synced).toNat < ROOM)
    (c : Nat) (h : @InvR g4 chunk c (pre chunk q gb).ppu) (hi : c + 24 < ROOM)
    (rd : Ready (pre chunk q gb)) :
    QuickStep.behind_cycle portS coreS oA chunk (absQA q) (absGS gb) =
      QuickStep.both (absQA (Loop.behind_cycle chunk q gb out).1)
        (absGS (Loop.behind_cycle chunk q gb out).2.1) := by
  have e : QuickStep.behind_cycle portS coreS oA chunk (absQA q) (absGS gb) =
      QuickStep.bodied portS coreS oA chunk
        (QuickStep.flushed_if (QuickStep.touches (QuickStep.caught portS coreS chunk (absQA q) (absGS gb)).gb)
          (QuickStep.caught portS coreS chunk (absQA q) (absGS gb))) := rfl
  rw [e, flush_part_link chunk q gb ok good room, behind_split]
  have hs := flush_synced chunk q gb
  unfold pre at h rd
  generalize flushPart chunk q gb = fp at h rd hs ⊢
  obtain ⟨q3, g3⟩ := fp
  exact bodied_link_any chunk q3 g3 out c h hi rd hs

end Ratboy.Quick.LinkStepAny

/-! The statements for a rendering display unit and `chunk = true`. -/
namespace Ratboy.Quick.LinkStep

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Quick.Behind Ratboy.Machine.Link
open Ratboy.Machine.Link.Real (portS coreS absGS Inv Ready g4 oA)
open RatboyModel.Spec

/-- The rest of **lib.rt `behind_cycle`** (`behind_finish`, `behind_serve`), from a console
caught up but for the sound unit, its display unit rendering. -/
theorem bodied_link (q : Loop.Quick) (gb : U) (out : Output) (c : Nat)
    (h : @Inv g4 c (pre_of gb).ppu) (hi : c + 24 < ROOM) (rd : Ready (pre_of gb))
    (hsy : q.lag.synced = gb.counters.ticks) :
    QuickStep.bodied portS coreS oA true (QuickStep.both (absQA q) (absGS gb)) =
      QuickStep.both (absQA (bodyPart true q gb out).1) (absGS (bodyPart true q gb out).2.1) :=
  LinkStepAny.bodied_link_any true q gb out c h hi rd hsy

/-- **lib.rt `behind_cycle`** is the loop's, for the real display and sound units: the console
before the M-cycle's body (`pre`) must have its display unit at grade 4 and clock `c` (rendering:
lib.rt runs it with the picture wanted), and be `Ready`. -/
theorem behind_cycle_link (chunk : Bool) (q : Loop.Quick) (gb : U) (out : Output)
    (ok : SerialBound gb.serial) (good : Ratboy.Ppu.GoodPpu.Good gb.ppu)
    (room : gb.ppu.ppu.cc.toNat + 2 * (gb.counters.ticks - q.lag.synced).toNat < ROOM)
    (c : Nat) (rv : chunk = true) (h : @Inv g4 c (pre chunk q gb).ppu) (hi : c + 24 < ROOM)
    (rd : Ready (pre chunk q gb)) :
    QuickStep.behind_cycle portS coreS oA chunk (absQA q) (absGS gb) =
      QuickStep.both (absQA (Loop.behind_cycle chunk q gb out).1)
        (absGS (Loop.behind_cycle chunk q gb out).2.1) := by
  subst rv
  exact LinkStepAny.behind_cycle_link_any true q gb out ok good room c h hi rd

end Ratboy.Quick.LinkStep

#print axioms Ratboy.Quick.LinkStepAny.behind_cycle_link_any
