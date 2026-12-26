/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.LinkLemmas
import RatboyModel.Quick.LinkPicture
import RatboyModel.Quick.LinkRun
import RatboyModel.Quick.LinkFrame2
import RatboyModel.Machine.RunVideo
import RatboyModel.Machine.ReachKeep
/-! # The picture of lib.rt's `catch_up`, `settle`, `behind_cycle` and `step`

`crates/quick/specs/QuickStep.antt` and `QuickRun.antt` state the picture the fast engine leaves in
`Output::video` with `*_picture` functions beside the state functions. The model keeps the picture
in the display unit (`Ppu.Unit.video`, read through `Behind.vid`). Here, with the hypotheses of the
state links (`Quick/LinkStep.lean`, `Quick/LinkRun.lean`) and the picture wanted (`chunk = true`),
the model's picture is the specification's: the catch-ups draw `sync_gb_picture`
(`Quick/LinkPicture.lean`), the body and the HDMA service M-cycle draw `body_picture` and
`m_cycle_hdma_picture` (`Machine/RunVideo.lean`), a whole `Gb::cycle` draws `cycle_picture`, and the
fast paths do not touch the picture. -/

namespace Ratboy.Quick.LinkPicture2

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Quick.Behind Ratboy.Machine.Link
open Ratboy.Machine.Link.Real (toPpu portS coreS absGS M oA g4)
open Ratboy.Machine.Link.Video (picS)
open Ratboy.Ppu.PortLink (absVideo)
open Ratboy.Quick.LinkStep
open RatboyModel.Spec
open RatboyModel.Spec.GbMachine (GbCore)

local notation "mapC" => Ratboy.Machine.Link.Nat.mapC

/-! ## The picture specifications do not read the sound unit -/

section Map
variable {B C V : Type} (h : B → C)

theorem after_dot_picture_map (port : GbMachine.GbPpuPort PpuState.PpuState)
    (pic : GbMachine.GbPpuPicture PpuState.PpuState V) (g : GbCore PpuState.PpuState B) (w : Bool) (v : V) :
    QuickSync.after_dot_picture port pic (mapC id h g) w v = QuickSync.after_dot_picture port pic g w v := by
  have e : ∀ {X : Type} (x : GbCore PpuState.PpuState X),
      QuickSync.after_dot_picture port pic x w v =
        GbClock.frame_dot_picture port pic (GbClock.take_ppu_irqs port x) w v := fun _ => rfl
  rw [e, e, Ratboy.Machine.Link.Nat.GbClock_take_ppu_irqs (f := id) (h := h) (xA := port)]
  rfl

theorem stepped_picture_map (port : GbMachine.GbPpuPort PpuState.PpuState)
    (core : GbMachine.GbPpuCore PpuState.PpuState) (pic : GbMachine.GbPpuPicture PpuState.PpuState V)
    (k : Nat) (g : GbCore PpuState.PpuState B) (w : Bool) (v : V) :
    QuickSync.stepped_picture port core pic k (mapC id h g) w v =
      QuickSync.stepped_picture port core pic k g w v :=
  after_dot_picture_map h port pic
    { g with ppu := core.dot { g.ppu with core := QuickSync.skipped g.ppu.core (k - 1) } } w
    (pic.dot { g.ppu with core := QuickSync.skipped g.ppu.core (k - 1) } v)

theorem ppu_dots_picture_map (port : GbMachine.GbPpuPort PpuState.PpuState)
    (core : GbMachine.GbPpuCore PpuState.PpuState) (pic : GbMachine.GbPpuPicture PpuState.PpuState V)
    (want : Bool) : ∀ (fuel left : Nat) (g : GbCore PpuState.PpuState B) (v : V),
    QuickSync.ppu_dots_picture fuel port core pic want left (mapC id h g) v =
      QuickSync.ppu_dots_picture fuel port core pic want left g v := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro left g v
    have c : QuickSync.chunk want (mapC id h g) left = QuickSync.chunk want g left := rfl
    have e : ∀ {X : Type} (x : GbCore PpuState.PpuState X),
        QuickSync.ppu_dots_picture (fuel + 1) port core pic want left x v =
        (match Nat.beq left 0 with
          | true => v
          | false => QuickSync.ppu_dots_picture fuel port core pic want (left - QuickSync.chunk want x left)
              (QuickSync.stepped port core (QuickSync.chunk want x left) x)
              (QuickSync.stepped_picture port core pic (QuickSync.chunk want x left) x want v)) := fun _ => rfl
    rw [e, e, c, LinkStep.stepped_map h port core, stepped_picture_map h port core pic, ih]

theorem dots_done_picture_map (port : GbMachine.GbPpuPort PpuState.PpuState)
    (core : GbMachine.GbPpuCore PpuState.PpuState) (pic : GbMachine.GbPpuPicture PpuState.PpuState V)
    (want : Bool) (s : Nat) (g : GbCore PpuState.PpuState B) (v : V) :
    QuickSync.dots_done_picture port core pic want s (mapC id h g) v =
      QuickSync.dots_done_picture port core pic want s g v := by
  have e : ∀ {X : Type} (x : GbCore PpuState.PpuState X),
      QuickSync.dots_done_picture port core pic want s x v =
        QuickSync.ppu_dots_picture (QuickSync.behind_dots s x) port core pic want (QuickSync.behind_dots s x)
          (QuickSync.before_dots s x) v := fun _ => rfl
  have bd : QuickSync.before_dots s (mapC id h g) = mapC id h (QuickSync.before_dots s g) :=
    LinkStep.counters_sync_map h _ g
  have bdots : QuickSync.behind_dots s (mapC id h g) = QuickSync.behind_dots s g := rfl
  rw [e, e, bd, bdots, ppu_dots_picture_map]

theorem sync_gb_picture_map (port : GbMachine.GbPpuPort PpuState.PpuState)
    (core : GbMachine.GbPpuCore PpuState.PpuState) (pic : GbMachine.GbPpuPicture PpuState.PpuState V)
    (want : Bool) (s : Nat) (g : GbCore PpuState.PpuState B) (v : V) :
    QuickSync.sync_gb_picture port core pic want s (mapC id h g) v =
      QuickSync.sync_gb_picture port core pic want s g v := by
  have e : ∀ {X : Type} (x : GbCore PpuState.PpuState X),
      QuickSync.sync_gb_picture port core pic want s x v =
        (match Nat.beq x.counters.ticks s with
          | true => v
          | false => QuickSync.dots_done_picture port core pic want s x v) := fun _ => rfl
  have t : (mapC id h g).counters.ticks = g.counters.ticks := rfl
  rw [e, e, t, dots_done_picture_map]

end Map

/-! ## Helpers: what keeps the picture -/

theorem set_halted_video (u : Ppu.Unit) (b : Bool) : (DmaPpu.set_halted u b).video = u.video := by
  show (u.map _).video = _
  unfold Ppu.Unit.map
  rfl

theorem tail_vid (g : U) : vid (m_cycle_tail g) = vid g := by
  show absVideo (DmaPpu.set_halted g.ppu (held g)).video = absVideo g.ppu.video
  rw [set_halted_video]

theorem pre_of_vid (g : U) : vid (pre_of g) = vid g := tail_vid g

theorem cart_sync_vid (l : Lag) (g : U) : vid (cart_sync l g).2 = vid g := by
  rw [cart_sync_only l g]
  rfl

theorem apu_flush_vid (l : Lag) (g : U) : vid (apu_flush l g).2 = vid g := by
  rw [apu_flush_only l g]
  rfl

/-- The console `sync` starts from, as the specification's `cart_of`. -/
theorem cart_of_sync (chunk : Bool) (q : Loop.Quick) (gb : U) :
    mapC id Ratboy.Apu.absApu { absU gb with cart := Cart.absCart (sync chunk q.lag gb).2.cart } =
      QuickStep.cart_of (absQA q) (absGS gb) := by
  have e : QuickStep.cart_of (absQA q) (absGS gb) =
      (match Nat.beq gb.counters.ticks.toNat q.lag.synced.toNat with
        | true => absGS gb
        | false => { absGS gb with
            cart := QuickBehind.cart_ticks
              (QuickBehind.cart_periods gb.tick_phase.toNat q.lag.synced.toNat q.lag.cart_at.toNat
                gb.counters.ticks.toNat) (Cart.absCart gb.cart) }) := rfl
  rw [e, Ratboy.nbeq64]
  cases h : gb.counters.ticks == q.lag.synced
  · have ne : gb.counters.ticks ≠ q.lag.synced := fun c => by rw [beq_iff_eq.mpr c] at h; exact Bool.noConfusion h
    rw [sync_cart_ne chunk q.lag gb ne, (cart_sync_abs gb q.lag).1]
    rfl
  · rw [sync_same chunk q.lag gb (beq_iff_eq.mp h)]
    rfl

/-- **`behind::sync`'s picture**, on the lib.rt `Quick` and the specification's `cart_of`. -/
theorem sync_picture_eq (q : Loop.Quick) (gb : U) (ok : SerialBound gb.serial)
    (good : Ratboy.Ppu.GoodPpu.Good gb.ppu)
    (room : gb.ppu.ppu.cc.toNat + 2 * (gb.counters.ticks - q.lag.synced).toNat < ROOM) (v : PpuVideo.PpuVideo)
    (hv : v = vid gb) :
    QuickSync.sync_gb_picture portS coreS picS true q.lag.synced.toNat (QuickStep.cart_of (absQA q) (absGS gb)) v =
      vid (sync true q.lag gb).2 := by
  rw [← cart_of_sync true q gb, sync_gb_picture_map, sync_pic_of q.lag gb ok good room, hv]

/-! ## `catch_up` and `settle` -/

/-- **lib.rt `catch_up`'s picture**. -/
theorem catch_up_pic (q : Loop.Quick) (gb : U) (ok : SerialBound gb.serial)
    (good : Ratboy.Ppu.GoodPpu.Good gb.ppu)
    (room : gb.ppu.ppu.cc.toNat + 2 * (gb.counters.ticks - q.lag.synced).toNat < ROOM) :
    vid (Loop.catch_up true q gb).2 =
      QuickStep.catch_up_picture portS coreS picS true (absQA q) (absGS gb) (vid gb) := by
  have e1 : (Loop.catch_up true q gb).2 = (sync true q.lag gb).2 := by
    obtain ⟨⟨l1, g1⟩, hs⟩ : ∃ p, sync true q.lag gb = p := ⟨_, rfl⟩
    unfold Loop.catch_up
    simp only [hs]
  show _ = QuickSync.sync_gb_picture portS coreS picS true q.lag.synced.toNat
    (QuickStep.cart_of (absQA q) (absGS gb)) (vid gb)
  rw [e1, sync_picture_eq q gb ok good room _ rfl]

/-- **lib.rt `settle`'s picture**. -/
theorem settle_pic (q : Loop.Quick) (gb : U) (ok : SerialBound gb.serial)
    (good : Ratboy.Ppu.GoodPpu.Good gb.ppu)
    (room : gb.ppu.ppu.cc.toNat + 2 * (gb.counters.ticks - q.lag.synced).toNat < ROOM) :
    vid (Loop.settle true q gb).2 =
      QuickStep.settle_picture portS coreS picS true (absQA q) (absGS gb) (vid gb) := by
  have e1 : vid (Loop.settle true q gb).2 = vid (sync true q.lag gb).2 := by
    obtain ⟨⟨l1, g1⟩, hs⟩ : ∃ p, sync true q.lag gb = p := ⟨_, rfl⟩
    have c := cart_sync_vid l1 g1
    obtain ⟨⟨l2, g2⟩, hc⟩ : ∃ p, cart_sync l1 g1 = p := ⟨_, rfl⟩
    have a := apu_flush_vid l2 g2
    obtain ⟨⟨l3, g3⟩, ha⟩ : ∃ p, apu_flush l2 g2 = p := ⟨_, rfl⟩
    rw [hc] at c
    rw [ha] at a
    have e : (Loop.settle true q gb).2 = { g3 with ppu := DmaPpu.set_halted g3.ppu (held g3) } := by
      unfold Loop.settle
      simp only [hs, hc, ha]
    rw [e, hs]
    exact (tail_vid g3).trans (a.trans c)
  show _ = QuickSync.sync_gb_picture portS coreS picS true q.lag.synced.toNat
    (QuickStep.cart_of (absQA q) (absGS gb)) (vid gb)
  rw [e1, sync_picture_eq q gb ok good room _ rfl]

/-! ## `behind_cycle` -/

theorem flush_part_vid (q : Loop.Quick) (gb : U) : vid (flushPart true q gb).2 = vid (sync true q.lag gb).2 := by
  obtain ⟨⟨l1, g1⟩, hs⟩ : ∃ p, sync true q.lag gb = p := ⟨_, rfl⟩
  have c := cart_sync_vid l1 g1
  obtain ⟨⟨l2, g2⟩, hc⟩ : ∃ p, cart_sync l1 g1 = p := ⟨_, rfl⟩
  rw [hc] at c
  have e : (flushPart true q gb).2 = (if Loop.touches_apu g2 then apu_flush l2 g2 else (l2, g2)).2 := by
    unfold flushPart
    simp only [hs, hc]
  rw [e, hs]
  cases Loop.touches_apu g2
  · exact c
  · exact (apu_flush_vid l2 g2).trans c

section Body
open Ratboy.Machine.Link.Real (Inv Ready Laws PA CA Resumes at_body body_runs_eq at_m_cycle_hdma body_after_ds)
open RatboyModel.Spec.GbCycle (body_after body_runs rendered)

attribute [local irreducible] sync cart_sync apu_flush m_cycle_body m_cycle_hdma m_cycle_tail next_event held
  Loop.remap Loop.resynced Loop.touches_apu

set_option maxHeartbeats 1000000 in
/-- The picture of the rest of **lib.rt `behind_cycle`** (`behind_finish`, `behind_serve`), with
`LinkStep.bodied_link`'s hypotheses. -/
theorem bodied_pic (q : Loop.Quick) (gb : U) (out : Output) (c : Nat)
    (h : @Inv g4 c (pre_of gb).ppu) (hi : c + 24 < ROOM) (rd : Ready (pre_of gb))
    (hsy : q.lag.synced = gb.counters.ticks) :
    vid (bodyPart true q gb out).2.1 =
      QuickStep.bodied_picture portS coreS oA picS true (QuickStep.both (absQA q) (absGS gb)) (vid gb) := by
  letI : Ratboy.Machine.Link.Real.Grade := g4
  have L : Laws := Ratboy.Machine.Link.Real.laws
  have cc : (pre_of gb).ppu.ppu.cc.toNat = c := h.2.2.2
  obtain ⟨⟨g5, o5, ran⟩, hb⟩ : ∃ p, m_cycle_body (pre_of gb) out = p := ⟨_, rfl⟩
  obtain ⟨γ', hγ, e, c', l, u, inv⟩ := at_body L c (pre_of gb) h (by omega) rd
  have c'c : c' = c := by omega
  subst c'c
  have br := body_real (pre_of gb) out
  rw [hb] at br
  have rr := runs_real (pre_of gb) out
  rw [hb] at rr
  have body : body_after portS coreS oA (absGS (pre_of gb)) = absGS g5 := by
    have e' := e
    rw [br] at e'
    exact e'
  have runs : body_runs portS coreS (absGS (pre_of gb)) = ran :=
    (body_runs_eq (γ := g4) L c' (absGA (pre_of gb)) h (by omega)).trans rr
  have told : (QuickStep.told_held portS (QuickStep.both (absQA q) (absGS gb))).gb = absGS (pre_of gb) :=
    (set_halted_link gb).symm
  have rnd : rendered portS coreS (absGS (pre_of gb)) true = absGS (pre_of gb) :=
    rendered_same _ true h.2.2.1
  have hl : GbClock.held_g (absGS gb) = held gb := (held_link gb).symm
  -- the body's picture
  have bp : GbCycle.body_picture portS coreS oA picS (absGS (pre_of gb)) (vid gb) = vid g5 := by
    have k := Ratboy.Machine.Link.Video.body_picture_eq L c' (pre_of gb) h (by omega) rd
    have s := (Ratboy.Machine.ReachRun.body_state (pre_of gb) out).1
    rw [hb] at s
    have pv : absVideo (pre_of gb).ppu.video = vid gb := pre_of_vid gb
    rw [pv] at k
    rw [← k]
    show _ = absVideo g5.ppu.video
    rw [show g5 = (m_cycle_body (pre_of gb) {}).1 from s]
  have spec : QuickStep.bodied_picture portS coreS oA picS true (QuickStep.both (absQA q) (absGS gb)) (vid gb) =
      QuickStep.after_body_picture portS coreS oA picS true (held gb) ran
        (QuickStep.both (absQA q) (absGS g5)) (vid g5) := by
    show QuickStep.after_body_picture portS coreS oA picS true (GbClock.held_g (absGS gb))
      (body_runs portS coreS (rendered portS coreS
        (QuickStep.told_held portS (QuickStep.both (absQA q) (absGS gb))).gb true))
      (QuickStep.both (absQA q) (body_after portS coreS oA (rendered portS coreS
        (QuickStep.told_held portS (QuickStep.both (absQA q) (absGS gb))).gb true)))
      (GbCycle.body_picture portS coreS oA picS (rendered portS coreS
        (QuickStep.told_held portS (QuickStep.both (absQA q) (absGS gb))).gb true) (vid gb)) = _
    rw [told, rnd, body, runs, hl, bp]
  rw [spec]
  have hb' : m_cycle_body { gb with ppu := DmaPpu.set_halted gb.ppu (held gb) } out = (g5, o5, ran) := hb
  unfold bodyPart
  simp only [hb']
  have br' : body_after PA CA oA (absGA (pre_of gb)) = absGA g5 := br
  rw [br'] at inv
  cases ran
  · -- an HDMA/GDMA service: `behind_serve`
    have hbr : body_runs PA CA (absGA (pre_of gb)) = false := rr
    have g' : γ' = g4 := hγ (body_after_ds (absGA (pre_of gb)) hbr)
    subst g'
    have only := apu_flush_only q.lag g5
    have inv' : @Inv g4 c' (absGA (apu_flush q.lag g5).2).ppu := by
      show @Inv g4 c' (apu_flush q.lag g5).2.ppu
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
    have k := Ratboy.Machine.Link.Video.m_cycle_hdma_picture_eq (γ := g4) L (by decide) c' _ inv' (by omega)
      two res
    rw [hdma_real _ sb] at k
    have f : (QuickStep.flushed (QuickStep.both (absQA q) (absGS g5))).gb = absGS (apu_flush q.lag g5).2 :=
      congrArg QuickStep.Held.gb (flush_link q q.lag g5)
    have v5 : vid (apu_flush q.lag g5).2 = vid g5 := apu_flush_vid q.lag g5
    show vid (m_cycle_tail (Clock.m_cycle_hdma (apu_flush q.lag g5).2)) =
      GbCycle.m_cycle_hdma_picture portS coreS oA picS
        (QuickStep.flushed (QuickStep.both (absQA q) (absGS g5))).gb true (vid g5)
    rw [f, tail_vid, ← v5]
    exact k
  · -- the body ran: `behind_finish`
    show vid (m_cycle_tail (if held { g5 with counters := { g5.counters with
        ticks := g5.counters.ticks + Lib.m_ticks g5 } } != held gb then
        sync true q.lag { g5 with counters := { g5.counters with ticks := g5.counters.ticks + Lib.m_ticks g5 } }
      else (q.lag, { g5 with counters := { g5.counters with ticks := g5.counters.ticks + Lib.m_ticks g5 } })).2) =
      QuickStep.caught_up_picture portS coreS picS true (held gb)
        (QuickStep.both (absQA q) (QuickStep.ticked_m (absGS g5))) (vid g5)
    rw [ticked_abs]
    generalize hg6 : ({ g5 with counters := { g5.counters with
      ticks := g5.counters.ticks + Lib.m_ticks g5 } } : U) = g6
    have v6 : vid g6 = vid g5 := by rw [← hg6]; rfl
    have hl6 : GbClock.held_g (absGS g6) = held g6 := (held_link g6).symm
    have cu : QuickStep.caught_up_picture portS coreS picS true (held gb)
        (QuickStep.both (absQA q) (absGS g6)) (vid g5) =
        (match QuickStep.same_held (GbClock.held_g (absGS g6)) (held gb) with
          | true => vid g5
          | false => QuickStep.synced_picture portS coreS picS true
              (QuickStep.both (absQA q) (absGS g6)) (vid g5)) := rfl
    rw [cu, hl6, same_held_eq, tail_vid]
    cases hh : (held g6 != held gb)
    · show vid g6 = vid g5
      exact v6
    · have sb : SerialBound g6.serial := by
        have b := body_bounded (pre_of gb) out rd.serial
        rw [hb] at b
        rw [← hg6]
        exact b
      have good : Ratboy.Ppu.GoodPpu.Good g6.ppu := by rw [← hg6]; exact inv.1
      have room : g6.ppu.ppu.cc.toNat + 2 * (g6.counters.ticks - q.lag.synced).toNat < ROOM := by
        have c6 : g6.ppu.ppu.cc.toNat = c' := by rw [← hg6]; exact inv.2.2.2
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
      show vid (sync true q.lag g6).2 =
        QuickSync.sync_gb_picture portS coreS picS true q.lag.synced.toNat
          (QuickStep.cart_of (absQA q) (absGS g6)) (vid g5)
      rw [sync_picture_eq q g6 sb good room _ v6.symm]

set_option maxHeartbeats 1000000 in
/-- **lib.rt `behind_cycle`'s picture** is `behind_cycle_picture`, with `LinkStep.behind_cycle_link`'s
hypotheses. -/
theorem behind_cycle_pic (q : Loop.Quick) (gb : U) (out : Output)
    (ok : SerialBound gb.serial) (good : Ratboy.Ppu.GoodPpu.Good gb.ppu)
    (room : gb.ppu.ppu.cc.toNat + 2 * (gb.counters.ticks - q.lag.synced).toNat < ROOM)
    (c : Nat) (h : @Inv g4 c (pre true q gb).ppu) (hi : c + 24 < ROOM)
    (rd : Ready (pre true q gb)) :
    vid (Loop.behind_cycle true q gb out).2.1 =
      QuickStep.behind_cycle_picture portS coreS oA picS true (absQA q) (absGS gb) (vid gb) := by
  have cp : QuickStep.caught_picture portS coreS picS true (absQA q) (absGS gb) (vid gb) =
      vid (flushPart true q gb).2 := by
    show QuickSync.sync_gb_picture portS coreS picS true q.lag.synced.toNat
      (QuickStep.cart_of (absQA q) (absGS gb)) (vid gb) = _
    rw [sync_picture_eq q gb ok good room _ rfl, flush_part_vid]
  have e : QuickStep.behind_cycle_picture portS coreS oA picS true (absQA q) (absGS gb) (vid gb) =
      QuickStep.bodied_picture portS coreS oA picS true
        (QuickStep.flushed_if (QuickStep.touches (QuickStep.caught portS coreS true (absQA q) (absGS gb)).gb)
          (QuickStep.caught portS coreS true (absQA q) (absGS gb)))
        (QuickStep.caught_picture portS coreS picS true (absQA q) (absGS gb) (vid gb)) := rfl
  rw [e, flush_part_link true q gb ok good room, cp, behind_split]
  have hs := flush_synced true q gb
  unfold pre at h rd
  generalize flushPart true q gb = fp at h rd hs ⊢
  obtain ⟨q3, g3⟩ := fp
  exact bodied_pic q3 g3 out c h hi rd hs

end Body

/-! ## The fast paths keep the picture -/

section Fast
open Ratboy.Quick.Lib Ratboy.Quick.Loop

/-- `g'` has the picture of `g`. -/
def KV (g g' : U) : Prop := g'.ppu.video = g.ppu.video

theorem KV.refl (g : U) : KV g g := rfl

theorem KV.trans {a b c : U} (x : KV a b) (y : KV b c) : KV a c := Eq.trans y x

theorem cart_sync_kv (l : Lag) (g : U) : KV g (cart_sync l g).2 := by
  unfold KV; rw [LinkFrame.cart_sync_eq]

theorem advance_kv (g : U) : KV g (Dma.advance g) := by
  unfold Dma.advance
  dsimp only
  split <;> exact KV.refl _

theorem finish_dma_kv (g : U) : KV g (Dma.finish_dma g) := by
  unfold Dma.finish_dma
  dsimp only
  split <;> exact KV.refl _

theorem dma_step_kv (g : U) : KV g (Dma.step g) := by
  have a := advance_kv g
  unfold Dma.step
  dsimp only
  generalize Dma.advance g = x at a ⊢
  split
  · exact a.trans (KV.refl _)
  split
  · exact a.trans (finish_dma_kv _)
  · exact a

theorem begin_kv (g : U) : KV g (Dma.«begin» g) := by
  unfold Dma.«begin»
  dsimp only
  split
  · exact KV.refl _
  · refine KV.trans ?_ (dma_step_kv _)
    exact KV.refl _

theorem halt_check_kv (g : U) : KV g (Hdma.halt_check g) := by
  unfold Hdma.halt_check
  split
  · exact KV.refl _
  · unfold Hdma.enabled_in_period Hdma.hdma_period
    cases DmaPpu.hdma_enabled g.ppu <;> exact KV.refl _

theorem complete_kv (g : U) (d : UInt8) : KV g (complete g d) := by
  have key : KV g (if (g.cpu.phase == .exec && g.cpu.opcode == 0x76 && g.cpu.step == 1) = true
      then Hdma.halt_check g else g) := by
    split
    · exact halt_check_kv g
    · exact KV.refl g
  unfold complete
  dsimp only
  generalize (if (g.cpu.phase == .exec && g.cpu.opcode == 0x76 && g.cpu.step == 1) = true
      then Hdma.halt_check g else g) = x at key ⊢
  split <;> exact key

theorem done_kv (g : U) (fetch : Bool) (d : UInt8) (m : UInt64) : KV g (quick_done g fetch d m) := by
  have c := complete_kv { g with counters := { g.counters with
    cycles := g.counters.cycles + 1,
    instructions := if fetch = true then g.counters.instructions + 1 else g.counters.instructions } } d
  unfold quick_done
  dsimp only
  exact c

theorem read_kv (q : Loop.Quick) (g : U) (a : UInt16) : KV g (quick_read_t q g a).2.2 := by
  unfold quick_read_t
  split
  · split <;> exact KV.refl g
  split
  · exact KV.refl g
  split
  · exact KV.refl g
  split
  · exact KV.refl g
  split
  · exact cart_sync_kv q.lag g
  split
  · exact KV.refl g
  split <;> exact KV.refl g

theorem write_kv (q : Loop.Quick) (g : U) (a : UInt16) (v : UInt8) : KV g (quick_write_t q g a v).2.2 := by
  have key : ∀ q' g', quick_write q g a v = some (q', g') → KV g g' := by
    intro q' g' h
    unfold quick_write at h
    split at h
    · cases h; exact KV.refl _
    split at h
    · cases h; exact KV.refl _
    split at h
    · cases h; exact KV.refl _
    split at h
    · dsimp only at h
      have e := cart_sync_kv q.lag g
      generalize cart_sync q.lag g = s at h e
      obtain ⟨l, k⟩ := s
      dsimp only at h e
      cases h; exact e
    · cases h
  unfold quick_write_t
  cases h : quick_write q g a v with
  | none => exact KV.refl g
  | some r => exact key r.1 r.2 h

theorem qc_kv (q : Loop.Quick) (g : U) (m : UInt64) : KV g (Loop.quick_cycle q g m).2.2 := by
  unfold Loop.quick_cycle
  split
  · exact KV.refl g
  split
  · rename_i a _
    have f := read_kv q g a
    generalize quick_read_t q g a = s at f ⊢
    obtain ⟨r, q', g'⟩ := s
    dsimp only at f ⊢
    cases r with
    | none => exact f
    | some d =>
      dsimp only
      split
      · exact f
      · exact f.trans (done_kv _ _ _ _)
  · rename_i a v _
    have f := write_kv q g a v
    generalize quick_write_t q g a v = s at f ⊢
    obtain ⟨ok, q', g'⟩ := s
    dsimp only at f ⊢
    cases ok
    · exact f
    · exact f.trans (done_kv _ _ _ _)
  · exact done_kv _ _ _ _

theorem blk_kv (q : Loop.Quick) (g : U) (mt limit room : UInt64) (pending : UInt8) (single : Bool) :
    KV g (CaseBlock.blk q g mt limit room pending single).2 := by
  obtain ⟨b, e | e⟩ := LinkFrame2.blk_ppu q g mt limit room pending single
  · unfold KV; rw [e]; rfl
  · unfold KV; rw [e]

theorem quick_run_kv (q : Loop.Quick) (g : U) (stop : Stop) : KV g (Loop.quick_run CaseBlock.blk q g stop).2 := by
  unfold Loop.quick_run
  exact LinkFrame2.loop_ind KV KV.refl KV.trans qc_kv blk_kv _ _ _ _ _ _ _ _ _

theorem dma_cycle_kv (g g' : U) (h : Loop.dma_cycle g = some g') : KV g g' := by
  unfold Loop.dma_cycle at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  · rename_i data store _
    cases h
    refine KV.trans ?_ (complete_kv _ _)
    cases store with
    | none => exact begin_kv _
    | some s => exact begin_kv _

theorem skip_stall_kv (g g' : U) (u : UInt64) (stop : Stop) (h : skip_stall g u stop = some g') : KV g g' := by
  unfold Lib.skip_stall at h
  dsimp only at h
  split at h
  · cases h
  generalize (if cycles_to g u stop > g.stall.toNat then g.stall.toNat else cycles_to g u stop) = n at h
  split at h
  · cases h
  · cases h; exact KV.refl _

theorem skip_halt_kv (g g' : U) (u : UInt64) (stop : Stop) (h : skip_halt g u stop = some g') : KV g g' := by
  unfold Lib.skip_halt at h
  dsimp only at h
  split at h
  · cases h
  generalize cycles_to g u stop = n at h
  split at h
  · cases h
  · cases h; exact KV.refl _

theorem halted_cycle_kv (g g' : U) (h : halted_cycle g = some g') : KV g g' := by
  unfold Lib.halted_cycle at h
  dsimp only at h
  split at h
  · cases h
  · cases h
    refine KV.trans ?_ (complete_kv _ _)
    cases g.hdma.was_halted <;> exact KV.refl _

theorem leave_halt_kv (g g' : U) (h : leave_halt g = some g') : KV g g' := by
  unfold Lib.leave_halt at h
  split at h
  · cases h
  split at h
  · cases h
  · cases h
    dsimp only
    cases g.hdma.was_halted <;> exact KV.refl _

/-- **The fast part of lib.rt `step` keeps the picture.** -/
theorem fast_vid (q : Loop.Quick) (g : U) (input : Input) (stop : Stop) :
    vid (Loop.fast CaseBlock.blk q g input stop).2.2 = vid g := by
  have k : KV g (Loop.fast CaseBlock.blk q g input stop).2.2 :=
    LinkFrame2.fast_ind KV KV.refl KV.trans dma_cycle_kv skip_stall_kv skip_halt_kv halted_cycle_kv
      leave_halt_kv quick_run_kv q g input stop
  unfold vid
  rw [k]

end Fast

/-! ## A whole `Gb::cycle` and `step` -/

section Step
open Ratboy.Quick.Lib
open Ratboy.Machine.Link.Real (Inv Ready Laws upS)
open Ratboy.Quick.LinkRun (SlowHyps QuickRunLink fast_link behind_ok_abs settled_up whole_state)
open Ratboy.Quick.LinkGbStep (absStop)

/-- Without a power-up, `cycle_picture` does not read its power-up function. -/
theorem cycle_picture_up {P' X V : Type} (port : GbMachine.GbPpuPort P') (core : GbMachine.GbPpuCore P')
    (apu : GbMachine.GbApuOps X) (pic : GbMachine.GbPpuPicture P' V)
    (u u' : GbMachine.GbCore P' X → GbMachine.GbCore P' X)
    (g : GbMachine.GbCore P' X) (b : Nat) (pw w : Bool) (v : V) (h : pw = true → g.powered = true) :
    GbCycle.cycle_picture port core apu pic u g b pw w v = GbCycle.cycle_picture port core apu pic u' g b pw w v := by
  have e := settled_up u u' (GbCycle.buttons_set g b) pw h
  cases pw
  · rfl
  · show GbCycle.m_cycle_picture port core apu pic
        (GbCycle.rendered port core (GbCycle.settled u (GbCycle.buttons_set g b) true) w) w v =
      GbCycle.m_cycle_picture port core apu pic
        (GbCycle.rendered port core (GbCycle.settled u' (GbCycle.buttons_set g b) true) w) w v
    rw [e]

/-- **The picture of a whole `Gb::cycle`** (`Loop.whole`), from a rendering display unit at grade 4
that is not powered up in this cycle (the power-up function is then not read). -/
theorem whole_pic (input : Input) (g : U) (out : Output) (c : Nat)
    (up : GbCore PpuState.PpuState ApuState.ApuCore → GbCore PpuState.PpuState ApuState.ApuCore)
    (h : @Inv g4 c g.ppu) (hi : c + 24 < ROOM) (ser : SerialBound g.serial)
    (pw : input.power = true → g.powered = true)
    (rd : input.power = true → Ready (Ratboy.Gb.settle (pressed g input) input.power).1) :
    vid (Loop.whole input g out).1 =
      GbCycle.cycle_picture portS coreS oA picS up (absGS g) input.buttons.toNat input.power true (vid g) := by
  have L : Laws := Ratboy.Machine.Link.Real.laws
  have k := Ratboy.Machine.Link.Video.cycle_link_video L g input c c h hi ser
    (fun hp hq => absurd (pw hq) (by rw [hp]; decide)) rd
  have e : Ratboy.Machine.Link.Video.MV (absGA g) =
      Ratboy.Machine.Link.Video.lift (absGS g) (absVideo g.ppu.video) := rfl
  rw [e, Ratboy.Machine.Link.Video.pair_cycle_video] at k
  have pv := congrArg (fun x : Ratboy.Machine.Link.Video.GV => x.ppu.2) k
  rw [whole_state, cycle_picture_up portS coreS oA picS up (upS (pressed g input)) (absGS g)
    input.buttons.toNat input.power true (vid g) pw]
  exact pv

/-- **The picture of lib.rt `step`** is `step_picture` (the picture wanted, `chunk = true`), with
`LinkRun.step_link`'s hypotheses. -/
theorem step_pic (q : Loop.Quick) (g : U) (input : Input) (out : Output) (stop : Stop)
    (hqr : QuickRunLink q g input stop)
    (H : (Loop.fast CaseBlock.blk q g input stop).1 = false →
      SlowHyps true (Loop.fast CaseBlock.blk q g input stop).2.1 (Loop.fast CaseBlock.blk q g input stop).2.2 input) :
    vid (Loop.step true CaseBlock.blk q g input out stop).2.1 =
      QuickRun.step_picture portS coreS oA picS (fun x => x) true (absQA q) (absGS g) input.buttons.toNat
        input.power (absStop stop) (vid g) := by
  have f := fast_link q g input stop hqr
  have fv := fast_vid q g input stop
  unfold QuickRun.step_picture Loop.step
  dsimp only
  rw [f]
  dsimp only
  generalize Loop.fast CaseBlock.blk q g input stop = F at fv H ⊢
  obtain ⟨b, q', g'⟩ := F
  dsimp only at fv H ⊢
  cases b
  · simp only [Bool.false_eq_true, if_false]
    have Hs := H rfl
    rw [← fv]
    unfold QuickRun.slow_picture
    dsimp only
    rw [behind_ok_abs]
    cases hb : (input.power && g'.powered && g'.joypad.buttons == input.buttons && !hdma_on g')
    · simp only [Bool.false_eq_true, if_false]
      rw [LinkStep.settle_link true q' g' Hs.ser Hs.good Hs.room, ← settle_pic q' g' Hs.ser Hs.good Hs.room]
      obtain ⟨⟨q2, g2⟩, hs⟩ : ∃ p, Loop.settle true q' g' = p := ⟨_, rfl⟩
      have hw := Hs.whole
      have hpw := Hs.pw
      have hwr := Hs.wr
      rw [hs] at hw hpw hwr
      obtain ⟨c, c0, hi, hc, hser, hup, hrd⟩ := hw
      rw [hs]
      have wp := whole_pic input g2 out c (fun x => x) ⟨hi.1, hi.2.1, hwr, hi.2.2⟩ hc hser hpw hrd
      obtain ⟨⟨g3, o3⟩, hw3⟩ : ∃ p, Loop.whole input g2 out = p := ⟨_, rfl⟩
      rw [hw3] at wp
      simp only [hw3]
      exact wp
    · simp only [if_true]
      obtain ⟨c, hc, hi, hrd⟩ := Hs.behind
      exact behind_cycle_pic q' g' out Hs.ser Hs.good Hs.room c hc hi hrd
  · simp only [if_true]
    exact fv

end Step


end Ratboy.Quick.LinkPicture2
