/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.LinkLemmas
import RatboyModel.Quick.LinkRunUnit
import RatboyModel.Quick.LinkRunPicture
import RatboyModel.Quick.LinkPicture2
/-! # The picture of lib.rt `run` from power-on

`LinkRunUnit.run_power_on` with the picture (`Output::video`): from `Gb::power_on` with the picture
wanted, the specification of lib.rt `run` (fast, or `slow_run` with sound; the Rattle contract
`ensures picture` proves the code equal to it) leaves the picture of the reference run's display unit
(`Final.slow_run_model`, which `QuickUnit.quick_eq_cycle` shows `quick::run` equals, picture included).
`Machine.Link.Video.run_video_from_power_on` states the reference run's picture as the specification of
`Gb::cycle` (`GbCycle.cycle_picture`). -/

namespace Ratboy.Quick.LinkRunUnit

open Ratboy.Gb Ratboy.Quick.Lib Ratboy.Machine Ratboy.Machine.Link Ratboy.Machine.ReachRun
open Ratboy.Machine.Link.Real (toPpu portS coreS absGS oA g4 Inv Ready upS)
open Ratboy.Machine.Link.Video (picS)
open Ratboy.Quick.LinkStep (U absQA)
open Ratboy.Quick.LinkGbStep (absStop)
open Ratboy.Quick.LinkRun
open Ratboy.Quick.LinkPicture2
open Ratboy.Quick.Behind (ROOM vid)
open RatboyModel.Spec

/-- **lib.rt `run`'s loop head draws the model's picture** (`Final.obs`). -/
theorem headed_pic {I0 : U → Prop} (law : Assembly.Laws QuickUnit.G I0) (ol : CaseObs.ObsLaws QuickUnit.G)
    (stop : Stop) (l : Final.L Ppu.Unit Ratboy.Apu.Apu) (ser : SerialBound l.2.1.serial)
    (good : QuickUnit.G l.2.1)
    (room : l.2.1.ppu.ppu.cc.toNat + 2 * (l.2.1.counters.ticks - l.1.lag.synced).toNat < ROOM)
    (hc : l.1.lag.synced.toNat ≤ l.1.lag.cart_at.toNat ∧ l.1.lag.cart_at.toNat ≤ l.2.1.counters.ticks.toNat) :
    QuickRun.headed_picture portS coreS picS true (absStop stop) (absL l) (vidL l) =
      vidL (Final.obs true stop l) := by
  obtain ⟨q, g, out⟩ := l
  dsimp only at ser good room hc
  obtain ⟨⟨q1, g1⟩, h1⟩ : ∃ p, (if decide (g.counters.ticks ≥ q.next_event) then Loop.catch_up true q g else (q, g)) = p :=
    ⟨_, rfl⟩
  have a1 : QuickRun.at_event portS coreS true (absL (q, g, out)) = QuickStep.both (absQA q1) (absGS g1) ∧
      QuickRun.at_event_picture portS coreS picS true (absL (q, g, out)) (vid g) = vid g1 ∧
      SerialBound g1.serial ∧ QuickUnit.G g1 ∧
      g1.ppu.ppu.cc.toNat + 2 * (g1.counters.ticks - q1.lag.synced).toNat < ROOM ∧
      (q1.lag.synced.toNat ≤ q1.lag.cart_at.toNat ∧ q1.lag.cart_at.toNat ≤ g1.counters.ticks.toNat) := by
    unfold QuickRun.at_event QuickRun.at_event_picture
    show (match Nat.ble q.next_event.toNat g.counters.ticks.toNat with
      | true => QuickStep.catch_up portS coreS true (absQA q) (absGS g) | false => absL (q, g, out)) = _ ∧
      (match Nat.ble q.next_event.toNat g.counters.ticks.toNat with
      | true => QuickStep.catch_up_picture portS coreS picS true (absQA q) (absGS g) (vid g) | false => vid g) = _ ∧ _
    rw [Ratboy.ble64]
    cases hd : decide (g.counters.ticks ≥ q.next_event)
    · rw [hd] at h1
      simp only [Bool.false_eq_true, if_false, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      exact ⟨rfl, rfl, ser, good, room, hc⟩
    · rw [hd] at h1
      simp only [if_true] at h1
      rw [LinkStep.catch_up_link true q g ser good room, ← catch_up_pic q g ser good room, h1]
      have k := catch_up_keeps law ol true q g ser good room hc
      rw [h1] at k
      exact ⟨rfl, rfl, k⟩
  obtain ⟨e1, p1, s1, g1g, r1, c1⟩ := a1
  unfold QuickRun.headed_picture Final.obs
  dsimp only
  rw [e1, p1, h1]
  unfold QuickRun.before_peek_picture
  dsimp only
  rw [show QuickLibStep.plain_pc (QuickStep.both (absQA q1) (absGS g1)).gb.cpu.pc = plain_pc g1.cpu.pc from
    (LinkLib.plain_pc_link _).symm, show Nat.ble (absStop stop).opcode 255 = decide (stop.opcode ≤ 0xFF) from le_ff _]
  cases hp : (decide (stop.opcode ≤ 0xFF) && !plain_pc g1.cpu.pc)
  · rfl
  · simp only [if_true]
    show QuickStep.catch_up_picture portS coreS picS true (absQA q1) (absGS g1) (vid g1) = _
    rw [← catch_up_pic q1 g1 s1 g1g r1]
    obtain ⟨⟨q2, g2⟩, h2⟩ : ∃ p, Loop.catch_up true q1 g1 = p := ⟨_, rfl⟩
    rw [h2]
    dsimp only
    obtain ⟨⟨l3, g3⟩, h3⟩ : ∃ p, Behind.cart_sync q2.lag g2 = p := ⟨_, rfl⟩
    have v3 : vid g3 = vid g2 := by
      have := cart_sync_vid q2.lag g2
      rw [h3] at this
      exact this
    rw [h3]
    dsimp only
    show vid g2 = vid (Behind.apu_flush l3 g3).2
    rw [apu_flush_vid, v3]

/-- **The per-turn picture links of `run`'s loop**, under `TI`. -/
theorem turn_pic (input : Input) (stop : Stop) (hst : stop.ticks.toNat ≤ 2 ^ 58) (f0 : UInt64) (s0 : Nat) :
    TurnPic input stop f0 s0 (TI true input) where
  obs l h := by
    obtain ⟨good, room, hc, _⟩ := invx_lag h.x
    exact headed_pic (QuickUnit.hyps true input stop hst).env.law (QuickUnit.hyps true input stop hst).env.obs
      stop l h.ser good room hc
  step l h hs := by
    have ho := ti_obs true input stop hst f0 s0 l h
    obtain ⟨good, _, _, cc⟩ := invx_lag ho.x
    have hqr := quick_run_link_at input stop hst (Final.obs true stop l).1 (Final.obs true stop l).2.1
      ho.x.inv.map.2 good cc ho.rom
    exact (step_pic (Final.obs true stop l).1 (Final.obs true stop l).2.1 input (Final.obs true stop l).2.2 stop
      hqr (fall_hyps true input stop hst f0 s0 _ ho hs)).symm

/-- A whole cycle's picture, from a reachable state with the picture on. -/
theorem whole_pic_sane (i : Input) (g : U) (out : Gb.Output) (hs : Reach.Sane g) (hrn : RunInv g)
    (hg : Ratboy.Ppu.GoodPpu.Good g.ppu) (hl : Ratboy.Ppu.GoodLy.G 4 g.ppu) (hr : g.ppu.ppu.render = true)
    (ht : g.counters.ticks.toNat < 2 ^ 59 - 2 ^ 18)
    (up : GbMachine.GbCore PpuState.PpuState ApuState.ApuCore → GbMachine.GbCore PpuState.PpuState ApuState.ApuCore)
    (hpw : i.power = true → g.powered = true) :
    GbCycle.cycle_picture portS coreS oA picS up (absGS g) i.buttons.toNat i.power true (vid g) =
      vid (Loop.whole i g out).1 := by
  obtain ⟨hi, hc, hser, _, hrd⟩ := cycle_hyps i g hs hrn hg hl ht
  exact (whole_pic i g out _ up ⟨hi.1, hi.2.1, hr, hi.2.2⟩ hc hser hpw hrd).symm

/-- **The per-cycle picture links of `slow_run`'s loop**, under `RefI`. -/
theorem ref_pic (input : Input) (stop : Stop) (hst : stop.ticks.toNat ≤ 2 ^ 58) (f0 : UInt64) (s0 : Nat) :
    RefPic input stop f0 s0 (RefI true input) := fun s h hq => by
  have ht := not_stopped_ticks hq
  exact whole_pic_sane input s.1 s.2 h.sane.sane h.sane.run h.sane.good h.sane.ly h.render (by have := hst; omega)
    (fun x => x) h.pw

/-- **lib.rt `run` from power-on, the picture** (picture wanted), with or without sound: whenever
the reference run (`Final.slow_run_model`) stops within `fuel ≤ 2^64 - 1` cycles at `t`, the
specification of `run`'s picture is `t`'s. -/
theorem run_picture_power_on (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn)
    (hrom : Cart.BANK ≤ cart.rom.size ∧ cart.rom.size < 2 ^ 62) (audio : Bool)
    (q0 : Loop.Quick) (input : Input) (out : Gb.Output) (stop : Stop) (hst : stop.ticks.toNat ≤ 2 ^ 58)
    (fuel : Nat) (hf : fuel ≤ 18446744073709551615) (t : U × Gb.Output)
    (href : Final.slow_run_model (start true cart boot init config) input out stop fuel = some t) :
    QuickRun.run_picture portS coreS oA picS (fun g => g) audio
        (absIn true input stop (start true cart boot init config).counters.frames out.serial.length)
        (absQA q0) (absGS (start true cart boot init config)) (ser out) (vid (start true cart boot init config)) =
      vid t.1 := by
  have pw : input.power = true → (start true cart boot init config).powered = true :=
    fun _ => start_powered true cart boot init config
  have w := whole_link true input (start true cart boot init config) out
    (QuickUnit.sane_start cart boot init config true) (QuickUnit.run_start cart boot init config true)
    (QuickUnit.good_start cart boot init config true) (QuickUnit.ly_start cart boot init config true)
    (start_render true cart boot init config) (by rw [QuickUnit.start_ticks]; decide) (fun g => g) pw (Or.inl rfl)
  have p3 := whole_pic_sane input (start true cart boot init config) out
    (QuickUnit.sane_start cart boot init config true) (QuickUnit.run_start cart boot init config true)
    (QuickUnit.good_start cart boot init config true) (QuickUnit.ly_start cart boot init config true)
    (start_render true cart boot init config) (by rw [QuickUnit.start_ticks]; decide) (fun g => g) pw
  cases audio
  · have hq := QuickUnit.quick_eq_cycle true cart boot init config true q0 input out stop hst fuel t href
    show QuickRun.quick_whole_picture portS coreS oA picS (fun g => g) _ (absQA q0)
      (absGS (start true cart boot init config)) (ser out) (vid (start true cart boot init config)) = _
    exact quick_whole_picture_link q0 _ out (fun g => g) (turn_links true input stop hst _ _)
      (turn_pic input stop hst _ _)
      (fun l h => by
        have ho := ti_obs true input stop hst (start true cart boot init config).counters.frames out.serial.length l h
        obtain ⟨good, room, _, _⟩ := invx_lag ho.x
        exact LinkStep.settle_link true _ _ ho.ser good room)
      (fun l h => by
        have ho := ti_obs true input stop hst (start true cart boot init config).counters.frames out.serial.length l h
        obtain ⟨good, room, _, _⟩ := invx_lag ho.x
        exact (settle_pic _ _ ho.ser good room).symm)
      w.1 w.2.1 p3 (ti_first true cart boot init config hrom q0 input out stop hst) fuel hf t hq
  · show QuickRun.slow_run_picture portS coreS oA picS (fun g => g) _
      (absGS (start true cart boot init config)) (ser out) (vid (start true cart boot init config)) = _
    exact slow_run_picture_link _ out (fun g => g) (ref_links true input stop hst _ _) (ref_pic input stop hst _ _)
      w.1 w.2.1 p3 (refI_first true cart boot init config input out) fuel hf t href

/-- **`run_picture_power_on` for every cartridge the emulator accepts** (`Cart::new`). -/
theorem run_picture_power_on_new (image : ByteArray) (cart : Cart.Cart) (hc : Cart.Cart.new image = .ok cart)
    (boot : ByteArray) (init : InitData) (config : PowerOn) (audio : Bool)
    (q0 : Loop.Quick) (input : Input) (out : Gb.Output) (stop : Stop) (hst : stop.ticks.toNat ≤ 2 ^ 58)
    (fuel : Nat) (hf : fuel ≤ 18446744073709551615) (t : U × Gb.Output)
    (href : Final.slow_run_model (start true cart boot init config) input out stop fuel = some t) :
    QuickRun.run_picture portS coreS oA picS (fun g => g) audio
        (absIn true input stop (start true cart boot init config).counters.frames out.serial.length)
        (absQA q0) (absGS (start true cart boot init config)) (ser out) (vid (start true cart boot init config)) =
      vid t.1 :=
  run_picture_power_on cart boot init config (Ratboy.Cart.new_rom_bounds image cart hc) audio q0 input out stop hst
    fuel hf t href

end Ratboy.Quick.LinkRunUnit
