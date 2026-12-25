/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Spec.QuickStep
import RatboyModel.Quick.BehindSyncLink
import RatboyModel.Quick.Loop
import RatboyModel.Machine.LinkRealApu
import RatboyModel.Machine.LinkPpuReal
import RatboyModel.Machine.LinkLaws
import RatboyModel.Quick.LinkLib
import RatboyModel.Quick.BodyTicks
import RatboyModel.Quick.Final
/-! The loop's catch-ups (`Quick/Loop.lean` `catch_up`, `settle`) are the specification
`crates/quick/specs/QuickStep.antt` that lib.rt's `catch_up` and `settle` are proved equal to, for
the real display and sound units (`Machine.Link.Real.absGS`). -/

namespace Ratboy.Quick.LinkStep

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Quick.Behind Ratboy.Machine.Link
open Ratboy.Machine.Link.Real (toPpu portS coreS absGS M)
open RatboyModel.Spec
open RatboyModel.Spec.GbMachine (GbCore)

abbrev U := Gb Ppu.Unit Ratboy.Apu.Apu

/-- lib.rt `Quick` without its statistics, as `specs.qabs.qall` sees it. -/
def absQA (q : Loop.Quick) : QuickStep.QAll :=
  { synced := q.lag.synced.toNat, cart_at := q.lag.cart_at.toNat, apu_owed := q.lag.apu_owed.toNat,
    next_event := q.next_event.toNat, rom_lo := q.rom_lo, rom_hi := q.rom_hi, wram_hi := q.wram_hi,
    boot := q.boot, if_until := q.if_until.toNat, if_valid := q.if_valid }

/-! ### The catch-up specification moves no sound unit -/

section Map
variable {B C : Type} (h : B → C)

local notation "mapC" => Ratboy.Machine.Link.Nat.mapC

theorem after_dot_map (port : GbMachine.GbPpuPort PpuState.PpuState) (g : GbCore PpuState.PpuState B) :
    QuickSync.after_dot port (mapC id h g) = mapC id h (QuickSync.after_dot port g) := by
  have e : ∀ {X : Type} (x : GbCore PpuState.PpuState X),
      QuickSync.after_dot port x = GbClock.frame_dot port (GbClock.take_ppu_irqs port x) := fun _ => rfl
  rw [e, e, Ratboy.Machine.Link.Nat.GbClock_take_ppu_irqs (f := id) (h := h) (xA := port),
    Ratboy.Machine.Link.Nat.GbClock_frame_dot (f := id) (h := h) (xA := port)]

theorem stepped_map (port : GbMachine.GbPpuPort PpuState.PpuState) (core : GbMachine.GbPpuCore PpuState.PpuState)
    (k : Nat) (g : GbCore PpuState.PpuState B) :
    QuickSync.stepped port core k (mapC id h g) = mapC id h (QuickSync.stepped port core k g) :=
  after_dot_map h port { g with ppu := core.dot { g.ppu with core := QuickSync.skipped g.ppu.core (k - 1) } }

theorem ppu_dots_map (port : GbMachine.GbPpuPort PpuState.PpuState) (core : GbMachine.GbPpuCore PpuState.PpuState)
    (want : Bool) : ∀ (fuel left : Nat) (g : GbCore PpuState.PpuState B),
    QuickSync.ppu_dots fuel port core want left (mapC id h g) =
      mapC id h (QuickSync.ppu_dots fuel port core want left g) := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro left g
    have c : QuickSync.chunk want (mapC id h g) left = QuickSync.chunk want g left := rfl
    have e : ∀ {X : Type} (x : GbCore PpuState.PpuState X), QuickSync.ppu_dots (fuel + 1) port core want left x =
        (match Nat.beq left 0 with
          | true => x
          | false => QuickSync.ppu_dots fuel port core want (left - QuickSync.chunk want x left)
              (QuickSync.stepped port core (QuickSync.chunk want x left) x)) := fun _ => rfl
    rw [e, e, c, stepped_map h port core, ih]
    cases Nat.beq left 0
    · rfl
    · rfl

theorem counters_sync_map (n : Nat) (g : GbCore PpuState.PpuState B) :
    QuickSync.counters_sync n (mapC id h g) = mapC id h (QuickSync.counters_sync n g) := by
  have e : ∀ {X : Type} (x : GbCore PpuState.PpuState X), QuickSync.counters_sync n x =
      (match x.stop_mode with
        | true => x
        | false => QuickSync.serial_sync n (QuickSync.timer_sync n x)) := fun _ => rfl
  rw [e, e]
  have s : (mapC id h g).stop_mode = g.stop_mode := rfl
  rw [s]
  cases g.stop_mode
  · rfl
  · rfl

theorem sync_gb_map (port : GbMachine.GbPpuPort PpuState.PpuState) (core : GbMachine.GbPpuCore PpuState.PpuState)
    (want : Bool) (s : Nat) (g : GbCore PpuState.PpuState B) :
    QuickSync.sync_gb port core want s (mapC id h g) = mapC id h (QuickSync.sync_gb port core want s g) := by
  have e : ∀ {X : Type} (x : GbCore PpuState.PpuState X), QuickSync.sync_gb port core want s x =
      (match Nat.beq x.counters.ticks s with
        | true => x
        | false => QuickSync.phased x.tick_phase (QuickSync.behind_len x.counters.ticks s)
            (QuickSync.ppu_dots (QuickSync.behind_dots s x) port core want (QuickSync.behind_dots s x)
              (QuickSync.before_dots s x))) := fun _ => rfl
  have bd : QuickSync.before_dots s (mapC id h g) = mapC id h (QuickSync.before_dots s g) :=
    counters_sync_map h _ g
  have ph : ∀ (a b : Nat) (x : GbCore PpuState.PpuState B),
      QuickSync.phased a b (mapC id h x) = mapC id h (QuickSync.phased a b x) := fun _ _ _ => rfl
  have t : (mapC id h g).counters.ticks = g.counters.ticks := rfl
  have bdots : QuickSync.behind_dots s (mapC id h g) = QuickSync.behind_dots s g := rfl
  have tp : (mapC id h g).tick_phase = g.tick_phase := rfl
  rw [e, e, bd, ppu_dots_map, ph, t, bdots, tp]
  cases Nat.beq g.counters.ticks s
  · rfl
  · rfl

end Map

theorem absGS_absU (gb : U) : absGS gb = Ratboy.Machine.Link.Nat.mapC id Ratboy.Apu.absApu (absU gb) := rfl


/-! ### `behind::sync` -/

theorem beq_toNat (a b : UInt64) : Nat.beq a.toNat b.toNat = (a == b) := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, beq_iff_eq, UInt64.toNat_inj]

theorem len_toNat (a b : UInt64) :
    QuickSync.behind_len a.toNat b.toNat = (a - b).toNat := by
  show (a.toNat + 18446744073709551616 - b.toNat) % 18446744073709551616 = _
  have := a.toNat_lt
  have := b.toNat_lt
  rw [UInt64.toNat_sub]; omega

theorem sync_same (chunk : Bool) (q : Lag) (gb : U) (e : gb.counters.ticks = q.synced) :
    sync chunk q gb = (q, gb) := by
  unfold sync
  dsimp only
  rw [if_pos (beq_iff_eq.mpr e)]

theorem sync_cart_ne (chunk : Bool) (q : Lag) (gb : U) (ne : gb.counters.ticks ≠ q.synced) :
    (sync chunk q gb).2.cart = (cart_sync q gb).2.cart := by
  unfold sync
  dsimp only
  rw [if_neg (fun c => ne (beq_iff_eq.mp c))]
  show (ppu_dots_loop chunk _ _ (counters_sync _ (cart_sync q gb).2)).cart = _
  rw [ppu_dots_cart, counters_sync_cart]

theorem serial_stop (n : Nat) (g : U) : (serial n g).stop_mode = g.stop_mode := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    unfold serial
    split
    · rfl
    · exact ih _

theorem ppu_dots_stop (chunk : Bool) (fuel : Nat) :
    ∀ (left : Nat) (g : U), (ppu_dots_loop chunk fuel left g).stop_mode = g.stop_mode := by
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro left g
    unfold ppu_dots_loop
    split
    · rfl
    · dsimp only
      rw [ih]
      exact (Ratboy.Quick.Behind.ppu_dot_keeps _).stop

theorem sync_stop (chunk : Bool) (q : Lag) (gb : U) : (sync chunk q gb).2.stop_mode = gb.stop_mode := by
  have only := cart_sync_only q gb
  unfold sync
  dsimp only
  split
  · rfl
  · show (ppu_dots_loop chunk _ _ (counters_sync _ (cart_sync q gb).2)).stop_mode = _
    rw [ppu_dots_stop]
    unfold counters_sync
    split
    · rw [serial_stop]; rw [only]
    · rw [only]

theorem phased_stop (a b : Nat) (y : GbCore PpuState.PpuState ApuState.ApuCore) :
    (QuickSync.phased a b y).stop_mode = y.stop_mode := rfl

theorem sync_gb_stop (port : GbMachine.GbPpuPort PpuState.PpuState)
    (core : GbMachine.GbPpuCore PpuState.PpuState) (want : Bool) (s : Nat)
    (x : GbCore PpuState.PpuState ApuState.ApuCore) (h : Nat.beq x.counters.ticks s = false) :
    (QuickSync.sync_gb port core want s x).stop_mode = (QuickSync.dots_done port core want s x).stop_mode := by
  unfold QuickSync.sync_gb
  split
  rw [h]
  exact phased_stop _ _ _

/-- **`behind::sync`**, on the lib.rt `Quick` and the whole console. -/
theorem sync_link (chunk : Bool) (q : Loop.Quick) (gb : U) (ok : SerialBound gb.serial)
    (good : Ratboy.Ppu.GoodPpu.Good gb.ppu)
    (room : gb.ppu.ppu.cc.toNat + 2 * (gb.counters.ticks - q.lag.synced).toNat < ROOM) :
    QuickStep.synced_all portS coreS chunk (QuickStep.both (absQA q) (absGS gb)) =
      QuickStep.both (absQA { q with lag := (sync chunk q.lag gb).1 }) (absGS (sync chunk q.lag gb).2) := by
  have sg : absGS (sync chunk q.lag gb).2 =
      QuickSync.sync_gb portS coreS chunk q.lag.synced.toNat (QuickStep.cart_of (absQA q) (absGS gb)) := by
    rw [absGS_absU, sync_absU_of chunk q.lag gb ok good room, ← sync_gb_map]
    congr 1
    have e : QuickStep.cart_of (absQA q) (absGS gb) =
        (match Nat.beq gb.counters.ticks.toNat q.lag.synced.toNat with
          | true => absGS gb
          | false => { absGS gb with
              cart := QuickBehind.cart_ticks
                (QuickBehind.cart_periods gb.tick_phase.toNat q.lag.synced.toNat q.lag.cart_at.toNat
                  gb.counters.ticks.toNat) (Cart.absCart gb.cart) }) := rfl
    rw [e, beq_toNat]
    cases h : gb.counters.ticks == q.lag.synced
    · have ne : gb.counters.ticks ≠ q.lag.synced := fun c => by rw [beq_iff_eq.mpr c] at h; exact Bool.noConfusion h
      rw [sync_cart_ne chunk q.lag gb ne, (cart_sync_abs gb q.lag).1]
      rfl
    · rw [sync_same chunk q.lag gb (beq_iff_eq.mp h)]
      rfl
  have sq := sync_quick_abs chunk q.lag gb
  have so := sync_owed_abs chunk q.lag gb
  have qe : QuickStep.synced_q portS coreS chunk (absQA q) (absGS gb) =
      absQA { q with lag := (sync chunk q.lag gb).1 } := by
    have e : QuickStep.synced_q portS coreS chunk (absQA q) (absGS gb) =
        { absQA q with
          synced := gb.counters.ticks.toNat,
          cart_at := (match Nat.beq gb.counters.ticks.toNat q.lag.synced.toNat with
            | true => q.lag.cart_at.toNat
            | false => gb.counters.ticks.toNat),
          apu_owed := (match Nat.beq gb.counters.ticks.toNat q.lag.synced.toNat with
            | true => q.lag.apu_owed.toNat
            | false => QuickStep.owing portS coreS chunk (absQA q) (absGS gb)) } := rfl
    rw [e]
    have ca : (match Nat.beq gb.counters.ticks.toNat q.lag.synced.toNat with
        | true => q.lag.cart_at.toNat
        | false => gb.counters.ticks.toNat) = (sync chunk q.lag gb).1.cart_at.toNat := by
      rw [sq.2]
      rfl
    have ow : (match Nat.beq gb.counters.ticks.toNat q.lag.synced.toNat with
        | true => q.lag.apu_owed.toNat
        | false => QuickStep.owing portS coreS chunk (absQA q) (absGS gb)) =
        (sync chunk q.lag gb).1.apu_owed.toNat := by
      rw [so]
      cases h : Nat.beq gb.counters.ticks.toNat q.lag.synced.toNat
      · show QuickSync.owed _ _ _ = QuickSync.owed _ _ _
        have ne : gb.counters.ticks ≠ q.lag.synced := fun c => by
          rw [beq_toNat, beq_iff_eq.mpr c] at h; exact Bool.noConfusion h
        have st : (QuickSync.dots_done portS coreS chunk (absQA q).synced
            (QuickStep.cart_of (absQA q) (absGS gb))).stop_mode = gb.stop_mode := by
          have a := congrArg GbCore.stop_mode sg
          have c : Nat.beq (QuickStep.cart_of (absQA q) (absGS gb)).counters.ticks q.lag.synced.toNat
              = false := by
            have c0 : (QuickStep.cart_of (absQA q) (absGS gb)).counters.ticks = gb.counters.ticks.toNat := by
              unfold QuickStep.cart_of
              dsimp only
              split <;> rfl
            rw [c0]; exact h
          have b := sync_gb_stop portS coreS chunk q.lag.synced.toNat _ c
          exact b.symm.trans (a.symm.trans (sync_stop chunk q.lag gb))
        rw [st]
        have bd : QuickSync.behind_dots (absQA q).synced (absGS gb) =
            hits gb.tick_phase.toNat (gb.counters.ticks - q.lag.synced).toNat 2 := by
          show QuickBehind.hits gb.tick_phase.toNat
            (QuickSync.behind_len gb.counters.ticks.toNat q.lag.synced.toNat) 2 = _
          rw [len_toNat, hits_two]
        rw [bd]
        rfl
      · rfl
    rw [ca, ow, ← sq.1]
    rfl
  show QuickStep.both (QuickStep.synced_q portS coreS chunk (absQA q) (absGS gb))
    (QuickSync.sync_gb portS coreS chunk q.lag.synced.toNat (QuickStep.cart_of (absQA q) (absGS gb))) = _
  rw [qe, ← sg]


/-! ### `catch_up` and `settle` -/

theorem next_link (q : Loop.Quick) (gb : U) :
    QuickStep.next_for (absQA q) (absGS gb) = (next_event gb q.lag).toNat :=
  next_event_for_abs gb q.lag gb.ie (absSerial gb.serial) rfl rfl

/-- **lib.rt `catch_up`**. -/
theorem catch_up_link (chunk : Bool) (q : Loop.Quick) (gb : U) (ok : SerialBound gb.serial)
    (good : Ratboy.Ppu.GoodPpu.Good gb.ppu)
    (room : gb.ppu.ppu.cc.toNat + 2 * (gb.counters.ticks - q.lag.synced).toNat < ROOM) :
    QuickStep.catch_up portS coreS chunk (absQA q) (absGS gb) =
      QuickStep.both (absQA (Loop.catch_up chunk q gb).1) (absGS (Loop.catch_up chunk q gb).2) := by
  have s := sync_link chunk { q with if_valid := false } gb ok good room
  have r : ∀ A G, QuickStep.requeued (QuickStep.both A G) =
      QuickStep.both { A with next_event := QuickStep.next_for A G } G := fun _ _ => rfl
  have e : QuickStep.catch_up portS coreS chunk (absQA q) (absGS gb) =
      QuickStep.requeued (QuickStep.synced_all portS coreS chunk
        (QuickStep.both (absQA { q with if_valid := false }) (absGS gb))) := rfl
  rw [e, s, r, next_link]
  rfl

theorem cart_link (q : Loop.Quick) (l : Lag) (gb : U) :
    QuickStep.cart_synced (QuickStep.both (absQA { q with lag := l }) (absGS gb)) =
      QuickStep.both (absQA { q with lag := (cart_sync l gb).1 }) (absGS (cart_sync l gb).2) := by
  obtain ⟨c, l'⟩ := cart_sync_abs gb l
  have only := cart_sync_only l gb
  have e : absGS (cart_sync l gb).2 = { absGS gb with cart := Cart.absCart (cart_sync l gb).2.cart } := by
    conv => lhs; rw [only]
    rfl
  rw [e, c, l']
  rfl

theorem apu_flush_only (q : Lag) (gb : U) :
    (apu_flush q gb).2 = { gb with apu := (apu_flush q gb).2.apu } := by
  unfold apu_flush
  dsimp only
  split <;> rfl

theorem flush_link (q : Loop.Quick) (l : Lag) (gb : U) :
    QuickStep.flushed (QuickStep.both (absQA { q with lag := l }) (absGS gb)) =
      QuickStep.both (absQA { q with lag := (apu_flush l gb).1 }) (absGS (apu_flush l gb).2) := by
  obtain ⟨a, o⟩ := apu_flush_abs l gb
  have only := apu_flush_only l gb
  have e : absGS (apu_flush l gb).2 =
      { absGS gb with apu := Ratboy.Apu.absApu (apu_flush l gb).2.apu } := by
    conv => lhs; rw [only]
    rfl
  have qe : absQA { q with lag := (apu_flush l gb).1 } = { absQA { q with lag := l } with apu_owed := 0 } := by
    unfold absQA
    rw [o]
    rfl
  rw [e, a, qe]
  rfl

theorem set_halted_link (gb : U) :
    absGS { gb with ppu := DmaPpu.set_halted gb.ppu (held gb) } =
      { absGS gb with ppu := portS.set_halted (absGS gb).ppu (GbClock.held_g (absGS gb)) } := by
  have h : held gb = GbClock.held_g (absGS gb) := held_link gb
  rw [← h]
  show ({ absGS gb with ppu := toPpu (DmaPpu.set_halted gb.ppu (held gb)) } : GbCore _ _) = _
  congr 1

/-- **lib.rt `settle`**. -/
theorem settle_link (chunk : Bool) (q : Loop.Quick) (gb : U) (ok : SerialBound gb.serial)
    (good : Ratboy.Ppu.GoodPpu.Good gb.ppu)
    (room : gb.ppu.ppu.cc.toNat + 2 * (gb.counters.ticks - q.lag.synced).toNat < ROOM) :
    QuickStep.settle portS coreS chunk (absQA q) (absGS gb) =
      QuickStep.both (absQA (Loop.settle chunk q gb).1) (absGS (Loop.settle chunk q gb).2) := by
  have e : QuickStep.settle portS coreS chunk (absQA q) (absGS gb) =
      QuickStep.told_held portS (QuickStep.flushed (QuickStep.cart_synced
        (QuickStep.synced_all portS coreS chunk (QuickStep.both (absQA q) (absGS gb))))) := rfl
  have t : ∀ A G, QuickStep.told_held portS (QuickStep.both A G) =
      QuickStep.both A { G with ppu := portS.set_halted G.ppu (GbClock.held_g G) } := fun _ _ => rfl
  rw [e, sync_link chunk q gb ok good room, cart_link, flush_link, t, ← set_halted_link]
  rfl


/-! ### The pieces of `behind_cycle` -/

section Pieces
open Ratboy.Machine.Link.Real (Inv Ready Laws g4 PA CA oA Resumes)
open RatboyModel.Spec.GbCycle (body_after body_runs m_cycle_hdma resume_step)

theorem remap_abs (q : Loop.Quick) (gb : U) :
    absQA (Loop.remap q gb) = QuickStep.remapped_all (absQA q) (absGS gb) := by
  obtain ⟨_, lo, hi, wh⟩ := LinkLib.remap_link q gb
  have len : (Cart.bytes gb.wram).length = gb.wram.size := Cart.bytes_length gb.wram
  show _ =
    { absQA q with
      boot := gb.boot_mapped, rom_lo := CartBoard.rom_offset (Cart.absCart gb.cart) 0,
      rom_hi := CartBoard.rom_offset (Cart.absCart gb.cart) 16384,
      wram_hi := GbConsole.wram_index 53248 gb.cgb_mode gb.svbk.toNat (Cart.bytes gb.wram).length }
  rw [len, ← lo, ← hi, ← wh]
  rfl

theorem resynced_abs (q : Loop.Quick) (gb : U) :
    absQA (Loop.resynced q gb) = QuickStep.resynced_q (absQA q) (absGS gb) := by
  let l0 : Lag := { synced := gb.counters.ticks, cart_at := gb.counters.ticks, apu_owed := 0 }
  have n := next_link { q with lag := l0 } gb
  show absQA (Loop.remap _ gb) = QuickStep.remapped_all _ (absGS gb)
  rw [remap_abs]
  congr 1
  show _ =
    { absQA q with
      if_valid := false, synced := gb.counters.ticks.toNat,
      cart_at := gb.counters.ticks.toNat, apu_owed := 0,
      next_event := QuickStep.next_for { absQA q with synced := gb.counters.ticks.toNat } (absGS gb) }
  have e : QuickStep.next_for { absQA q with synced := gb.counters.ticks.toNat } (absGS gb) =
      QuickStep.next_for (absQA { q with lag := l0 }) (absGS gb) := rfl
  rw [e, n]
  rfl

theorem tail_abs (gb : U) : absGS (m_cycle_tail gb) = GbClock.m_cycle_tail portS (absGS gb) :=
  set_halted_link gb

theorem wrote_abs (gb : U) :
    QuickStep.wrote_bank (absGS gb) =
      (match gb.cpu.next with
        | .write _ _ => gb.stall == 0
        | _ => false) := by
  have st : Nat.beq gb.stall.toNat 0 = (gb.stall == 0) := (LinkLib.beq32 gb.stall 0).symm
  show (QuickStep.writes (Ratboy.Cpu.absAccess gb.cpu.next) && Nat.beq gb.stall.toNat 0) = _
  rw [st]
  cases gb.cpu.next <;> rfl

theorem ticked_abs (gb : U) :
    QuickStep.ticked_m (absGS gb) =
      absGS { gb with counters := { gb.counters with ticks := gb.counters.ticks + Lib.m_ticks gb } } := by
  have m := LinkLib.m_ticks_link gb
  show
    { absGS gb with
      counters := { (absGS gb).counters with
        ticks := QuickLibStep.wrap64 (gb.counters.ticks.toNat + QuickLibStep.m_ticks gb.double_speed) } } = _
  rw [← m]
  show _ =
    { absGS gb with
      counters := { (absGS gb).counters with ticks := (gb.counters.ticks + Lib.m_ticks gb).toNat } }
  rw [UInt64.toNat_add]
  rfl

theorem body_real (zm : U) (out : Output) :
    body_after PA CA oA (absGA zm) = absGA (m_cycle_body zm out).1 := by
  have a : absG (m_cycle_body zm out).1 =
      body_after PA CA (apuOf Ratboy.Apu.Apu) (absG zm) := (body_link zm out).1
  show body_after PA CA oA (Ratboy.Machine.Link.Nat.mapC _root_.id Ratboy.Apu.absApu (absG zm)) =
    Ratboy.Machine.Link.Nat.mapC _root_.id Ratboy.Apu.absApu (absG (m_cycle_body zm out).1)
  rw [a]
  exact Ratboy.Machine.Link.Nat.GbCycle_body_after (f := _root_.id) (h := Ratboy.Apu.absApu) _

theorem runs_real (zm : U) (out : Output) :
    body_runs PA CA (absGA zm) = (m_cycle_body zm out).2.2 := by
  have a : (m_cycle_body zm out).2.2 = body_runs PA CA (absG zm) := (body_link zm out).2
  rw [a]
  exact Ratboy.Machine.Link.Nat.GbCycle_body_runs (f := _root_.id) (h := Ratboy.Apu.absApu) _

theorem hdma_real (gb : U) (sb : SerialBound gb.serial) :
    m_cycle_hdma PA CA oA (absGA gb) = absGA (Clock.m_cycle_hdma gb) := by
  have a : absG (Clock.m_cycle_hdma gb) = m_cycle_hdma PA CA (apuOf Ratboy.Apu.Apu) (absG gb) :=
    m_cycle_hdma_link gb sb
  show m_cycle_hdma PA CA oA (Ratboy.Machine.Link.Nat.mapC _root_.id Ratboy.Apu.absApu (absG gb)) =
    Ratboy.Machine.Link.Nat.mapC _root_.id Ratboy.Apu.absApu (absG (Clock.m_cycle_hdma gb))
  rw [a]
  exact Ratboy.Machine.Link.Nat.GbCycle_m_cycle_hdma (f := _root_.id) (h := Ratboy.Apu.absApu) _

/-- `Resumes` does not look at the sound unit. -/
theorem resumes_apu (c : Nat) (g : Ratboy.Machine.Link.Real.GM) (a : RatboyModel.Spec.ApuState.ApuCore)
    (r : Resumes c g) : Resumes c { g with apu := a } := by
  have e : resume_step PA CA { g with apu := a } =
      Ratboy.Machine.Link.Nat.mapC _root_.id (fun _ => a) (resume_step PA CA g) :=
    Ratboy.Machine.Link.Nat.GbCycle_resume_step (f := _root_.id) (h := fun _ => a) g
  intro c1 c2 c3
  rw [e] at c3 ⊢
  exact r c1 c2 c3

end Pieces


/-! ### `behind_cycle` -/

/-- lib.rt `behind_flush`. -/
def flushPart (chunk : Bool) (q : Loop.Quick) (gb : U) : Loop.Quick × U :=
  let q := { q with if_valid := false }
  let (lag, gb) := sync chunk q.lag gb
  let (lag, gb) := cart_sync lag gb
  let (lag, gb) := if Loop.touches_apu gb then apu_flush lag gb else (lag, gb)
  ({ q with lag := lag }, gb)

/-- The rest of lib.rt `behind_cycle`: the body, then `behind_finish` or `behind_serve`. -/
def bodyPart (chunk : Bool) (q : Loop.Quick) (gb : U) (out : Output) : Loop.Quick × U × Output :=
  let wrote := match gb.cpu.next with
    | .write _ _ => gb.stall == 0
    | _ => false
  let h := held gb
  let gb := { gb with ppu := DmaPpu.set_halted gb.ppu h }
  let (gb, out, ran) := m_cycle_body gb out
  if ran then
    let gb := { gb with counters := { gb.counters with ticks := gb.counters.ticks + Lib.m_ticks gb } }
    let (lag, gb) := if held gb != h then sync chunk q.lag gb else (q.lag, gb)
    let q := { q with lag := lag }
    let gb := m_cycle_tail gb
    let q := { q with next_event := next_event gb q.lag }
    (if wrote then Loop.remap q gb else q, gb, out)
  else
    let (lag, gb) := apu_flush q.lag gb
    let q := { q with lag := lag }
    let gb := m_cycle_tail (m_cycle_hdma gb)
    (Loop.resynced q gb, gb, out)

/-- The console the body of `behind_cycle` runs from, after `behind_flush`. -/
def pre_of (gb : U) : U := { gb with ppu := DmaPpu.set_halted gb.ppu (held gb) }

def pre (chunk : Bool) (q : Loop.Quick) (gb : U) : U := pre_of (flushPart chunk q gb).2

theorem touches_abs (gb : U) : QuickStep.touches (absGS gb) = Loop.touches_apu gb :=
  (LinkLib.touches_apu_link gb).symm

/-- **lib.rt `behind_flush`**. -/
theorem flush_part_link (chunk : Bool) (q : Loop.Quick) (gb : U) (ok : SerialBound gb.serial)
    (good : Ratboy.Ppu.GoodPpu.Good gb.ppu)
    (room : gb.ppu.ppu.cc.toNat + 2 * (gb.counters.ticks - q.lag.synced).toNat < ROOM) :
    QuickStep.flushed_if (QuickStep.touches (QuickStep.caught portS coreS chunk (absQA q) (absGS gb)).gb)
        (QuickStep.caught portS coreS chunk (absQA q) (absGS gb)) =
      QuickStep.both (absQA (flushPart chunk q gb).1) (absGS (flushPart chunk q gb).2) := by
  have hc : QuickStep.caught portS coreS chunk (absQA q) (absGS gb) =
      QuickStep.cart_synced (QuickStep.synced_all portS coreS chunk
        (QuickStep.both (absQA { q with if_valid := false }) (absGS gb))) := rfl
  rw [hc, sync_link chunk { q with if_valid := false } gb ok good room, cart_link]
  unfold flushPart
  dsimp only
  generalize sync chunk q.lag gb = s1
  obtain ⟨l1, g1⟩ := s1
  dsimp only
  generalize cart_sync l1 g1 = s2
  obtain ⟨l2, g2⟩ := s2
  dsimp only
  have t : (QuickStep.both (absQA { q with if_valid := false, lag := l2 }) (absGS g2)).gb = absGS g2 := rfl
  rw [t, touches_abs]
  cases Loop.touches_apu g2
  · rfl
  · show QuickStep.flushed _ = _
    rw [if_pos rfl]
    exact flush_link { q with if_valid := false } l2 g2


theorem flush_synced (chunk : Bool) (q : Loop.Quick) (gb : U) :
    (flushPart chunk q gb).1.lag.synced = (flushPart chunk q gb).2.counters.ticks := by
  obtain ⟨t1, s1⟩ := Final.sync_ticks chunk q.lag gb
  unfold flushPart
  dsimp only
  generalize sync chunk q.lag gb = r1 at t1 s1
  obtain ⟨l1, g1⟩ := r1
  dsimp only at t1 s1 ⊢
  have t2 := Final.ticks_cart_sync l1 g1
  have s2 : (cart_sync l1 g1).1.synced = l1.synced := by rw [(cart_sync_abs g1 l1).2]
  generalize cart_sync l1 g1 = r2 at t2 s2
  obtain ⟨l2, g2⟩ := r2
  dsimp only at t2 s2 ⊢
  cases Loop.touches_apu g2
  · show l2.synced = g2.counters.ticks
    rw [s2, s1, t2, t1]
  · show (apu_flush l2 g2).1.synced = (apu_flush l2 g2).2.counters.ticks
    rw [apu_flush_only]
    show l2.synced = g2.counters.ticks
    rw [s2, s1, t2, t1]

section Body
open Ratboy.Machine.Link.Real (Inv Ready Laws g4 PA CA oA Resumes At at_body body_runs_eq
  at_m_cycle_hdma body_after_ds)
open RatboyModel.Spec.GbCycle (body_after body_runs rendered)

attribute [local irreducible] sync cart_sync apu_flush m_cycle_body m_cycle_hdma m_cycle_tail next_event held
  Loop.remap Loop.resynced Loop.touches_apu

/-- **lib.rt `behind_cycle`** splits into `behind_flush` and the rest. -/
theorem behind_split (chunk : Bool) (q : Loop.Quick) (gb : U) (out : Output) :
    Loop.behind_cycle chunk q gb out =
      (match flushPart chunk q gb with | (q', g') => bodyPart chunk q' g' out) := by
  obtain ⟨⟨l1, g1⟩, hs⟩ : ∃ p, sync chunk q.lag gb = p := ⟨_, rfl⟩
  obtain ⟨⟨l2, g2⟩, hc⟩ : ∃ p, cart_sync l1 g1 = p := ⟨_, rfl⟩
  have e1 : flushPart chunk q gb = if Loop.touches_apu g2 then
      ({ q with if_valid := false, lag := (apu_flush l2 g2).1 }, (apu_flush l2 g2).2)
      else ({ q with if_valid := false, lag := l2 }, g2) := by
    unfold flushPart
    simp only [hs, hc]
    cases Loop.touches_apu g2 <;> rfl
  have e2 : Loop.behind_cycle chunk q gb out =
      (match (if Loop.touches_apu g2 then
      ({ q with if_valid := false, lag := (apu_flush l2 g2).1 }, (apu_flush l2 g2).2)
      else ({ q with if_valid := false, lag := l2 }, g2)) with | (q', g') => bodyPart chunk q' g' out) := by
    unfold Loop.behind_cycle
    simp only [hs, hc]
    cases Loop.touches_apu g2 <;> rfl
  rw [e1, e2]

theorem rendered_true (g : U) (r : g.ppu.ppu.render = true) :
    rendered portS coreS (absGS g) true = absGS g := by
  show (match ((g.ppu.ppu.render && true) || (!g.ppu.ppu.render && !true)) with
    | true => absGS g | false => _) = _
  rw [r]
  rfl

theorem same_held_eq (a b : Bool) : QuickStep.same_held a b = !(a != b) := by
  cases a <;> cases b <;> rfl

theorem add_sub_self (a b : UInt64) : (a + b - a).toNat = b.toNat := by
  rw [UInt64.toNat_sub, UInt64.toNat_add]
  have := a.toNat_lt
  have := b.toNat_lt
  omega

theorem m_ticks_le (g : U) : (Lib.m_ticks g).toNat ≤ 8 := by
  unfold Lib.m_ticks
  split <;> decide

/-- lib.rt `behind_finish` from the tail on: `m_cycle_tail`, then `requeue`. -/
theorem finish_link (q : Loop.Quick) (g : U) (w : Bool) :
    QuickStep.finished portS w (QuickStep.both (absQA q) (absGS g)) =
      QuickStep.both
        (absQA (if w then Loop.remap { q with next_event := next_event (m_cycle_tail g) q.lag } (m_cycle_tail g)
          else { q with next_event := next_event (m_cycle_tail g) q.lag }))
        (absGS (m_cycle_tail g)) := by
  have t := tail_abs g
  have n := next_link q (m_cycle_tail g)
  show QuickStep.both (QuickStep.banked w { absQA q with
      next_event := QuickStep.next_for (absQA q) (GbClock.m_cycle_tail portS (absGS g)) }
    (GbClock.m_cycle_tail portS (absGS g))) (GbClock.m_cycle_tail portS (absGS g)) = _
  rw [← t, n]
  cases w
  · rfl
  · show QuickStep.both (QuickStep.remapped_all (absQA { q with next_event := next_event (m_cycle_tail g) q.lag })
      (absGS (m_cycle_tail g))) _ = _
    rw [← remap_abs]
    rfl

/-- lib.rt `behind_serve`, given the HDMA M-cycle's link. -/
theorem serve_link (q : Loop.Quick) (g : U)
    (hd : GbCycle.m_cycle_hdma portS coreS oA (absGS (apu_flush q.lag g).2) =
      absGS (Clock.m_cycle_hdma (apu_flush q.lag g).2)) :
    QuickStep.served portS coreS oA (QuickStep.both (absQA q) (absGS g)) =
      QuickStep.both
        (absQA (Loop.resynced { q with lag := (apu_flush q.lag g).1 }
          (m_cycle_tail (Clock.m_cycle_hdma (apu_flush q.lag g).2))))
        (absGS (m_cycle_tail (Clock.m_cycle_hdma (apu_flush q.lag g).2))) := by
  have f : QuickStep.flushed (QuickStep.both (absQA q) (absGS g)) =
      QuickStep.both (absQA { q with lag := (apu_flush q.lag g).1 }) (absGS (apu_flush q.lag g).2) :=
    flush_link q q.lag g
  have e : QuickStep.served portS coreS oA (QuickStep.both (absQA q) (absGS g)) =
      QuickStep.both
        (QuickStep.resynced_q (QuickStep.flushed (QuickStep.both (absQA q) (absGS g))).q
          (GbClock.m_cycle_tail portS (GbCycle.m_cycle_hdma portS coreS oA
            (QuickStep.flushed (QuickStep.both (absQA q) (absGS g))).gb)))
        (GbClock.m_cycle_tail portS (GbCycle.m_cycle_hdma portS coreS oA
            (QuickStep.flushed (QuickStep.both (absQA q) (absGS g))).gb)) := rfl
  rw [e, f]
  show QuickStep.both (QuickStep.resynced_q (absQA { q with lag := (apu_flush q.lag g).1 })
      (GbClock.m_cycle_tail portS (GbCycle.m_cycle_hdma portS coreS oA (absGS (apu_flush q.lag g).2))))
    (GbClock.m_cycle_tail portS (GbCycle.m_cycle_hdma portS coreS oA (absGS (apu_flush q.lag g).2))) = _
  rw [hd, ← tail_abs, ← resynced_abs]

set_option maxHeartbeats 1000000 in
/-- The rest of **lib.rt `behind_cycle`** (`behind_finish`, `behind_serve`), from a console
caught up but for the sound unit, its display unit rendering. -/
theorem bodied_link (q : Loop.Quick) (gb : U) (out : Output) (c : Nat)
    (h : @Inv g4 c (pre_of gb).ppu) (hi : c + 24 < ROOM) (rd : Ready (pre_of gb))
    (hsy : q.lag.synced = gb.counters.ticks) :
    QuickStep.bodied portS coreS oA true (QuickStep.both (absQA q) (absGS gb)) =
      QuickStep.both (absQA (bodyPart true q gb out).1) (absGS (bodyPart true q gb out).2.1) := by
  letI : Ratboy.Machine.Link.Real.Grade := g4
  have L : Laws := Ratboy.Machine.Link.Real.laws
  have cc : (pre_of gb).ppu.ppu.cc.toNat = c := h.2.2.2
  obtain ⟨⟨g5, o5, ran⟩, hb⟩ : ∃ p, m_cycle_body (pre_of gb) out = p := ⟨_, rfl⟩
  -- the body, on the specification's states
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
    rendered_true _ h.2.2.1
  have hl : GbClock.held_g (absGS gb) = held gb := (held_link gb).symm
  have spec : QuickStep.bodied portS coreS oA true (QuickStep.both (absQA q) (absGS gb)) =
      QuickStep.after_body portS coreS oA true (held gb)
        (match gb.cpu.next with
          | .write _ _ => gb.stall == 0
          | _ => false) ran (QuickStep.both (absQA q) (absGS g5)) := by
    show QuickStep.after_body portS coreS oA true (GbClock.held_g (absGS gb)) (QuickStep.wrote_bank (absGS gb))
      (body_runs portS coreS (rendered portS coreS
        (QuickStep.told_held portS (QuickStep.both (absQA q) (absGS gb))).gb true))
      (QuickStep.both (absQA q) (body_after portS coreS oA (rendered portS coreS
        (QuickStep.told_held portS (QuickStep.both (absQA q) (absGS gb))).gb true))) = _
    rw [told, rnd, body, runs, hl, wrote_abs]
  rw [spec]
  have model : bodyPart true q gb out = (if ran then
      (let g6 := { g5 with counters := { g5.counters with ticks := g5.counters.ticks + Lib.m_ticks g5 } }
       let r := if held g6 != held gb then sync true q.lag g6 else (q.lag, g6)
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
  rw [model]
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
    have k := at_m_cycle_hdma (γ := g4) L (by decide) c' _ inv' (by omega) two res
    have hd : GbCycle.m_cycle_hdma portS coreS oA (absGS (apu_flush q.lag g5).2) =
        absGS (Clock.m_cycle_hdma (apu_flush q.lag g5).2) := by
      have k1 := k.1
      rw [hdma_real _ sb] at k1
      exact k1
    show QuickStep.served portS coreS oA (QuickStep.both (absQA q) (absGS g5)) = _
    rw [serve_link q g5 hd]
    rfl
  · -- the body ran: `behind_finish`
    dsimp only [↓reduceIte]
    show QuickStep.finished portS _ (QuickStep.caught_up portS coreS true (held gb)
      (QuickStep.both (absQA q) (QuickStep.ticked_m (absGS g5)))) = _
    rw [ticked_abs]
    generalize hg6 : ({ g5 with counters := { g5.counters with
      ticks := g5.counters.ticks + Lib.m_ticks g5 } } : U) = g6
    have hl6 : GbClock.held_g (absGS g6) = held g6 := (held_link g6).symm
    have cu : QuickStep.caught_up portS coreS true (held gb) (QuickStep.both (absQA q) (absGS g6)) =
        (match QuickStep.same_held (GbClock.held_g (absGS g6)) (held gb) with
          | true => QuickStep.both (absQA q) (absGS g6)
          | false => QuickStep.synced_all portS coreS true (QuickStep.both (absQA q) (absGS g6))) := rfl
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
      show QuickStep.finished portS _ (QuickStep.synced_all portS coreS true
        (QuickStep.both (absQA q) (absGS g6))) = _
      rw [sync_link true q g6 sb good room, finish_link]
      rfl

set_option maxHeartbeats 1000000 in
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
  have e : QuickStep.behind_cycle portS coreS oA true (absQA q) (absGS gb) =
      QuickStep.bodied portS coreS oA true
        (QuickStep.flushed_if (QuickStep.touches (QuickStep.caught portS coreS true (absQA q) (absGS gb)).gb)
          (QuickStep.caught portS coreS true (absQA q) (absGS gb))) := rfl
  rw [e, flush_part_link true q gb ok good room, behind_split]
  have hs := flush_synced true q gb
  unfold pre at h rd
  generalize flushPart true q gb = fp at h rd hs ⊢
  obtain ⟨q3, g3⟩ := fp
  exact bodied_link q3 g3 out c h hi rd hs

end Body

end Ratboy.Quick.LinkStep
