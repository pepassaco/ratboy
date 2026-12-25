/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.BehindLink
import RatboyModel.Quick.TimerLink
import RatboyModel.Machine.MachineLinkClock
import RatboyModel.Machine.LinkPpuReal
import RatboyModel.Spec.QuickSync
import RatboyModel.Apu.LinkRun
import RatboyModel.Apu.Invariant
import RatboyModel.Ppu.QuickAssembly
import RatboyModel.Quick.BehindEq
import RatboyModel.Ppu.GoodBulk
import RatboyModel.Ppu.GoodLink
/-! The model of `behind.rt` `after_dot`, `ppu_dots` and `sync` is the specification the Rattle
code is proved equal to (`crates/quick/specs/QuickSync.antt`).

The display unit's dot is related to the specification's only on good states
(`Machine/LinkPpuReal.lean`), so `ppu_dots` and `sync` take it as a hypothesis at the states the
loop runs a dot from (`Dots`).
`sync_absU_of` gets that from the display unit's invariant `GoodPpu.Good`. -/

namespace Ratboy.Quick.Behind

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Ppu Ratboy.Machine.Link
open Ratboy.Machine.Link.Real (toPpu portS coreS)
open RatboyModel.Spec
open RatboyModel.Spec.GbMachine (GbCore)

variable {A : Type} [QuickApu A] [Ratboy.Machine.MachineApu A]

/-- The console as `specs.machineabs.gb` sees it. -/
def absU (gb : Gb Ppu.Unit A) : GbCore PpuState.PpuState A :=
  { absG gb with ppu := toPpu gb.ppu }

theorem take_irqs_ppu (gb : Gb Ppu.Unit A) :
    (take_ppu_irqs gb).ppu = (DmaPpu.irq_lines gb.ppu).1 := by
  unfold take_ppu_irqs
  dsimp only
  cases (DmaPpu.irq_lines gb.ppu).2 &&& 0x03 != 0
  all_goals simp only [Bool.false_eq_true, if_false, if_true]
  all_goals repeat' (first | rfl | split)

theorem take_irqs_absU (gb : Gb Ppu.Unit A) :
    absU (take_ppu_irqs gb) = GbClock.take_ppu_irqs portS (absU gb) := by
  have k := congrArg (fun x => { x with ppu := toPpu (take_ppu_irqs gb).ppu })
    (take_ppu_irqs_link gb)
  refine k.trans ?_
  rw [show (take_ppu_irqs gb).ppu = (DmaPpu.irq_lines gb.ppu).1 from take_irqs_ppu gb]
  rfl

/-- A frame boundary touches the picture only, of the display unit, and not the cartridge. -/
theorem paint_blank_keeps (gb : Gb Ppu.Unit A) :
    toPpu (paint_blank gb).ppu = toPpu gb.ppu ∧ (paint_blank gb).cart = gb.cart := by
  unfold paint_blank
  dsimp only
  cases (decide (gb.stall > 0) || (gb.cpu.phase == .stopped && decide (gb.switch_pause > 0)) ||
    gb.blank_lcd) <;> exact ⟨rfl, rfl⟩

theorem blit_keeps (gb : Gb Ppu.Unit A) :
    toPpu (blit gb).ppu = toPpu gb.ppu ∧ (blit gb).cart = gb.cart := by
  unfold blit
  dsimp only
  cases (DmaPpu.lcd_on gb.ppu || gb.blank_lcd)
  · exact ⟨rfl, rfl⟩
  · exact paint_blank_keeps gb

theorem count_frame_keeps (gb : Gb Ppu.Unit A) :
    toPpu (count_frame gb).ppu = toPpu gb.ppu ∧ (count_frame gb).cart = gb.cart := by
  have k := blit_keeps gb
  unfold count_frame
  dsimp only
  cases DmaPpu.lcd_on (blit gb).ppu <;> exact k

theorem count_frame_ppu (gb : Gb Ppu.Unit A) : toPpu (count_frame gb).ppu = toPpu gb.ppu :=
  (count_frame_keeps gb).1

theorem count_frame_absU (gb : Gb Ppu.Unit A) :
    absU (count_frame gb) = GbClock.count_frame portS (absU gb) := by
  have k := congrArg (fun x => { x with ppu := toPpu gb.ppu }) (count_frame_link gb)
  have e : absU (count_frame gb) = { absG (count_frame gb) with ppu := toPpu gb.ppu } :=
    congrArg (fun p => { absG (count_frame gb) with ppu := p }) (count_frame_ppu gb)
  refine e.trans (k.trans ?_)
  have l : ∀ u : Ppu.Unit, portS.lcd_on (toPpu u) = DmaPpu.lcd_on u := fun u =>
    (PortLink.lcd_on_abs u.ppu).symm
  have l' : ∀ u : Ppu.Unit, (portOf Ppu.Unit).lcd_on u = DmaPpu.lcd_on u := fun _ => rfl
  have lp : ∀ (u : Ppu.Unit) (c : UInt16), DmaPpu.lcd_on (DmaPpu.paint u c) = DmaPpu.lcd_on u :=
    fun _ _ => rfl
  have lq : ∀ (u : Ppu.Unit) (c : Nat), (portOf Ppu.Unit).lcd_on ((portOf Ppu.Unit).paint u c) =
      DmaPpu.lcd_on u := fun _ _ => rfl
  have ps : ∀ (p : PpuState.PpuState) (c : Nat), portS.paint p c = p := fun _ _ => rfl
  have lr : ∀ (u : Ppu.Unit) (c : Nat), DmaPpu.lcd_on ((portOf Ppu.Unit).paint u c) =
      DmaPpu.lcd_on u := fun _ _ => rfl
  have bh : GbClock.blit_held (absU gb) = GbClock.blit_held (absG gb) := rfl
  have pp : (absU gb).ppu = toPpu gb.ppu := rfl
  have gp : (absG gb).ppu = gb.ppu := rfl
  have bl : (absU gb).blank_lcd = gb.blank_lcd := rfl
  have bl' : (absG gb).blank_lcd = gb.blank_lcd := rfl
  cases h1 : DmaPpu.lcd_on gb.ppu <;> cases h2 : gb.blank_lcd <;>
    cases h3 : GbClock.blit_held (absG gb)
  all_goals simp only [GbClock.count_frame, GbClock.count_vblank, GbClock.frame_counted,
    GbClock.vblank_counted, GbClock.blit, GbClock.paint_blank, pp, gp, bl, bl', bh, h1, h2, h3, l, l', lq, lr, ps,
    cond_true, cond_false, Bool.or_false, Bool.or_true, Bool.false_or, Bool.true_or, Bool.not_true,
    Bool.not_false]
  all_goals rfl

theorem after_dot_absU (gb : Gb Ppu.Unit A) :
    absU (after_dot gb) = QuickSync.after_dot portS (absU gb) := by
  unfold after_dot QuickSync.after_dot GbClock.frame_dot
  dsimp only
  rw [← take_irqs_absU]
  generalize take_ppu_irqs gb = g
  show absU (if DmaPpu.vblank_started g.ppu then count_frame g else g) = _
  have v : portS.vblank_started (absU g).ppu = DmaPpu.vblank_started g.ppu := rfl
  rw [v]
  cases DmaPpu.vblank_started g.ppu
  · rfl
  · exact count_frame_absU g

/-- One dot of the display unit is the specification's, at `u`. -/
def DotOk (u : Ppu.Unit) : Prop := toPpu (DmaPpu.dot u) = coreS.dot (toPpu u)

/-- The dots of `ppu_dots` are the specification's. -/
def Dots (chunk : Bool) : Nat → Nat → Gb Ppu.Unit A → Prop
  | 0, _, _ => True
  | fuel + 1, left, gb =>
    if left = 0 then True
    else
      let k := min (dots_to_event gb) left
      let k := if chunk && QuickPpu.lcdc gb.ppu &&& 0x80 != 0 && decide (k > CHUNK) then CHUNK else k
      let w := QuickPpu.skip gb.ppu (UInt64.ofNat (ds_step gb * (k - 1)))
      DotOk w ∧ Dots chunk fuel (left - k) (ppu_dot { gb with ppu := w })

theorem skip_abs (gb : Gb Ppu.Unit A) (k : Nat) :
    toPpu (QuickPpu.skip gb.ppu (UInt64.ofNat (ds_step gb * (k - 1)))) =
      { toPpu gb.ppu with core := QuickSync.skipped (toPpu gb.ppu).core (k - 1) } := by
  have st : QuickBehind.dot_step (toPpu gb.ppu).core = ds_step gb := by
    show (match gb.ppu.ppu.ds with | true => 2 | false => 1) = if gb.ppu.ppu.ds then 2 else 1
    cases gb.ppu.ppu.ds <;> rfl
  have off : QuickBehind.lcd_off (toPpu gb.ppu).core = (gb.ppu.ppu.lcdc &&& 0x80 == 0) :=
    lcd_off_abs gb.ppu
  have add : ∀ (x : UInt64) (m : Nat), (x + UInt64.ofNat m).toNat =
      (x.toNat + m % 18446744073709551616) % 18446744073709551616 := by
    intro x m
    rw [UInt64.toNat_add, UInt64.toNat_ofNat']
  unfold QuickSync.skipped
  dsimp only
  rw [st, off]
  show toPpu (gb.ppu.map _) = _
  have u : ∀ (s o : UInt64), PortLink.absCore
        { gb.ppu.ppu.toCore with cc := gb.ppu.ppu.cc + s, off_cycles := o } =
      { PortLink.absCore gb.ppu.ppu.toCore with
        cc := (gb.ppu.ppu.cc + s).toNat, off_cycles := o.toNat } := fun _ _ => rfl
  cases h : gb.ppu.ppu.lcdc &&& 0x80 == 0
  all_goals simp only [Ppu.Unit.map, toPpu, h, Bool.false_eq_true, if_false, if_true]
  all_goals rw [u]
  all_goals simp only [add]
  all_goals rfl

theorem chunk_abs (want : Bool) (gb : Gb Ppu.Unit A) (left : Nat) :
    QuickSync.chunk want (absU gb) left =
      (let k := min (dots_to_event gb) left
       if want && QuickPpu.lcdc gb.ppu &&& 0x80 != 0 && decide (k > CHUNK) then CHUNK else k) := by
  have d := dots_to_event_abs gb
  have off : QuickBehind.lcd_off (absU gb).ppu.core = (gb.ppu.ppu.lcdc &&& 0x80 == 0) :=
    lcd_off_abs gb.ppu
  have m : (match Nat.blt left (dots_to_event gb) with | true => left | false => dots_to_event gb) =
      min (dots_to_event gb) left := by
    cases h : Nat.blt left (dots_to_event gb)
    · have : ¬ left < dots_to_event gb := by
        intro c; have t := Nat.blt_eq.mpr c; rw [h] at t; exact Bool.false_ne_true t
      show dots_to_event gb = _
      omega
    · have : left < dots_to_event gb := Nat.blt_eq.mp h
      show left = _
      omega
  have first : QuickSync.chunk want (absU gb) left =
      QuickSync.capped want (absU gb).ppu.core (min (dots_to_event gb) left) := by
    unfold QuickSync.chunk
    dsimp only
    rw [show QuickBehind.dots_to_event (absU gb).ppu.core (absU gb).ppu_irq_hold
      (absU gb).ppu_irq_due = dots_to_event gb from d]
    congr 1
  rw [first]
  unfold QuickSync.capped
  dsimp only
  rw [off]
  have b : Nat.blt 24 (min (dots_to_event gb) left) =
      decide (min (dots_to_event gb) left > CHUNK) := by
    rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_eq]; exact Iff.rfl
  have l : (QuickPpu.lcdc gb.ppu &&& 0x80 != 0) = !(gb.ppu.ppu.lcdc &&& 0x80 == 0) := rfl
  rw [b, l]
  cases (want && !(gb.ppu.ppu.lcdc &&& 0x80 == 0) && decide (min (dots_to_event gb) left > CHUNK)) <;> rfl

theorem ppu_dots_absU (want : Bool) (fuel : Nat) :
    ∀ (left : Nat) (gb : Gb Ppu.Unit A), Dots want fuel left gb →
      absU (ppu_dots_loop want fuel left gb) =
        QuickSync.ppu_dots fuel portS coreS want left (absU gb) := by
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro left gb h
    unfold ppu_dots_loop QuickSync.ppu_dots
    unfold Dots at h
    by_cases z : left = 0
    · subst z; rfl
    · have b : Nat.beq left 0 = false := by
        cases h0 : Nat.beq left 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h0) z
      rw [if_neg z, b]
      rw [if_neg z] at h
      dsimp only at h ⊢
      rw [chunk_abs]
      dsimp only
      generalize hk : (if (want && QuickPpu.lcdc gb.ppu &&& 0x80 != 0 &&
          decide (min (dots_to_event gb) left > CHUNK)) = true then CHUNK
          else min (dots_to_event gb) left) = k at h ⊢
      rw [ih _ _ h.2]
      congr 1
      unfold QuickSync.stepped ppu_dot
      rw [after_dot_absU]
      congr 1
      have d := h.1
      unfold DotOk at d
      have e : ∀ w : Ppu.Unit, DmaPpu.dot w = Ppu.Unit.dot w := fun _ => rfl
      have m : ∀ w : Ppu.Unit, toPpu (DmaPpu.dot w) = coreS.dot (toPpu w) →
          absU { gb with ppu := DmaPpu.dot w } = { absU gb with ppu := coreS.dot (toPpu w) } :=
        fun w h => congrArg (fun x => { absU gb with ppu := x }) h
      refine (m _ d).trans ?_
      rw [skip_abs]
      rfl

theorem serial_sync_absU (nt : Nat) (gb : Gb Ppu.Unit A) (ok : SerialBound gb.serial) :
    absU (serial nt gb) = QuickSync.serial_sync nt (absU gb) := by
  have k := serial_abs nt gb ok
  have f : ∀ (n : Nat) (g : Gb Ppu.Unit A),
      serial n g = { g with serial := (serial n g).serial, iflag := (serial n g).iflag } := by
    intro n
    induction n with
    | zero => intro g; rfl
    | succ n ih =>
      intro g
      unfold serial
      cases g.serial.active
      · rfl
      · simp only [Bool.not_true, Bool.false_eq_true, if_false]
        exact ih _
  have k := serial_abs nt gb ok
  have spec : QuickSync.serial_sync nt (absU gb) =
      { absU gb with
        serial := (QuickBehind.serial_run nt (absSerial gb.serial) gb.iflag.toNat).serial
        iflag := (QuickBehind.serial_run nt (absSerial gb.serial) gb.iflag.toNat).iflag } := rfl
  rw [spec, k]
  exact (congrArg absU (f nt gb)).trans rfl

theorem counters_sync_absU (nt : Nat) (gb : Gb Ppu.Unit A) (ok : SerialBound gb.serial) :
    absU (counters_sync nt gb) = QuickSync.counters_sync nt (absU gb) := by
  have spec : QuickSync.counters_sync nt (absU gb) =
      (match gb.stop_mode with
        | true => absU gb
        | false => QuickSync.serial_sync nt (QuickSync.timer_sync nt (absU gb))) := rfl
  rw [spec]
  unfold counters_sync
  cases h : gb.stop_mode
  · simp only [Bool.not_false, if_true]
    rw [serial_sync_absU nt _ (by exact ok)]
    congr 1
    have t := Quick.Timer.spec_run gb.timer nt
    rw [← Quick.Timer.run_eq_ticks] at t
    have spec2 : QuickSync.timer_sync nt (absU gb) =
        { absU gb with
          timer := (QuickTimer.run (Timer.absTimer gb.timer) nt).timer
          iflag := match (QuickTimer.run (Timer.absTimer gb.timer) nt).irq with
            | true => Nat.lor gb.iflag.toNat 4
            | false => gb.iflag.toNat } := rfl
    rw [spec2, t]
    dsimp only
    cases (Quick.Timer.run gb.timer nt).2
    · simp only [Bool.false_eq_true, if_false]
      rw [← h]
      rfl
    · have e : (gb.iflag ||| 0x04).toNat = Nat.lor gb.iflag.toNat 4 := by
        rw [UInt8.toNat_or]; rfl
      simp only [if_true]
      rw [← e, ← h]
      rfl
  · rfl

theorem take_irqs_cart (gb : Gb Ppu.Unit A) : (take_ppu_irqs gb).cart = gb.cart :=
  congrArg (fun x => x) (show (take_ppu_irqs gb).cart = gb.cart by
    unfold take_ppu_irqs
    dsimp only
    cases (DmaPpu.irq_lines gb.ppu).2 &&& 0x03 != 0
    all_goals simp only [Bool.false_eq_true, if_false, if_true]
    all_goals repeat' (first | rfl | split))

theorem count_frame_cart (gb : Gb Ppu.Unit A) : (count_frame gb).cart = gb.cart :=
  (count_frame_keeps gb).2

theorem after_dot_cart (gb : Gb Ppu.Unit A) : (after_dot gb).cart = gb.cart := by
  unfold after_dot
  dsimp only
  cases DmaPpu.vblank_started (take_ppu_irqs gb).ppu
  · exact take_irqs_cart gb
  · exact (count_frame_cart _).trans (take_irqs_cart gb)

theorem ppu_dots_cart (want : Bool) (fuel : Nat) :
    ∀ (left : Nat) (gb : Gb Ppu.Unit A), (ppu_dots_loop want fuel left gb).cart = gb.cart := by
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro left gb
    unfold ppu_dots_loop
    by_cases z : left = 0
    · rw [if_pos z]
    · rw [if_neg z]
      dsimp only
      rw [ih]
      exact after_dot_cart _

theorem counters_sync_cart (nt : Nat) (gb : Gb Ppu.Unit A) : (counters_sync nt gb).cart = gb.cart := by
  have f : ∀ (n : Nat) (g : Gb Ppu.Unit A), (serial n g).cart = g.cart := by
    intro n
    induction n with
    | zero => intro g; rfl
    | succ n ih =>
      intro g
      unfold serial
      cases g.serial.active
      · rfl
      · simp only [Bool.not_true, Bool.false_eq_true, if_false]
        exact ih _
  unfold counters_sync
  cases gb.stop_mode
  · simp only [Bool.not_false, if_true]
    exact f _ _
  · rfl

theorem cart_sync_only (q : Lag) (gb : Gb Ppu.Unit A) :
    (cart_sync q gb).2 = { gb with cart := (cart_sync q gb).2.cart } := by
  unfold cart_sync
  dsimp only
  cases gb.counters.ticks == q.cart_at <;> rfl

/-- **`behind::sync`**: the console afterwards, over the one with the cartridge caught up. -/
theorem sync_absU (chunk : Bool) (q : Lag) (gb : Gb Ppu.Unit A) (ok : SerialBound gb.serial)
    (dots : gb.counters.ticks ≠ q.synced →
      let c := cart_sync q gb
      let len := (gb.counters.ticks - q.synced).toNat
      let g := counters_sync (len / ticks_per_t c.2) c.2
      Dots chunk (hits c.2.tick_phase.toNat len 2) (hits c.2.tick_phase.toNat len 2) g) :
    absU (sync chunk q gb).2 =
      QuickSync.sync_gb portS coreS chunk q.synced.toNat
        { absU gb with cart := Cart.absCart (sync chunk q gb).2.cart } := by
  have synced : Nat.beq gb.counters.ticks.toNat q.synced.toNat = (gb.counters.ticks == q.synced) := by
    rw [Bool.eq_iff_iff, Nat.beq_eq, beq_iff_eq, UInt64.toNat_inj]
  have spec : ∀ g : GbCore PpuState.PpuState A,
      QuickSync.sync_gb portS coreS chunk q.synced.toNat g =
        (match Nat.beq g.counters.ticks q.synced.toNat with
          | true => g
          | false => QuickSync.phased g.tick_phase
              (QuickSync.behind_len g.counters.ticks q.synced.toNat)
              (QuickSync.dots_done portS coreS chunk q.synced.toNat g)) := fun _ => rfl
  rw [spec]
  have ticks : ∀ c : RatboyModel.Spec.CartState.CartCore,
      ({ absU gb with cart := c } : GbCore PpuState.PpuState A).counters.ticks =
        gb.counters.ticks.toNat := fun _ => rfl
  rw [ticks, synced]
  unfold sync
  dsimp only
  cases h : gb.counters.ticks == q.synced
  · simp only [Bool.false_eq_true, if_false]
    have ne : gb.counters.ticks ≠ q.synced := by
      intro c; rw [beq_iff_eq.mpr c] at h; exact Bool.noConfusion h
    have d := dots ne
    dsimp only at d
    have len : QuickSync.behind_len gb.counters.ticks.toNat q.synced.toNat =
        (gb.counters.ticks - q.synced).toNat := by
      show (gb.counters.ticks.toNat + 18446744073709551616 - q.synced.toNat) % 18446744073709551616 = _
      have := q.synced.toNat_lt
      have := gb.counters.ticks.toNat_lt
      rw [UInt64.toNat_sub]; omega
    have only := cart_sync_only q gb
    generalize hc : cart_sync q gb = c at d only ⊢
    have ok2 : SerialBound c.2.serial := by rw [only]; exact ok
    have tp : c.2.tick_phase = gb.tick_phase := by rw [only]
    have cart : ∀ n m k, (ppu_dots_loop chunk n m (counters_sync k c.2)).cart = c.2.cart :=
      fun n m k => (ppu_dots_cart chunk n m _).trans (counters_sync_cart k c.2)
    show absU { ppu_dots chunk _ (counters_sync _ c.2) with tick_phase := _ } = _
    unfold ppu_dots
    have g' : ({ absU gb with cart := Cart.absCart (ppu_dots_loop chunk
          (hits c.2.tick_phase.toNat (gb.counters.ticks - q.synced).toNat 2)
          (hits c.2.tick_phase.toNat (gb.counters.ticks - q.synced).toNat 2)
          (counters_sync ((gb.counters.ticks - q.synced).toNat / ticks_per_t c.2) c.2)).cart } :
        GbCore PpuState.PpuState A) = absU c.2 := by
      rw [cart]
      exact (congrArg absU only).symm
    rw [g']
    have bl : QuickSync.behind_len (absU c.2).counters.ticks q.synced.toNat =
        (gb.counters.ticks - q.synced).toNat := by
      rw [show (absU c.2).counters.ticks = gb.counters.ticks.toNat by rw [only]; rfl]
      exact len
    have bd : QuickSync.before_dots q.synced.toNat (absU c.2) =
        QuickSync.counters_sync ((gb.counters.ticks - q.synced).toNat / ticks_per_t c.2) (absU c.2) := by
      unfold QuickSync.before_dots
      dsimp only
      rw [bl]
      have e : (match (absU c.2).double_speed with | true => 1 | false => 2) = ticks_per_t c.2 := by
        show (match c.2.double_speed with | true => 1 | false => 2) = if c.2.double_speed then 1 else 2
        cases c.2.double_speed <;> rfl
      rw [← e]
      rfl
    have bdots : QuickSync.behind_dots q.synced.toNat (absU c.2) =
        hits c.2.tick_phase.toNat (gb.counters.ticks - q.synced).toNat 2 := by
      unfold QuickSync.behind_dots
      dsimp only
      rw [bl]
      exact hits_two _ _
    have done : QuickSync.dots_done portS coreS chunk q.synced.toNat (absU c.2) =
        absU (ppu_dots_loop chunk
          (hits c.2.tick_phase.toNat (gb.counters.ticks - q.synced).toNat 2)
          (hits c.2.tick_phase.toNat (gb.counters.ticks - q.synced).toNat 2)
          (counters_sync ((gb.counters.ticks - q.synced).toNat / ticks_per_t c.2) c.2)) := by
      unfold QuickSync.dots_done
      dsimp only
      rw [bdots, bd, ← counters_sync_absU _ c.2 ok2, ← ppu_dots_absU chunk _ _ _ d]
    rw [done]
    have byte : ∀ x : Nat, (UInt8.ofNat x).toNat = (x % 18446744073709551616) % 256 := by
      intro x
      rw [UInt8.toNat_ofNat']
      show x % 256 = _
      omega
    unfold QuickSync.phased
    dsimp only
    rw [len, show (absU gb).tick_phase = c.2.tick_phase.toNat by rw [tp]; rfl]
    exact congrArg (fun t => { absU (ppu_dots_loop chunk
        (hits c.2.tick_phase.toNat (gb.counters.ticks - q.synced).toNat 2)
        (hits c.2.tick_phase.toNat (gb.counters.ticks - q.synced).toNat 2)
        (counters_sync ((gb.counters.ticks - q.synced).toNat / ticks_per_t c.2) c.2)) with
      tick_phase := t }) (byte _)
  · rfl

/-- **`behind::sync`**: `Quick` afterwards. -/
theorem sync_quick_abs (chunk : Bool) (q : Lag) (gb : Gb Ppu.Unit A) :
    (sync chunk q gb).1.synced.toNat = gb.counters.ticks.toNat ∧
    (sync chunk q gb).1.cart_at.toNat =
      (match Nat.beq gb.counters.ticks.toNat q.synced.toNat with
        | true => q.cart_at.toNat
        | false => gb.counters.ticks.toNat) := by
  have synced : Nat.beq gb.counters.ticks.toNat q.synced.toNat = (gb.counters.ticks == q.synced) := by
    rw [Bool.eq_iff_iff, Nat.beq_eq, beq_iff_eq, UInt64.toNat_inj]
  rw [synced]
  unfold sync
  dsimp only
  cases h : gb.counters.ticks == q.synced
  · simp only [Bool.false_eq_true, if_false, true_and]
    unfold cart_sync
    dsimp only
    cases k : gb.counters.ticks == q.cart_at
    · rfl
    · have e : gb.counters.ticks = q.cart_at := beq_iff_eq.mp k
      exact (congrArg UInt64.toNat e).symm
  · exact ⟨(congrArg UInt64.toNat (beq_iff_eq.mp h)).symm, rfl⟩

/-- The sound unit's owed dots, `stop` STOP mode (which neither the counters nor the dots
change, so it is the console's). -/
theorem sync_owed_abs (chunk : Bool) (q : Lag) (gb : Gb Ppu.Unit A) :
    (sync chunk q gb).1.apu_owed.toNat =
      (match Nat.beq gb.counters.ticks.toNat q.synced.toNat with
        | true => q.apu_owed.toNat
        | false => QuickSync.owed gb.stop_mode q.apu_owed.toNat
            (hits gb.tick_phase.toNat (gb.counters.ticks - q.synced).toNat 2)) := by
  have synced : Nat.beq gb.counters.ticks.toNat q.synced.toNat = (gb.counters.ticks == q.synced) := by
    rw [Bool.eq_iff_iff, Nat.beq_eq, beq_iff_eq, UInt64.toNat_inj]
  rw [synced]
  have only := cart_sync_only q gb
  have owed : (cart_sync q gb).1.apu_owed = q.apu_owed := by
    unfold cart_sync
    dsimp only
    cases gb.counters.ticks == q.cart_at <;> rfl
  have stop : (cart_sync q gb).2.stop_mode = gb.stop_mode := by rw [only]
  have phase : (cart_sync q gb).2.tick_phase = gb.tick_phase := by rw [only]
  unfold sync
  dsimp only
  cases h : gb.counters.ticks == q.synced
  · simp only [Bool.false_eq_true, if_false]
    rw [owed, stop, phase]
    unfold QuickSync.owed
    cases gb.stop_mode
    · simp only [Bool.false_eq_true, if_false]
      rw [UInt64.toNat_add, UInt64.toNat_ofNat']
      exact Nat.add_mod_mod _ _ _
    · rfl
  · rfl

/-- **`behind::apu_flush`**, on the sound unit of the console. -/
theorem apu_flush_abs (q : Lag) (gb : Gb Ppu.Unit Ratboy.Apu.Apu) :
    Ratboy.Apu.absApu (apu_flush q gb).2.apu =
      (match Nat.blt 0 q.apu_owed.toNat with
        | true => RatboyModel.Spec.ApuRun.apu_run q.apu_owed.toNat (Ratboy.Apu.absApu gb.apu)
        | false => Ratboy.Apu.absApu gb.apu) ∧
    (apu_flush q gb).1.apu_owed = 0 := by
  refine ⟨?_, rfl⟩
  have b : Nat.blt 0 q.apu_owed.toNat = decide (q.apu_owed > 0) := by
    rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_eq]
    exact (UInt64.lt_iff_toNat_lt (a := 0) (b := q.apu_owed)).symm
  rw [b]
  unfold apu_flush
  dsimp only
  by_cases h : q.apu_owed > 0
  · rw [if_pos h, decide_eq_true h]
    exact Ratboy.Apu.apu_run_eq gb.apu q.apu_owed.toNat q.apu_owed.toNat_lt
  · rw [if_neg h, decide_eq_false h]

/-! ## `Dots` from the display unit's invariant -/

/-- A skip moves the clocks only, so the dot from the skipped state is the specification's. -/
theorem dot_skip_ok (u : Ppu.Unit) (s : UInt64) (g : GoodPpu.Good u) (room : u.ppu.cc.toNat < ROOM) :
    DotOk (QuickPpu.skip u s) := by
  have ok := GoodPpu.good_lcdOk u g room
  have ok' : LinkLcdOk.LcdOk (QuickPpu.skip u s).ppu.toCore :=
    ⟨ok.bnd.congr rfl rfl rfl rfl rfl rfl rfl, ok.ly, ok.lt⟩
  show toPpu (DmaPpu.dot _) = _
  generalize QuickPpu.skip u s = w at ok' ⊢
  have e : (DmaPpu.dot w).ppu = (Ratboy.Ppu.Ppu.dot w.ppu Real.noVideo).1 :=
    FifoVideo.ppu_dot_fifo w.video Real.noVideo w.ppu
  obtain ⟨a, b, _, d⟩ := LinkLcdOk.dot_ok w.ppu Real.noVideo ok'
  rw [← e] at a b d
  have av : Ratboy.Ppu.PortLink.absVideo Real.noVideo = Real.blank := rfl
  rw [av] at b
  show ({ core := Ratboy.Ppu.PortLink.absCore (DmaPpu.dot w).ppu.toCore,
          render := (DmaPpu.dot w).ppu.render,
          fifo := Ratboy.Ppu.PortLink.absFifo (DmaPpu.dot w).ppu.fifo } : PpuState.PpuState) = _
  rw [a, b, d]
  rfl

/-- The loop of `ppu_dots` on a good console with room on the display clock runs only dots that
are the specification's. -/
theorem dots_of_good (chunk : Bool) :
    ∀ (fuel left : Nat) (gb : Gb Ppu.Unit A), GoodPpu.Good gb.ppu →
      gb.ppu.ppu.cc.toNat + 2 * left < ROOM → Dots chunk fuel left gb := by
  intro fuel
  induction fuel with
  | zero => intros; trivial
  | succ fuel ih =>
    intro left gb g room
    unfold Dots
    by_cases h0 : left = 0
    · rw [if_pos h0]; trivial
    rw [if_neg h0]
    dsimp only
    have hpos := dots_to_event_pos gb
    generalize hk : (if (chunk && QuickPpu.lcdc gb.ppu &&& 0x80 != 0 &&
        decide (min (dots_to_event gb) left > CHUNK)) = true then CHUNK
        else min (dots_to_event gb) left) = k
    have k1 : 1 ≤ k ∧ k ≤ left ∧ k ≤ dots_to_event gb := by
      subst hk
      cases c : (chunk && QuickPpu.lcdc gb.ppu &&& 0x80 != 0 &&
        decide (min (dots_to_event gb) left > CHUNK))
      · rw [if_neg Bool.false_ne_true]
        refine ⟨?_, ?_, ?_⟩ <;> omega
      · rw [if_pos rfl]
        have d : min (dots_to_event gb) left > CHUNK :=
          of_decide_eq_true (Bool.and_eq_true_iff.mp c).2
        have : 1 ≤ CHUNK := by decide
        refine ⟨?_, ?_, ?_⟩ <;> omega
    refine ⟨dot_skip_ok _ _ g (by omega), ?_⟩
    have e : ppu_dot { gb with ppu := QuickPpu.skip gb.ppu (UInt64.ofNat (ds_step gb * (k - 1))) } =
        iter ppu_dot k gb := by
      have q := (GoodBulk.bulk' (A := A)).quiet gb (k - 1) g
        (show (DmaPpu.cc gb.ppu).toNat + 2 * (k - 1 + 1) < ROOM by
          show gb.ppu.ppu.cc.toNat + _ < _; omega) (by omega)
      rw [show k - 1 + 1 = k by omega] at q
      exact q.symm
    rw [e]
    have i := good_iter (GoodBulk.bulk' (A := A)) k gb g
      (show gb.ppu.ppu.cc.toNat + 2 * k < ROOM by omega)
    have c : (iter ppu_dot k gb).ppu.ppu.cc.toNat ≤ gb.ppu.ppu.cc.toNat + 2 * k := i.2
    exact ih _ _ i.1 (by omega)

theorem hits_two_le (p len : Nat) : hits p len 2 ≤ len := by
  unfold hits
  dsimp only
  split <;> omega

/-- **`behind::sync`**, on a console whose serial port is bounded and whose display unit is `Good`
with room on its clock for the ticks owed. -/
theorem sync_absU_of (chunk : Bool) (q : Lag) (gb : Gb Ppu.Unit A) (ok : SerialBound gb.serial)
    (good : GoodPpu.Good gb.ppu)
    (room : gb.ppu.ppu.cc.toNat + 2 * (gb.counters.ticks - q.synced).toNat < ROOM) :
    absU (sync chunk q gb).2 =
      QuickSync.sync_gb portS coreS chunk q.synced.toNat
        { absU gb with cart := Cart.absCart (sync chunk q gb).2.cart } := by
  refine sync_absU chunk q gb ok (fun _ => ?_)
  dsimp only
  have only := cart_sync_only q gb
  generalize cart_sync q gb = c at only ⊢
  have p : ∀ n, (counters_sync n c.2).ppu = gb.ppu := by
    intro n
    have f : ∀ (n : Nat) (g : Gb Ppu.Unit A), (serial n g).ppu = g.ppu := by
      intro n
      induction n with
      | zero => intro g; rfl
      | succ n ih =>
        intro g
        unfold serial
        split
        · rfl
        · exact ih _
    have h : (counters_sync n c.2).ppu = c.2.ppu := by
      unfold counters_sync
      split
      · exact f _ _
      · rfl
    rw [h, only]
  have le := hits_two_le c.2.tick_phase.toNat (gb.counters.ticks - q.synced).toNat
  refine dots_of_good chunk _ _ _ (by rw [p]; exact good) ?_
  rw [p]
  omega

/-- `behind::sync` keeps the serial port's bound. -/
theorem sync_serial_bound (chunk : Bool) (q : Lag) (gb : Gb Ppu.Unit A) (ok : SerialBound gb.serial) :
    SerialBound (sync chunk q gb).2.serial := by
  have f : ∀ (n : Nat) (g : Gb Ppu.Unit A), SerialBound g.serial → SerialBound (serial n g).serial := by
    intro n
    induction n with
    | zero => intro g h; exact h
    | succ n ih =>
      intro g h
      unfold serial
      split
      · exact h
      · exact ih _ (serial_bound_tick _ h)
  have cs : ∀ (n : Nat) (g : Gb Ppu.Unit A), SerialBound g.serial →
      SerialBound (counters_sync n g).serial := by
    intro n g h
    unfold counters_sync
    split
    · exact f _ _ h
    · exact h
  have dots : ∀ (fuel left : Nat) (g : Gb Ppu.Unit A),
      (ppu_dots_loop chunk fuel left g).serial = g.serial := by
    intro fuel
    induction fuel with
    | zero => intros; rfl
    | succ fuel ih =>
      intro left g
      unfold ppu_dots_loop
      split
      · rfl
      · dsimp only
        rw [ih]
        exact (ppu_dot_keeps _).serial
  have only := cart_sync_only q gb
  unfold sync
  dsimp only
  split
  · exact ok
  · show SerialBound (ppu_dots_loop chunk _ _ (counters_sync _ _)).serial
    rw [dots]
    exact cs _ _ (by rw [only]; exact ok)

end Ratboy.Quick.Behind
