/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.BehindSyncLink
import RatboyModel.Machine.LinkVideo
/-! # The picture of `behind.rt`

The model keeps the picture in the display unit (`Ppu.Unit.video`); the code keeps it in
`Output::video`, and `crates/quick/specs/QuickSync.antt` states it with `*_picture` functions beside
the state functions. Here the model's picture after `after_dot`, `ppu_dots` and `sync` is the
specification's (`picS`, `Machine/LinkVideo.lean`), for a console that wants the picture
(`want_video`; the model always draws). The lazy drawing of `ppu_dots` (a skip of the clock, then one
dot that catches the pixels up) needs nothing beyond the per-dot links: the specification states the
same skip-then-dot, and `Ppu/FifoSplit.lean` proves that this equals the dots one at a time. -/

namespace Ratboy.Quick.Behind

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Ppu Ratboy.Machine.Link
open Ratboy.Machine.Link.Real (toPpu portS coreS)
open Ratboy.Machine.Link.Video (picS paint_video)
open Ratboy.Ppu.PortLink (absVideo)
open RatboyModel.Spec
open RatboyModel.Spec.GbMachine (GbCore)

variable {A : Type} [QuickApu A] [Ratboy.Machine.MachineApu A]

/-- The console's picture as the specification's record. -/
def vid (gb : Gb Ppu.Unit A) : PpuVideo.PpuVideo := absVideo gb.ppu.video

theorem take_irqs_video (gb : Gb Ppu.Unit A) : vid (take_ppu_irqs gb) = vid gb := by
  unfold vid
  rw [take_irqs_ppu]
  rfl

set_option linter.unusedSectionVars false in -- the linter walks the proof term for over a minute
/-- A frame boundary draws `blit_picture` (the model always draws: `want_video` is `true`). -/
theorem count_frame_pic (gb : Gb Ppu.Unit A) :
    vid (count_frame gb) = GbClock.blit_picture portS picS (absU gb) true (vid gb) := by
  have k := congrArg (fun x => absVideo x.ppu.video) (count_frame_link gb)
  refine k.trans ?_
  show absVideo (GbClock.count_frame (portOf Ppu.Unit) (absG gb)).ppu.video = _
  have l : portS.lcd_on (toPpu gb.ppu) = DmaPpu.lcd_on gb.ppu := (PortLink.lcd_on_abs gb.ppu.ppu).symm
  have l' : (portOf Ppu.Unit).lcd_on gb.ppu = DmaPpu.lcd_on gb.ppu := rfl
  have lq : ∀ (u : Ppu.Unit) (c : Nat), (portOf Ppu.Unit).lcd_on ((portOf Ppu.Unit).paint u c) =
      DmaPpu.lcd_on u := fun _ _ => rfl
  have bh : GbClock.blit_held (absU gb) = GbClock.blit_held (absG gb) := rfl
  have bc : GbClock.blank_colour (absU gb) = GbClock.blank_colour (absG gb) := rfl
  have pp : (absU gb).ppu = toPpu gb.ppu := rfl
  have gp : (absG gb).ppu = gb.ppu := rfl
  have bl : (absU gb).blank_lcd = gb.blank_lcd := rfl
  have bl' : (absG gb).blank_lcd = gb.blank_lcd := rfl
  have pv : ∀ (c : Nat), absVideo ((portOf Ppu.Unit).paint gb.ppu c).video = picS.fill (vid gb) c :=
    fun c => paint_video gb.ppu c
  cases h1 : DmaPpu.lcd_on gb.ppu <;> cases h2 : gb.blank_lcd <;> cases h3 : GbClock.blit_held (absG gb)
  all_goals simp only [GbClock.count_frame, GbClock.count_vblank, GbClock.frame_counted,
    GbClock.vblank_counted, GbClock.blit, GbClock.paint_blank, GbClock.blit_picture, pp, gp, bl, bl',
    bh, bc, h1, h2, h3, l, l', lq, cond_true, cond_false, Bool.or_false, Bool.or_true, Bool.false_or,
    Bool.true_or, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and]
  all_goals first
    | exact (rfl : absVideo gb.ppu.video = vid gb)
    | exact pv _
    | (split <;> first | exact (rfl : absVideo gb.ppu.video = vid gb) | exact pv _)

/-- **`after_dot`'s picture** is `after_dot_picture`. -/
theorem after_dot_pic (gb : Gb Ppu.Unit A) :
    vid (after_dot gb) = QuickSync.after_dot_picture portS picS (absU gb) true (vid gb) := by
  unfold after_dot QuickSync.after_dot_picture GbClock.frame_dot_picture
  dsimp only
  rw [← take_irqs_absU, ← take_irqs_video gb]
  generalize take_ppu_irqs gb = g
  have v : portS.vblank_started (absU g).ppu = DmaPpu.vblank_started g.ppu := rfl
  rw [v]
  cases DmaPpu.vblank_started g.ppu
  · rfl
  · exact count_frame_pic g

/-- One dot's picture is the specification's, at `u`. -/
def DotPic (u : Ppu.Unit) : Prop := absVideo (DmaPpu.dot u).video = picS.dot (toPpu u) (absVideo u.video)

/-- The dots of `ppu_dots` are the specification's, picture included. -/
def DotsP (chunk : Bool) : Nat → Nat → Gb Ppu.Unit A → Prop
  | 0, _, _ => True
  | fuel + 1, left, gb =>
    if left = 0 then True
    else
      let k := min (dots_to_event gb) left
      let k := if chunk && QuickPpu.lcdc gb.ppu &&& 0x80 != 0 && decide (k > CHUNK) then CHUNK else k
      let w := QuickPpu.skip gb.ppu (UInt64.ofNat (ds_step gb * (k - 1)))
      DotOk w ∧ DotPic w ∧ DotsP chunk fuel (left - k) (ppu_dot { gb with ppu := w })

/-- One step of `DotsP`, by `rfl`: the equation lemma `unfold` would generate takes minutes. -/
theorem dotsP_succ (chunk : Bool) (fuel left : Nat) (gb : Gb Ppu.Unit A) :
    DotsP chunk (fuel + 1) left gb = (if left = 0 then True
      else
        let k := min (dots_to_event gb) left
        let k := if chunk && QuickPpu.lcdc gb.ppu &&& 0x80 != 0 && decide (k > CHUNK) then CHUNK else k
        let w := QuickPpu.skip gb.ppu (UInt64.ofNat (ds_step gb * (k - 1)))
        DotOk w ∧ DotPic w ∧ DotsP chunk fuel (left - k) (ppu_dot { gb with ppu := w })) := rfl

theorem skip_video (u : Ppu.Unit) (s : UInt64) : (QuickPpu.skip u s).video = u.video := by
  show (u.map _).video = _
  unfold Ppu.Unit.map
  rfl

/-- One step of `ppu_dots`, the state: a skip and a dot. -/
theorem stepped_absU (gb : Gb Ppu.Unit A) (k : Nat)
    (d : DotOk (QuickPpu.skip gb.ppu (UInt64.ofNat (ds_step gb * (k - 1))))) :
    absU (ppu_dot { gb with ppu := QuickPpu.skip gb.ppu (UInt64.ofNat (ds_step gb * (k - 1))) }) =
      QuickSync.stepped portS coreS k (absU gb) := by
  unfold QuickSync.stepped ppu_dot
  rw [after_dot_absU]
  congr 1
  unfold DotOk at d
  have m : ∀ w : Ppu.Unit, toPpu (DmaPpu.dot w) = coreS.dot (toPpu w) →
      absU { gb with ppu := DmaPpu.dot w } = { absU gb with ppu := coreS.dot (toPpu w) } :=
    fun w h => congrArg (fun x => { absU gb with ppu := x }) h
  refine (m _ d).trans ?_
  rw [skip_abs]
  rfl

/-- One step of `ppu_dots`, the picture. -/
theorem stepped_pic (gb : Gb Ppu.Unit A) (k : Nat)
    (d : DotOk (QuickPpu.skip gb.ppu (UInt64.ofNat (ds_step gb * (k - 1)))))
    (p : DotPic (QuickPpu.skip gb.ppu (UInt64.ofNat (ds_step gb * (k - 1))))) :
    vid (ppu_dot { gb with ppu := QuickPpu.skip gb.ppu (UInt64.ofNat (ds_step gb * (k - 1))) }) =
      QuickSync.stepped_picture portS coreS picS k (absU gb) true (vid gb) := by
  unfold ppu_dot QuickSync.stepped_picture
  rw [after_dot_pic]
  unfold DotOk at d
  unfold DotPic at p
  have m : absU { gb with ppu := DmaPpu.dot (QuickPpu.skip gb.ppu (UInt64.ofNat (ds_step gb * (k - 1)))) } =
      { absU gb with ppu := coreS.dot (toPpu (QuickPpu.skip gb.ppu (UInt64.ofNat (ds_step gb * (k - 1))))) } :=
    congrArg (fun x => { absU gb with ppu := x }) d
  have vv : vid { gb with ppu := DmaPpu.dot (QuickPpu.skip gb.ppu (UInt64.ofNat (ds_step gb * (k - 1)))) } =
      picS.dot (toPpu (QuickPpu.skip gb.ppu (UInt64.ofNat (ds_step gb * (k - 1))))) (vid gb) := by
    unfold vid
    rw [p, skip_video]
  rw [m, vv, skip_abs]
  rfl

/-- **The picture of `ppu_dots`** (drawing): the specification's skip-then-dot steps. -/
theorem ppu_dots_pic (fuel : Nat) :
    ∀ (left : Nat) (gb : Gb Ppu.Unit A), DotsP true fuel left gb →
      vid (ppu_dots_loop true fuel left gb) =
        QuickSync.ppu_dots_picture fuel portS coreS picS true left (absU gb) (vid gb) := by
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro left gb h
    unfold ppu_dots_loop QuickSync.ppu_dots_picture
    rw [dotsP_succ] at h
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
      generalize hk : (if (true && QuickPpu.lcdc gb.ppu &&& 0x80 != 0 &&
          decide (min (dots_to_event gb) left > CHUNK)) = true then CHUNK
          else min (dots_to_event gb) left) = k at h ⊢
      obtain ⟨d, p, r⟩ := h
      rw [ih _ _ r, stepped_absU gb k d, stepped_pic gb k d p]

/-- A skip moves the clocks only, so the dot from the skipped state draws the specification's
picture. -/
theorem dot_skip_pic (u : Ppu.Unit) (s : UInt64) (g : GoodPpu.Good u) (room : u.ppu.cc.toNat < ROOM) :
    DotPic (QuickPpu.skip u s) := by
  have ok := GoodPpu.good_lcdOk u g room
  have ok' : LinkLcdOk.LcdOk (QuickPpu.skip u s).ppu.toCore :=
    ⟨ok.bnd.congr rfl rfl rfl rfl rfl rfl rfl, ok.ly, ok.lt⟩
  generalize QuickPpu.skip u s = w at ok' ⊢
  obtain ⟨_, _, c, _⟩ := LinkLcdOk.dot_ok w.ppu w.video ok'
  exact c

/-- The loop of `ppu_dots` on a good console with room on the display clock runs only dots that
are the specification's, picture included. -/
theorem dotsP_of_good :
    ∀ (fuel left : Nat) (gb : Gb Ppu.Unit A), GoodPpu.Good gb.ppu →
      gb.ppu.ppu.cc.toNat + 2 * left < ROOM → DotsP true fuel left gb := by
  intro fuel
  induction fuel with
  | zero => intros; trivial
  | succ fuel ih =>
    intro left gb g room
    rw [dotsP_succ]
    by_cases h0 : left = 0
    · rw [if_pos h0]; trivial
    rw [if_neg h0]
    dsimp only
    have hpos := dots_to_event_pos gb
    generalize hk : (if (true && QuickPpu.lcdc gb.ppu &&& 0x80 != 0 &&
        decide (min (dots_to_event gb) left > CHUNK)) = true then CHUNK
        else min (dots_to_event gb) left) = k
    have k1 : 1 ≤ k ∧ k ≤ left ∧ k ≤ dots_to_event gb := by
      subst hk
      cases c : (true && QuickPpu.lcdc gb.ppu &&& 0x80 != 0 &&
        decide (min (dots_to_event gb) left > CHUNK))
      · rw [if_neg Bool.false_ne_true]
        refine ⟨?_, ?_, ?_⟩ <;> omega
      · rw [if_pos rfl]
        have d : min (dots_to_event gb) left > CHUNK :=
          of_decide_eq_true (Bool.and_eq_true_iff.mp c).2
        have : 1 ≤ CHUNK := by decide
        refine ⟨?_, ?_, ?_⟩ <;> omega
    refine ⟨dot_skip_ok _ _ g (by omega), dot_skip_pic _ _ g (by omega), ?_⟩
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

theorem counters_sync_video (n : Nat) (g : Gb Ppu.Unit A) : vid (counters_sync n g) = vid g := by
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
  unfold vid counters_sync
  split
  · rw [f]
  · rfl

/-- **`behind::sync`'s picture** is `sync_gb_picture`, given the dots' links. -/
theorem sync_pic (q : Lag) (gb : Gb Ppu.Unit A) (ok : SerialBound gb.serial)
    (dots : gb.counters.ticks ≠ q.synced →
      let c := cart_sync q gb
      let len := (gb.counters.ticks - q.synced).toNat
      let g := counters_sync (len / ticks_per_t c.2) c.2
      DotsP true (hits c.2.tick_phase.toNat len 2) (hits c.2.tick_phase.toNat len 2) g) :
    vid (sync true q gb).2 =
      QuickSync.sync_gb_picture portS coreS picS true q.synced.toNat
        { absU gb with cart := Cart.absCart (sync true q gb).2.cart } (vid gb) := by
  have synced : Nat.beq gb.counters.ticks.toNat q.synced.toNat = (gb.counters.ticks == q.synced) := by
    rw [Bool.eq_iff_iff, Nat.beq_eq, beq_iff_eq, UInt64.toNat_inj]
  have spec : ∀ (g : GbCore PpuState.PpuState A) (v : PpuVideo.PpuVideo),
      QuickSync.sync_gb_picture portS coreS picS true q.synced.toNat g v =
        (match Nat.beq g.counters.ticks q.synced.toNat with
          | true => v
          | false => QuickSync.dots_done_picture portS coreS picS true q.synced.toNat g v) := fun _ _ => rfl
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
    have vg : vid gb = vid (cart_sync q gb).2 := by rw [only]; rfl
    rw [vg]
    generalize hc : cart_sync q gb = c at d only ⊢
    have ok2 : SerialBound c.2.serial := by rw [only]; exact ok
    have cart : ∀ n m k, (ppu_dots_loop true n m (counters_sync k c.2)).cart = c.2.cart :=
      fun n m k => (ppu_dots_cart true n m _).trans (counters_sync_cart k c.2)
    show vid (ppu_dots true _ (counters_sync _ c.2)) = _
    unfold ppu_dots
    have g' : ({ absU gb with cart := Cart.absCart (ppu_dots_loop true
          (hits c.2.tick_phase.toNat (gb.counters.ticks - q.synced).toNat 2)
          (hits c.2.tick_phase.toNat (gb.counters.ticks - q.synced).toNat 2)
          (counters_sync ((gb.counters.ticks - q.synced).toNat / ticks_per_t c.2) c.2)).cart } :
        GbCore PpuState.PpuState A) = absU c.2 := by
      rw [cart]
      exact (congrArg absU only).symm
    have g'' : ({ absU gb with cart := Cart.absCart ({ ppu_dots_loop true
          (hits c.2.tick_phase.toNat (gb.counters.ticks - q.synced).toNat 2)
          (hits c.2.tick_phase.toNat (gb.counters.ticks - q.synced).toNat 2)
          (counters_sync ((gb.counters.ticks - q.synced).toNat / ticks_per_t c.2) c.2) with
            tick_phase := UInt8.ofNat (c.2.tick_phase.toNat + (gb.counters.ticks - q.synced).toNat) }).cart } :
        GbCore PpuState.PpuState A) = absU c.2 := g'
    rw [g'']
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
    unfold QuickSync.dots_done_picture
    dsimp only
    rw [bdots, bd, ← counters_sync_absU _ c.2 ok2, ppu_dots_pic _ _ _ d, counters_sync_video]
  · rfl

/-- **`behind::sync`'s picture on a good console** with room on the display clock. -/
theorem sync_pic_of (q : Lag) (gb : Gb Ppu.Unit A) (ok : SerialBound gb.serial)
    (good : GoodPpu.Good gb.ppu)
    (room : gb.ppu.ppu.cc.toNat + 2 * (gb.counters.ticks - q.synced).toNat < ROOM) :
    vid (sync true q gb).2 =
      QuickSync.sync_gb_picture portS coreS picS true q.synced.toNat
        { absU gb with cart := Cart.absCart (sync true q gb).2.cart } (vid gb) := by
  refine sync_pic q gb ok (fun _ => ?_)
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
  refine dotsP_of_good _ _ _ (by rw [p]; exact good) ?_
  rw [p]
  omega

end Ratboy.Quick.Behind
