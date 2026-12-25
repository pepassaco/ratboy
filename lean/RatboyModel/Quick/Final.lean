/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.Loop
import RatboyModel.Quick.Assembly
import RatboyModel.Quick.Sim
/-! # quick::run = slow_run

`quick::run` (`Loop.lean`) as a lagging engine of `Sim.lean` over the reference `Gb::cycle`, and
the final theorem: whenever the engine's step facts hold (`Sim.Sound`), `quick::run` returns
exactly what `slow_run` returns. The step facts are proved case by case in `Assembly.lean`; what
remains open is listed in docs/lean.md "quick = cycle".

Here: the engine; `real` is kept by the catch-ups (`flushed_sync`, `catch_up_real`); the final
theorem from `Sound`. -/

namespace Ratboy.Quick.Final

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Quick.Behind Ratboy.Quick.Lib Ratboy.Quick.Loop

variable {P A : Type} [LibPpu P] [QuickApu A]

/-- `x == x` on `UInt64`, without the classical `LawfulBEq` proof behind `beq_self_eq_true`. -/
theorem beq_rfl64 (x : UInt64) : (x == x) = true := beq_iff_eq.mpr rfl

/-! ## The catch-up keeps the tick count, so catching up twice is catching up once -/

theorem ticks_take (g : Gb P A) : (take_ppu_irqs g).counters.ticks = g.counters.ticks := by
  unfold take_ppu_irqs; dsimp only; repeat' split
  all_goals rfl

theorem ticks_count_frame (g : Gb P A) : (count_frame g).counters.ticks = g.counters.ticks := by
  unfold count_frame blit paint_blank; dsimp only; repeat' split
  all_goals rfl

theorem ticks_ppu_dot (g : Gb P A) : (ppu_dot g).counters.ticks = g.counters.ticks := by
  unfold ppu_dot after_dot; dsimp only
  split
  · rw [ticks_count_frame, ticks_take]
  · rw [ticks_take]

theorem ticks_ppu_dots_loop (chunk : Bool) (fuel left : Nat) (g : Gb P A) :
    (ppu_dots_loop chunk fuel left g).counters.ticks = g.counters.ticks := by
  induction fuel generalizing left g with
  | zero => rfl
  | succ fuel ih =>
    unfold ppu_dots_loop
    split
    · rfl
    · rw [ih, ticks_ppu_dot]

theorem ticks_serial (n : Nat) (g : Gb P A) : (serial n g).counters.ticks = g.counters.ticks := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    unfold serial
    split
    · rfl
    · rw [ih]

theorem ticks_counters_sync (n : Nat) (g : Gb P A) :
    (counters_sync n g).counters.ticks = g.counters.ticks := by
  unfold counters_sync; split
  · rw [ticks_serial]
  · rfl

theorem ticks_cart_sync (q : Lag) (g : Gb P A) : (cart_sync q g).2.counters.ticks = g.counters.ticks := by
  unfold cart_sync; dsimp only; split <;> rfl

theorem sync_ticks (chunk : Bool) (q : Lag) (g : Gb P A) :
    (sync chunk q g).2.counters.ticks = g.counters.ticks ∧ (sync chunk q g).1.synced = g.counters.ticks := by
  unfold sync
  dsimp only
  split
  · rename_i h; exact ⟨rfl, (beq_iff_eq.mp h).symm⟩
  · refine ⟨?_, rfl⟩
    show (ppu_dots chunk _ (counters_sync _ (cart_sync q g).2)).counters.ticks = _
    rw [ppu_dots, ticks_ppu_dots_loop, ticks_counters_sync, ticks_cart_sync]

/-- Catching up an already caught-up console does nothing. -/
theorem sync_sync (chunk : Bool) (q : Lag) (g : Gb P A) :
    sync chunk (sync chunk q g).1 (sync chunk q g).2 = sync chunk q g := by
  obtain ⟨h1, h2⟩ := sync_ticks chunk q g
  generalize sync chunk q g = r at h1 h2 ⊢
  obtain ⟨q', g'⟩ := r
  simp only at h1 h2
  unfold sync
  dsimp only
  rw [if_pos (by rw [h1, h2]; exact beq_iff_eq.mpr rfl)]

/-- `flushed` after a `sync` is `flushed`: the catch-up at an event keeps the real state. -/
theorem flushed_sync (chunk : Bool) (q : Lag) (g : Gb P A) :
    flushed chunk (sync chunk q g).1 (sync chunk q g).2 = flushed chunk q g := by
  unfold flushed
  rw [sync_sync]

theorem catch_up_real (chunk : Bool) (q : Quick) (g : Gb P A) :
    Assembly.real chunk (catch_up chunk q g).1.lag (catch_up chunk q g).2 = Assembly.real chunk q.lag g := by
  unfold catch_up Assembly.real
  dsimp only
  rw [flushed_sync]

/-! ## The engine -/

/-- quick's lagging state. -/
abbrev L (P A : Type) := Quick × Gb P A × Output

/-- What runs before the stop condition is looked at (lib.rt `run`'s loop head). -/
def obs (chunk : Bool) (stop : Stop) (l : L P A) : L P A :=
  let (q, gb, out) := l
  let (q, gb) := if decide (gb.counters.ticks ≥ q.next_event) then catch_up chunk q gb else (q, gb)
  if decide (stop.opcode ≤ 0xFF) && !plain_pc gb.cpu.pc then
    let (q, gb) := catch_up chunk q gb
    let (lag, gb) := cart_sync q.lag gb
    let (lag, gb) := apu_flush lag gb
    ({ q with lag := lag }, gb, out)
  else (q, gb, out)

/-- `quick::run` as a lagging engine over `Gb::cycle` with input `input`. -/
def engine (chunk : Bool) (blk : Blk P A) (input : Input) (stop : Stop) (frame0 : UInt64)
    (serial0 : Nat) (Inv : L P A → Prop) : Sim.Lag (Gb P A × Output) (L P A) where
  real l := (Assembly.real chunk l.1.lag l.2.1, l.2.2)
  Inv := Inv
  obs := obs chunk stop
  qstop l := should_stop l.2.1 l.2.2 stop frame0 serial0
  qstep l := step chunk blk l.1 l.2.1 input l.2.2 stop

/-- The reference step: `Gb::cycle` with the run's input. -/
def ref (input : Input) (s : Gb P A × Output) : Gb P A × Output := whole input s.1 s.2

/-- The stop condition on the reference state. -/
def refStop (stop : Stop) (frame0 : UInt64) (serial0 : Nat) (s : Gb P A × Output) : Bool :=
  should_stop s.1 s.2 stop frame0 serial0

/-- `quick::run` with its loop bounded by `fuel` turns (the Rust `guard`): the first M-cycle a
whole `Gb::cycle`, then the loop, then `settle`. `none` if the fuel runs out. -/
def quick_run_model (chunk : Bool) (blk : Blk P A) (Inv : L P A → Prop) (q0 : Quick) (gb : Gb P A)
    (input : Input) (out : Output) (stop : Stop) (fuel : Nat) : Option (Gb P A × Output) :=
  let frame0 := gb.counters.frames
  let serial0 := out.serial.length
  let s := whole input gb out
  let q := resynced q0 s.1
  match (engine chunk blk input stop frame0 serial0 Inv).loop fuel (q, s.1, s.2) with
  | some l => some ((Loop.settle chunk l.1 l.2.1).2, l.2.2)
  | none => none

/-- `slow_run`: one `Gb::cycle`, then `Gb::cycle` until the stop condition, bounded by `fuel`. -/
def slow_run_model (gb : Gb P A) (input : Input) (out : Output) (stop : Stop) (fuel : Nat) :
    Option (Gb P A × Output) :=
  let frame0 := gb.counters.frames
  let serial0 := out.serial.length
  Sim.refLoop (ref input) (refStop stop frame0 serial0) fuel (whole input gb out)

/-- After `sync` the cartridge crystal is caught up too. -/
theorem sync_cart (chunk : Bool) (q : Lag) (g : Gb P A)
    (hc : q.synced.toNat ≤ q.cart_at.toNat ∧ q.cart_at.toNat ≤ g.counters.ticks.toNat) :
    cart_sync (sync chunk q g).1 (sync chunk q g).2 = sync chunk q g := by
  have h1 := (sync_ticks chunk q g).1
  have hca : (sync chunk q g).1.cart_at = g.counters.ticks := by
    unfold sync; dsimp only
    split
    · rename_i h
      have : q.synced = g.counters.ticks := (beq_iff_eq.mp h).symm
      have e : q.cart_at.toNat = g.counters.ticks.toNat := by rw [← this] at hc ⊢; omega
      exact UInt64.toNat_inj.mp e
    · unfold cart_sync; dsimp only; split
      · rename_i h; exact (beq_iff_eq.mp h).symm
      · rfl
  generalize sync chunk q g = r at h1 hca ⊢
  unfold cart_sync
  rw [if_pos (by rw [h1, hca]; exact beq_iff_eq.mpr rfl)]

/-- `settle` gives the real state. -/
theorem settle_real (chunk : Bool) (q : Quick) (g : Gb P A)
    (hc : q.lag.synced.toNat ≤ q.lag.cart_at.toNat ∧ q.lag.cart_at.toNat ≤ g.counters.ticks.toNat) :
    (Loop.settle chunk q g).2 = Assembly.real chunk q.lag g := by
  unfold Loop.settle Assembly.real Assembly.tail flushed
  dsimp only
  rw [sync_cart chunk q.lag g hc]

/-- After `sync`, the lag is all caught up but the APU. -/
theorem sync_bounds (chunk : Bool) (q : Lag) (g : Gb P A)
    (hc : q.synced.toNat ≤ q.cart_at.toNat ∧ q.cart_at.toNat ≤ g.counters.ticks.toNat) :
    (sync chunk q g).1.synced = (sync chunk q g).2.counters.ticks ∧
      (sync chunk q g).1.cart_at = (sync chunk q g).2.counters.ticks := by
  obtain ⟨h1, h2⟩ := sync_ticks chunk q g
  refine ⟨by rw [h1, h2], ?_⟩
  rw [h1]
  unfold sync; dsimp only
  split
  · rename_i h
    have : q.synced = g.counters.ticks := (beq_iff_eq.mp h).symm
    have e : q.cart_at.toNat = g.counters.ticks.toNat := by rw [← this] at hc ⊢; omega
    exact UInt64.toNat_inj.mp e
  · unfold cart_sync; dsimp only; split
    · rename_i h; exact (beq_iff_eq.mp h).symm
    · rfl

/-- With nothing behind but the APU, `flushed` is `apu_flush`. -/
theorem flushed_apu (chunk : Bool) (q : Lag) (g : Gb P A) (h1 : q.synced = g.counters.ticks) :
    flushed chunk q g = (apu_flush q g).2 := by
  unfold flushed sync
  simp only [h1, beq_rfl64, if_true]

theorem apu_flush_twice (q : Lag) (g : Gb P A) :
    (apu_flush (apu_flush q g).1 (apu_flush q g).2).2 = (apu_flush q g).2 := by
  have h0 : (apu_flush q g).1.apu_owed = 0 := rfl
  generalize apu_flush q g = r at h0 ⊢
  unfold apu_flush
  rw [if_neg (by rw [h0]; decide)]

/-- With nothing behind but the APU, `cart_sync` and `apu_flush` keep the real state. -/
theorem flushed_cart_apu (chunk : Bool) (q : Lag) (g : Gb P A) (h1 : q.synced = g.counters.ticks)
    (h2 : q.cart_at = g.counters.ticks) :
    flushed chunk (apu_flush (cart_sync q g).1 (cart_sync q g).2).1
      (apu_flush (cart_sync q g).1 (cart_sync q g).2).2 = flushed chunk q g := by
  have hc : cart_sync q g = (q, g) := by
    unfold cart_sync; rw [if_pos (by rw [h2]; exact beq_iff_eq.mpr rfl)]
  rw [hc]
  have ht : (apu_flush q g).2.counters.ticks = g.counters.ticks := by
    unfold apu_flush; dsimp only; split <;> rfl
  rw [flushed_apu chunk _ _ (by show q.synced = _; rw [ht, h1]), apu_flush_twice, flushed_apu chunk q g h1]

/-- **The loop head keeps the real state** (`obs`: the catch-up at an event, and the full catch-up
before a `Stop::opcode` peek outside plain memory). -/
theorem obs_real (chunk : Bool) (stop : Stop) (l : L P A)
    (hc : l.1.lag.synced.toNat ≤ l.1.lag.cart_at.toNat ∧ l.1.lag.cart_at.toNat ≤ l.2.1.counters.ticks.toNat) :
    Assembly.real chunk (obs chunk stop l).1.lag (obs chunk stop l).2.1 = Assembly.real chunk l.1.lag l.2.1 ∧
      (obs chunk stop l).2.2 = l.2.2 := by
  obtain ⟨q, gb, out⟩ := l
  simp only at hc
  unfold obs
  dsimp only
  have first : ∃ q1 gb1, (if decide (gb.counters.ticks ≥ q.next_event) then catch_up chunk q gb else (q, gb)) =
      (q1, gb1) ∧ Assembly.real chunk q1.lag gb1 = Assembly.real chunk q.lag gb ∧
      q1.lag.synced.toNat ≤ q1.lag.cart_at.toNat ∧ q1.lag.cart_at.toNat ≤ gb1.counters.ticks.toNat := by
    split
    · have b := sync_bounds chunk q.lag gb hc
      refine ⟨(catch_up chunk q gb).1, (catch_up chunk q gb).2, rfl, catch_up_real chunk q gb, ?_, ?_⟩
      · show (sync chunk q.lag gb).1.synced.toNat ≤ (sync chunk q.lag gb).1.cart_at.toNat
        rw [b.1, b.2]; exact Nat.le_refl _
      · show (sync chunk q.lag gb).1.cart_at.toNat ≤ (sync chunk q.lag gb).2.counters.ticks.toNat
        rw [b.2]; exact Nat.le_refl _
    · exact ⟨q, gb, rfl, rfl, hc.1, hc.2⟩
  obtain ⟨q1, gb1, e1, r1, b1, b2⟩ := first
  rw [e1]
  dsimp only
  split
  · refine ⟨?_, rfl⟩
    have b := sync_bounds chunk q1.lag gb1 ⟨b1, b2⟩
    unfold Assembly.real
    show Assembly.tail (flushed chunk (apu_flush (cart_sync (sync chunk q1.lag gb1).1 (sync chunk q1.lag gb1).2).1
      (cart_sync (sync chunk q1.lag gb1).1 (sync chunk q1.lag gb1).2).2).1
      (apu_flush (cart_sync (sync chunk q1.lag gb1).1 (sync chunk q1.lag gb1).2).1
      (cart_sync (sync chunk q1.lag gb1).1 (sync chunk q1.lag gb1).2).2).2) = _
    rw [flushed_cart_apu chunk _ _ b.1 b.2, flushed_sync]
    exact r1
  · exact ⟨r1, rfl⟩

/-- Nothing behind right after a whole `Gb::cycle`: the real state is the console itself, once the
PPU already knows whether the CPU is held (as `m_cycle_tail` left it). -/
theorem real_resynced (chunk : Bool) (q0 : Quick) (g : Gb P A) (hflag : Assembly.tail g = g) :
    Assembly.real chunk (resynced q0 g).lag g = g := by
  unfold Assembly.real flushed resynced remap sync apu_flush
  simp only [beq_rfl64, if_true]
  have : ¬ ((0 : UInt64) > 0) := by decide
  simp only [this, if_false]
  exact hflag

/-- **quick::run = slow_run.** If quick's steps have the step facts (`Sim.Sound`, proved case by
case in `Assembly.lean`) and the invariant holds after the first whole `Gb::cycle`, then whenever
`slow_run` stops within `fuel` M-cycles, `quick::run` with the same fuel for its loop returns the
same console and output. -/
theorem quick_run_eq_slow_run (chunk : Bool) (blk : Blk P A) (Inv : L P A → Prop) (q0 : Quick)
    (gb : Gb P A) (input : Input) (out : Output) (stop : Stop) (fuel : Nat)
    (hsound : Sim.Sound (engine chunk blk input stop gb.counters.frames out.serial.length Inv) (ref input)
      (refStop stop gb.counters.frames out.serial.length))
    (hinit : Inv (resynced q0 (whole input gb out).1, (whole input gb out).1, (whole input gb out).2))
    (hflag : Assembly.tail (whole input gb out).1 = (whole input gb out).1)
    (hcart : ∀ l, Inv l → l.1.lag.synced.toNat ≤ l.1.lag.cart_at.toNat ∧
      l.1.lag.cart_at.toNat ≤ l.2.1.counters.ticks.toNat)
    (t : Gb P A × Output) (href : slow_run_model gb input out stop fuel = some t) :
    quick_run_model chunk blk Inv q0 gb input out stop fuel = some t := by
  unfold slow_run_model at href
  unfold quick_run_model
  dsimp only at href ⊢
  have h0 : (engine chunk blk input stop gb.counters.frames out.serial.length Inv).real
      (resynced q0 (whole input gb out).1, (whole input gb out).1, (whole input gb out).2) =
      whole input gb out := by
    show (Assembly.real chunk (resynced q0 (whole input gb out).1).lag (whole input gb out).1,
      (whole input gb out).2) = _
    rw [real_resynced chunk q0 _ hflag]
  rw [← h0] at href
  obtain ⟨r, hr, hrt⟩ := Sim.loop_eq_refLoop hsound _ hinit fuel t href
  rw [hr]
  obtain ⟨hinv, _⟩ := Sim.refLoop_of_loop hsound _ hinit fuel r hr
  simp only [Option.some.injEq]
  rw [← hrt]
  show ((Loop.settle chunk r.1 r.2.1).2, r.2.2) = (Assembly.real chunk r.1.lag r.2.1, r.2.2)
  rw [settle_real chunk r.1 r.2.1 (hcart r hinv)]

/-- Conversely: whatever `quick::run` returns is what `slow_run` returns, given enough fuel. -/
theorem slow_run_of_quick_run (chunk : Bool) (blk : Blk P A) (Inv : L P A → Prop) (q0 : Quick)
    (gb : Gb P A) (input : Input) (out : Output) (stop : Stop) (fuel : Nat)
    (hsound : Sim.Sound (engine chunk blk input stop gb.counters.frames out.serial.length Inv) (ref input)
      (refStop stop gb.counters.frames out.serial.length))
    (hinit : Inv (resynced q0 (whole input gb out).1, (whole input gb out).1, (whole input gb out).2))
    (hflag : Assembly.tail (whole input gb out).1 = (whole input gb out).1)
    (hcart : ∀ l, Inv l → l.1.lag.synced.toNat ≤ l.1.lag.cart_at.toNat ∧
      l.1.lag.cart_at.toNat ≤ l.2.1.counters.ticks.toNat)
    (t : Gb P A × Output) (hq : quick_run_model chunk blk Inv q0 gb input out stop fuel = some t) :
    ∃ n, slow_run_model gb input out stop (n + 1) = some t := by
  unfold quick_run_model at hq
  dsimp only at hq
  split at hq
  · rename_i r hr
    simp only [Option.some.injEq] at hq
    obtain ⟨hinv, n, hn⟩ := Sim.refLoop_of_loop hsound _ hinit fuel r hr
    refine ⟨n, ?_⟩
    unfold slow_run_model
    dsimp only
    have h0 : (engine chunk blk input stop gb.counters.frames out.serial.length Inv).real
        (resynced q0 (whole input gb out).1, (whole input gb out).1, (whole input gb out).2) =
        whole input gb out := by
      show (Assembly.real chunk (resynced q0 (whole input gb out).1).lag (whole input gb out).1,
        (whole input gb out).2) = _
      rw [real_resynced chunk q0 _ hflag]
    rw [h0] at hn
    rw [hn, ← hq]
    show some (Assembly.real chunk r.1.lag r.2.1, r.2.2) = some ((Loop.settle chunk r.1 r.2.1).2, r.2.2)
    rw [settle_real chunk r.1 r.2.1 (hcart r hinv)]
  · cases hq

end Ratboy.Quick.Final
