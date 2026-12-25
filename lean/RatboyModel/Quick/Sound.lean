/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.Stop
import RatboyModel.Quick.CaseCart
/-! # quick = cycle: the loop invariant

`Inv` is what holds of `quick::run`'s lagging state at the head of every turn of its loop. It
makes `real` meaningful and gives each step the facts its case lemma needs:

* `lag`: the catch-up invariant (`CaseCart.LagW`: the parts behind are `n` T-cycles behind, the
  cartridge crystal behind from `cart_at`);
* `quiet`: nothing behind can be seen before `next_event` (no IF bit IE enables, no frame);
* `map`: quick's map of plain memory is the console's;
* `room`: the tick count is far from overflowing.

Here: the facts the loop head needs (`bounds`, `obs_keeps_real`, `stop_agrees`). -/

namespace Ratboy.Quick.Sound

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Quick.Behind Ratboy.Quick.Lib Ratboy.Quick.Loop
  Ratboy.Quick.Assembly Ratboy.Quick.Frame

variable {P A : Type} [LibPpu P] [QuickApu A]

/-- The invariant of `quick::run`'s loop. -/
structure Inv (Good : Gb P A → Prop) (l : Final.L P A) : Prop where
  lag : ∃ n, CaseCart.LagW Good l.1.lag l.2.1 n
  quiet : ∀ c, Stop.Quiet l.1 l.2.1 c
  map : l.1.boot = l.2.1.boot_mapped ∧ l.1.rom_lo = l.2.1.cart.rom_offset 0 ∧
    l.1.rom_hi = l.2.1.cart.rom_offset 0x4000 ∧ l.1.wram_hi = wram_index l.2.1 0xD000
  room : l.2.1.counters.ticks.toNat < 2 ^ 59 - 2 ^ 18
  hold : ∀ c, Stop.QuietH l.1 l.2.1 c
  /-- The window holds for every VRAM content (a VRAM store keeps it). -/
  vq : ∀ c b, Stop.Win l.1.next_event l.2.1.ie l.1 (Stop.vr l.2.1 b) c
  /-- The IF cache is exact: no IF bit moves before `if_until`, for every VRAM content. -/
  ifc : l.1.if_valid = true → ∀ c b, Stop.Win l.1.if_until 0x1F l.1 (Stop.vr l.2.1 b) c

theorem bounds {Good : Gb P A → Prop} {l : Final.L P A} (h : Inv Good l) :
    l.1.lag.synced.toNat ≤ l.1.lag.cart_at.toNat ∧ l.1.lag.cart_at.toNat ≤ l.2.1.counters.ticks.toNat := by
  obtain ⟨n, w⟩ := h.lag
  exact ⟨w.sync, w.cart⟩

/-- **The loop head keeps the real state** (`Final.obs_real` under the invariant). -/
theorem obs_keeps_real (chunk : Bool) (stop : Stop) {Good : Gb P A → Prop} {l : Final.L P A}
    (h : Inv Good l) :
    real chunk (Final.obs chunk stop l).1.lag (Final.obs chunk stop l).2.1 = real chunk l.1.lag l.2.1 ∧
      (Final.obs chunk stop l).2.2 = l.2.2 :=
  Final.obs_real chunk stop l (bounds h)

/-- **The stop condition agrees** at a state of the invariant before its next event, when the
byte at PC is not peeked or PC is in plain memory. -/
theorem stop_agrees (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) (stop : Stop)
    (f0 : UInt64) (s0 : Nat) {l : Final.L P A} (h : Inv Good l)
    (hlt : l.2.1.counters.ticks.toNat < l.1.next_event.toNat ∨ l.1.lag.synced = l.2.1.counters.ticks)
    (hpk : decide (stop.opcode ≤ 0xFF) = true → plain_pc l.2.1.cpu.pc = true) :
    should_stop (real chunk l.1.lag l.2.1) l.2.2 stop f0 s0 = should_stop l.2.1 l.2.2 stop f0 s0 := by
  obtain ⟨n, w⟩ := h.lag
  have hok := CaseCart.lagok_lagcart law w l.2.1.cart
  -- the real state of `l` and of its `lagcart` twin share everything but the cartridge
  have f := CaseCart.flushed_lagW chunk law w l.2.1.cart
  have rest : SameRest l.2.1 (real chunk l.1.lag l.2.1) := by
    have r := run_t_rest n (base l.1.lag l.2.1 l.2.1.cart)
    show SameRest l.2.1 (tail (flushed chunk l.1.lag l.2.1))
    rw [f]
    exact ⟨r.1, r.2, r.3, r.4, r.5, r.6, r.7, r.8, r.9, r.10, r.11, r.12, r.13, r.14, r.15, r.16,
      r.17, r.18, r.19, r.20, r.21⟩
  have hfr : (real chunk l.1.lag l.2.1).counters.frames = l.2.1.counters.frames := by
    show (flushed chunk l.1.lag l.2.1).counters.frames = _
    rw [f]
    rcases hlt with hlt | hsy
    · have e : l.1.lag.synced.toNat + n * ticks_per_t l.2.1 < l.1.next_event.toNat := by
        have := w.len; have := w.sync; have := w.cart; omega
      exact (h.quiet l.2.1.cart n e (by have := w.len; have := w.sync; have := w.cart; have := w.tick; omega)).2
    · have hn : n * ticks_per_t l.2.1 = 0 := by have := w.len; rw [hsy] at this; omega
      have hn0 : n = 0 := by
        have : 0 < ticks_per_t l.2.1 := by unfold ticks_per_t; split <;> omega
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · exact h0
        · exact absurd hn (Nat.pos_iff_ne_zero.mp (Nat.mul_pos h0 this))
      subst hn0
      rfl
  have hrom : CartRom.SameRom l.2.1.cart (real chunk l.1.lag l.2.1).cart := by
    show CartRom.SameRom l.2.1.cart (flushed chunk l.1.lag l.2.1).cart
    rw [f]
    show CartRom.SameRom l.2.1.cart (cart_sync l.1.lag l.2.1).2.cart
    rw [CaseCart.cart_sync_eq]
    exact CartRom.iter_rom _ _
  apply Stop.stop_agree _ _ _ _ _ _ (Stop.real_ticks chunk _ _) rest.cycles hfr
  apply Stop.at_stop_pc_agree _ _ _ rest
  intro hw
  exact Stop.peek_plain_rest _ _ rest hrom _ (hpk hw)

/-- With everything caught up (lag 0, crystal and APU caught up), the real state is the console
told whether the CPU is held. -/
theorem real_caught (chunk : Bool) (q : Lag) (g : Gb P A) (h1 : q.synced = g.counters.ticks)
    (h2 : q.cart_at = g.counters.ticks) (h3 : q.apu_owed = 0) : real chunk q g = tail g := by
  unfold real
  rw [Final.flushed_apu chunk q g h1]
  unfold apu_flush
  rw [h3, if_neg (by decide)]

/-- The stop condition at a caught-up console, given that peeking ignores the PPU's halt flag. -/
theorem stop_caught (stop : Stop) (f0 : UInt64) (s0 : Nat) (g : Gb P A) (out : Output)
    (hpeek : ∀ (p : P) (b : Bool) (a : UInt16), PpuPort.peek (DmaPpu.set_halted p b) a = PpuPort.peek p a) :
    should_stop (tail g) out stop f0 s0 = should_stop g out stop f0 s0 := by
  apply Stop.stop_agree g (tail g) out stop f0 s0 rfl rfl rfl
  apply Stop.at_stop_pc_agree g (tail g) stop ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro _
  unfold peek_plain
  show (if compat_hidden g g.cpu.pc = true then 0xFF
    else if ppu_owned g.cpu.pc = true then PpuPort.peek (DmaPpu.set_halted g.ppu (held g)) g.cpu.pc
    else read_other (tail g) g.cpu.pc) = _
  rw [hpeek]
  rfl

/-- **The stop condition agrees after the loop head**, given the invariant there and that peeking
ignores the PPU's halt flag. -/
theorem stop_eq_obs (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) (stop : Stop)
    (f0 : UInt64) (s0 : Nat) (l : Final.L P A) (hI : Inv Good (Final.obs chunk stop l))
    (hpeek : ∀ (p : P) (b : Bool) (a : UInt16), PpuPort.peek (DmaPpu.set_halted p b) a = PpuPort.peek p a) :
    should_stop (Final.obs chunk stop l).2.1 (Final.obs chunk stop l).2.2 stop f0 s0 =
      should_stop (real chunk (Final.obs chunk stop l).1.lag (Final.obs chunk stop l).2.1)
        (Final.obs chunk stop l).2.2 stop f0 s0 := by
  obtain ⟨q, gb, out⟩ := l
  revert hI
  unfold Final.obs
  dsimp only
  -- the first catch-up
  generalize hc1 : (if decide (gb.counters.ticks ≥ q.next_event) then catch_up chunk q gb else (q, gb)) = r1
  obtain ⟨q1, gb1⟩ := r1
  have f1 : gb1.counters.ticks.toNat < q1.next_event.toNat ∨ q1.lag.synced = gb1.counters.ticks := by
    split at hc1
    · right
      injection hc1 with e1 e2
      subst e1 e2
      show (sync chunk q.lag gb).1.synced = (sync chunk q.lag gb).2.counters.ticks
      exact ((Final.sync_ticks chunk q.lag gb).2).trans ((Final.sync_ticks chunk q.lag gb).1).symm
    · left
      injection hc1 with e1 e2
      subst e1 e2
      rename_i hn
      have : ¬ (q.next_event.toNat ≤ gb.counters.ticks.toNat) := by
        intro h; apply hn; simp only [decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le]; exact h
      omega
  dsimp only
  split
  · -- the full catch-up before a peek outside plain memory
    intro _
    have hsy : (catch_up chunk q1 gb1).1.lag.synced = (catch_up chunk q1 gb1).2.counters.ticks := by
      show (sync chunk q1.lag gb1).1.synced = (sync chunk q1.lag gb1).2.counters.ticks
      exact ((Final.sync_ticks chunk q1.lag gb1).2).trans ((Final.sync_ticks chunk q1.lag gb1).1).symm
    generalize catch_up chunk q1 gb1 = r2 at hsy
    obtain ⟨q2, gb2⟩ := r2
    dsimp only at hsy ⊢
    have ec := CaseCart.cart_sync_eq q2.lag gb2
    generalize cart_sync q2.lag gb2 = r3 at ec
    obtain ⟨l3, g3⟩ := r3
    injection ec with el eg
    subst el eg
    dsimp only
    have hreal : real chunk (apu_flush { q2.lag with cart_at := gb2.counters.ticks }
        (CaseCart.Sc (iter Cart.Cart.tick (hits (phase_at gb2 q2.lag q2.lag.cart_at)
          (gb2.counters.ticks - q2.lag.cart_at).toNat 256) gb2.cart) gb2)).1
        (apu_flush { q2.lag with cart_at := gb2.counters.ticks }
        (CaseCart.Sc (iter Cart.Cart.tick (hits (phase_at gb2 q2.lag q2.lag.cart_at)
          (gb2.counters.ticks - q2.lag.cart_at).toNat 256) gb2.cart) gb2)).2 =
        tail (apu_flush { q2.lag with cart_at := gb2.counters.ticks }
        (CaseCart.Sc (iter Cart.Cart.tick (hits (phase_at gb2 q2.lag q2.lag.cart_at)
          (gb2.counters.ticks - q2.lag.cart_at).toNat 256) gb2.cart) gb2)).2 := by
      apply real_caught
      · show q2.lag.synced = _
        rw [Stop.ticks_apu_flush]; exact hsy
      · show gb2.counters.ticks = _
        rw [Stop.ticks_apu_flush]; rfl
      · rfl
    rw [hreal, stop_caught stop f0 s0 _ out hpeek]
  · intro hI
    rename_i hw
    symm
    apply stop_agrees chunk law stop f0 s0 hI f1
    intro hd
    simp only [hd, Bool.true_and, Bool.not_eq_true', Bool.eq_false_iff, ne_eq] at hw
    cases h : plain_pc gb1.cpu.pc
    · exact (hw (by rw [h]; exact Bool.false_ne_true)).elim
    · rfl

/-! ## What one step of `quick::run` is -/

/-- What the fast part of `step` leaves when it did not run: the state it was given, or the state
a `quick_run` that ran no M-cycle left (`leave_halt`'s clearing, a refusal's side effects). -/
inductive Fall (blk : Blk P A) (q : Quick) (gb : Gb P A) (input : Input) (stop : Stop) :
    Quick → Gb P A → Prop
  | same : Fall blk q gb input stop q gb
  | run (g0 : Gb P A) (q' : Quick) (g' : Gb P A) : input.power = true → gb.powered = true →
      plain gb input = true → ¬ gb.stall > 0 → gb.cpu.phase ≠ .halted →
      (if runnable gb then some gb else leave_halt gb) = some g0 →
      quick_run blk q g0 stop = (q', g') → g'.counters.cycles = gb.counters.cycles →
      Fall blk q gb input stop q' g'

/-- The kinds of step lib.rt's `step` takes, with what it checked. -/
inductive StepKind (chunk : Bool) (blk : Blk P A) (q : Quick) (gb : Gb P A) (input : Input)
    (out : Output) (stop : Stop) : Quick × Gb P A × Output → Prop
  | dma (g : Gb P A) : input.power = true → gb.powered = true → gb.dma.running = true →
      plain_but_dma gb input = true → dma_cycle gb = some g → StepKind chunk blk q gb input out stop (q, g, out)
  | stall (g : Gb P A) : input.power = true → gb.powered = true → plain gb input = true →
      gb.stall > 0 → skip_stall gb q.next_event stop = some g →
      StepKind chunk blk q gb input out stop (q, g, out)
  | skip (g : Gb P A) : input.power = true → gb.powered = true → plain gb input = true →
      ¬ gb.stall > 0 → gb.cpu.phase = .halted → skip_halt gb q.next_event stop = some g →
      StepKind chunk blk q gb input out stop (q, g, out)
  | halted (g : Gb P A) : input.power = true → gb.powered = true → plain gb input = true →
      ¬ gb.stall > 0 → gb.cpu.phase = .halted → skip_halt gb q.next_event stop = none →
      halted_cycle gb = some g → StepKind chunk blk q gb input out stop (q, g, out)
  | run (g0 : Gb P A) (q' : Quick) (g' : Gb P A) : input.power = true → gb.powered = true →
      plain gb input = true → ¬ gb.stall > 0 → gb.cpu.phase ≠ .halted →
      (if runnable gb then some gb else leave_halt gb) = some g0 →
      quick_run blk q g0 stop = (q', g') → g'.counters.cycles ≠ gb.counters.cycles →
      StepKind chunk blk q gb input out stop (q', g', out)
  | behind (q1 : Quick) (g1 : Gb P A) : Fall blk q gb input stop q1 g1 →
      input.power = true → g1.powered = true → g1.joypad.buttons = input.buttons →
      hdma_on g1 = false → StepKind chunk blk q gb input out stop (behind_cycle chunk q1 g1 out)
  | whole (q1 : Quick) (g1 : Gb P A) : Fall blk q gb input stop q1 g1 →
      StepKind chunk blk q gb input out stop
      (resynced (Loop.settle chunk q1 g1).1 (whole input (Loop.settle chunk q1 g1).2 out).1,
       (whole input (Loop.settle chunk q1 g1).2 out).1, (whole input (Loop.settle chunk q1 g1).2 out).2)

/-- The fast part of `step` either ran (a fast kind of step) or fell through (`Fall`). -/
theorem fast_cases (chunk : Bool) (blk : Blk P A) (q : Quick) (gb : Gb P A) (input : Input)
    (out : Output) (stop : Stop) (r : Bool × Quick × Gb P A) (hr : fast blk q gb input stop = r) :
    (r.1 = true ∧ StepKind chunk blk q gb input out stop (r.2.1, r.2.2, out)) ∨
      (r.1 = false ∧ Fall blk q gb input stop r.2.1 r.2.2) := by
  unfold fast at hr
  split at hr
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
    cases hd : dma_cycle gb with
    | none => rw [hd] at hr; subst hr; exact Or.inr ⟨rfl, Fall.same⟩
    | some g => rw [hd] at hr; subst hr; exact Or.inl ⟨rfl, StepKind.dma _ h1 h2 h3 h4 hd⟩
  · split at hr
    · rename_i hc2
      simp only [Bool.and_eq_true] at hc2
      obtain ⟨⟨h1, h2⟩, h3⟩ := hc2
      split at hr
      · rename_i hst
        cases hs : skip_stall gb q.next_event stop with
        | none => rw [hs] at hr; subst hr; exact Or.inr ⟨rfl, Fall.same⟩
        | some g => rw [hs] at hr; subst hr; exact Or.inl ⟨rfl, StepKind.stall _ h1 h2 h3 hst hs⟩
      · rename_i hst
        split at hr
        · rename_i hph
          have hph' : gb.cpu.phase = .halted := by
            cases e : gb.cpu.phase <;> simp_all
          cases hk : skip_halt gb q.next_event stop with
          | some g =>
            rw [hk] at hr; subst hr; exact Or.inl ⟨rfl, StepKind.skip _ h1 h2 h3 hst hph' hk⟩
          | none =>
            rw [hk] at hr
            cases hc3 : halted_cycle gb with
            | none => rw [hc3] at hr; subst hr; exact Or.inr ⟨rfl, Fall.same⟩
            | some g =>
              rw [hc3] at hr; subst hr; exact Or.inl ⟨rfl, StepKind.halted _ h1 h2 h3 hst hph' hk hc3⟩
        · rename_i hph
          have hph' : gb.cpu.phase ≠ .halted := by
            intro e; rw [e] at hph; exact hph rfl
          split at hr
          · rename_i g0 hg0
            subst hr
            by_cases hne : (quick_run blk q g0 stop).2.counters.cycles = gb.counters.cycles
            · refine Or.inr ⟨?_, Fall.run g0 _ _ h1 h2 h3 hst hph' hg0 rfl hne⟩
              simp [hne]
            · refine Or.inl ⟨?_, StepKind.run g0 _ _ h1 h2 h3 hst hph' hg0 rfl hne⟩
              simp [hne]
          · subst hr; exact Or.inr ⟨rfl, Fall.same⟩
    · subst hr; exact Or.inr ⟨rfl, Fall.same⟩

/-- **Every step of `quick::run` is one of these.** -/
theorem step_kind (chunk : Bool) (blk : Blk P A) (q : Quick) (gb : Gb P A) (input : Input)
    (out : Output) (stop : Stop) :
    StepKind chunk blk q gb input out stop (step chunk blk q gb input out stop) := by
  unfold step
  dsimp only
  rcases fast_cases chunk blk q gb input out stop _ rfl with ⟨h1, hk⟩ | ⟨h1, hf⟩
  · rw [if_pos h1]; exact hk
  · rw [if_neg (by rw [h1]; decide)]
    generalize (fast blk q gb input stop).2.1 = q1 at hf ⊢
    generalize (fast blk q gb input stop).2.2 = g1 at hf ⊢
    split
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
      exact StepKind.behind q1 g1 hf h1 h2 h3 h4
    · exact StepKind.whole q1 g1 hf

/-! ## From the cases to `Sim.Sound` -/

/-- What each kind of step must satisfy: from a state of the invariant just after the loop head,
with the stop condition false, it moves the real state by `k ≥ 1` reference cycles, passes no
stop point, and keeps the invariant. -/
def CaseOk (chunk : Bool) (input : Input) (stop : Stop) (f0 : UInt64) (s0 : Nat)
    (I : Final.L P A → Prop) (l l' : Final.L P A) : Prop :=
  ∃ k, 0 < k ∧ (real chunk l'.1.lag l'.2.1, l'.2.2) =
      Sim.iter (Final.ref input) k (real chunk l.1.lag l.2.1, l.2.2) ∧
    (∀ j, 0 < j → j < k → Final.refStop stop f0 s0
      (Sim.iter (Final.ref input) j (real chunk l.1.lag l.2.1, l.2.2)) = false) ∧ I l'

/-- The facts the final theorem rests on, one per kind of step and for the loop head. -/
structure Cases (chunk : Bool) (blk : Blk P A) (input : Input) (stop : Stop) (f0 : UInt64) (s0 : Nat)
    (I : Final.L P A → Prop) : Prop where
  obs_inv : ∀ l, I l → I (Final.obs chunk stop l)
  obs_real : ∀ l, I l → real chunk (Final.obs chunk stop l).1.lag (Final.obs chunk stop l).2.1 =
    real chunk l.1.lag l.2.1 ∧ (Final.obs chunk stop l).2.2 = l.2.2
  stop_eq : ∀ l, I l → should_stop (Final.obs chunk stop l).2.1 (Final.obs chunk stop l).2.2 stop f0 s0 =
    should_stop (real chunk (Final.obs chunk stop l).1.lag (Final.obs chunk stop l).2.1)
      (Final.obs chunk stop l).2.2 stop f0 s0
  step : ∀ l r, I l → should_stop l.2.1 l.2.2 stop f0 s0 = false →
    StepKind chunk blk l.1 l.2.1 input l.2.2 stop r → CaseOk chunk input stop f0 s0 I l r

theorem engine_qstep (chunk : Bool) (blk : Blk P A) (input : Input) (stop : Stop) (f0 : UInt64)
    (s0 : Nat) (I : Final.L P A → Prop) (x : Final.L P A) :
    (Final.engine chunk blk input stop f0 s0 I).qstep x = step chunk blk x.1 x.2.1 input x.2.2 stop := rfl
theorem engine_obs (chunk : Bool) (blk : Blk P A) (input : Input) (stop : Stop) (f0 : UInt64)
    (s0 : Nat) (I : Final.L P A → Prop) (x : Final.L P A) :
    (Final.engine chunk blk input stop f0 s0 I).obs x = Final.obs chunk stop x := rfl
theorem engine_real (chunk : Bool) (blk : Blk P A) (input : Input) (stop : Stop) (f0 : UInt64)
    (s0 : Nat) (I : Final.L P A → Prop) (x : Final.L P A) :
    (Final.engine chunk blk input stop f0 s0 I).real x = (real chunk x.1.lag x.2.1, x.2.2) := rfl
theorem engine_qstop (chunk : Bool) (blk : Blk P A) (input : Input) (stop : Stop) (f0 : UInt64)
    (s0 : Nat) (I : Final.L P A → Prop) (x : Final.L P A) :
    (Final.engine chunk blk input stop f0 s0 I).qstop x = should_stop x.2.1 x.2.2 stop f0 s0 := rfl

theorem step_case (chunk : Bool) (blk : Blk P A) (input : Input) (stop : Stop) (f0 : UInt64)
    (s0 : Nat) (I : Final.L P A → Prop) (c : Cases chunk blk input stop f0 s0 I) (l : Final.L P A)
    (hl : I l) (hs : should_stop (Final.obs chunk stop l).2.1 (Final.obs chunk stop l).2.2 stop f0 s0 = false) :
    ∃ k, 0 < k ∧
      (real chunk (step chunk blk (Final.obs chunk stop l).1 (Final.obs chunk stop l).2.1 input
          (Final.obs chunk stop l).2.2 stop).1.lag
        (step chunk blk (Final.obs chunk stop l).1 (Final.obs chunk stop l).2.1 input
          (Final.obs chunk stop l).2.2 stop).2.1,
       (step chunk blk (Final.obs chunk stop l).1 (Final.obs chunk stop l).2.1 input
          (Final.obs chunk stop l).2.2 stop).2.2) =
        Sim.iter (Final.ref input) k (real chunk l.1.lag l.2.1, l.2.2) ∧
      (∀ j, 0 < j → j < k → Final.refStop stop f0 s0
        (Sim.iter (Final.ref input) j (real chunk l.1.lag l.2.1, l.2.2)) = false) ∧
      I (step chunk blk (Final.obs chunk stop l).1 (Final.obs chunk stop l).2.1 input
          (Final.obs chunk stop l).2.2 stop) := by
  have hi := c.obs_inv l hl
  obtain ⟨e1, e2⟩ := c.obs_real l hl
  generalize Final.obs chunk stop l = o at hi hs e1 e2 ⊢
  have hk0 := step_kind chunk blk o.1 o.2.1 input o.2.2 stop
  generalize step chunk blk o.1 o.2.1 input o.2.2 stop = r at hk0 ⊢
  obtain ⟨k, hk, hreal, hbet, hinv⟩ := c.step o r hi hs hk0
  refine ⟨k, hk, ?_, ?_, hinv⟩
  · rw [hreal, e1, e2]
  · intro j hj0 hjk
    have := hbet j hj0 hjk
    rw [e1, e2] at this
    exact this

/-- **The cases give `Sim.Sound`**, and with it `Final.quick_run_eq_slow_run`. -/
theorem sound_of_cases (chunk : Bool) (blk : Blk P A) (input : Input) (stop : Stop) (f0 : UInt64)
    (s0 : Nat) (I : Final.L P A → Prop) (c : Cases chunk blk input stop f0 s0 I) :
    Sim.Sound (Final.engine chunk blk input stop f0 s0 I) (Final.ref input) (Final.refStop stop f0 s0) := by
  refine ⟨fun l hl => c.obs_inv l hl, ?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨e1, e2⟩ := c.obs_real l hl
    show (real chunk (Final.obs chunk stop l).1.lag (Final.obs chunk stop l).2.1, (Final.obs chunk stop l).2.2) =
      (real chunk l.1.lag l.2.1, l.2.2)
    rw [e1, e2]
  · intro l hl
    exact c.stop_eq l hl
  · intro l hl hs
    rw [engine_qstep, engine_obs, engine_real, engine_real]
    rw [engine_qstop, engine_obs] at hs
    exact step_case chunk blk input stop f0 s0 I c l hl hs

/-- **quick::run = slow_run, from the cases.** -/
theorem quick_eq_cycle_of_cases (chunk : Bool) (blk : Blk P A) {Good : Gb P A → Prop}
    (q0 : Quick) (gb : Gb P A) (input : Input) (out : Output) (stop : Stop) (fuel : Nat)
    (c : Cases chunk blk input stop gb.counters.frames out.serial.length (Inv Good))
    (hinit : Inv Good (resynced q0 (whole input gb out).1, (whole input gb out).1, (whole input gb out).2))
    (hflag : tail (whole input gb out).1 = (whole input gb out).1)
    (t : Gb P A × Output) (href : Final.slow_run_model gb input out stop fuel = some t) :
    Final.quick_run_model chunk blk (Inv Good) q0 gb input out stop fuel = some t :=
  Final.quick_run_eq_slow_run chunk blk (Inv Good) q0 gb input out stop fuel
    (sound_of_cases chunk blk input stop _ _ (Inv Good) c) hinit hflag (fun _ h => bounds h) t href

end Ratboy.Quick.Sound
