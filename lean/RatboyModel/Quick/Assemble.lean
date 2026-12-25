/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.BehindCase
/-! # quick = cycle: the cases assembled for `Cases.InvX`

* `obs_inv_x`: the loop head keeps `InvX`. -/

namespace Ratboy.Quick.Assemble

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Quick.Behind Ratboy.Quick.Lib Ratboy.Quick.Loop
  Ratboy.Quick.Assembly Ratboy.Quick.CaseCart Ratboy.Quick.BehindCase

variable {P A : Type} [LibPpu P] [QuickApu A]

/-- The bookkeeping `InvX` adds, in a form the catch-ups keep. -/
structure Ok (q : Lag) (gb : Gb P A) : Prop where
  sync : q.synced.toNat ≤ gb.counters.ticks.toNat
  tick : gb.counters.ticks.toNat < 2 ^ 62
  owed : q.apu_owed.toNat ≤ q.synced.toNat

theorem ok_sync {Good Pre : Gb P A → Prop} (BL : BodyLaws Good Pre) (chunk : Bool) {q : Lag} {gb : Gb P A}
    (h : Ok q gb) : Ok (sync chunk q gb).1 (sync chunk q gb).2 := by
  obtain ⟨t1, t2⟩ := Final.sync_ticks chunk q gb
  have o := sync_owed chunk q gb h.sync (by have := h.owed; have := h.sync; have := h.tick; omega)
  have a := h.owed; have b := h.sync; have c := h.tick
  refine ⟨by rw [t1, t2]; exact Nat.le_refl _, by rw [t1]; exact h.tick, ?_⟩
  rw [t2]; omega

theorem ok_cart {q : Lag} {gb : Gb P A} (h : Ok q gb) : Ok (cart_sync q gb).1 (cart_sync q gb).2 := by
  have e := cart_sync_eq q gb
  have t := Final.ticks_cart_sync q gb
  have hs : (cart_sync q gb).1.synced = q.synced := by unfold cart_sync; dsimp only; split <;> rfl
  have hp : (cart_sync q gb).2.ppu = gb.ppu := by unfold cart_sync; dsimp only; split <;> rfl
  exact ⟨by rw [hs, t]; exact h.sync, by rw [t]; exact h.tick, by rw [hs, cart_sync_owed]; exact h.owed⟩

theorem ok_flush {q : Lag} {gb : Gb P A} (h : Ok q gb) : Ok (apu_flush q gb).1 (apu_flush q gb).2 := by
  rw [CaseBehind.flush_snd]
  exact ⟨h.sync, h.tick, Nat.zero_le _⟩

theorem ok_catch {Good Pre : Gb P A → Prop} (BL : BodyLaws Good Pre) (chunk : Bool) {q : Quick} {gb : Gb P A}
    (h : Ok q.lag gb) : Ok (catch_up chunk q gb).1.lag (catch_up chunk q gb).2 :=
  ok_sync BL chunk h

theorem ok_obs {Good Pre : Gb P A → Prop} (BL : BodyLaws Good Pre) (chunk : Bool) (stop : Stop) (l : Final.L P A)
    (h : Ok l.1.lag l.2.1) : Ok (Final.obs chunk stop l).1.lag (Final.obs chunk stop l).2.1 := by
  obtain ⟨q, gb, out⟩ := l
  unfold Final.obs
  dsimp only
  have first : ∃ q1 gb1, (if decide (gb.counters.ticks ≥ q.next_event) then catch_up chunk q gb
      else (q, gb)) = (q1, gb1) ∧ Ok q1.lag gb1 := by
    split
    · exact ⟨_, _, rfl, ok_catch BL chunk h⟩
    · exact ⟨_, _, rfl, h⟩
  obtain ⟨q1, gb1, e1, i1⟩ := first
  rw [e1]
  dsimp only
  split
  · have i2 := ok_catch BL chunk (q := q1) i1
    generalize catch_up chunk q1 gb1 = r2 at i2
    obtain ⟨q2, gb2⟩ := r2
    have i3 := ok_cart i2
    generalize cart_sync q2.lag gb2 = r3 at i3
    obtain ⟨l3, g3⟩ := r3
    exact ok_flush i3
  · exact i1

/-- **The loop head keeps `InvX`.** -/
theorem obs_inv_x (chunk : Bool) (stop : Stop) {input : Input} {Good Idle Owned Sane : Gb P A → Prop}
    (E : Cases.Env chunk input stop Good Idle Owned Sane) {Pre : Gb P A → Prop} (BL : BodyLaws Good Pre) (l : Final.L P A)
    (hx : Cases.InvX chunk Good Sane l) : Cases.InvX chunk Good Sane (Final.obs chunk stop l) := by
  obtain ⟨n, w⟩ := hx.inv.lag
  have hok : Ok l.1.lag l.2.1 := ⟨by have := w.sync; have := w.cart; omega, by have := w.tick; omega,
    hx.owed⟩
  have o := ok_obs BL chunk stop l hok
  obtain ⟨e1, _⟩ := Sound.obs_keeps_real chunk stop hx.inv
  exact { inv := CaseObs.obs_inv chunk stop E.law E.quiet E.obs l hx.inv,
          sane := by rw [e1]; exact hx.sane,
          serial := (CaseObs.obs_lt chunk stop E.law E.quiet E.obs l hx.inv hx.serial).2,
          owed := o.owed }

/-! ## The halted M-cycle -/

theorem noreq_halted (hl : Laws.HdmaLaws P A) {g : Gb P A} (b : Bool) (h : NoReq g) :
    NoReq { g with ppu := DmaPpu.set_halted g.ppu b } := by
  intro he
  have he' : DmaPpu.hdma_enabled g.ppu = false := by rw [← hl.en_halted _ b]; exact he
  exact hl.rq_halted _ _ (h he')

/-- **`StepKind.halted`.** -/
theorem step_halted (chunk : Bool) {input : Input} {stop : Stop} {Good Idle Owned Sane : Gb P A → Prop}
    (E : Cases.Env chunk input stop Good Idle Owned Sane) (f0 : UInt64) (s0 : Nat) (l : Final.L P A)
    (g : Gb P A) (hx : Cases.InvX chunk Good Sane l) (hs : should_stop l.2.1 l.2.2 stop f0 s0 = false)
    (hlt : l.2.1.counters.ticks.toNat < l.1.next_event.toNat)
    (hi : input.power = true) (hpw : l.2.1.powered = true) (hpl : plain l.2.1 input = true)
    (hstall : ¬ l.2.1.stall > 0) (hph : l.2.1.cpu.phase = .halted)
    (hk : halted_cycle l.2.1 = some g) :
    Sound.CaseOk chunk input stop f0 s0 (Cases.InvX chunk Good Sane) l (l.1, g, l.2.2) := by
  have howe := Cases.owed_lt hx
  obtain ⟨q, gb, out⟩ := l
  have inv := hx.inv
  obtain ⟨n, w⟩ := inv.lag
  dsimp only at hs hpw hpl hstall hph hk howe w hlt
  have sf := E.facts _ hx.sane
  have rr := AssemblyW.rest_real_w chunk E.law w
  have p := CaseHalt.plain_facts hpl
  have hph' : (real chunk q.lag gb).cpu.phase = .halted := by rw [rr.cpu]; exact hph
  obtain ⟨_, hidu⟩ := sf.halted_pins hph'
  rw [rr.cpu] at hidu
  have hack : gb.cpu.irq_ack = none := by have := sf.ack; rw [rr.cpu] at this; exact this
  have hidle := fun c => Cases.idle_base chunk E.law E.back w (sf.idle (by rw [rr.dma]; exact p.dma)) c
  have c := CaseHalt.case_halted chunk E.law input stop f0 s0 (q, gb, out) g inv hs hi hpw hpl hstall hph hk
    hidu hack howe hlt (Or.inr E.ticks) hidle E.quiet.vram (fun c b => E.vidle _ b (hidle c))
    (Cases.hen_flushed chunk E.law E.hdma w p.en)
    (Cases.hrq_real chunk E.law E.hdma w p.en (E.hdma.rq_flag _ (Cases.plain_rq' hpl)))
  have hg := Assembly.halted_cycle_some gb g hk hph
  refine Cases.caseOk_x chunk E.sane hx c (by have := E.ticks; omega) ?_ hx.owed
  show CaseObs.SerialOk g; rw [hg]; exact hx.serial

/-! ## The whole cycle -/

/-- **`StepKind.whole`.** -/
theorem step_whole (chunk : Bool) {input : Input} {stop : Stop} {Good Idle Owned Sane : Gb P A → Prop}
    (E : Cases.Env chunk input stop Good Idle Owned Sane) (f0 : UInt64) (s0 : Nat) (l : Final.L P A)
    (hx : Cases.InvX chunk Good Sane l) (hst : l.2.1.counters.ticks.toNat < stop.ticks.toNat) :
    Sound.CaseOk chunk input stop f0 s0 (Cases.InvX chunk Good Sane) l
      (resynced (Loop.settle chunk l.1 l.2.1).1 (whole input (Loop.settle chunk l.1 l.2.1).2 l.2.2).1,
       (whole input (Loop.settle chunk l.1 l.2.1).2 l.2.2).1, (whole input (Loop.settle chunk l.1 l.2.1).2 l.2.2).2) := by
  obtain ⟨q, gb, out⟩ := l
  obtain ⟨n, w⟩ := hx.inv.lag
  dsimp only at hst w ⊢
  have hc : q.lag.synced.toNat ≤ q.lag.cart_at.toNat ∧ q.lag.cart_at.toNat ≤ gb.counters.ticks.toNat :=
    ⟨w.sync, w.cart⟩
  have hT : gb.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18 := by
    have := hst; have := E.ticks; omega
  have hR := Final.settle_real chunk q gb hc
  rw [hR]
  have hRt : (real chunk q.lag gb).counters.ticks = gb.counters.ticks := Stop.real_ticks chunk _ _
  have hstep : (whole input (real chunk q.lag gb) out).1.counters.ticks.toNat ≤
      (real chunk q.lag gb).counters.ticks.toNat + 8 := E.step_ticks _ out (lt_of_eq_of_lt (congrArg UInt64.toNat hRt) (by omega))
  rw [hRt] at hstep
  have hsane : Sane (whole input (real chunk q.lag gb) out).1 := E.sane _ out hx.sane (lt_of_eq_of_lt (congrArg UInt64.toNat hRt) (by have := w.tick; omega))
  have sf := E.facts _ hsane
  have hreal := Final.real_resynced chunk (Loop.settle chunk q gb).1 _ sf.flag
  refine ⟨1, Nat.one_pos, ?_, fun j h1 h2 => absurd h2 (by omega), ?_⟩
  · show (real chunk _ _, _) = whole input (real chunk q.lag gb) out
    rw [hreal]
  · refine { inv := CaseObs.resynced_inv E.quiet E.obs _ _ _ sf.good (by omega) sf.clock sf.apu,
             sane := ?_, serial := sf.serial, owed := ?_ }
    · show Sane (real chunk _ _); rw [hreal]; exact hsane
    · show (0 : UInt64).toNat ≤ _; exact Nat.zero_le _

/-! ## From the cases to the theorem, with the loop head's `ticks < next_event` -/

/-- `Sound.Cases`, with each step also told that the loop head left the next event ahead. -/
structure CasesL (chunk : Bool) (blk : Blk P A) (input : Input) (stop : Stop) (f0 : UInt64) (s0 : Nat)
    (I : Final.L P A → Prop) : Prop where
  obs_inv : ∀ l, I l → I (Final.obs chunk stop l)
  obs_real : ∀ l, I l → real chunk (Final.obs chunk stop l).1.lag (Final.obs chunk stop l).2.1 =
    real chunk l.1.lag l.2.1 ∧ (Final.obs chunk stop l).2.2 = l.2.2
  obs_lt : ∀ l, I l →
    (Final.obs chunk stop l).2.1.counters.ticks.toNat < (Final.obs chunk stop l).1.next_event.toNat
  stop_eq : ∀ l, I l → should_stop (Final.obs chunk stop l).2.1 (Final.obs chunk stop l).2.2 stop f0 s0 =
    should_stop (real chunk (Final.obs chunk stop l).1.lag (Final.obs chunk stop l).2.1)
      (Final.obs chunk stop l).2.2 stop f0 s0
  step : ∀ l r, I l → l.2.1.counters.ticks.toNat < l.1.next_event.toNat →
    should_stop l.2.1 l.2.2 stop f0 s0 = false →
    Sound.StepKind chunk blk l.1 l.2.1 input l.2.2 stop r → Sound.CaseOk chunk input stop f0 s0 I l r

theorem step_caseL (chunk : Bool) (blk : Blk P A) (input : Input) (stop : Stop) (f0 : UInt64)
    (s0 : Nat) (I : Final.L P A → Prop) (c : CasesL chunk blk input stop f0 s0 I) (l : Final.L P A)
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
  have hlt := c.obs_lt l hl
  obtain ⟨e1, e2⟩ := c.obs_real l hl
  generalize Final.obs chunk stop l = o at hi hs e1 e2 hlt ⊢
  have hk0 := Sound.step_kind chunk blk o.1 o.2.1 input o.2.2 stop
  generalize step chunk blk o.1 o.2.1 input o.2.2 stop = r at hk0 ⊢
  obtain ⟨k, hk, hreal, hbet, hinv⟩ := c.step o r hi hlt hs hk0
  refine ⟨k, hk, ?_, ?_, hinv⟩
  · rw [hreal, e1, e2]
  · intro j hj0 hjk
    have := hbet j hj0 hjk
    rw [e1, e2] at this
    exact this

theorem sound_of_casesL (chunk : Bool) (blk : Blk P A) (input : Input) (stop : Stop) (f0 : UInt64)
    (s0 : Nat) (I : Final.L P A → Prop) (c : CasesL chunk blk input stop f0 s0 I) :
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
    rw [Sound.engine_qstep, Sound.engine_obs, Sound.engine_real, Sound.engine_real]
    rw [Sound.engine_qstop, Sound.engine_obs] at hs
    exact step_caseL chunk blk input stop f0 s0 I c l hl hs

/-- **quick::run = slow_run, from `CasesL`.** -/
theorem quick_eq_cycle_of_casesL (chunk : Bool) (blk : Blk P A) (I : Final.L P A → Prop)
    (q0 : Quick) (gb : Gb P A) (input : Input) (out : Output) (stop : Stop) (fuel : Nat)
    (c : CasesL chunk blk input stop gb.counters.frames out.serial.length I)
    (hinit : I (resynced q0 (whole input gb out).1, (whole input gb out).1, (whole input gb out).2))
    (hflag : tail (whole input gb out).1 = (whole input gb out).1)
    (hcart : ∀ l, I l → l.1.lag.synced.toNat ≤ l.1.lag.cart_at.toNat ∧
      l.1.lag.cart_at.toNat ≤ l.2.1.counters.ticks.toNat)
    (t : Gb P A × Output) (href : Final.slow_run_model gb input out stop fuel = some t) :
    Final.quick_run_model chunk blk I q0 gb input out stop fuel = some t :=
  Final.quick_run_eq_slow_run chunk blk I q0 gb input out stop fuel
    (sound_of_casesL chunk blk input stop _ _ I c) hinit hflag hcart t href

end Ratboy.Quick.Assemble
