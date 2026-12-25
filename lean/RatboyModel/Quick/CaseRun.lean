/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.Sound
/-! # quick = cycle: the `run` step (`quick_run`'s loop)

`quick_loop` runs passes of a block (`block::run`, several M-cycles) or one `quick_cycle`
M-cycle until the limit, the stop's M-cycle count, a stop point or a refusal. `loop_sim` is the
induction over its passes, generic in the loop invariant `J` and in what one pass does to the
real state (`LoopHyps`): the loop moves the real state by as many reference cycles as it adds
to the M-cycle count, and none of the states it passes is a stop point. -/

namespace Ratboy.Quick.CaseRun

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Quick.Behind Ratboy.Quick.Lib Ratboy.Quick.Loop

variable {P A : Type} [LibPpu P] [QuickApu A]

/-- What the loop head checks before it runs a pass (with `passes` the passes already run). -/
def Head (stop : Stop) (limit : UInt64) (look : Bool) (passes : Nat) (g : Gb P A) : Prop :=
  g.counters.ticks < limit ∧ g.counters.cycles < stop.cycles ∧
    ((g.cpu.phase == .fetch) = true → look = true → 0 < passes →
      ((decide (stop.opcode ≤ 0xFF) && !plain_pc g.cpu.pc) = false ∧ at_stop_pc g stop = false))

/-- The phases the loop runs passes in (it stops after a `quick_cycle` that leaves another). -/
def PhaseOk (g : Gb P A) : Prop :=
  (g.cpu.phase == .fetch || g.cpu.phase == .exec || g.cpu.phase == .interrupt) = true

theorem phaseOk_fetch {g : Gb P A} (h : g.cpu.phase = .fetch) : PhaseOk g := by
  unfold PhaseOk; rw [h]; rfl

/-- What one pass of the loop does, for a loop invariant `J`, the real state `R`, the reference
step `f` and the states `Clear` that are not stop points. -/
structure LoopHyps {S : Type} (blk : Blk P A) (stop : Stop) (limit : UInt64) (look : Bool) (m : UInt64)
    (pending : UInt8) (J : Quick → Gb P A → Prop) (R : Quick → Gb P A → S) (f : S → S)
    (Clear : S → Prop) : Prop where
  /-- A block pass of `k > 0` M-cycles. -/
  blk_step : ∀ q g passes k g', J q g → Head stop limit look passes g → g.cpu.phase = .fetch →
    blk q g m limit (stop.cycles - g.counters.cycles) pending look = (k, g') → 0 < k →
    J q g' ∧ R q g' = Sim.iter f k (R q g) ∧ (∀ j, 0 < j → j < k → Clear (Sim.iter f j (R q g))) ∧
      g'.counters.cycles.toNat = g.counters.cycles.toNat + k ∧ g'.cpu.phase = .fetch
  /-- A `quick_cycle` pass. -/
  cyc_step : ∀ q g passes q' g', J q g → Head stop limit look passes g → PhaseOk g →
    quick_cycle q g m = (true, q', g') → J q' g' ∧ R q' g' = f (R q g) ∧
      g'.counters.cycles.toNat = g.counters.cycles.toNat + 1
  /-- A refused `quick_cycle`: what it leaves (the IF cache filled, the cartridge crystal caught
  up) keeps the invariant and the real state. -/
  ref_step : ∀ q g passes q' g', J q g → Head stop limit look passes g → PhaseOk g →
    quick_cycle q g m = (false, q', g') → J q' g' ∧ R q' g' = R q g ∧
      g'.counters.cycles.toNat = g.counters.cycles.toNat
  /-- A state the loop head lets through is not a stop point. -/
  clear : ∀ q g passes, J q g → 0 < passes → Head stop limit look passes g → Clear (R q g)

theorem iter_one {S : Type} (f : S → S) (s : S) : Sim.iter f 1 s = f s := rfl

-- arithmetic in a clean context (`omega` next to `∧`/`∨` hypotheses can pull in `Classical.choice`)
theorem ar_pos {j k : Nat} (d : k < j) : 0 < j - k := by omega
theorem ar_lt {j k K : Nat} (d : k < j) (h2 : j < k + K) : j - k < K := by omega
theorem ar_K {k K : Nat} (h : k < k + K) : 0 < K := by omega
theorem ar_add {j k : Nat} (c : k ≤ j) : k + (j - k) = j := by omega
theorem ar_pass {p : Nat} (h : 0 < p) : p + 1 > 1 := by omega

/-- **The loop**, by induction over its passes. -/
theorem loop_sim {S : Type} (blk : Blk P A) (stop : Stop) (limit : UInt64) (look : Bool) (m : UInt64)
    (pending : UInt8) (J : Quick → Gb P A → Prop) (R : Quick → Gb P A → S) (f : S → S)
    (Clear : S → Prop) (H : LoopHyps blk stop limit look m pending J R f Clear) :
    ∀ (fuel passes : Nat) (q : Quick) (g : Gb P A), J q g → PhaseOk g →
      let r := quick_loop blk stop limit look m pending fuel passes q g
      J r.1 r.2 ∧ ∃ K, r.2.counters.cycles.toNat = g.counters.cycles.toNat + K ∧
        R r.1 r.2 = Sim.iter f K (R q g) ∧ (0 < K → Head stop limit look passes g) ∧
        (∀ j, 0 < j → j < K → Clear (Sim.iter f j (R q g))) := by
  intro fuel
  induction fuel with
  | zero =>
    intro passes q g hj _
    exact ⟨hj, 0, rfl, rfl, fun h => absurd h (Nat.lt_irrefl 0), fun j h1 h2 => absurd (Nat.lt_trans h1 h2) (Nat.lt_irrefl 0)⟩
  | succ fuel ih =>
    intro passes q g hj hpo
    have stay : J q g ∧ ∃ K, g.counters.cycles.toNat = g.counters.cycles.toNat + K ∧
        R q g = Sim.iter f K (R q g) ∧ (0 < K → Head stop limit look passes g) ∧
        (∀ j, 0 < j → j < K → Clear (Sim.iter f j (R q g))) :=
      ⟨hj, 0, rfl, rfl, fun h => absurd h (Nat.lt_irrefl 0), fun j h1 h2 => absurd (Nat.lt_trans h1 h2) (Nat.lt_irrefl 0)⟩
    -- after a pass that moved `k > 0` M-cycles to `(q', g')`, the rest of the loop
    have cont : ∀ (k : Nat) (q' : Quick) (g' : Gb P A), 0 < k → Head stop limit look passes g →
        J q' g' → PhaseOk g' → R q' g' = Sim.iter f k (R q g) →
        (∀ j, 0 < j → j < k → Clear (Sim.iter f j (R q g))) →
        g'.counters.cycles.toNat = g.counters.cycles.toNat + k →
        let r := quick_loop blk stop limit look m pending fuel (passes + 1) q' g'
        J r.1 r.2 ∧ ∃ K, r.2.counters.cycles.toNat = g.counters.cycles.toNat + K ∧
          R r.1 r.2 = Sim.iter f K (R q g) ∧ (0 < K → Head stop limit look passes g) ∧
          (∀ j, 0 < j → j < K → Clear (Sim.iter f j (R q g))) := by
      intro k q' g' hk hh hj' hpo' hr hc hcy
      obtain ⟨j1, K', e1, e2, e3, e4⟩ := ih (passes + 1) q' g' hj' hpo'
      refine ⟨j1, k + K', ?_, ?_, fun _ => hh, ?_⟩
      · rw [e1, hcy, Nat.add_assoc]
      · rw [e2, hr, Sim.iter_add]
      · intro j h1 h2
        rcases Nat.lt_or_ge j k with c | c
        · exact hc j h1 c
        · rcases Nat.lt_or_ge k j with d | d
          · have := e4 (j - k) (ar_pos d) (ar_lt d h2)
            rw [hr, ← Sim.iter_add, ar_add c] at this
            exact this
          · have ejk : j = k := Nat.le_antisymm d c
            subst ejk
            have hK : 0 < K' := ar_K h2
            have := H.clear q' g' (passes + 1) hj' (Nat.succ_pos _) (e3 hK)
            rw [hr] at this
            exact this
    show J (quick_loop blk stop limit look m pending (fuel + 1) passes q g).1
        (quick_loop blk stop limit look m pending (fuel + 1) passes q g).2 ∧ _
    unfold quick_loop
    by_cases c1 : (!(decide (g.counters.ticks < limit) && decide (g.counters.cycles < stop.cycles))) = true
    · rw [if_pos c1]; exact stay
    rw [if_neg c1]
    have hlim : g.counters.ticks < limit ∧ g.counters.cycles < stop.cycles := by
      cases e1 : decide (g.counters.ticks < limit) <;> cases e2 : decide (g.counters.cycles < stop.cycles) <;>
        rw [e1, e2] at c1
      all_goals first
        | exact absurd rfl c1
        | exact ⟨of_decide_eq_true e1, of_decide_eq_true e2⟩
    dsimp only
    by_cases c2 : ((g.cpu.phase == .fetch) && look && decide (passes + 1 > 1) && decide (stop.opcode ≤ 0xFF) &&
        !plain_pc g.cpu.pc) = true
    · rw [if_pos c2]; exact stay
    rw [if_neg c2]
    by_cases c3 : ((g.cpu.phase == .fetch) && look && decide (passes + 1 > 1) && at_stop_pc g stop) = true
    · rw [if_pos c3]; exact stay
    rw [if_neg c3]
    have hh : Head stop limit look passes g := by
      refine ⟨hlim.1, hlim.2, fun hf hl hp => ⟨?_, ?_⟩⟩
      · cases e : (decide (stop.opcode ≤ 0xFF) && !plain_pc g.cpu.pc)
        · rfl
        · exfalso; apply c2
          have hp' : decide (passes + 1 > 1) = true := decide_eq_true (ar_pass hp)
          rw [hf, hl, hp', Bool.and_assoc, e]; rfl
      · cases e : at_stop_pc g stop
        · rfl
        · exfalso; apply c3
          have hp' : decide (passes + 1 > 1) = true := decide_eq_true (ar_pass hp)
          rw [hf, hl, hp', e]; rfl
    -- the block pass
    by_cases hf : (g.cpu.phase == .fetch) = true
    · have hf' : g.cpu.phase = .fetch := beq_iff_eq.mp hf
      rw [if_pos hf]
      generalize hb : blk q g m limit (stop.cycles - g.counters.cycles) pending look = b
      obtain ⟨k, g1⟩ := b
      dsimp only
      by_cases hk : k > 0
      · rw [if_pos hk]
        dsimp only
        obtain ⟨a1, a2, a3, a4, a5⟩ := H.blk_step q g passes k g1 hj hh hf' hb hk
        exact cont k q g1 hk hh a1 (phaseOk_fetch a5) a2 a3 a4
      · rw [if_neg hk]
        dsimp only
        generalize hc : quick_cycle q g m = c
        obtain ⟨ok, q2, g2⟩ := c
        dsimp only
        cases ok with
        | false =>
          rw [if_pos (show (!false) = true from rfl)]
          obtain ⟨a1, a2, a4⟩ := H.ref_step q g passes q2 g2 hj hh hpo hc
          exact ⟨a1, 0, a4, a2, fun h => absurd h (Nat.lt_irrefl 0),
            fun j h1 h2 => absurd (Nat.lt_trans h1 h2) (Nat.lt_irrefl 0)⟩
        | true =>
          rw [if_neg (by decide)]
          obtain ⟨a1, a2, a4⟩ := H.cyc_step q g passes q2 g2 hj hh hpo hc
          split
          · refine ⟨a1, 1, a4, a2, fun _ => hh, fun j h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩
          · rename_i hok
            have hp2 : PhaseOk g2 := by
              unfold PhaseOk; revert hok
              cases (g2.cpu.phase == .fetch || g2.cpu.phase == .exec || g2.cpu.phase == .interrupt) <;>
                intro hok <;> first | rfl | exact absurd rfl hok
            exact cont 1 q2 g2 (Nat.succ_pos 0) hh a1 hp2 a2 (fun j h1 h2 => absurd h2 (Nat.not_lt.mpr h1)) a4
    · rw [if_neg hf]
      dsimp only
      generalize hc : quick_cycle q g m = c
      obtain ⟨ok, q2, g2⟩ := c
      dsimp only
      cases ok with
      | false =>
        rw [if_pos (show (!false) = true from rfl)]
        obtain ⟨a1, a2, a4⟩ := H.ref_step q g passes q2 g2 hj hh hpo hc
        exact ⟨a1, 0, a4, a2, fun h => absurd h (Nat.lt_irrefl 0),
          fun j h1 h2 => absurd (Nat.lt_trans h1 h2) (Nat.lt_irrefl 0)⟩
      | true =>
        rw [if_neg (by decide)]
        obtain ⟨a1, a2, a4⟩ := H.cyc_step q g passes q2 g2 hj hh hpo hc
        split
        · refine ⟨a1, 1, a4, a2, fun _ => hh, fun j h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩
        · rename_i hok
          have hp2 : PhaseOk g2 := by
            unfold PhaseOk; revert hok
            cases (g2.cpu.phase == .fetch || g2.cpu.phase == .exec || g2.cpu.phase == .interrupt) <;>
              intro hok <;> first | rfl | exact absurd rfl hok
          exact cont 1 q2 g2 (Nat.succ_pos 0) hh a1 hp2 a2 (fun j h1 h2 => absurd h2 (Nat.not_lt.mpr h1)) a4

end Ratboy.Quick.CaseRun
