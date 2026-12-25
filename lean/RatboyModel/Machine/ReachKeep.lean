/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.ReachLink
import RatboyModel.Machine.ReachCaught
import RatboyModel.Quick.BodyLaws
/-! **A cycle keeps the display unit's `Good`, the LY event near (`GoodLy.G 4`) and the run
invariant**, on the model alone, whether or not the display unit draws (nothing about `render`),
with `Good` at the entry of each of its T-cycle runs (`Reach.RunsGood`). The case structure is
`ReachCycle.m_cycle_run_inv`'s; the display facts there come from the specification's link, here from
a walk of the M-cycle. -/

namespace Ratboy.Machine.ReachRun

open Ratboy.Gb Ratboy.Ppu Ratboy.Ppu.GoodPpu Ratboy.Machine Ratboy.Machine.Link Ratboy.Quick.BodyWalk
open Ratboy.Machine.ReachFrozen
open Ratboy.Quick.Behind (ROOM)

/-! ## The display unit through an HDMA M-cycle -/

/-- `v` keeps `Good` and `GoodLy.G 4` of `u`, from a clock past 2, the clock moving by at most `n`. -/
def Ku (n : Nat) (u v : Ppu.Unit) : Prop :=
  Good u → GoodLy.G 4 u → 2 ≤ u.ppu.cc.toNat → u.ppu.cc.toNat + n + 8 < ROOM →
    Good v ∧ GoodLy.G 4 v ∧ u.ppu.cc.toNat ≤ v.ppu.cc.toNat ∧ v.ppu.cc.toNat ≤ u.ppu.cc.toNat + n

theorem Ku.trans {a b : Nat} {u v w : Ppu.Unit} (x : Ku a u v) (y : Ku b v w) : Ku (a + b) u w :=
  fun g l t r => by
    obtain ⟨g1, l1, c1, c2⟩ := x g l t (by omega)
    obtain ⟨g2, l2, c3, c4⟩ := y g1 l1 (by omega) (by omega)
    exact ⟨g2, l2, by omega, by omega⟩

theorem Ku.mono {a b : Nat} {u v : Ppu.Unit} (x : Ku a u v) (le : a ≤ b) : Ku b u v :=
  fun g l t r => by
    obtain ⟨g1, l1, c1, c2⟩ := x g l t (by omega)
    exact ⟨g1, l1, c1, by omega⟩

theorem Ku.t0 {u v w : Ppu.Unit} (x : Ku 0 u v) (y : Ku 0 v w) : Ku 0 u w :=
  (x.trans y).mono (Nat.le_refl _)

theorem ku_refl (u : Ppu.Unit) : Ku 0 u u := fun g l _ _ => ⟨g, l, Nat.le_refl _, Nat.le_refl _⟩

theorem ku_of {u v : Ppu.Unit}
    (f : Good u → u.ppu.cc.toNat + 8 < ROOM → 2 ≤ u.ppu.cc.toNat → GoodLy.G 4 u →
      Good v ∧ GoodLy.G 4 v ∧ v.ppu.cc.toNat = u.ppu.cc.toNat) : Ku 0 u v := fun g l t r => by
  obtain ⟨a, b, e⟩ := f g (by omega) t l
  exact ⟨a, b, by omega, by omega⟩

/-- Copied from `Quick/BodyLaws.lean` (`op_keeps`, private there). -/
private theorem op_keeps' {k c : Nat} (hc : c + 8 < ROOM) {u v : Ppu.Unit} (e : Op u v)
    (h : Good u ∧ GoodLy.G k u ∧ u.ppu.cc.toNat = c) : Good v ∧ GoodLy.G k v ∧ v.ppu.cc.toNat = c := by
  obtain ⟨g, l, cc⟩ := h
  have room : u.ppu.cc.toNat + 8 < ROOM := by omega
  have o := Reach.unit_cc
  have fin : ∀ w : Ppu.Unit, Good w → GoodLy.G k w → DmaPpu.cc w = DmaPpu.cc u →
      Good w ∧ GoodLy.G k w ∧ w.ppu.cc.toNat = c := fun w a b e =>
    ⟨a, b, (congrArg UInt64.toNat e).trans cc⟩
  cases e
  case irq_lines => exact fin _ (good_irq_lines _ g) (GoodLy.G_irq_lines _ l) (o.irq_lines _)
  case take_hdma => exact fin _ (good_take_hdma_request _ g) (GoodLy.G_take_hdma_request _ l) (o.take_hdma _)
  case dma_write i x => exact fin _ (good_dma_write _ _ _ g) (GoodLy.G_dma_write _ _ _ l) (o.dma_write _ _ _)
  case set_compat on => exact fin _ (good_set_compat _ _ g) (GoodLy.G_set_compat _ _ l) (o.set_compat _ _)
  case set_stopped on => exact fin _ (good_set_stopped _ _ g) (GoodLy.G_set_stopped _ _ l) (o.set_stopped _ _)
  case set_oam v => exact fin _ (good_set_oam _ _ g) (GoodLy.G_set_oam _ _ l) (o.set_oam _ _)
  case disable_hdma => exact fin _ (good_disable_hdma _ g room) (GoodLy.G_disable_hdma _ l) (o.disable_hdma _)
  case enable_hdma => exact fin _ (good_enable_hdma _ g room) (GoodLy.G_enable_hdma _ g room l) (o.enable_hdma _)
  case read a => exact fin _ (good_read _ _ g room) (GoodLy.G_read _ _ g room l) (o.read _ _)
  case oam_bug a x => exact fin _ (good_oam_bug _ _ _ g room) (GoodLy.G_oam_bug _ _ _ g room l) (o.oam_bug _ _ _)
  case hdma_period => exact fin _ (good_hdma_period _ g room) (GoodLy.G_hdma_period _ g room l) (o.hdma_period _)
  case set_oam_dma on =>
    exact fin _ (good_set_oam_dma _ _ g room) (GoodLy.G_set_oam_dma _ _ g room l) (o.set_oam_dma _ _)
  case oam_read_blocked =>
    exact fin _ (good_oam_read_blocked _ g room) (GoodLy.G_oam_read_blocked _ g room l) (o.oam_read_blocked _)
  case oam_write_blocked =>
    exact fin _ (good_oam_write_blocked _ g room) (GoodLy.G_oam_write_blocked _ g room l)
      (o.oam_write_blocked _)

theorem ku_op {u v : Ppu.Unit} (e : Op u v) : Ku 0 u v :=
  ku_of fun g r _ l => op_keeps' (c := u.ppu.cc.toNat) r e ⟨g, l, rfl⟩

theorem ku_hip (u : Ppu.Unit) (b : Bool) : Ku 0 u (DmaPpu.set_hdma_in_progress u b) :=
  ku_of fun g _ _ l => ⟨good_set_hdma_in_progress _ _ g, GoodLy.G_set_hdma_in_progress _ _ l,
    congrArg UInt64.toNat (Reach.unit_cc.set_hdma_in_progress _ _)⟩

theorem ku_write (u : Ppu.Unit) (a : UInt16) (v : UInt8) : Ku 0 u (PpuPort.write u a v) :=
  ku_of fun g r t l => ⟨good_write _ _ _ g r (fun _ => t) l,
    (Nat.max_eq_left (show 2 ≤ 4 by decide)) ▸ GoodLy.G_write _ _ _ g r l,
    congrArg UInt64.toNat (Reach.unit_cc.write _ _ _)⟩

theorem ku_sync (u : Ppu.Unit) (n : UInt8) (hn : n.toNat ≤ 2) : Ku 0 u (PpuPort.sync_ahead u n) :=
  ku_of fun g r _ l => ⟨good_sync_ahead _ _ g r hn,
    (Nat.max_eq_left (show 2 ≤ 4 by decide)) ▸ GoodLy.G_sync_ahead _ _ g r hn l,
    congrArg UInt64.toNat (Reach.unit_cc.sync_ahead _ _)⟩

theorem ku_steps {d : Nat} {u v : Ppu.Unit} (s : ReachG.Steps d u v) : Ku (2 * d) u v := fun g l t r => by
  obtain ⟨b, k, c1, c2⟩ := s g (by omega)
  exact ⟨b, (k 4 l).mono (by omega), by omega, by omega⟩

section Generic
variable {A : Type} [MachineApu A]
set_option linter.unusedSectionVars false

/-- `Ku` of the display units. -/
abbrev Kp (n : Nat) (x y : Gb Ppu.Unit A) : Prop := Ku n x.ppu y.ppu

theorem kp_walk : Walk (Kp (A := A) 0) where
  trans x y := Ku.t0 x y
  frame g g' p _ _ _ _ _ _ _ := by show Ku 0 g.ppu g'.ppu; rw [p]; exact ku_refl _
  ppu g p e := ku_op e
  serial g _ _ := ku_refl _

theorem kp_sync : Sync (Kp (A := A) 0) := fun _ _ hn => ku_sync _ _ hn

theorem kp_run2 (g : Gb Ppu.Unit A) : Kp 4 g (Clock.run_t 2 g) :=
  (ku_steps (ReachG.run2 g)).mono (by split <;> decide)

theorem kp_run4 (g : Gb Ppu.Unit A) : Kp 8 g (Clock.run_t 4 g) :=
  (ku_steps (ReachG.run4 g)).mono (by split <;> decide)

theorem kp_step_during (g : Gb Ppu.Unit A) (s : UInt16) (v : UInt8) :
    Kp 0 g (Dma.step_during_hdma g s v) := by
  have W := kp_walk (A := A)
  unfold Dma.step_during_hdma
  split
  · exact w_refl W _
  dsimp only
  refine W.trans (w_advance W g) ?_
  generalize Dma.advance g = h
  split
  · unfold Dma.hdma_oam_write
    dsimp only
    split
    · exact W.ppu _ _ (.set_oam _ _)
    · fr W
  split
  · exact w_finish_dma W h
  · exact w_refl W _

theorem kp_copy_byte (g : Gb Ppu.Unit A) (b : Bool) : Kp 0 g (Gb.Hdma.copy_byte g b) := by
  have W := kp_walk (A := A)
  let g1 : Gb Ppu.Unit A := { g with hdma := { g.hdma with src := g.hdma.src + 1 } }
  have k : Kp 0 g (if b then Dma.step_during_hdma g1 g.hdma.src (Gb.Hdma.read_source g g.hdma.src)
      else g1) := by
    have k1 : Kp 0 g g1 := ku_refl _
    split
    · exact W.trans k1 (kp_step_during _ _ _)
    · exact k1
  exact Ku.t0 k (ku_write _ _ _)

theorem kp_copy_if (g : Gb Ppu.Unit A) (b : Bool) : Kp 0 g (Gb.Hdma.copy_if g b) := by
  unfold Gb.Hdma.copy_if
  split
  · exact kp_copy_byte g b
  · exact ku_refl _

theorem kp_copy_window (g : Gb Ppu.Unit A) : Kp 8 g (Gb.Hdma.copy_window g) := by
  unfold Gb.Hdma.copy_window
  split
  · exact ((kp_run4 g).trans (kp_copy_if (Clock.run_t 4 g) true)).mono (by decide)
  · exact (((kp_run2 g).trans (kp_copy_if (Clock.run_t 2 g) false)).trans
      ((kp_run2 _).trans (kp_copy_if _ true))).mono (by decide)

theorem kp_finish (g : Gb Ppu.Unit A) : Kp 0 g (Gb.Hdma.finish g) := by
  show Ku 0 g.ppu (Gb.Hdma.finish g).ppu
  unfold Gb.Hdma.finish Gb.Hdma.switch_off Gb.Hdma.take_request
  dsimp only
  split
  · split
    · exact Ku.t0 (Ku.t0 (ku_op (.take_hdma _)) (ku_hip _ _)) (ku_op (.disable_hdma _))
    · exact Ku.t0 (ku_op (.take_hdma _)) (ku_hip _ _)
  · exact Ku.t0 (ku_op (.take_hdma _)) (ku_hip _ _)

theorem kp_bytes_done (g : Gb Ppu.Unit A) : Kp 0 g (Clock.bytes_done g) := by
  have s : Kp 0 g (Clock.shorten_pause g) := by
    show Ku 0 g.ppu (Clock.shorten_pause g).ppu
    unfold Clock.shorten_pause
    split <;> exact ku_refl _
  unfold Clock.bytes_done
  dsimp only
  generalize Clock.shorten_pause g = h at s
  split
  · exact Ku.t0 s (kp_finish h)
  · exact s

theorem kp_window (g : Gb Ppu.Unit A) : Kp 8 g (Clock.window g) := by
  have c : Kp 8 g (Gb.Hdma.copy_cycle g).1 := kp_copy_window g
  unfold Clock.window
  generalize Gb.Hdma.copy_cycle g = q at c ⊢
  obtain ⟨h, done⟩ := q
  dsimp only at c ⊢
  split
  · exact (c.trans (kp_bytes_done h)).mono (Nat.le_refl _)
  · exact c

theorem kp_service_fetch (g : Gb Ppu.Unit A) : Kp 0 g (Clock.service_fetch g).1 := by
  have W := kp_walk (A := A)
  unfold Clock.service_fetch
  split
  · exact ku_refl _
  · split
    · exact w_cpu_read W _ _
    · exact ku_refl _

/-- A service's start, up to the window. -/
theorem kp_pre (y : Gb Ppu.Unit A) :
    Kp 0 y (Gb.Hdma.start (Clock.service_fetch (Dma.«begin» (Clock.count_fetch y))).1
      (Clock.service_fetch (Dma.«begin» (Clock.count_fetch y))).2) := by
  have W := kp_walk (A := A)
  have f : Kp 0 y (Dma.«begin» (Clock.count_fetch y)) :=
    W.trans (by show Ku 0 y.ppu (Clock.count_fetch y).ppu
                unfold Clock.count_fetch; split <;> exact ku_refl _) (w_begin W _)
  exact Ku.t0 (W.trans f (kp_service_fetch _)) (ku_hip _ _)

/-- **An HDMA M-cycle that does not resume the CPU keeps the display invariant.** -/
theorem kp_hdma (y : Gb Ppu.Unit A) (nr : y.hdma.copying = true → y.hdma.resume = false) :
    Kp 8 y (Clock.m_cycle_hdma y) := by
  unfold Clock.m_cycle_hdma
  by_cases c : y.hdma.copying = true
  · rw [if_pos c]
    unfold Clock.hdma_cycle
    rw [nr c, if_neg Bool.false_ne_true]
    split
    · exact ((kp_run4 y).trans (kp_finish (Clock.run_t Clock.M_T y))).mono (Nat.le_refl _)
    · exact kp_window y
  · rw [if_neg c]
    show Kp 8 y (Clock.window (Gb.Hdma.start (Clock.service_fetch (Dma.«begin» (Clock.count_fetch y))).1
      (Clock.service_fetch (Dma.«begin» (Clock.count_fetch y))).2))
    exact (Ku.trans (kp_pre y) (kp_window _)).mono (by decide)

theorem window_runs (w : Gb Ppu.Unit A) (g : Good w.ppu) (l : GoodLy.G 4 w.ppu) (t : 2 ≤ w.ppu.ppu.cc.toNat)
    (r : w.ppu.ppu.cc.toNat + 16 < ROOM) : Reach.WindowRuns w :=
  ⟨g, fun _ => ((kp_run2 w).trans (kp_copy_if (Clock.run_t 2 w) false) g l t (by omega)).1⟩

/-- **`Good` at the runs of an HDMA M-cycle that does not resume the CPU.** -/
theorem hdma_runs (y : Gb Ppu.Unit A) (nr : y.hdma.copying = true → y.hdma.resume = false)
    (g : Good y.ppu) (l : GoodLy.G 4 y.ppu) (t : 2 ≤ y.ppu.ppu.cc.toNat)
    (r : y.ppu.ppu.cc.toNat + 16 < ROOM) : Reach.HdmaRuns y := by
  unfold Reach.HdmaRuns
  by_cases c : y.hdma.copying = true
  · rw [if_pos c, if_neg (by rw [nr c]; exact Bool.false_ne_true)]
    split
    · exact g
    · exact window_runs y g l t r
  · rw [if_neg c]
    obtain ⟨g1, l1, c1, c2⟩ := kp_pre y g l t (by omega)
    exact window_runs _ g1 l1 (by omega) (by omega)

/-! ## The body -/

/-- Copied from `Quick/BodyLaws.lean` (`rg_walk`, private there). -/
private theorem rg_walk' (k c : Nat) (hc : c + 8 < ROOM) : Walk (Ratboy.Quick.BodyLaws.Rg (A := A) k c) where
  trans x y := ⟨y.1.trans x.1, fun h => y.2 (x.2 h)⟩
  frame g g' p _ _ _ _ _ _ d := ⟨d, fun h => by rw [p]; exact h⟩
  ppu g p e := ⟨rfl, op_keeps' hc e⟩
  serial g s _ := ⟨rfl, id⟩

/-- Copied from `Quick/BodyLaws.lean` (`rg_sync`, private there). -/
private theorem rg_sync' (k c : Nat) (hc : c + 8 < ROOM) (two : 2 ≤ k) :
    Sync (Ratboy.Quick.BodyLaws.Rg (A := A) k c) :=
  fun g n hn => ⟨rfl, fun ⟨a, l, cc⟩ => by
    have room : g.ppu.ppu.cc.toNat + 8 < ROOM := by omega
    refine ⟨good_sync_ahead _ _ a room hn, ?_, (congrArg UInt64.toNat (Reach.unit_cc.sync_ahead _ _)).trans cc⟩
    exact (Nat.max_eq_left two) ▸ GoodLy.G_sync_ahead _ _ a room hn l⟩

/-- Copied from `Quick/BodyLaws.lean` (`rg_writes`, private there; `good_write` in place of
`Laws.write`). -/
private theorem rg_writes' (c : Nat) (hc : c + 8 < ROOM) (two : 2 ≤ c) :
    Writes (Ratboy.Quick.BodyLaws.Rg (A := A) 4 c) where
  write g a v := ⟨rfl, fun ⟨x, l, cc⟩ => by
    have room : g.ppu.ppu.cc.toNat + 8 < ROOM := by omega
    refine ⟨good_write _ _ _ x room (fun _ => by omega) l, ?_,
      (congrArg UInt64.toNat (Reach.unit_cc.write _ _ _)).trans cc⟩
    exact (Nat.max_eq_left (show 2 ≤ 4 by decide)) ▸ GoodLy.G_write _ _ _ x room l⟩
  other g g' p _ d := ⟨d, fun h => by rw [p]; exact h⟩

/-- **The body keeps the display invariant at its clock**: keeping the speed, `GoodLy.G 4`;
switching it, `GoodLy.G 8` (`BodyLaws.good_body`'s walk). -/
theorem body_keeps (g : Gb Ppu.Unit A) (ok : Good g.ppu) (pre : Ratboy.Quick.BodyLaws.Pre g) :
    ((Clock.m_cycle_body g {}).1.double_speed = g.double_speed ∧ Good (Clock.m_cycle_body g {}).1.ppu ∧
        GoodLy.G 4 (Clock.m_cycle_body g {}).1.ppu ∧
        (Clock.m_cycle_body g {}).1.ppu.ppu.cc.toNat = g.ppu.ppu.cc.toNat) ∨
      ((Clock.m_cycle_body g {}).1.double_speed ≠ g.double_speed ∧ Good (Clock.m_cycle_body g {}).1.ppu ∧
        GoodLy.G 8 (Clock.m_cycle_body g {}).1.ppu ∧
        (Clock.m_cycle_body g {}).1.ppu.ppu.cc.toNat = g.ppu.ppu.cc.toNat ∧ 2 ≤ g.ppu.ppu.cc.toNat) := by
  have hc := pre.room
  have inv : Reach.Inv (Clock.dmg_early_wake (Clock.prologue g)) :=
    Reach.early_keeps _ (Reach.prologue_keeps _ pre.inv)
  have start : ∀ k, GoodLy.G k g.ppu →
      Good g.ppu ∧ GoodLy.G k g.ppu ∧ g.ppu.ppu.cc.toNat = g.ppu.ppu.cc.toNat :=
    fun _ l => ⟨ok, l, rfl⟩
  by_cases cap : Link.Flip.Capable (woken g)
  · have calm := Link.Flip.capable_calm (woken g) inv.step inv.ack cap
    have nw : ∀ (R : Gb Ppu.Unit A → Gb Ppu.Unit A → Prop), ¬(Clock.prologue g).stall > 0 →
        ∀ a v, (woken g).next = .write a v → Writes R ∧ Sync R := fun _ _ a v h => absurd h (calm.1 a v)
    by_cases ds : (Clock.m_cycle_body g {}).1.double_speed = g.double_speed
    · rcases w_body (rg_walk' 4 _ hc) g {} (nw _) (.inl calm.2) with x | ⟨_, h, x, f⟩
      · exact .inl ⟨ds, x.2 (start 4 pre.ly)⟩
      · rw [f.2.1, x.1] at ds
        exact absurd ds (by cases g.double_speed <;> decide)
    · obtain ⟨n, two⟩ := pre.near ds
      rcases w_body (rg_walk' 0 _ hc) g {} (nw _) (.inl calm.2) with x | ⟨_, h, x, f⟩
      · exact absurd x.1 ds
      · have k := x.2 (start 0 n)
        have room : h.ppu.ppu.cc.toNat + 8 < ROOM := by have := k.2.2; omega
        refine .inr ⟨ds, ?_, ?_, ?_, two⟩
        · rw [f.1]
          exact good_set_double_speed _ _ k.1 room (by have := k.2.2; omega) k.2.1
        · rw [f.1]
          exact GoodLy.G_switch _ _ k.1 room
        · rw [f.1]
          exact (congrArg UInt64.toNat (Reach.unit_cc.set_double_speed _ _)).trans k.2.2
  · have S := rg_sync' (A := A) 4 _ hc (by decide)
    have hw : ¬(Clock.prologue g).stall > 0 → ∀ a v, (woken g).next = .write a v →
        Writes (Ratboy.Quick.BodyLaws.Rg (A := A) 4 g.ppu.ppu.cc.toNat) ∧
          Sync (Ratboy.Quick.BodyLaws.Rg (A := A) 4 g.ppu.ppu.cc.toNat) :=
      fun _ a v h => by
        by_cases young : g.ppu.ppu.cc.toNat < 2
        · exact absurd h ((pre.young young).1 a v)
        · exact ⟨rg_writes' _ hc (by omega), S⟩
    rcases w_body (rg_walk' 4 _ hc) g {} hw (.inr S) with x | ⟨st, _⟩
    · exact .inl ⟨x.1, x.2 (start 4 pre.ly)⟩
    · exact absurd st cap

/-- The prologue keeps the display invariant. -/
theorem prologue_good (g : Gb Ppu.Unit A) (ok : Good g.ppu) (l : GoodLy.G 4 g.ppu)
    (hc : g.ppu.ppu.cc.toNat + 8 < ROOM) : Good (Clock.prologue g).ppu :=
  ((w_prologue (rg_walk' 4 _ hc) g).2 ⟨ok, l, rfl⟩).1

/-- A body the CPU does not run keeps the speed. -/
theorem noran_ds (g : Gb Ppu.Unit A) (out : Gb.Output) (hr : (Clock.m_cycle_body g out).2.2 = false) :
    (Clock.m_cycle_body g out).1.double_speed = g.double_speed := by
  rw [body_unfold] at hr ⊢
  split at hr
  · rename_i c; rw [if_pos c]; exact ds_prologue g
  · rename_i c
    rw [if_neg c]
    split at hr
    · cases hr
    · rename_i s
      rw [if_neg s]
      split at hr
      · rename_i v; rw [if_pos v]; exact (early_facts _).2.2.2.trans (ds_prologue g)
      · cases hr

/-- The body's state does not depend on what the output already holds. -/
theorem body_state (g : Gb Ppu.Unit A) (o : Gb.Output) :
    (Clock.m_cycle_body g o).1 = (Clock.m_cycle_body g {}).1 ∧
      (Clock.m_cycle_body g o).2.2 = (Clock.m_cycle_body g {}).2.2 := by
  rw [body_unfold, body_unfold]
  by_cases c1 : (Clock.prologue g).hdma.copying = true
  · rw [if_pos c1, if_pos c1]; exact ⟨rfl, rfl⟩
  rw [if_neg c1, if_neg c1]
  by_cases c2 : (Clock.prologue g).stall > 0
  · rw [if_pos c2, if_pos c2]; exact ⟨rfl, rfl⟩
  rw [if_neg c2, if_neg c2]
  by_cases c3 : Clock.serves (Clock.dmg_early_wake (Clock.prologue g)) = true
  · rw [if_pos c3, if_pos c3]; exact ⟨rfl, rfl⟩
  · rw [if_neg c3, if_neg c3]
    dsimp only
    exact ⟨cpu_access_state (Clock.dmg_early_wake (Clock.prologue g)) o {}, rfl⟩

end Generic

/-! ## The powered M-cycle -/

/-- **The powered M-cycle keeps `Good`, `GoodLy.G 4` and the run invariant's clock parts**, with
`Good` at the entry of its T-cycle runs, on the model, whether or not the display unit draws. -/
theorem m_cycle_keeps (zm : Gb Ppu.Unit Ratboy.Apu.Apu) (inv : Reach.Inv zm) (h : RunInv zm)
    (good : Good zm.ppu) (ly : GoodLy.G 4 zm.ppu) (room : zm.ppu.ppu.cc.toNat + 24 < ROOM) :
    Reach.MCycleRuns zm ∧ Good (Clock.m_cycle zm {}).1.ppu ∧ GoodLy.G 4 (Clock.m_cycle zm {}).1.ppu ∧
      2 ≤ (Clock.m_cycle zm {}).1.ppu.ppu.cc.toNat ∧ StopG (Clock.m_cycle zm {}).1 := by
  suffices k : (if (Clock.m_cycle_body zm {}).2.2 then Good (Clock.m_cycle_body zm {}).1.ppu
      else Good (Clock.prologue zm).ppu ∧ Reach.HdmaRuns (Clock.m_cycle_body zm {}).1) ∧
      Good (Clock.m_cycle zm {}).1.ppu ∧ GoodLy.G 4 (Clock.m_cycle zm {}).1.ppu ∧
      2 ≤ (Clock.m_cycle zm {}).1.ppu.ppu.cc.toNat ∧ StopG (Clock.m_cycle zm {}).1 by
    refine ⟨?_, k.2⟩
    unfold Reach.MCycleRuns
    intro out
    rw [(body_state zm out).1, (body_state zm out).2]
    exact k.1
  have pre : Ratboy.Quick.BodyLaws.Pre zm :=
    { room := by omega, ly := ly, inv := inv, young := young_calm zm inv h, near := near_model zm inv h }
  have bk := body_keeps zm good pre
  have em : (Clock.m_cycle zm {}).1 = Clock.m_cycle_tail
      (if (Clock.m_cycle_body zm {}).2.2 then Clock.run_t Clock.M_T (Clock.m_cycle_body zm {}).1
        else Clock.m_cycle_hdma (Clock.m_cycle_body zm {}).1) := rfl
  -- the tail sets the halt flag only
  have tail : ∀ y : Gb Ppu.Unit Ratboy.Apu.Apu, Good y.ppu → GoodLy.G 4 y.ppu → 2 ≤ y.ppu.ppu.cc.toNat →
      (y.cpu.phase = .exec ∧ y.cpu.opcode = 0x10 → GoodLy.G 0 y.ppu) →
      Good (Clock.m_cycle_tail y).ppu ∧ GoodLy.G 4 (Clock.m_cycle_tail y).ppu ∧
        2 ≤ (Clock.m_cycle_tail y).ppu.ppu.cc.toNat ∧ StopG (Clock.m_cycle_tail y) := by
    intro y g l t s
    have cc : (Clock.m_cycle_tail y).ppu.ppu.cc.toNat = y.ppu.ppu.cc.toNat :=
      congrArg UInt64.toNat (Reach.unit_cc.set_halted y.ppu _)
    refine ⟨good_set_halted _ _ g, GoodLy.G_set_halted _ _ l, by rw [cc]; exact t,
      fun hx => ⟨?_, by rw [cc]; exact t⟩⟩
    exact GoodLy.G_set_halted _ _ (s hx)
  rw [em, show Clock.M_T = 4 from rfl]
  cases hr : (Clock.m_cycle_body zm {}).2.2
  · -- a transfer's M-cycle
    rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
    have gp := prologue_good zm good ly (by omega)
    have nf := noran_ds zm {} hr
    have two : 2 ≤ zm.ppu.ppu.cc.toNat :=
      young_runs zm h (by rw [Link.Real.body_runs_real]; exact hr)
    obtain ⟨g4, l4, c4⟩ : Good (Clock.m_cycle_body zm {}).1.ppu ∧
        GoodLy.G 4 (Clock.m_cycle_body zm {}).1.ppu ∧
        (Clock.m_cycle_body zm {}).1.ppu.ppu.cc.toNat = zm.ppu.ppu.cc.toNat := by
      rcases bk with ⟨_, b⟩ | ⟨d, _⟩
      · exact b
      · exact absurd nf d
    have hstop := fun hx => hdma_stop zm {} h.cpy hr hx
    have hcop := body_copying zm {}
    generalize hb : (Clock.m_cycle_body zm {}).1 = b at g4 l4 c4 nf hstop hcop
    by_cases cr : b.hdma.copying = true ∧ b.hdma.resume = true
    · -- resuming the CPU's instruction
      have e1 : Clock.m_cycle_hdma b = Clock.resume_cycle b := by
        unfold Clock.m_cycle_hdma Clock.hdma_cycle
        rw [if_pos cr.1, if_pos cr.2]
      have e2 : Clock.resume_cycle b = if (resumeY b).cpu.phase == .stopped then resumeY b
          else Clock.run_t 4 (Clock.complete_cpu (resumeY b) (resumeY b).hdma.fetched) := rfl
      have e3 : Reach.HdmaRuns b = if (resumeY b).cpu.phase == .stopped then Good b.ppu
          else Good (Clock.complete_cpu (resumeY b) (resumeY b).hdma.fetched).ppu := by
        unfold Reach.HdmaRuns
        rw [if_pos cr.1, if_pos cr.2]
        rfl
      have yc : (resumeY b).cpu = b.cpu := by
        unfold resumeY
        split
        · exact (begin_fz _).cpu
        · rfl
      have ky : Kp 0 b (resumeY b) := by
        unfold resumeY
        split
        · exact w_begin (kp_walk (A := Ratboy.Apu.Apu))
            { b with hdma := { b.hdma with resume := false, copying := false } }
        · exact ku_refl _
      obtain ⟨gy, ly', cy1, cy2⟩ := ky g4 l4 (by omega) (by omega)
      rw [e1, e2, e3]
      by_cases st : (resumeY b).cpu.phase = .stopped
      · have t : ((resumeY b).cpu.phase == .stopped) = true := by rw [st]; rfl
        rw [t, if_pos rfl, if_pos rfl]
        exact ⟨⟨gp, g4⟩, tail _ gy ly' (by omega) (fun hx => absurd (st.symm.trans hx.1) (by decide))⟩
      · have t : ((resumeY b).cpu.phase == .stopped) = false := by
          cases hp : (resumeY b).cpu.phase <;> first | rfl | exact absurd hp st
        rw [t, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
        -- the CPU cannot switch the speed: it was not at STOP when the transfer took it
        have ncap : ¬ Link.Flip.Capable (resumeY b).cpu := by
          intro cap
          obtain ⟨pc, bx⟩ := hcop cr.1
          rw [yc, bx] at cap
          rw [yc, bx] at st
          have zc : zm.hdma.copying = true := (prologue_copying zm).symm.trans pc
          obtain ⟨p1, p2, _⟩ := prologue_cap zm cap
          rcases cap with c1 | ⟨c1, c2⟩
          · exact st c1
          · exact h.cpy zc ⟨p1.symm.trans c1, p2.symm.trans c2⟩
        have kc : Kp 0 (resumeY b) (Clock.complete_cpu (resumeY b) (resumeY b).hdma.fetched) := by
          rcases w_complete (kp_walk (A := Ratboy.Apu.Apu)) (resumeY b) (resumeY b).hdma.fetched (resumeY b).cpu
              (resumeY b).cpu.joypad_held rfl (.inr (kp_sync (A := Ratboy.Apu.Apu))) with x | ⟨c, _⟩
          · exact x
          · exact absurd c ncap
        obtain ⟨gc, lc, cc1, cc2⟩ := kc gy ly' (by omega) (by omega)
        have low := ReachG.run_low _ gc (by omega)
        exact ⟨⟨gp, gc⟩, tail _ low.1 ((low.2.1 4 lc).mono (by decide)) (by have := low.2.2.1; omega)
          (fun _ => low.2.1 4 lc)⟩
    · -- a service or a window: the CPU is not at STOP
      have nr : b.hdma.copying = true → b.hdma.resume = false := fun c => by
        cases e : b.hdma.resume
        · rfl
        · exact absurd ⟨c, e⟩ cr
      obtain ⟨gk, lk, ck1, ck2⟩ := kp_hdma b nr g4 l4 (by omega) (by omega)
      refine ⟨⟨gp, hdma_runs b nr g4 l4 (by omega) (by omega)⟩, tail _ gk lk (by omega) (fun hx => ?_)⟩
      exfalso
      obtain ⟨pc, rr, xe⟩ := hstop hx
      rw [← xe] at pc rr
      exact cr ⟨pc, rr⟩
  · -- the CPU's M-cycle
    rw [if_pos rfl, if_pos rfl]
    rcases bk with ⟨_, g4, l4, c4⟩ | ⟨fl, g8, l8, c8, two⟩
    · have low := ReachG.run_low (Clock.m_cycle_body zm {}).1 g4 (by omega)
      exact ⟨g4, tail _ low.1 ((low.2.1 4 l4).mono (by decide)) (by have := low.2.2.1; omega)
        (fun _ => low.2.1 4 l4)⟩
    · have low := ReachG.run_low (Clock.m_cycle_body zm {}).1 g8 (by omega)
      refine ⟨g8, tail _ low.1 (low.2.1 8 l8) (by have := low.2.2.1; omega) (fun hx => ?_)⟩
      exfalso
      have st := flip_stopped zm {} fl
      have q : (Clock.run_t 4 (Clock.m_cycle_body zm {}).1).cpu.phase = .exec := hx.1
      rw [(run_t_fz _ _).cpu, st] at q
      cases q

#print axioms m_cycle_keeps

/-! ## The whole cycle -/

/-- **`Gb::cycle` keeps `Good`, `GoodLy.G 4` and the run invariant, with `Good` at the entry of its
T-cycle runs** (`Reach.RunsGood`), whatever the output so far and whether or not the display unit
draws. -/
theorem cycle_keeps (g : Gb Ppu.Unit Ratboy.Apu.Apu) (i : Input) (out : Gb.Output) (s : Reach.Sane g)
    (h : RunInv g) (good : Ratboy.Ppu.GoodPpu.Good g.ppu) (ly : Ratboy.Ppu.GoodLy.G 4 g.ppu)
    (room : g.counters.ticks.toNat < 2 ^ 59 - 2 ^ 18) :
    Reach.RunsGood g i ∧ Good (Gb.cycle Clock.m_cycle g i out).1.ppu ∧
      GoodLy.G 4 (Gb.cycle Clock.m_cycle g i out).1.ppu ∧ RunInv (Gb.cycle Clock.m_cycle g i out).1 := by
  have e0 : (Gb.cycle Clock.m_cycle g i out).1 = (Machine.cycle g i).1 := by
    have a : (Gb.cycle Clock.m_cycle g i out).1 =
        (if (settle (pressed g i) i.power).2 then Clock.m_cycle (settle (pressed g i) i.power).1 out
          else (Gb.off_cycle (settle (pressed g i) i.power).1, out)).1 := by
      unfold Ratboy.Gb.cycle
      rfl
    have b : (Machine.cycle g i).1 =
        (if (settle (pressed g i) i.power).2 then Clock.m_cycle (settle (pressed g i) i.power).1 {}
          else (Gb.off_cycle (settle (pressed g i) i.power).1, {})).1 := by
      unfold Machine.cycle Ratboy.Gb.cycle
      rfl
    rw [a, b]
    cases (settle (pressed g i) i.power).2
    · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
    · rw [if_pos rfl, if_pos rfl]
      exact m_cycle_state _ _ _
  have er : Reach.RunsGood g i ↔
      ((settle (pressed g i) i.power).2 = true → Reach.MCycleRuns (settle (pressed g i) i.power).1) :=
    Iff.rfl
  rw [e0, er]
  have hR : ROOM = 1152921504606846976 := rfl
  have p59 : (2 : Nat) ^ 59 - 2 ^ 18 = 576460752303161344 := rfl
  have ck : g.ppu.ppu.cc.toNat ≤ 2 * g.counters.ticks.toNat + 300000 := s.clock
  have rm : g.ppu.ppu.cc.toNat + 24 < ROOM := by omega
  have b := cycle_both g i ⟨h.stp, h.cpy⟩
  have e : (Machine.cycle g i).1 =
      (if (settle (pressed g i) i.power).2 then Clock.m_cycle (settle (pressed g i) i.power).1 {}
        else (Gb.off_cycle (settle (pressed g i) i.power).1, {})).1 := by
    unfold Machine.cycle Ratboy.Gb.cycle
    rfl
  rw [e] at b ⊢
  have mk : ∀ z : Gb Ppu.Unit Ratboy.Apu.Apu, Both (Clock.m_cycle z {}).1 →
      Reach.MCycleRuns z ∧ Good (Clock.m_cycle z {}).1.ppu ∧ GoodLy.G 4 (Clock.m_cycle z {}).1.ppu ∧
        2 ≤ (Clock.m_cycle z {}).1.ppu.ppu.cc.toNat ∧ StopG (Clock.m_cycle z {}).1 →
      (true = true → Reach.MCycleRuns z) ∧ Good (Clock.m_cycle z {}).1.ppu ∧
        GoodLy.G 4 (Clock.m_cycle z {}).1.ppu ∧ RunInv (Clock.m_cycle z {}).1 := fun z bz k =>
    ⟨fun _ => k.1, k.2.1, k.2.2.1,
      { stp := bz.1, cpy := bz.2, yng := fun l => absurd l (by have := k.2.2.2.1; omega),
        hst := k.2.2.2.2 }⟩
  have off : ∀ z : Gb Ppu.Unit Ratboy.Apu.Apu, z.ppu = g.ppu → RunInv z → Both (Gb.off_cycle z) →
      (false = true → Reach.MCycleRuns z) ∧ Good (Gb.off_cycle z).ppu ∧
        GoodLy.G 4 (Gb.off_cycle z).ppu ∧ RunInv (Gb.off_cycle z) :=
    fun z zp hz bz => by
      have op := (off_same z).2.1
      exact ⟨fun f => absurd f Bool.false_ne_true, by rw [op, zp]; exact good, by rw [op, zp]; exact ly,
        off_run_inv _ hz.yng hz.hst bz⟩
  have hy : RunInv (pressed g i) := { stp := h.stp, cpy := h.cpy, yng := h.yng, hst := h.hst }
  cases hp : (pressed g i).powered <;> cases hq : i.power <;> rw [hq] at b
  · -- off and staying off
    have e' : settle (pressed g i) false = (pressed g i, false) := by
      unfold settle; rw [hp]; rfl
    rw [e'] at b ⊢
    dsimp only at b ⊢
    exact off _ rfl hy b
  · -- power comes back
    have e' : settle (pressed g i) true = (power_up (pressed g i), true) := by
      unfold settle; rw [hp]; rfl
    rw [e'] at b ⊢
    dsimp only at b ⊢
    have pc : (power_up (pressed g i)).ppu.ppu.cc.toNat ≤ Reach.BOOT := Reach.power_up_cc _
    have bt : Reach.BOOT = 300000 := rfl
    exact mk (power_up (pressed g i)) b (m_cycle_keeps (power_up (pressed g i)) (Reach.power_up_inv _) (Link.Real.run_inv_power_up _)
      (Ratboy.Ppu.GoodPpu.good_power_up Link.Real.write_law _)
      (fun hd _ => absurd ((ds_power_up _).symm.trans hd) (by decide)) (by omega))
  · -- power cut
    let z : Gb Ppu.Unit Ratboy.Apu.Apu :=
      { pressed g i with powered := false, cart := (pressed g i).cart.power_cycle, lcd_off_dots := 0 }
    have e' : settle (pressed g i) false = (z, false) := by
      unfold settle; rw [hp]; rfl
    rw [e'] at b ⊢
    dsimp only at b ⊢
    exact off z rfl { stp := h.stp, cpy := h.cpy, yng := h.yng, hst := h.hst } b
  · -- running
    have e' : settle (pressed g i) true = (pressed g i, true) := by
      unfold settle; rw [hp]; rfl
    rw [e'] at b ⊢
    dsimp only at b ⊢
    have iy : Reach.Inv (pressed g i) :=
      { halted := s.inv.halted, ack := s.inv.ack, rom := s.inv.rom, step := s.inv.step,
        fetch := s.inv.fetch }
    exact mk (pressed g i) b (m_cycle_keeps (pressed g i) iy hy good ly rm)

#print axioms cycle_keeps

end Ratboy.Machine.ReachRun
