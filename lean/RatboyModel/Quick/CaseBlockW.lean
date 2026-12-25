/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.CaseIoW
import RatboyModel.Quick.CaseBlock
/-! # The block case under `LagW`, with the VRAM write proved

`CaseBlock.blk_cycles` with the crystal-free invariant `CaseCart.LagW` (`blk_cycles_w`), and the
same without the hypothesis about VRAM-writing M-cycles (`blk_cycles_w'`): `blk` only writes VRAM
before `vram_until`, so `CaseIoW.vram_write_step_w` applies. -/

namespace Ratboy.Quick.CaseBlockW

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Cpu Ratboy.Quick.Behind Ratboy.Quick.Lib Ratboy.Quick.Loop
open Ratboy.Quick.Assembly Ratboy.Quick.CaseCart Ratboy.Quick.AssemblyW Ratboy.Quick.CaseIo
  Ratboy.Quick.CaseBlock
open Ratboy.Quick.Block (exec restore finalize busStep busRun writable)

variable {P A : Type} [LibPpu P] [QuickApu A]

/-! ## The M-cycles are reference M-cycles -/

/-- What must hold at an intermediate state `g`, `n` T-cycles behind. `vram` is the M-cycle that
writes VRAM (see `StepAtV` for the version without it). -/
structure StepAtW (chunk : Bool) (Good Idle : Gb P A → Prop) (q : Loop.Quick) (vbase : Nat)
    (c0 : Cart.Cart) (g : Gb P A) (n : Nat) : Prop where
  cond : PlainCond g (data q g)
  room : g.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18
  owed : q.lag.apu_owed.toNat + hits g.tick_phase.toNat ((n + 4) * ticks_per_t g) 2 < 2 ^ 64
  pend : g.ie &&& (flushed chunk q.lag g).iflag &&& 0x1F = g.ie &&& g.iflag &&& 0x1F
  en : DmaPpu.hdma_enabled (flushed chunk q.lag g).ppu = false
  rq : DmaPpu.take_hdma_request (real chunk q.lag g).ppu = ((real chunk q.lag g).ppu, false)
  idle : Idle (base q.lag g c0)
  vram : ∀ a v, g.cpu.next = .write a v → 0x8000 ≤ a.toNat → a.toNat < 0xA000 → ∀ out : Output,
    m_cycle (real chunk q.lag g) out = (real chunk q.lag (mstep q vbase g), out) ∧
      LagW Good q.lag (mstep q vbase g) (n + 4)

/-- **One plain M-cycle** is a reference M-cycle of the real state. -/
theorem mstep_real_w (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Loop.Quick}
    {vbase : Nat} {g : Gb P A} {n : Nat} {c0 : Cart.Cart} (h : LagW Good q.lag g n)
    (hmap : Map q g) (ok : NextOk q g) (s : StepAtW chunk Good Idle q vbase c0 g n) (out : Output) :
    m_cycle (real chunk q.lag g) out = (real chunk q.lag (mstep q vbase g), out) ∧
      LagW Good q.lag (mstep q vbase g) (n + 4) := by
  have cond := s.cond
  unfold NextOk at ok
  cases hn : g.cpu.next with
  | read a =>
    rw [hn] at ok
    dsimp only at ok
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp ok
    have hdata : data q g = d := by unfold data; rw [hn]; dsimp only; rw [hd]; rfl
    have hro : d = read_other g a := rd_read_other hmap a d hd
    have e : mstep q vbase g = adv g (Cpu.clock g.cpu (read_other g a) (irq_of g)) g.wram g.hram
        (g.counters.cycles + 1) (ins_next g) := by
      unfold mstep mem_next
      rw [hdata, hro, hn]
    rw [hdata, hro] at cond
    rw [e]
    by_cases ha : a.toNat < 0x8000
    · exact plain_rom_step_w chunk law h out a ha hn cond s.room s.owed s.pend s.en s.rq c0 s.idle
    · exact plain_read_step_w chunk law h out a (rd_high hmap a ha d hd).1 hn cond s.room s.owed
        s.pend s.en s.rq c0 s.idle
  | write a v =>
    rw [hn] at ok
    dsimp only at ok
    have hdata : data q g = 0xFF := by unfold data; rw [hn]
    rw [hdata] at cond
    have e : mstep q vbase g = adv (wr q vbase g a v) (Cpu.clock g.cpu 0xFF (irq_of g))
        (wr q vbase g a v).wram (wr q vbase g a v).hram (g.counters.cycles + 1) (ins_next g) := by
      unfold mstep mem_next
      rw [hdata, hn]
    rcases writable_ranges a ok with r | r | r
    · exact s.vram a v hn r.1 r.2 out
    · have h1 : ¬ a < 0xA000 := by
        simp only [UInt16.lt_iff_toNat_lt, UInt16.reduceToNat]; omega
      have h2 : a < 0xFE00 := by rw [UInt16.lt_iff_toNat_lt]; exact r.2
      have w : wr q vbase g a v = { g with wram := g.wram.set! (wram_index g a) v } := by
        unfold wr; rw [if_neg h1, if_pos h2, wram_at_index hmap]
      rw [w] at e
      rw [e]
      exact plain_wram_step_w chunk law h out a v r.1 r.2 hn cond s.room s.owed s.pend s.en s.rq c0 s.idle
    · have h1 : ¬ a < 0xA000 := by
        simp only [UInt16.lt_iff_toNat_lt, UInt16.reduceToNat]; omega
      have h2 : ¬ a < 0xFE00 := by
        simp only [UInt16.lt_iff_toNat_lt, UInt16.reduceToNat]; omega
      have w : wr q vbase g a v = { g with hram := g.hram.set! (a - 0xFF80).toNat v } := by
        unfold wr; rw [if_neg h1, if_neg h2]
      rw [w] at e
      rw [e]
      exact plain_hram_step_w chunk law h out a v r.1 r.2 hn cond s.room s.owed s.pend s.en s.rq c0 s.idle
  | idle =>
    have hdata : data q g = 0xFF := by unfold data; rw [hn]
    rw [hdata] at cond
    have e : mstep q vbase g = adv g (Cpu.clock g.cpu 0xFF (irq_of g)) g.wram g.hram
        (g.counters.cycles + 1) (ins_next g) := by
      unfold mstep mem_next
      rw [hdata, hn]
    rw [e]
    exact plain_idle_step_w chunk law h out hn cond s.room s.owed s.pend s.en s.rq c0 s.idle

/-- **`k` plain M-cycles** are `k` reference cycles of the real state. -/
theorem msteps_real_w (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) (input : Input)
    (hi : input.power = true) (out : Output) (q : Loop.Quick) (vbase : Nat) (c0 : Cart.Cart) :
    ∀ (k : Nat) (g : Gb P A) (n : Nat), LagW Good q.lag g n → Map q g →
    g.powered = true → g.joypad.buttons = input.buttons → AllOk q vbase k g →
    (∀ j, j < k → StepAtW chunk Good Idle q vbase c0 (msteps q vbase j g) (n + 4 * j)) →
    (real chunk q.lag (msteps q vbase k g), out) =
        Sim.iter (fun s => Ratboy.Gb.cycle m_cycle s.1 input s.2) k (real chunk q.lag g, out) ∧
      LagW Good q.lag (msteps q vbase k g) (n + 4 * k) ∧ Map q (msteps q vbase k g) := by
  intro k
  induction k with
  | zero => intro g n h m _ _ _ _; exact ⟨rfl, h, m⟩
  | succ k ih =>
    intro g n h m hpw hbt ok hat
    have a0 := hat 0 (by omega)
    simp only [msteps, Nat.mul_zero, Nat.add_zero] at a0
    have ok0 := ok 0 (by omega)
    simp only [msteps] at ok0
    obtain ⟨step, h'⟩ := mstep_real_w chunk law h m ok0 a0 out
    have rr := rest_real_w chunk law h
    have hw : Ratboy.Gb.cycle m_cycle (real chunk q.lag g) input out = m_cycle (real chunk q.lag g) out :=
      whole_m_cycle _ input out (by rw [rr.powered]; exact hpw) hi (by rw [rr.joypad]; exact hbt)
    have con := mstep_console q vbase g
    have ok' : AllOk q vbase k (mstep q vbase g) := fun j hj => ok (j + 1) (by omega)
    have hat' : ∀ j, j < k → StepAtW chunk Good Idle q vbase c0
        (msteps q vbase j (mstep q vbase g)) (n + 4 + 4 * j) := by
      intro j hj
      have := hat (j + 1) (by omega)
      rw [show n + 4 * (j + 1) = n + 4 + 4 * j by omega] at this
      exact this
    obtain ⟨it, lg, mp⟩ := ih (mstep q vbase g) (n + 4) h' (map_mstep m) (by rw [con.1]; exact hpw)
      (by rw [con.2]; exact hbt) ok' hat'
    refine ⟨?_, ?_, mp⟩
    · show (real chunk q.lag (msteps q vbase k (mstep q vbase g)), out) =
        Sim.iter (fun s => Ratboy.Gb.cycle m_cycle s.1 input s.2) k
          (Ratboy.Gb.cycle m_cycle (real chunk q.lag g) input out)
      rw [hw, step]
      exact it
    · rw [show n + 4 * (k + 1) = n + 4 + 4 * k by omega]
      exact lg

/-- **(a) `block::run` = that many reference `Gb::cycle`s** of the real state, under `LagW`. -/
theorem blk_cycles_w (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) (input : Input)
    (hi : input.power = true) (out : Output) (q : Loop.Quick) (gb : Gb P A) (n : Nat) (c0 : Cart.Cart)
    (h : LagW Good q.lag gb n) (hmap : Map q gb) (hpw : gb.powered = true)
    (hbt : gb.joypad.buttons = input.buttons) (hfin : finalize gb.cpu = gb.cpu)
    (limit room : UInt64) (single : Bool) (k : Nat) (gb' : Gb P A)
    (hb : blk q gb (m_ticks gb) limit room (gb.ie &&& gb.iflag &&& 0x1F) single = (k, gb'))
    (hat : ∀ j, j < k →
      StepAtW chunk Good Idle q (vram_base gb) c0 (msteps q (vram_base gb) j gb) (n + 4 * j)) :
    (real chunk q.lag gb', out) =
        Sim.iter (fun s => Ratboy.Gb.cycle m_cycle s.1 input s.2) k (real chunk q.lag gb, out) ∧
      LagW Good q.lag gb' (n + 4 * k) ∧ Map q gb' := by
  obtain ⟨e, ok⟩ := blk_msteps q gb limit room single hfin k gb' hb
  subst e
  exact msteps_real_w chunk law input hi out q (vram_base gb) c0 k gb n h hmap hpw hbt ok hat

/-! ## `blk` writes VRAM only before `vram_until` -/

/-- If M-cycle `j` from `g0` writes below $A000, it starts before `vram_until` (as computed at
`g0`). The room hypothesis rules out a wrap of `block::run`'s `last`. -/
def VramAt (q : Loop.Quick) (vbase : Nat) (g0 : Gb P A) (j : Nat) : Prop :=
  ∀ a v, (msteps q vbase j g0).cpu.next = .write a v → a.toNat < 0xA000 →
    (msteps q vbase j g0).counters.ticks.toNat + 48 < 2 ^ 64 →
    (msteps q vbase j g0).counters.ticks < vram_until q g0

theorem busStep_writable (q : Loop.Quick) (vbase : Nat) (v : Bool) (irq : Irq) (g m : Gb P A)
    (y : Cpu.Cpu × Gb P A) (h : busStep (bus q vbase) v irq (g.cpu, m) = some y)
    (a : UInt16) (d : UInt8) (hn : g.cpu.next = .write a d) : writable { vram := v } a = true := by
  unfold busStep at h
  dsimp only at h
  rw [hn] at h
  dsimp only at h
  split at h
  · rename_i hw; exact hw
  · cases h

/-- The writes of one instruction's `busRun` are `writable`, and when each happens. -/
theorem run_writes (q : Loop.Quick) (vbase : Nat) (v : Bool) (irq : Irq) :
    ∀ (n : Nat) (g m : Gb P A) (cf : Cpu.Cpu) (mf : Gb P A), g = frame m g → irq_of g = irq →
    busRun (bus q vbase) v (fun _ => irq) n (g.cpu, m) = some (cf, mf) →
    ∀ j, j < n → ∀ a d, (msteps q vbase j g).cpu.next = .write a d →
      writable { vram := v } a = true ∧
      (msteps q vbase j g).counters.ticks =
        g.counters.ticks + UInt64.ofNat j * UInt64.ofNat (4 * ticks_per_t g) := by
  intro n
  induction n with
  | zero => intro g m cf mf _ _ _ j hj; exact absurd hj (Nat.not_lt_zero j)
  | succ n ih =>
    intro g m cf mf hg hirq hrun j hj a d hw
    unfold busRun at hrun
    cases hs : busStep (bus q vbase) v irq (g.cpu, m) with
    | none => rw [hs] at hrun; cases hrun
    | some y =>
      rw [hs] at hrun
      dsimp only at hrun
      split at hrun
      case isFalse => cases hrun
      case isTrue hc =>
        obtain ⟨c1, m1⟩ := y
        cases j with
        | zero =>
          refine ⟨busStep_writable q vbase v irq g m _ hs a d hw, ?_⟩
          show g.counters.ticks = _
          rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.zero_mul, UInt64.add_zero]
        | succ j =>
          rw [← hirq] at hs
          obtain ⟨_, hcpu, hfr, hcnt, hie, hif, hds⟩ := mstep_bus q vbase v g m hg c1 m1 hs
          have hirq1 : irq_of (mstep q vbase g) = irq := by
            rw [← hirq]; unfold irq_of; rw [hie, hif]
          have hrun1 : busRun (bus q vbase) v (fun _ => irq) n ((mstep q vbase g).cpu, m1) = some (cf, mf) := by
            rw [hcpu]; exact hrun
          obtain ⟨x, t⟩ := ih (mstep q vbase g) m1 cf mf hfr hirq1 hrun1 j (by omega) a d hw
          have ht : ticks_per_t (mstep q vbase g) = ticks_per_t g := by unfold ticks_per_t; rw [hds]
          refine ⟨x, ?_⟩
          show (msteps q vbase j (mstep q vbase g)).counters.ticks = _
          rw [t, ht, hcnt]
          exact sum_step _ _ j

/-- An accepted instruction writes VRAM only before `vram_until`. -/
theorem vram_accept (q : Loop.Quick) (vbase : Nat) (g0 : Gb P A) (e : Env) (s : St P A) (total count : Nat)
    (I : Inv q vbase g0 e s total count) (hvu : e.vu = vram_until q g0) (op : UInt8) (c' : Cpu.Cpu)
    (p : Block.Plan) (hime : ¬ (s.c.ime && e.pending != 0) = true)
    (hop : rd q s.g s.c.pc = some op)
    (hex : exec ⟨rd q s.g⟩ s.c { vram := decide (s.ticks + e.mt * 5 < e.vu) } op = (c', p, true))
    (old : ∀ j, j < total → VramAt q vbase g0 j) :
    ∀ j, j < total + p.n → VramAt q vbase g0 j := by
  intro i hi
  by_cases hlt : i < total
  · exact old i hlt
  have sh := exec_sh ⟨rd q s.g⟩ s.c { vram := decide (s.ticks + e.mt * 5 < e.vu) } op
    (by show (0 : Nat) ≤ 6; omega)
  rw [hex] at sh
  have h6 : p.n ≤ 6 := sh.2
  have hirq : ¬(s.c.ime = true ∧ (((irq_of g0).pending &&& 0x1F) != 0) = true) := by
    intro ⟨a, b⟩
    apply hime
    have b' : (e.pending != 0) = true := by
      have x : (irq_of g0).pending &&& 0x1F = e.pending := by
        rw [I.pend]; exact and_idem31 _
      rw [x] at b; exact b
    rw [a, b']; rfl
  obtain ⟨_, hrun⟩ := Block.block_eq (bus q vbase) _ (fun _ => irq_of g0) s.g s.c c' p op
    I.halt_bug hirq hop hex
  have hirqg : irq_of (msteps q vbase total g0) = irq_of g0 := by
    unfold irq_of; rw [I.ie, I.iflag]
  rw [← I.cpu] at hrun
  obtain ⟨j, hj⟩ : ∃ j, i = total + j := ⟨i - total, by omega⟩
  subst hj
  intro a v hw ha hfar
  rw [msteps_add] at hw hfar ⊢
  obtain ⟨x, t⟩ := run_writes q vbase _ (irq_of g0) p.n _ s.g _ _ I.mem hirqg hrun j (by omega) a v hw
  have htp : ticks_per_t (msteps q vbase total g0) = ticks_per_t g0 := by
    unfold ticks_per_t; rw [I.ds]
  have hs : (msteps q vbase total g0).counters.ticks = s.ticks := by rw [I.counters]
  rw [hs, htp, ← I.mt] at t
  -- the instruction was decoded with VRAM writable
  have hv : s.ticks + e.mt * 5 < e.vu := by
    unfold writable at x
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le,
      UInt16.le_iff_toNat_le, UInt16.lt_iff_toNat_lt, UInt16.reduceToNat] at x
    rcases x with (x | x) | x
    · omega
    · omega
    · exact x.1.1
  have hmt : e.mt.toNat ≤ 8 := by
    have p12 : ticks_per_t g0 = 1 ∨ ticks_per_t g0 = 2 := by
      unfold ticks_per_t; split <;> first | exact Or.inl rfl | exact Or.inr rfl
    rw [I.mt]; rcases p12 with p12 | p12 <;> rw [p12] <;> decide
  have hsplit : s.ticks + e.mt * 5 =
      (msteps q vbase j (msteps q vbase total g0)).counters.ticks + UInt64.ofNat (5 - j) * e.mt := by
    rw [t, UInt64.add_assoc, ← UInt64.add_mul, ← UInt64.ofNat_add, show j + (5 - j) = 5 by omega,
      UInt64.mul_comm e.mt]
    rfl
  rw [← hvu]
  generalize (msteps q vbase j (msteps q vbase total g0)).counters.ticks = tj at hsplit hfar ⊢
  have hm : (UInt64.ofNat (5 - j) * e.mt).toNat = (5 - j) * e.mt.toNat := by
    have : (5 - j) * e.mt.toNat ≤ 5 * 8 := Nat.mul_le_mul (by omega) hmt
    rw [UInt64.toNat_mul, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := 5 - j) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hsum : (tj + UInt64.ofNat (5 - j) * e.mt).toNat = tj.toNat + (5 - j) * e.mt.toNat := by
    have : (5 - j) * e.mt.toNat ≤ 5 * 8 := Nat.mul_le_mul (by omega) hmt
    rw [UInt64.toNat_add, hm, Nat.mod_eq_of_lt (by omega)]
  rw [hsplit, UInt64.lt_iff_toNat_lt, hsum] at hv
  rw [UInt64.lt_iff_toNat_lt]
  omega

/-- `CaseBlock.inv_loop` carrying `VramAt`. -/
theorem vram_loop (q : Loop.Quick) (vbase : Nat) (g0 : Gb P A) (e : Env) (hvu : e.vu = vram_until q g0) :
    ∀ (fuel : Nat) (s : St P A) (total count : Nat), Inv q vbase g0 e s total count →
    (∀ j, j < total → VramAt q vbase g0 j) →
    ∃ total' count', Inv q vbase g0 e (run_loop q vbase e fuel s) total' count' ∧
      (∀ j, j < total' → VramAt q vbase g0 j) ∧
      total' ≤ total + 6 * fuel ∧ count' ≤ count + fuel := by
  intro fuel
  induction fuel with
  | zero => intro s total count I W; exact ⟨total, count, I, W, Nat.le_refl _, Nat.le_refl _⟩
  | succ fuel ih =>
    intro s total count I W
    have stop : ∃ total' count', Inv q vbase g0 e s total' count' ∧
        (∀ j, j < total' → VramAt q vbase g0 j) ∧
        total' ≤ total + 6 * (fuel + 1) ∧ count' ≤ count + (fuel + 1) :=
      ⟨total, count, I, W, Nat.le_add_right _ _, Nat.le_add_right _ _⟩
    unfold run_loop
    split
    · exact stop
    rename_i hgo
    have hime : ¬ (s.c.ime && e.pending != 0) = true := by
      intro h; apply hgo; rw [h]; rfl
    split
    · exact stop
    split
    · exact stop
    rename_i op hop
    dsimp only
    generalize hr : exec ⟨rd q s.g⟩ s.c
      { vram := decide (s.ticks + e.mt * 5 < e.vu) } op = r
    obtain ⟨c', p, b⟩ := r
    have go : b = true → ∃ total' count', Inv q vbase g0 e
        (if e.single = true then s.accept q vbase e c' p
          else run_loop q vbase e fuel (s.accept q vbase e c' p)) total' count' ∧
        (∀ j, j < total' → VramAt q vbase g0 j) ∧
        total' ≤ total + 6 * (fuel + 1) ∧ count' ≤ count + (fuel + 1) := by
      intro hb
      subst hb
      obtain ⟨h6, I'⟩ := inv_accept q vbase g0 e s total count I _ op c' p hime hop hr
      have W' := vram_accept q vbase g0 e s total count I hvu op c' p hime hop hr W
      split
      · exact ⟨_, _, I', W',
          Nat.add_le_add_left (Nat.le_trans h6 (Nat.le_mul_of_pos_right 6 (Nat.succ_pos _))) _,
          Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) _⟩
      · obtain ⟨t, k, J, X, ht, hk⟩ := ih _ _ _ I' W'
        refine ⟨t, k, J, X, Nat.le_trans ht ?_, Nat.le_trans hk ?_⟩
        · rw [Nat.mul_succ, Nat.add_assoc, Nat.add_comm (6 * fuel)]
          exact Nat.add_le_add_left (Nat.add_le_add_right h6 _) _
        · rw [Nat.add_assoc, Nat.add_comm 1]
          exact Nat.le_refl _
    dsimp only
    split
    · split
      · exact stop
      · rename_i h
        refine go ?_
        cases b
        · exact absurd rfl h
        · rfl
    · split
      · rename_i h
        have hb : b = false := by cases b <;> first | rfl | cases h
        subst hb
        have back : restore s.c c' = s.c := by
          have := Block.exec_reject ⟨rd q s.g⟩ s.c { vram := decide (s.ticks + e.mt * 5 < e.vu) } op
            (by rw [hr])
          rw [hr] at this
          exact this
        rw [back]
        exact stop
      · rename_i h
        refine go ?_
        cases b
        · exact absurd rfl h
        · rfl

/-- **Every VRAM-writing M-cycle of `blk` starts before `vram_until`.** -/
theorem blk_vram (q : Loop.Quick) (gb : Gb P A) (limit room : UInt64) (single : Bool)
    (hfin : finalize gb.cpu = gb.cpu) (k : Nat) (gb' : Gb P A)
    (h : blk q gb (m_ticks gb) limit room (gb.ie &&& gb.iflag &&& 0x1F) single = (k, gb')) :
    ∀ j, j < k → VramAt q (vram_base gb) gb j := by
  unfold blk at h
  split at h
  · injection h with h1 h2
    subst h1
    exact fun j hj => absurd hj (Nat.not_lt_zero j)
  rename_i hstart
  have hhb : gb.cpu.halt_bug = false := by
    cases x : gb.cpu.halt_bug
    · rfl
    · exact absurd (by rw [x, Bool.or_true]) hstart
  have I0 : Inv q (vram_base gb) gb (env q gb (m_ticks gb) limit room (gb.ie &&& gb.iflag &&& 0x1F) single)
      ⟨gb.cpu, gb, gb.counters.ticks, 0, 0⟩ 0 0 := by
    refine
      { mem := rfl, cpu := hfin.symm, counters := ?_, cycles := rfl, cnt := rfl,
        pos := fun _ => ⟨rfl, rfl, rfl⟩, ok := fun j hj => absurd hj (Nat.not_lt_zero j),
        halt_bug := hhb, mt := m_ticks_eq gb,
        pend := rfl, ie := rfl, iflag := rfl, ds := rfl, gc := rfl }
    show gb.counters = _
    dsimp only
    rw [UInt64.add_zero, UInt64.add_zero]
  obtain ⟨total, count, I, W, ht, hc⟩ := vram_loop q (vram_base gb) gb
    (env q gb (m_ticks gb) limit room (gb.ie &&& gb.iflag &&& 0x1F) single) rfl 100000 _ 0 0 I0
    (fun j hj => absurd hj (Nat.not_lt_zero j))
  generalize run_loop q (vram_base gb) (env q gb (m_ticks gb) limit room (gb.ie &&& gb.iflag &&& 0x1F) single)
    100000 ⟨gb.cpu, gb, gb.counters.ticks, 0, 0⟩ = s at I h
  have htot : total < 2 ^ 64 := by omega
  have hcyc : s.cycles.toNat = total := by
    rw [I.cycles, UInt64.toNat_ofNat', Nat.mod_eq_of_lt htot]
  have hk : k = total := by
    unfold finish_run at h
    split at h <;> injection h with h1 h2 <;> rw [← h1, hcyc]
  rw [hk]
  exact W

/-! ## The VRAM write, discharged -/

/-- What quick's direct VRAM store (`CaseIo.put`) leaves alone, and how `vram_index` depends on
the address. -/
structure PutLaws (P : Type) [LibPpu P] : Prop where
  view : ∀ (p : P) (i : Nat) (v : UInt8),
    LibPpu.render (put p i v) = LibPpu.render p ∧ QuickPpu.lcdc (put p i v) = QuickPpu.lcdc p ∧
    LibPpu.ly (put p i v) = LibPpu.ly p ∧ LibPpu.ly_time (put p i v) = LibPpu.ly_time p ∧
    DmaPpu.cc (put p i v) = DmaPpu.cc p ∧ QuickPpu.ds (put p i v) = QuickPpu.ds p ∧
    LibPpu.wake (put p i v) = LibPpu.wake p
  index_put : ∀ (p : P) (i : Nat) (v : UInt8) (a : UInt16),
    LibPpu.vram_index (put p i v) a = LibPpu.vram_index p a
  index_off : ∀ (p : P) (a : UInt16), 0x8000 ≤ a.toNat → a.toNat < 0xA000 →
    LibPpu.vram_index p a = LibPpu.vram_index p 0x8000 + (a &&& 0x1FFF).toNat

/-- One M-cycle keeps what `vram_until` and `vram_base` read. -/
theorem mstep_view (pl : PutLaws P) (q : Loop.Quick) (vbase : Nat) (g : Gb P A) :
    vram_until q (mstep q vbase g) = vram_until q g ∧
      LibPpu.ly_time (mstep q vbase g).ppu = LibPpu.ly_time g.ppu ∧
      vram_base (mstep q vbase g) = vram_base g := by
  have hp : (mstep q vbase g).ppu = g.ppu ∨ ∃ i v, (mstep q vbase g).ppu = put g.ppu i v := by
    show (mem_next q vbase g).ppu = g.ppu ∨ ∃ i v, (mem_next q vbase g).ppu = put g.ppu i v
    unfold mem_next
    split
    · unfold wr
      split
      · exact Or.inr ⟨_, _, rfl⟩
      · split <;> exact Or.inl rfl
    · exact Or.inl rfl
  have hph : (mstep q vbase g).tick_phase = g.tick_phase := by
    show (mem_next q vbase g).tick_phase = g.tick_phase
    unfold mem_next
    split
    · unfold wr
      split
      · rfl
      · split <;> rfl
    · rfl
  rcases hp with e | ⟨i, v, e⟩
  · exact ⟨by unfold vram_until; dsimp only; rw [e, hph], by rw [e], by unfold vram_base; rw [e]⟩
  · obtain ⟨a, b, c, d, f, g', k⟩ := pl.view g.ppu i v
    refine ⟨?_, by rw [e, d], by unfold vram_base; rw [e, pl.index_put]⟩
    unfold vram_until
    dsimp only
    rw [e, hph, a, b, c, d, f, g', k]

theorem msteps_view (pl : PutLaws P) (q : Loop.Quick) (vbase : Nat) :
    ∀ (j : Nat) (g : Gb P A), vram_until q (msteps q vbase j g) = vram_until q g ∧
      LibPpu.ly_time (msteps q vbase j g).ppu = LibPpu.ly_time g.ppu ∧
      vram_base (msteps q vbase j g) = vram_base g := by
  intro j
  induction j with
  | zero => intro g; exact ⟨rfl, rfl, rfl⟩
  | succ j ih =>
    intro g
    have a := ih (mstep q vbase g)
    have b := mstep_view pl q vbase g
    exact ⟨a.1.trans b.1, a.2.1.trans b.2.1, a.2.2.trans b.2.2⟩

/-- One M-cycle keeps `LytOk` (the store leaves LCDC and `ly_time` alone). -/
theorem mstep_lyt (pl : PutLaws P) (q : Loop.Quick) (vbase : Nat) (g : Gb P A) (h : LytOk g.ppu) :
    LytOk (mstep q vbase g).ppu := by
  have hp : (mstep q vbase g).ppu = g.ppu ∨ ∃ i v, (mstep q vbase g).ppu = put g.ppu i v := by
    show (mem_next q vbase g).ppu = g.ppu ∨ ∃ i v, (mem_next q vbase g).ppu = put g.ppu i v
    unfold mem_next
    split
    · unfold wr
      split
      · exact Or.inr ⟨_, _, rfl⟩
      · split <;> exact Or.inl rfl
    · exact Or.inl rfl
  rcases hp with e | ⟨i, v, e⟩
  · rw [e]; exact h
  · obtain ⟨_, b, _, d, _, _, _⟩ := pl.view g.ppu i v
    intro off
    rw [e, b] at off
    rw [e, d]
    exact h off

theorem msteps_lyt (pl : PutLaws P) (q : Loop.Quick) (vbase : Nat) :
    ∀ (j : Nat) (g : Gb P A), LytOk g.ppu → LytOk (msteps q vbase j g).ppu
  | 0, _, h => h
  | j + 1, g, h => msteps_lyt pl q vbase j (mstep q vbase g) (mstep_lyt pl q vbase g h)

/-- **(b)** `StepAtW.vram`, for an M-cycle that starts before `vram_until`. -/
theorem vram_field (chunk : Bool) {Good Idle : Gb P A → Prop} {Caught : P → Prop} (law : Laws Good Idle)
    (io : IoLaws Good Idle Caught) (pl : PutLaws P) {q : Loop.Quick} {vbase : Nat} {g : Gb P A} {n : Nat}
    {c0 : Cart.Cart} (h : LagW Good q.lag g n) (hbase : vbase = vram_base g)
    (cond : PlainCond g (data q g))
    (room : g.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18)
    (owed : q.lag.apu_owed.toNat + hits g.tick_phase.toNat ((n + 4) * ticks_per_t g) 2 < 2 ^ 64)
    (pend : g.ie &&& (flushed chunk q.lag g).iflag &&& 0x1F = g.ie &&& g.iflag &&& 0x1F)
    (en : DmaPpu.hdma_enabled (flushed chunk q.lag g).ppu = false)
    (rq : DmaPpu.take_hdma_request (real chunk q.lag g).ppu = ((real chunk q.lag g).ppu, false))
    (idle : Idle (base q.lag g c0)) (hcR : Caught (real chunk q.lag g).ppu)
    (hlt : LytOk g.ppu)
    (a : UInt16) (v : UInt8) (hn : g.cpu.next = .write a v) (h1 : 0x8000 ≤ a.toNat) (h2 : a.toNat < 0xA000)
    (hv : g.counters.ticks < vram_until q g) (out : Output) :
    m_cycle (real chunk q.lag g) out = (real chunk q.lag (mstep q vbase g), out) ∧
      LagW Good q.lag (mstep q vbase g) (n + 4) := by
  have hdata : data q g = 0xFF := by unfold data; rw [hn]
  rw [hdata] at cond
  have e : mstep q vbase g = advv g a v (Cpu.clock g.cpu 0xFF (irq_of g)) (g.counters.cycles + 1)
      (ins_next g) := by
    have w : wr q vbase g a v = { g with ppu := put g.ppu (LibPpu.vram_index g.ppu a) v } := by
      have x : a < 0xA000 := by rw [UInt16.lt_iff_toNat_lt]; exact h2
      unfold wr
      rw [if_pos x, hbase, pl.index_off g.ppu a h1 h2]
      rfl
    unfold mstep mem_next
    rw [hdata, hn]
    dsimp only
    rw [w]
    rfl
  rw [e]
  exact CaseIoW.vram_write_step_w chunk law io h out a v h1 h2 hv hlt hn cond room owed pend en rq c0 idle hcR

/-- `StepAtW` without the `vram` field; `far` (which gives `room`) also keeps `block::run`'s
`ticks + 5 * mt` from wrapping. -/
structure StepAtV (chunk : Bool) (Idle : Gb P A → Prop) (Caught : P → Prop) (q : Loop.Quick) (c0 : Cart.Cart)
    (g : Gb P A) (n : Nat) : Prop where
  cond : PlainCond g (data q g)
  far : g.counters.ticks.toNat + 48 < 2 ^ 59 - 2 ^ 18
  owed : q.lag.apu_owed.toNat + hits g.tick_phase.toNat ((n + 4) * ticks_per_t g) 2 < 2 ^ 64
  pend : g.ie &&& (flushed chunk q.lag g).iflag &&& 0x1F = g.ie &&& g.iflag &&& 0x1F
  en : DmaPpu.hdma_enabled (flushed chunk q.lag g).ppu = false
  rq : DmaPpu.take_hdma_request (real chunk q.lag g).ppu = ((real chunk q.lag g).ppu, false)
  idle : Idle (base q.lag g c0)
  /-- The PPU of the real state is caught up (from the reachable machine). -/
  caught : Caught (real chunk q.lag g).ppu

/-- `msteps_real_w` with the VRAM writes proved. -/
theorem msteps_real_v (chunk : Bool) {Good Idle : Gb P A → Prop} {Caught : P → Prop} (law : Laws Good Idle)
    (io : IoLaws Good Idle Caught) (pl : PutLaws P) (input : Input)
    (hi : input.power = true) (out : Output) (q : Loop.Quick) (vbase : Nat) (c0 : Cart.Cart)
    (k : Nat) (g : Gb P A) (n : Nat) (h : LagW Good q.lag g n) (hmap : Map q g)
    (hpw : g.powered = true) (hbt : g.joypad.buttons = input.buttons) (ok : AllOk q vbase k g)
    (hbase : vbase = vram_base g) (hlt : LytOk g.ppu)
    (hv : ∀ j, j < k → VramAt q vbase g j)
    (hat : ∀ j, j < k → LagW Good q.lag (msteps q vbase j g) (n + 4 * j) →
      (real chunk q.lag (msteps q vbase j g), out) =
        Sim.iter (fun s => Ratboy.Gb.cycle m_cycle s.1 input s.2) j (real chunk q.lag g, out) →
      StepAtV chunk Idle Caught q c0 (msteps q vbase j g) (n + 4 * j)) :
    (real chunk q.lag (msteps q vbase k g), out) =
        Sim.iter (fun s => Ratboy.Gb.cycle m_cycle s.1 input s.2) k (real chunk q.lag g, out) ∧
      LagW Good q.lag (msteps q vbase k g) (n + 4 * k) ∧ Map q (msteps q vbase k g) := by
  -- the invariant at each earlier M-cycle, by induction, then `msteps_real_w`
  have field : ∀ j, j < k → LagW Good q.lag (msteps q vbase j g) (n + 4 * j) →
      (real chunk q.lag (msteps q vbase j g), out) =
        Sim.iter (fun s => Ratboy.Gb.cycle m_cycle s.1 input s.2) j (real chunk q.lag g, out) →
      StepAtW chunk Good Idle q vbase c0 (msteps q vbase j g) (n + 4 * j) := by
    intro j hj lg re
    have s := hat j hj lg re
    have view := msteps_view pl q vbase j g
    have room : (msteps q vbase j g).counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18 := by have := s.far; omega
    refine ⟨s.cond, room, s.owed, s.pend, s.en, s.rq, s.idle, ?_⟩
    intro a v hn h1 h2 out'
    exact vram_field chunk law io pl lg (by rw [view.2.2]; exact hbase) s.cond room s.owed s.pend s.en
      s.rq s.idle s.caught (msteps_lyt pl q vbase j g hlt) a v hn h1 h2
      (by rw [view.1]; exact hv j hj a v hn h2 (by have := s.far; omega)) out'
  have all : ∀ j, j ≤ k → ∀ i, i ≤ j →
      (real chunk q.lag (msteps q vbase i g), out) =
          Sim.iter (fun s => Ratboy.Gb.cycle m_cycle s.1 input s.2) i (real chunk q.lag g, out) ∧
        LagW Good q.lag (msteps q vbase i g) (n + 4 * i) ∧ Map q (msteps q vbase i g) := by
    intro j
    induction j with
    | zero =>
      intro _ i hi0
      have e : i = 0 := Nat.le_zero.mp hi0
      subst e
      exact ⟨rfl, h, hmap⟩
    | succ j ih =>
      intro hj i hij
      rcases Nat.lt_or_ge i (j + 1) with c | c
      · exact ih (Nat.le_of_succ_le hj) i (Nat.le_of_lt_succ c)
      · have e : i = j + 1 := Nat.le_antisymm hij c
        subst e
        exact msteps_real_w chunk law input hi out q vbase c0 (j + 1) g n h hmap hpw hbt
          (fun t ht => ok t (Nat.lt_of_lt_of_le ht hj))
          (fun t ht => field t (Nat.lt_of_lt_of_le ht hj)
            (ih (Nat.le_of_succ_le hj) t (Nat.le_of_lt_succ ht)).2.1
            (ih (Nat.le_of_succ_le hj) t (Nat.le_of_lt_succ ht)).1)
  exact all k (Nat.le_refl _) k (Nat.le_refl _)

/-- **`block::run` = that many reference `Gb::cycle`s**, VRAM writes included. -/
theorem blk_cycles_w' (chunk : Bool) {Good Idle : Gb P A → Prop} {Caught : P → Prop} (law : Laws Good Idle)
    (io : IoLaws Good Idle Caught) (pl : PutLaws P) (input : Input)
    (hi : input.power = true) (out : Output) (q : Loop.Quick) (gb : Gb P A) (n : Nat) (c0 : Cart.Cart)
    (h : LagW Good q.lag gb n) (hmap : Map q gb) (hpw : gb.powered = true)
    (hbt : gb.joypad.buttons = input.buttons) (hfin : finalize gb.cpu = gb.cpu)
    (hlt : LytOk gb.ppu)
    (limit room : UInt64) (single : Bool) (k : Nat) (gb' : Gb P A)
    (hb : blk q gb (m_ticks gb) limit room (gb.ie &&& gb.iflag &&& 0x1F) single = (k, gb'))
    (hat : ∀ j, j < k → StepAtV chunk Idle Caught q c0 (msteps q (vram_base gb) j gb) (n + 4 * j)) :
    (real chunk q.lag gb', out) =
        Sim.iter (fun s => Ratboy.Gb.cycle m_cycle s.1 input s.2) k (real chunk q.lag gb, out) ∧
      LagW Good q.lag gb' (n + 4 * k) ∧ Map q gb' := by
  have hv := blk_vram q gb limit room single hfin k gb' hb
  obtain ⟨e, ok⟩ := blk_msteps q gb limit room single hfin k gb' hb
  subst e
  exact msteps_real_v chunk law io pl input hi out q (vram_base gb) c0 k gb n h hmap hpw hbt ok rfl hlt
    hv (fun j hj _ _ => hat j hj)

end Ratboy.Quick.CaseBlockW
