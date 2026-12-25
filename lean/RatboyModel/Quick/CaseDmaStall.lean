/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.CaseStallDma
import RatboyModel.Quick.CaseHalt
/-! # quick = cycle: `Sound.Cases.step` for `StepKind.stall` and `StepKind.dma`

`case_stall` and `case_dma`, on the loop invariant (`CaseCart.LagW`, no crystal origin). The
per-step lemmas of `CaseStallDma` are stated with `LagOk`, so their `LagW` forms are built here
on `step_generic_f`, a `step_generic_w` whose CPU-side update may also move the PPU and need only
commute with the `n` T-cycles behind (the last M-cycle of a stall does not commute further).
`NoFrame` comes from `Stop.Quiet` (`noFrame_of_quiet`). -/

namespace Ratboy.Quick.CaseDmaStall

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Quick.Behind Ratboy.Quick.Frame Ratboy.Quick.Assembly
  Ratboy.Quick.AssemblyW Ratboy.Quick.CaseCart Ratboy.Quick.Lib Ratboy.Quick.Loop Ratboy.Quick.Sound
  Ratboy.Quick.CaseStallDma Ratboy.Quick.CaseHalt

set_option linter.unusedSectionVars false

variable {P A : Type} [LibPpu P] [QuickApu A]

/-! ## A quick M-cycle with a CPU-side update that may write the PPU -/

/-- **A quick M-cycle with a CPU-side update `U` is a reference M-cycle of the real state.** As
`AssemblyW.step_generic_w`; `U` may move the PPU by `f` (OAM DMA's write), needs to commute only
with the `n` T-cycles behind, and `hhalt` is the halt-flag law at the state after it. -/
theorem step_generic_f (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag}
    {gb gb' : Gb P A} {n : Nat} (h : LagW Good q gb n) (h' : LagW Good q gb' (n + 4))
    (U : Gb P A → Gb P A) (f : P → P) (c : Cart.Cart)
    (hcart : gb'.cart = gb.cart) (hphase : gb'.tick_phase = gb.tick_phase)
    (hticks : gb'.counters.ticks = gb.counters.ticks + UInt64.ofNat (4 * ticks_per_t gb))
    (hUs : ∀ (g : Gb P A) (k : Cart.Cart), U (Sc k g) = Sc k (U g))
    (hbase : base q gb' c = U (base q gb c))
    (hrun : run_t n (U (base q gb c)) = U (run_t n (base q gb c)))
    (hppu : ∀ g : Gb P A, (U g).ppu = f g.ppu)
    (hset : ∀ (g : Gb P A) (p : P), U { g with ppu := p } = { U g with ppu := f p })
    (hf : ∀ (p : P) (b : Bool), f (DmaPpu.set_halted p b) = DmaPpu.set_halted (f p) b)
    (hhalt : ∀ b : Bool, run_t M_T { U (run_t n (base q gb c)) with
          ppu := DmaPpu.set_halted (U (run_t n (base q gb c))).ppu b } =
        { run_t M_T (U (run_t n (base q gb c))) with
          ppu := DmaPpu.set_halted (run_t M_T (U (run_t n (base q gb c)))).ppu b })
    (out out' : Output)
    (hbody : m_cycle_body (real chunk q gb) out = (U (real chunk q gb), out', true)) :
    m_cycle (real chunk q gb) out = (real chunk q gb', out') := by
  have p1 : ticks_per_t gb = 1 ∨ ticks_per_t gb = 2 := by
    unfold ticks_per_t; split <;> first | exact Or.inl rfl | exact Or.inr rfl
  have p2 : ticks_per_t gb' = 1 ∨ ticks_per_t gb' = 2 := by
    unfold ticks_per_t; split <;> first | exact Or.inl rfl | exact Or.inr rfl
  have hsy := h.sync
  have hca := h.cart
  have hle := h.len
  have hle' := h'.len
  have hsy' := h'.sync
  have hca' := h'.cart
  have lt := gb.counters.ticks.toNat_lt
  have tn : gb'.counters.ticks.toNat =
      (gb.counters.ticks.toNat + 4 * ticks_per_t gb) % 2 ^ 64 := by
    rw [hticks, UInt64.toNat_add, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (a := 4 * ticks_per_t gb) (by omega)]
  have both : gb'.counters.ticks.toNat = gb.counters.ticks.toNat + 4 * ticks_per_t gb ∧
      ticks_per_t gb' = ticks_per_t gb := by
    rcases p1 with p1 | p1 <;> rcases p2 with p2 | p2 <;> rw [p1] at hle tn ⊢ <;>
      rw [p2] at hle' ⊢ <;> refine And.intro ?_ ?_ <;> omega
  obtain ⟨tn', tpt'⟩ := both
  have F := flushed_lagW chunk law h c
  have F' := flushed_lagW chunk law h' c
  have K : (cart_sync q gb).2.cart = iter Cart.Cart.tick (hits (phase_at gb q q.cart_at)
      (gb.counters.ticks - q.cart_at).toNat 256) gb.cart := by
    rw [cart_sync_eq]; rfl
  have K' : (cart_sync q gb').2.cart = iter Cart.Cart.tick (hits (phase_at gb' q q.cart_at)
      (gb'.counters.ticks - q.cart_at).toNat 256) gb'.cart := by
    rw [cart_sync_eq]; rfl
  have hR0 : U (run_t n (base q gb c)) = run_t n (base q gb' c) := by rw [hbase, hrun]
  have rest := run_t_rest n (base q gb' c)
  have tptU : ticks_per_t (U (run_t n (base q gb c))) = ticks_per_t gb := by
    rw [hR0, ← tpt']
    unfold ticks_per_t
    rw [rest.double_speed]
    rfl
  have phU : (U (run_t n (base q gb c))).tick_phase =
      gb.tick_phase + UInt8.ofNat (n * ticks_per_t gb) := by
    rw [hR0, run_t_phase, ← hphase, ← tpt']
    rfl
  have rR : real chunk q gb = Sc (cart_sync q gb).2.cart (tail (run_t n (base q gb c))) := by
    unfold real; rw [F]; rfl
  simp only [m_cycle, hbody, if_true]
  have e1 : U (real chunk q gb) = Sc (cart_sync q gb).2.cart
      { U (run_t n (base q gb c)) with
        ppu := DmaPpu.set_halted (U (run_t n (base q gb c))).ppu (held (run_t n (base q gb c))) } := by
    rw [rR, hUs]
    unfold tail
    rw [hset, hppu, hf]
  have e2 := hhalt (held (run_t n (base q gb c)))
  have e3 : run_t M_T (U (run_t n (base q gb c))) = run_t (n + 4) (base q gb' c) := by
    rw [hR0, ← Equiv.run_t_add]
    rfl
  have crystal : iter Cart.Cart.tick
        (hits (U (run_t n (base q gb c))).tick_phase.toNat
          (M_T * ticks_per_t (U (run_t n (base q gb c)))) 256) (cart_sync q gb).2.cart =
      (cart_sync q gb').2.cart := by
    rw [K, K', hcart, ← iter_add, tptU, phU]
    have d1 : (gb.counters.ticks - q.cart_at).toNat = gb.counters.ticks.toNat - q.cart_at.toNat :=
      UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega)
    have d2 : (gb'.counters.ticks - q.cart_at).toNat =
        gb.counters.ticks.toNat - q.cart_at.toNat + 4 * ticks_per_t gb := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega), tn']
      omega
    have d3 : (q.cart_at - q.synced).toNat = q.cart_at.toNat - q.synced.toNat :=
      UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega)
    have pa : phase_at gb q q.cart_at =
        (gb.tick_phase.toNat + (q.cart_at.toNat - q.synced.toNat)) % 256 := by
      unfold phase_at; rw [d3]
    have pa' : phase_at gb' q q.cart_at = phase_at gb q q.cart_at := by
      unfold phase_at; rw [hphase]
    have plt : phase_at gb q q.cart_at < 256 := by rw [pa]; omega
    have ph : (gb.tick_phase + UInt8.ofNat (n * ticks_per_t gb)).toNat =
        (phase_at gb q q.cart_at + (gb.counters.ticks.toNat - q.cart_at.toNat)) % 256 := by
      rw [pa, UInt8.toNat_add, UInt8.toNat_ofNat', ← hle]
      omega
    have m : M_T = 4 := rfl
    rw [pa', d1, d2, ph, m, hits_split256 _ _ _ plt]
  rw [e1, run_t_Sc]
  rw [show ∀ (x : Gb P A) (p : P), ({ x with ppu := p } : Gb P A).tick_phase = x.tick_phase from fun _ _ => rfl,
    show ∀ (x : Gb P A) (p : P), ticks_per_t ({ x with ppu := p } : Gb P A) = ticks_per_t x from fun _ _ => rfl,
    e2, e3, crystal]
  unfold real
  rw [F']
  simp only [m_cycle_tail, tail, Sc, law.halted_twice]
  rfl

/-! ## `NoFrame` from `Quiet` -/

/-- Nothing behind ends a frame before `next_event`. -/
theorem noFrame_of_quiet {q : Loop.Quick} {gb : Gb P A} {c : Cart.Cart} (hq : Stop.Quiet q gb c)
    (m : Nat) (h : q.lag.synced.toNat + m * ticks_per_t gb < q.next_event.toNat)
    (hm : q.lag.synced.toNat + m * ticks_per_t gb < 2 ^ 59 - 2 ^ 18) :
    NoFrame m (base q.lag gb c) := by
  intro j hj
  have : j * ticks_per_t gb ≤ m * ticks_per_t gb := Nat.mul_le_mul_right _ hj
  exact (hq j (by omega) (by omega)).2

/-! ## `skip_stall` -/

/-- One M-cycle of the stall keeps `LagW`. -/
theorem lagw_advs {Good Idle : Gb P A → Prop} (law : Laws Good Idle) (sl : StallLaws Good Idle)
    {q : Lag} {gb : Gb P A} {n : Nat} (h : LagW Good q gb n)
    (hroom : gb.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18)
    (howed : q.apu_owed.toNat + hits gb.tick_phase.toNat ((n + 4) * ticks_per_t gb) 2 < 2 ^ 64) :
    LagW Good q (advs gb) (n + 4) := by
  have a := lagok_advs law sl (lagok_lagcart law h gb.cart) hroom howed
  exact lagw_Sc law (lagw_of_lagok a) gb.cart

/-- **One M-cycle of the reset stall is a reference M-cycle of the real state** (`LagW` form). -/
theorem stall_step_w (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle)
    (sl : StallLaws Good Idle) {q : Lag} {gb : Gb P A} {n : Nat} (h : LagW Good q gb n)
    (out : Output) (hroom : gb.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18)
    (howed : q.apu_owed.toNat + hits gb.tick_phase.toNat ((n + 4) * ticks_per_t gb) 2 < 2 ^ 64)
    (hl : gb.joypad.lines_now = gb.joypad.lines) (hh : gb.cpu.joypad_held = (gb.joypad.lines != 0x0F))
    (hs : gb.stop_mode = false) (hph : gb.cpu.phase ≠ .halted) (hpause : gb.switch_pause = 0)
    (hwas : gb.hdma.was_halted = false) (hcopy : gb.hdma.copying = false) (hstall : gb.stall ≠ 0)
    (hbefore : gb.dma.halted_before = false) (hrun : gb.dma.running = false)
    (hen : DmaPpu.hdma_enabled (flushed chunk q gb).ppu = false)
    (hrq : DmaPpu.take_hdma_request (real chunk q gb).ppu = ((real chunk q gb).ppu, false))
    (c : Cart.Cart) (hidle : Idle (base q gb c)) (hnf : NoFrame n (base q gb c)) :
    m_cycle (real chunk q gb) out = (real chunk q (advs gb), out) := by
  have rr := rest_real_w chunk law h
  have hbody := Steps.body_stall (real chunk q gb) out
    ⟨by rw [rr.joypad]; exact hl, by rw [rr.cpu, rr.joypad]; exact hh, by rw [rr.stop_mode]; exact hs, hrq⟩
    (by rw [rr.cpu]; exact hph) (by rw [rr.switch_pause]; exact hpause)
    (by rw [rr.hdma]; exact hwas) (by rw [rr.hdma]; exact hcopy) (by rw [rr.stall]; exact hstall)
    (by rw [rr.dma]; exact hbefore) (by rw [rr.dma]; exact hrun)
  have hstop : (gb.cpu.phase == .stopped) = ((base q gb c).cpu.phase == .stopped) := rfl
  have gc : ∀ j, run_t j (Gc gb.cpu gb.wram gb.hram (gb.counters.cycles + 1) gb.counters.instructions
      (base q gb c)) = Gc gb.cpu gb.wram gb.hram (gb.counters.cycles + 1) gb.counters.instructions
      (run_t j (base q gb c)) := fun j => run_t_Gc j _ _ _ _ _ _ hstop
  have hnf' : NoFrame n (Gc gb.cpu gb.wram gb.hram (gb.counters.cycles + 1) gb.counters.instructions
      (base q gb c)) := by
    intro j hj
    rw [gc]
    exact hnf j hj
  have F := flushed_lagW chunk law h c
  have ppuF : (flushed chunk q gb).ppu = (run_t n (base q gb c)).ppu := by rw [F]; rfl
  have hid : Idle (St (gb.stall - 1) (Gc gb.cpu gb.wram gb.hram (gb.counters.cycles + 1)
      gb.counters.instructions (run_t n (base q gb c)))) :=
    sl.idle_stall _ _ (law.idle_gc _ _ _ _ _ _ (law.idle_run_t n _ hidle))
  have eU : ({ real chunk q gb with
        counters := { (real chunk q gb).counters with cycles := (real chunk q gb).counters.cycles + 1 },
        stall := (real chunk q gb).stall - 1 } : Gb P A) =
      St (gb.stall - 1) (Gc gb.cpu gb.wram gb.hram (gb.counters.cycles + 1) gb.counters.instructions
        (real chunk q gb)) := by
    rw [← rr.cpu, ← rr.wram, ← rr.hram, ← rr.cycles, ← rr.instructions, ← rr.stall]
    rfl
  refine step_generic_f chunk law h (lagw_advs law sl h hroom howed)
    (fun g => St (gb.stall - 1)
      (Gc gb.cpu gb.wram gb.hram (gb.counters.cycles + 1) gb.counters.instructions g))
    id c rfl rfl rfl (fun _ _ => rfl) rfl ?_ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) ?_
    out out (by rw [hbody, eU])
  · show run_t n (St _ (Gc _ _ _ _ _ (base q gb c))) = _
    rw [run_t_St _ n _ (Or.inr hnf'), gc]
  · intro b
    exact law.halt_flag M_T _ b hid (by
      show DmaPpu.hdma_enabled (run_t n (base q gb c)).ppu = false
      rw [← ppuF]; exact hen)

/-- The console as it stood at `synced`, after `k` stall M-cycles. -/
theorem base_advsN (q : Lag) (gb : Gb P A) (c : Cart.Cart) (k : Nat) :
    base q (advsN k gb) c = St (gb.stall - UInt32.ofNat k)
      (Gc gb.cpu gb.wram gb.hram (gb.counters.cycles + UInt64.ofNat k) gb.counters.instructions
        (base q gb c)) := by
  rw [advsN_eq]; rfl

/-- The T-cycles behind after `k` stall M-cycles are those behind before, while no frame ends. -/
theorem run_advsN (q : Lag) (gb : Gb P A) (c : Cart.Cart) (k j : Nat)
    (hnf : NoFrame j (base q gb c)) :
    run_t j (base q (advsN k gb) c) = St (gb.stall - UInt32.ofNat k)
      (Gc gb.cpu gb.wram gb.hram (gb.counters.cycles + UInt64.ofNat k) gb.counters.instructions
        (run_t j (base q gb c))) := by
  have hstop : (gb.cpu.phase == .stopped) = ((base q gb c).cpu.phase == .stopped) := rfl
  have gc : ∀ i, run_t i (Gc gb.cpu gb.wram gb.hram (gb.counters.cycles + UInt64.ofNat k)
        gb.counters.instructions (base q gb c)) =
      Gc gb.cpu gb.wram gb.hram (gb.counters.cycles + UInt64.ofNat k) gb.counters.instructions
        (run_t i (base q gb c)) := fun i => Behind.run_t_Gc i _ _ _ _ _ _ hstop
  have hnf' : NoFrame j (Gc gb.cpu gb.wram gb.hram (gb.counters.cycles + UInt64.ofNat k)
      gb.counters.instructions (base q gb c)) := by
    intro i hi
    rw [gc]
    exact hnf i hi
  rw [base_advsN, run_t_St _ j _ (Or.inr hnf'), gc]

theorem advsN_ticks (k : Nat) (gb : Gb P A) :
    (advsN k gb).counters.ticks = (advhN k gb).counters.ticks := by
  rw [advsN_eq, advhN_eq, m_ticks_eq]

/-- **`k` stall M-cycles are `k` reference cycles** (`LagW` form). `hquiet`: nothing behind ends a
frame at any of them. -/
theorem stall_iter_w (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle)
    (sl : StallLaws Good Idle) (input : Input) (hi : input.power = true) (out : Output)
    (c : Cart.Cart) :
    ∀ (k : Nat) (q : Lag) (gb : Gb P A) (n : Nat), LagW Good q gb n →
    gb.powered = true → gb.joypad.buttons = input.buttons →
    gb.joypad.lines_now = gb.joypad.lines → gb.cpu.joypad_held = (gb.joypad.lines != 0x0F) →
    gb.stop_mode = false → gb.cpu.phase ≠ .halted → gb.switch_pause = 0 →
    gb.hdma.was_halted = false → gb.hdma.copying = false → gb.dma.halted_before = false →
    gb.dma.running = false → Idle (base q gb c) → k ≤ gb.stall.toNat →
    (∀ j, j < k → NoFrame (n + 4 * j) (base q (advsN j gb) c)) →
    (∀ j, j < k → StallAt chunk q (advsN j gb) (n + 4 * j)) →
    LagW Good q (advsN k gb) (n + 4 * k) ∧
    (real chunk q (advsN k gb), out) =
      Sim.iter (fun s => Ratboy.Gb.cycle m_cycle s.1 input s.2) k (real chunk q gb, out) := by
  intro k
  induction k with
  | zero => intro q gb n h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; exact ⟨h, rfl⟩
  | succ k ih =>
    intro q gb n h hpw hbt hl hh hs hph hpause hwas hcopy hbefore hrun hidle hk hnf hat
    have a0 := hat 0 (by omega)
    have nf0 := hnf 0 (by omega)
    simp only [advsN, Nat.mul_zero, Nat.add_zero] at a0 nf0
    have rr := rest_real_w chunk law h
    have hstall : gb.stall ≠ 0 := by
      intro e; rw [e, UInt32.toNat_zero] at hk; omega
    have step := stall_step_w chunk law sl h out a0.room a0.owed hl hh hs hph hpause hwas hcopy hstall
      hbefore hrun a0.en a0.rq c hidle nf0
    have hw : Ratboy.Gb.cycle m_cycle (real chunk q gb) input out = m_cycle (real chunk q gb) out :=
      whole_m_cycle _ input out (by rw [rr.powered]; exact hpw) hi (by rw [rr.joypad]; exact hbt)
    have h' := lagw_advs law sl h a0.room a0.owed
    have pred := stall_pred gb.stall hstall
    have es : (advs gb).stall = gb.stall - 1 := rfl
    have hidle' : Idle (base q (advs gb) c) := by
      rw [base_advs]; exact sl.idle_stall _ _ (law.idle_gc _ _ _ _ _ _ hidle)
    have r := ih q (advs gb) (n + 4) h' hpw hbt hl hh hs hph hpause hwas hcopy hbefore hrun
      hidle' (by rw [es, pred]; exact Nat.le_sub_of_add_le hk)
      (by
        intro j hj
        have := hnf (j + 1) (by omega)
        rw [show n + 4 * (j + 1) = n + 4 + 4 * j by omega] at this
        exact this)
      (by
        intro j hj
        have := hat (j + 1) (by omega)
        rw [show n + 4 * (j + 1) = n + 4 + 4 * j by omega] at this
        exact this)
    refine ⟨?_, ?_⟩
    · rw [show n + 4 * (k + 1) = n + 4 + 4 * k by omega]; exact r.1
    · show (real chunk q (advsN k (advs gb)), out) =
        Sim.iter (fun s => Ratboy.Gb.cycle m_cycle s.1 input s.2) k
          (Ratboy.Gb.cycle m_cycle (real chunk q gb) input out)
      rw [hw, step]
      exact r.2

/-- With a stall left, the CPU is at no stop address. -/
theorem stop_false_stall (g : Gb P A) (out : Output) (stop : Lib.Stop) (f0 : UInt64) (s0 : Nat)
    (ht : g.counters.ticks.toNat < stop.ticks.toNat) (hc : g.counters.cycles.toNat < stop.cycles.toNat)
    (hf : (stop.on_frame && g.counters.frames != f0) = false)
    (hs : (stop.on_serial && out.serial.length != s0) = false) (hst : (g.stall == 0) = false) :
    should_stop g out stop f0 s0 = false := by
  have ha : at_stop_pc g stop = false := by
    unfold at_stop_pc
    rw [hst, Bool.and_false, Bool.false_and]
    rfl
  have h1 : ¬ (decide (g.counters.ticks ≥ stop.ticks) || decide (g.counters.cycles ≥ stop.cycles)) = true := by
    simp only [Bool.or_eq_true, not_or, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le]
    exact ⟨by omega, by omega⟩
  unfold should_stop
  rw [if_neg h1, if_neg (by rw [hf]; exact Bool.false_ne_true),
    if_neg (by rw [hs]; exact Bool.false_ne_true), ha]
  split <;> rfl

/-- What `skip_stall` checks. -/
theorem skip_stall_facts {gb g : Gb P A} {«until» : UInt64} {stop : Lib.Stop}
    (h : skip_stall gb «until» stop = some g) :
    gb.cpu.phase ≠ .halted ∧ gb.hdma.was_halted = false ∧ gb.dma.halted_before = false ∧
      0 < min (cycles_to gb «until» stop) gb.stall.toNat ∧
      g = advsN (min (cycles_to gb «until» stop) gb.stall.toNat) gb := by
  unfold skip_stall at h
  split at h
  · cases h
  rename_i hc
  have ek : (if cycles_to gb «until» stop > gb.stall.toNat then gb.stall.toNat
      else cycles_to gb «until» stop) = min (cycles_to gb «until» stop) gb.stall.toNat := by
    split
    · rename_i c; exact (Nat.min_eq_right (Nat.le_of_lt c)).symm
    · rename_i c; exact (Nat.min_eq_left (Nat.le_of_not_lt c)).symm
  dsimp only at h
  rw [ek] at h
  split at h
  · cases h
  rename_i hn
  injection h with h
  have c1 : gb.cpu.phase ≠ .halted := by
    intro e; apply hc; rw [e]; rfl
  have c2 : gb.hdma.was_halted = false := by
    cases e : gb.hdma.was_halted
    · rfl
    · exact absurd (by rw [e, Bool.or_true, Bool.true_or]) hc
  have c3 : gb.dma.halted_before = false := by
    cases e : gb.dma.halted_before
    · rfl
    · exact absurd (by rw [e, Bool.or_true]) hc
  refine ⟨c1, c2, c3, Nat.pos_of_ne_zero hn, ?_⟩
  rw [advsN_eq, ← h]

/-- `k` stall M-cycles keep the window. -/
theorem win_advsN {lim : UInt64} {m : UInt8} {q : Loop.Quick} {gb : Gb P A} {c : Cart.Cart} (k : Nat)
    (h : Stop.Win lim m q gb c) : Stop.Win lim m q (advsN k gb) c := by
  intro j hlt hr
  have tpt : ticks_per_t (advsN k gb) = ticks_per_t gb := by rw [advsN_eq]; rfl
  rw [tpt] at hlt hr
  have nq : NoFrame j (base q.lag gb c) := fun i hi => by
    have : i * ticks_per_t gb ≤ j * ticks_per_t gb := Nat.mul_le_mul_right _ hi
    exact (h i (by omega) (by omega)).2.2
  have quiet := h j hlt hr
  have eif : (advsN k gb).iflag = gb.iflag := by rw [advsN_eq]
  have eho : (advsN k gb).ppu_irq_hold = gb.ppu_irq_hold := by rw [advsN_eq]
  have efr : (advsN k gb).counters.frames = gb.counters.frames := by rw [advsN_eq]
  rw [run_advsN q.lag gb c k j nq, eif, eho, efr]
  exact quiet

theorem vr_advsN (k : Nat) (gb : Gb P A) (b : ByteArray) : Stop.vr (advsN k gb) b = advsN k (Stop.vr gb b) := by
  rw [advsN_eq, advsN_eq]; rfl

/-- **`skip_stall` keeps the cases.** -/
theorem case_stall (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle)
    (sl : StallLaws Good Idle) (input : Input)
    (stop : Lib.Stop) (f0 : UInt64) (s0 : Nat) (l : Final.L P A) (g : Gb P A) (inv : Inv Good l)
    (hs : should_stop l.2.1 l.2.2 stop f0 s0 = false)
    -- `StepKind.stall`
    (hi : input.power = true) (hpw : l.2.1.powered = true) (hpl : plain l.2.1 input = true)
    (_hstall : l.2.1.stall > 0)
    (hk : skip_stall l.2.1 l.1.next_event stop = some g)
    -- the extra facts
    (howe : l.1.lag.apu_owed.toNat < 2 ^ 59 - 2 ^ 18)
    (hfar : l.1.next_event.toNat ≤ 2 ^ 59 - 2 ^ 18 - 16 ∨ stop.ticks.toNat ≤ 2 ^ 59 - 2 ^ 18 - 16)
    (hidle : Idle (base l.1.lag l.2.1 l.2.1.cart))
    (hen : ∀ j, j < min (cycles_to l.2.1 l.1.next_event stop) l.2.1.stall.toNat →
      DmaPpu.hdma_enabled (flushed chunk l.1.lag (advsN j l.2.1)).ppu = false)
    (hrq : ∀ j, j < min (cycles_to l.2.1 l.1.next_event stop) l.2.1.stall.toNat →
      DmaPpu.take_hdma_request (real chunk l.1.lag (advsN j l.2.1)).ppu =
        ((real chunk l.1.lag (advsN j l.2.1)).ppu, false)) :
    CaseOk chunk input stop f0 s0 (Inv Good) l (l.1, g, l.2.2) := by
  obtain ⟨q, gb, out⟩ := l
  obtain ⟨⟨n, w⟩, iquiet, imap, _, ihold, ivq, iifc⟩ := inv
  dsimp only at w iquiet imap ihold ivq iifc hs hpw hpl hk howe hfar hidle hen hrq ⊢
  have p := plain_facts hpl
  obtain ⟨hph, hwas, hbefore, hpos, hg⟩ := skip_stall_facts hk
  have hcyc0 : 0 < cycles_to gb q.next_event stop := Nat.lt_of_lt_of_le hpos (Nat.min_le_left _ _)
  have b := cycles_to_bounds gb q.next_event stop hcyc0
  obtain ⟨_, hcyc, hfr, hser⟩ := not_stopped hs
  have kc : min (cycles_to gb q.next_event stop) gb.stall.toNat ≤ cycles_to gb q.next_event stop :=
    Nat.min_le_left _ _
  have ks : min (cycles_to gb q.next_event stop) gb.stall.toNat ≤ gb.stall.toNat := Nat.min_le_right _ _
  generalize min (cycles_to gb q.next_event stop) gb.stall.toNat = k at hg hpos hen hrq kc ks
  obtain ⟨b1, b2, b3, _⟩ := b
  have b3 := b3 hcyc
  have m : 4 ≤ 4 * ticks_per_t gb ∧ 4 * ticks_per_t gb ≤ 8 := by
    unfold ticks_per_t; split <;> exact ⟨by omega, by omega⟩
  have hmono : ∀ j, j < k → j * (4 * ticks_per_t gb) ≤
      (cycles_to gb q.next_event stop - 1) * (4 * ticks_per_t gb) :=
    fun j hj => Nat.mul_le_mul_right _ (by omega)
  have hlast := hmono (k - 1) (by omega)
  have hsucc : (k - 1) * (4 * ticks_per_t gb) + 4 * ticks_per_t gb = k * (4 * ticks_per_t gb) := by
    rw [← Nat.succ_mul, show (k - 1).succ = k by omega]
  have htot : gb.counters.ticks.toNat + k * (4 * ticks_per_t gb) < 2 ^ 59 - 2 ^ 18 - 8 := by
    rcases hfar with h | h <;> omega
  clear hfar  -- `omega` would split the disjunction classically
  -- the T-cycles behind at each of the M-cycles end before the next event
  have before : ∀ j, j < k → q.lag.synced.toNat + (n + 4 * j) * ticks_per_t gb < q.next_event.toNat := by
    intro j hj
    have e : (n + 4 * j) * ticks_per_t gb = n * ticks_per_t gb + j * (4 * ticks_per_t gb) := by
      rw [Nat.add_mul, Nat.mul_comm 4 j, Nat.mul_assoc]
    have := w.len; have := w.sync; have := w.cart; have := hmono j hj
    omega
  have nf : ∀ (c : Cart.Cart) j, j < k → NoFrame (n + 4 * j) (base q.lag gb c) :=
    fun c j hj => noFrame_of_quiet (iquiet c) _ (before j hj) (by
      have e : (n + 4 * j) * ticks_per_t gb = n * ticks_per_t gb + j * (4 * ticks_per_t gb) := by
        rw [Nat.add_mul, Nat.mul_comm 4 j, Nat.mul_assoc]
      have := w.len; have := w.sync; have := w.cart; have := htot
      have : j * (4 * ticks_per_t gb) ≤ k * (4 * ticks_per_t gb) := Nat.mul_le_mul_right _ (Nat.le_of_lt hj)
      omega)
  have nfj : ∀ (c : Cart.Cart) j, j < k → NoFrame (n + 4 * j) (base q.lag (advsN j gb) c) := by
    intro c j hj i hi'
    rw [run_advsN q.lag gb c j i (fun i' hi'' => nf c j hj i' (Nat.le_trans hi'' hi')), base_advsN]
    exact nf c j hj i hi'
  have at_ : ∀ j, j < k → StallAt chunk q.lag (advsN j gb) (n + 4 * j) := by
    intro j hj
    have hm : j * (4 * ticks_per_t gb) ≤ k * (4 * ticks_per_t gb) := Nat.mul_le_mul_right _ (Nat.le_of_lt hj)
    have t := advhN_ticks j gb (by omega)
    rw [← advsN_ticks] at t
    have tpt : ticks_per_t (advsN j gb) = ticks_per_t gb := by rw [advsN_eq]; rfl
    have ph : (advsN j gb).tick_phase = gb.tick_phase := by rw [advsN_eq]
    exact { room := by omega
            owed := by rw [tpt, ph]; exact owed_ok w howe _ j (by omega)
            en := hen j hj
            rq := hrq j hj }
  have iter : ∀ j, j ≤ k → LagW Good q.lag (advsN j gb) (n + 4 * j) ∧ (real chunk q.lag (advsN j gb), out) =
      Sim.iter (Final.ref input) j (real chunk q.lag gb, out) := by
    intro j hj
    exact stall_iter_w chunk law sl input hi out gb.cart j q.lag gb n w hpw p.buttons p.lines p.jheld
      p.stop hph p.pause hwas p.copy hbefore p.dma hidle (by omega)
      (fun i hi' => nfj gb.cart i (by omega)) (fun i hi' => at_ i (by omega))
  subst hg
  refine ⟨k, hpos, (iter k (Nat.le_refl _)).2, ?_, ?_⟩
  · intro j _ hj
    rw [← (iter j (by omega)).2]
    have hm := hmono j hj
    have hjk : j * (4 * ticks_per_t gb) ≤ k * (4 * ticks_per_t gb) := Nat.mul_le_mul_right _ (Nat.le_of_lt hj)
    have t := advhN_ticks j gb (by omega)
    rw [← advsN_ticks] at t
    have w' := (iter j (by omega)).1
    have rr := rest_real_w chunk law w'
    have cy : (advsN j gb).counters.cycles.toNat = gb.counters.cycles.toNat + j := by
      have hlt := stop.cycles.toNat_lt
      rw [advsN_eq]
      show (gb.counters.cycles + UInt64.ofNat j).toNat = _
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := j) (by omega),
        Nat.mod_eq_of_lt (by omega)]
    have st : ((advsN j gb).stall == 0) = false := by
      have e : (advsN j gb).stall = gb.stall - UInt32.ofNat j := by rw [advsN_eq]
      have lt := gb.stall.toNat_lt
      have ej : (UInt32.ofNat j).toNat = j := by
        rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      apply Bool.eq_false_iff.mpr
      intro h
      have := congrArg UInt32.toNat (beq_iff_eq.mp h)
      rw [e, UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, ej]; omega), ej,
        UInt32.toNat_zero] at this
      omega
    have fr : (real chunk q.lag (advsN j gb)).counters.frames = gb.counters.frames := by
      show (flushed chunk q.lag (advsN j gb)).counters.frames = _
      rw [flushed_lagW chunk law w' gb.cart, run_advsN q.lag gb gb.cart j _ (nf gb.cart j hj)]
      show (run_t (n + 4 * j) (base q.lag gb gb.cart)).counters.frames = _
      exact nf gb.cart j hj _ (Nat.le_refl _)
    apply stop_false_stall
    · rw [Stop.real_ticks]; show (advsN j gb).counters.ticks.toNat < _; omega
    · show (real chunk q.lag (advsN j gb)).counters.cycles.toNat < _
      rw [rr.cycles, cy]; omega
    · show (stop.on_frame && (real chunk q.lag (advsN j gb)).counters.frames != f0) = false
      rw [fr]; exact hfr
    · exact hser
    · show ((real chunk q.lag (advsN j gb)).stall == 0) = false
      rw [rr.stall]; exact st
  · refine { lag := ⟨_, (iter k (Nat.le_refl _)).1⟩, quiet := ?_, map := ?_, room := ?_, hold := ?_, vq := ?_, ifc := ?_ }
    · intro c j hlt hr
      dsimp only at hlt hr ⊢
      have tpt : ticks_per_t (advsN k gb) = ticks_per_t gb := by rw [advsN_eq]; rfl
      rw [tpt] at hlt hr
      have nq : NoFrame j (base q.lag gb c) := noFrame_of_quiet (iquiet c) _ hlt hr
      have quiet := iquiet c j hlt hr
      have eie : (advsN k gb).ie = gb.ie := by rw [advsN_eq]
      have eif : (advsN k gb).iflag = gb.iflag := by rw [advsN_eq]
      have efr : (advsN k gb).counters.frames = gb.counters.frames := by rw [advsN_eq]
      rw [run_advsN q.lag gb c k j nq, eie, eif, efr]
      exact quiet
    · dsimp only
      rw [advsN_eq]
      exact imap
    · show (advsN k gb).counters.ticks.toNat < 2 ^ 59 - 2 ^ 18
      rw [advsN_ticks, advhN_ticks k gb (by omega)]; omega
    · intro c j hlt hr
      dsimp only at hlt hr ⊢
      have tpt : ticks_per_t (advsN k gb) = ticks_per_t gb := by rw [advsN_eq]; rfl
      rw [tpt] at hlt hr
      have nq : NoFrame j (base q.lag gb c) := noFrame_of_quiet (iquiet c) _ hlt hr
      have quiet := ihold c j hlt hr
      have eie : (advsN k gb).ie = gb.ie := by rw [advsN_eq]
      have eho : (advsN k gb).ppu_irq_hold = gb.ppu_irq_hold := by rw [advsN_eq]
      rw [run_advsN q.lag gb c k j nq, eie, eho]
      exact quiet
    · intro c b
      dsimp only
      have eie : (advsN k gb).ie = gb.ie := by rw [advsN_eq]
      rw [vr_advsN, eie]
      exact win_advsN k (ivq c b)
    · intro hv c b
      dsimp only
      rw [vr_advsN]
      exact win_advsN k (iifc hv c b)

/-! ## `dma_cycle` -/

/-- The console after a `dma_cycle` M-cycle writing `v` at `i`. -/
def Gd (gb : Gb P A) (i v : UInt8) : Gb P A :=
  { U gb (wr i v gb) with counters := { (U gb (wr i v gb)).counters with
      ticks := gb.counters.ticks + m_ticks gb } }

/-- A `dma_cycle` M-cycle keeps the window. -/
theorem win_dma {Good Owned : Gb P A → Prop} (dl : DmaLaws Good Owned) {lim : UInt64} {m : UInt8}
    {q : Loop.Quick} {gb : Gb P A} {c : Cart.Cart} (i v : UInt8) (hown : Owned (base q.lag gb c))
    (hstop : ((dmaCpu gb).phase == .stopped) = (gb.cpu.phase == .stopped))
    (h : Stop.Win lim m q gb c) : Stop.Win lim m q (Gd gb i v) c := by
  intro j hj hr
  have quiet := h j hj hr
  have hb : base q.lag (Gd gb i v) c = U gb (wr i v (base q.lag gb c)) := rfl
  have cm : run_t j (U gb (wr i v (base q.lag gb c))) = U gb (wr i v (run_t j (base q.lag gb c))) := by
    unfold U
    rw [Commute.run_t_Wr, Behind.run_t_Gc j (dmaCpu gb) gb.wram (dmaHram gb) (gb.counters.cycles + 1)
      (if Cpu.at_fetch gb.cpu then gb.counters.instructions + 1 else gb.counters.instructions)
      (wr i v (base q.lag gb c)) hstop, dl.write_run_t j _ i v hown]
  rw [hb, cm]
  exact quiet

theorem vr_dma {Good : Gb P A → Prop} (vl : Stop.VramLaws Good) (gb : Gb P A) (i v : UInt8) (b : ByteArray) :
    Stop.vr (Gd gb i v) b = Gd (Stop.vr gb b) i v := by
  unfold Stop.vr Gd U wr Commute.Wr Gc
  dsimp only
  rw [vl.write]
  rfl

/-- What `plain_but_dma` checks. -/
structure PlainDma (gb : Gb P A) (input : Input) : Prop where
  copy : gb.hdma.copying = false
  req : gb.hdma.request = .None
  pre : gb.hdma.prefetched = false
  noirq : gb.hdma.no_irq = false
  en : DmaPpu.hdma_enabled gb.ppu = false
  stop : gb.stop_mode = false
  pause : gb.switch_pause = 0
  buttons : gb.joypad.buttons = input.buttons
  lines : gb.joypad.lines_now = gb.joypad.lines
  jheld : gb.cpu.joypad_held = (gb.joypad.lines != 0x0F)

theorem plain_dma_facts {gb : Gb P A} {input : Input} (h : plain_but_dma gb input = true) :
    PlainDma gb input := by
  unfold plain_but_dma at h
  split at h
  · cases h
  rename_i h1
  split at h
  · cases h
  rename_i h2
  split at h
  · cases h
  rename_i h3
  split at h
  · cases h
  split at h
  · cases h
  rename_i h5
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, bne_eq_false_iff_eq] at h1 h2 h3 h5
  dsimp only at h
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
  exact ⟨h1.1.1, h1.1.2, h2.1.1, h2.2, h3.1.1, h3.1.2, h3.2, h5, h.1, h.1 ▸ h.2⟩

/-- **`dma_cycle` keeps the cases.** -/
theorem case_dma (chunk : Bool) {Good Idle Owned : Gb P A → Prop} (law : Laws Good Idle)
    (dl : DmaLaws Good Owned) (input : Input)
    (stop : Lib.Stop) (f0 : UInt64) (s0 : Nat) (l : Final.L P A) (g : Gb P A) (inv : Inv Good l)
    (hs : should_stop l.2.1 l.2.2 stop f0 s0 = false)
    -- `StepKind.dma`
    (hi : input.power = true) (hpw : l.2.1.powered = true) (hrunning : l.2.1.dma.running = true)
    (hpl : plain_but_dma l.2.1 input = true) (hc : dma_cycle l.2.1 = some g)
    -- the extra facts
    (howe : l.1.lag.apu_owed.toNat < 2 ^ 59 - 2 ^ 18)
    (hlt : l.2.1.counters.ticks.toNat < l.1.next_event.toNat)
    (hfar : l.1.next_event.toNat ≤ 2 ^ 59 - 2 ^ 18 - 16 ∨ stop.ticks.toNat ≤ 2 ^ 59 - 2 ^ 18 - 16)
    (hrom : l.2.1.dma.src = .Rom → l.2.1.dma.reg < 0x80)
    (hack : (dmaCpu l.2.1).irq_ack = none) (hcstop : (dmaCpu l.2.1).phase ≠ .stopped)
    (hhold : halt_checking l.2.1.cpu = true → (flushed chunk l.1.lag l.2.1).ppu_irq_hold &&& l.2.1.ie = 0)
    (hen : DmaPpu.hdma_enabled (flushed chunk l.1.lag l.2.1).ppu = false)
    (hrq : DmaPpu.take_hdma_request (real chunk l.1.lag l.2.1).ppu =
      ((real chunk l.1.lag l.2.1).ppu, false))
    (hown : Owned (base l.1.lag l.2.1 l.2.1.cart))
    (vl : Stop.VramLaws Good) (hov : ∀ b, Owned (base l.1.lag (Stop.vr l.2.1 b) l.2.1.cart)) :
    CaseOk chunk input stop f0 s0 (Inv Good) l (l.1, g, l.2.2) := by
  obtain ⟨q, gb, out⟩ := l
  obtain ⟨⟨n, w⟩, iquiet, imap, _, ihold, ivq, iifc⟩ := inv
  dsimp only at w iquiet imap ihold ivq iifc hs hpw hrunning hpl hc howe hlt hfar hrom hack hcstop hhold hen hrq hown hov ⊢
  have p := plain_dma_facts hpl
  have hts := (not_stopped hs).1
  have htot : gb.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18 := by rcases hfar with h | h <;> omega
  have m : 4 ≤ 4 * ticks_per_t gb ∧ 4 * ticks_per_t gb ≤ 8 := by
    unfold ticks_per_t; split <;> exact ⟨by omega, by omega⟩
  have hroom : gb.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18 := by omega
  have howed : q.lag.apu_owed.toNat + hits gb.tick_phase.toNat ((n + 4) * ticks_per_t gb) 2 < 2 ^ 64 :=
    owed_ok w howe gb.tick_phase.toNat 0 (by omega)
  -- what `dma_cycle` checked
  have hrunnable : runnable gb = true := by
    cases e : runnable gb
    · unfold dma_cycle at hc
      dsimp only at hc
      rw [e] at hc
      simp at hc
    · rfl
  have run4 : running gb = true ∧ gb.halt_cycles = 0 ∧ gb.hdma.was_halted = false ∧
      gb.dma.halted_before = false := by
    unfold runnable at hrunnable
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hrunnable
    exact ⟨hrunnable.1.1.1, hrunnable.1.1.2, hrunnable.1.2, hrunnable.2⟩
  obtain ⟨hrn, hhalt, hwas, hbefore⟩ := run4
  have hph : gb.cpu.phase ≠ .halted := by
    intro e; unfold running at hrn; rw [e] at hrn; exact Bool.noConfusion hrn
  have hph2 : gb.cpu.phase ≠ .stopped := by
    intro e; unfold running at hrn; rw [e] at hrn; exact Bool.noConfusion hrn
  obtain ⟨⟨start, pos, src, _, stall, _, acc⟩, eg⟩ := dma_cycle_some gb g hc p.req p.en
    (fun i v => dl.en_write _ i v) hrunning hph hph2
  generalize hv : Dma.source_byte gb (gb.dma.pos + 1) = v at eg
  generalize hii : gb.dma.pos + 1 = i at eg hv
  have rr := rest_real_w chunk law w
  have rom := rom_real_w chunk law w
  have F := flushed_lagW chunk law w gb.cart
  have ppuF : (flushed chunk q.lag gb).ppu = (run_t n (base q.lag gb gb.cart)).ppu := by rw [F]; rfl
  -- the lagging console after the M-cycle
  have w' : LagW Good q.lag g (n + 4) := by
    have a := lagw_adv law w (dmaCpu gb) gb.wram (dmaHram gb) (gb.counters.cycles + 1)
      (if Cpu.at_fetch gb.cpu then gb.counters.instructions + 1 else gb.counters.instructions) hroom howed
    rw [eg, ← m_ticks_eq gb |>.symm]
    exact ⟨law.good_wr _ _ _ _ _ _ (dl.good_write _ i v a.good), a.sync, a.cart, a.len, a.owed,
      by show (DmaPpu.cc (DmaPpu.dma_write _ i v)).toNat ≤ _; rw [law.cc_write]; exact a.clock, a.tick, a.apu⟩
  -- `Quiet` gives the pending interrupts
  have before : q.lag.synced.toNat + n * ticks_per_t gb < q.next_event.toNat := by
    have := w.len; have := w.sync; have := w.cart; omega
  have hpend : gb.ie &&& (flushed chunk q.lag gb).iflag &&& 0x1F = gb.ie &&& gb.iflag &&& 0x1F := by
    have e : (flushed chunk q.lag gb).iflag = (run_t n (base q.lag gb gb.cart)).iflag := by rw [F]; rfl
    rw [e, and_swap, (iquiet gb.cart n before (by
      have := w.len; have := w.sync; have := w.cart; have := w.tick; omega)).1, and_swap]
  -- the source byte is the same on the real state
  have vr : PpuPort.vram (real chunk q.lag gb).ppu = PpuPort.vram gb.ppu ∧
      DmaPpu.vram_bank (real chunk q.lag gb).ppu = DmaPpu.vram_bank gb.ppu := by
    have a := dl.vram_run_t n (base q.lag gb gb.cart)
    rw [← ppuF] at a
    have b := dl.vram_halted (flushed chunk q.lag gb).ppu (held (flushed chunk q.lag gb))
    exact ⟨b.1.trans a.1, b.2.trans a.2⟩
  have hsrc : Dma.source_byte (real chunk q.lag gb) i = v := by
    rw [← hv]
    unfold Dma.source_byte
    rw [rr.dma]
    dsimp only
    cases e : gb.dma.src with
    | Rom =>
      have lt : ((gb.dma.reg.toUInt16 <<< 8) ||| i.toUInt16).toNat < 0x8000 := by
        have r := hrom e
        rw [UInt8.lt_iff_toNat_lt, show (0x80 : UInt8).toNat = 0x80 from rfl] at r
        have hb := i.toNat_lt
        rw [UInt16.toNat_or, UInt16.toNat_shiftLeft, UInt8.toNat_toUInt16, UInt8.toNat_toUInt16,
          show (8 : UInt16).toNat % 16 = 8 from rfl, Nat.shiftLeft_eq]
        exact Nat.or_lt_two_pow (n := 15) (by omega) (by omega)
      have lo : (gb.dma.reg.toUInt16 <<< 8) ||| i.toUInt16 < 0x8000 := by
        rw [UInt16.lt_iff_toNat_lt]; exact lt
      show (real chunk q.lag gb).cart.read _ = gb.cart.read _
      unfold Cart.Cart.read Cart.Cart.read_driven
      rw [if_pos lo, if_pos lo, rom.1, rom.2]
    | Sram => exact absurd e src
    | Vram => dsimp only; rw [vr.1, vr.2]
    | Wram =>
      dsimp only
      unfold wram_index
      rw [rr.cgb_mode, rr.svbk, rr.wram]
    | Invalid => rfl
    | Off => rfl
  -- the reference body on the real state
  have hp : (real chunk q.lag gb).ie &&& (real chunk q.lag gb).iflag &&& 0x1F = gb.ie &&& gb.iflag &&& 0x1F := by
    show (real chunk q.lag gb).ie &&& (flushed chunk q.lag gb).iflag &&& 0x1F = _
    rw [rr.ie, hpend]
  have eData : dmaData (real chunk q.lag gb) = dmaData gb := by unfold dmaData; rw [rr.cpu, rr.hram]
  have eHram : dmaHram (real chunk q.lag gb) = dmaHram gb := by unfold dmaHram; rw [rr.cpu, rr.hram]
  have eCpu : dmaCpu (real chunk q.lag gb) = dmaCpu gb := by unfold dmaCpu; rw [rr.cpu, hp, eData]
  have eU : ∀ x : Gb P A, U (real chunk q.lag gb) x = U gb x := by
    intro x
    unfold U
    rw [rr.halt_cycles, rr.cpu, rr.hdma, rr.dma, rr.ie, rr.joypad, eCpu, rr.wram, eHram, rr.cycles,
      rr.instructions]
  have cond : DmaCond (real chunk q.lag gb) :=
    { quiet := ⟨by rw [rr.joypad]; exact p.lines, by rw [rr.cpu, rr.joypad]; exact p.jheld,
        by rw [rr.stop_mode]; exact p.stop, hrq⟩
      phase := by rw [rr.cpu]; exact hph
      phase2 := by rw [rr.cpu]; exact hph2
      was := by rw [rr.hdma]; exact hwas
      copy := by rw [rr.hdma]; exact p.copy
      stall := by rw [rr.stall]; exact stall
      halt := by rw [rr.halt_cycles]; exact hhalt
      req := by rw [rr.hdma]; exact p.req
      pre := by rw [rr.hdma]; exact p.pre
      noirq := by rw [rr.hdma]; exact p.noirq
      pause := by rw [rr.switch_pause]; exact p.pause
      running := by rw [rr.dma]; exact hrunning
      pos := by rw [rr.dma]; exact pos
      start := by rw [rr.dma]; exact start
      before := by rw [rr.dma]; exact hbefore
      hold := by rw [rr.cpu, rr.ie]; exact hhold
      acc := by rw [rr.cpu]; exact acc
      ack := by rw [eCpu]; exact hack
      cstop := by rw [eCpu]; exact hcstop }
  have hbody := dma_body (real chunk q.lag gb) out cond (by
    rw [dl.en_write]
    exact (dl.en_halted _ _).trans hen)
  rw [rr.dma, hii, hsrc, eU] at hbody
  -- the T-cycles and the CPU's update
  have hstop : ((dmaCpu gb).phase == .stopped) = (gb.cpu.phase == .stopped) := by
    have a : ((dmaCpu gb).phase == .stopped) = false := by
      cases e : (dmaCpu gb).phase <;> first | rfl | exact absurd e hcstop
    have b : (gb.cpu.phase == .stopped) = false := by
      cases e : gb.cpu.phase <;> first | rfl | exact absurd e hph2
    exact a.trans b.symm
  have own : ∀ c, Owned (base q.lag gb c) := fun c => dl.own_rest (base q.lag gb gb.cart) _ rfl hown
  have comm : ∀ (c : Cart.Cart) (j : Nat),
      run_t j (U gb (wr i v (base q.lag gb c))) = U gb (wr i v (run_t j (base q.lag gb c))) := by
    intro c j
    unfold U
    rw [Commute.run_t_Wr, Behind.run_t_Gc j (dmaCpu gb) gb.wram (dmaHram gb) (gb.counters.cycles + 1)
      (if Cpu.at_fetch gb.cpu then gb.counters.instructions + 1 else gb.counters.instructions)
      (wr i v (base q.lag gb c)) hstop, dl.write_run_t j _ i v (own c)]
  have hbase : ∀ c, base q.lag g c = U gb (wr i v (base q.lag gb c)) := by
    intro c; rw [eg]; rfl
  have step : m_cycle (real chunk q.lag gb) out = (real chunk q.lag g, out) := by
    refine step_generic_f chunk law w w' (fun x => U gb (wr i v x))
      (fun y => DmaPpu.dma_write y i v) gb.cart (by rw [eg]; rfl) (by rw [eg]; rfl)
      (by rw [eg, ← m_ticks_eq gb]) (fun _ _ => rfl) (hbase _) (comm _ n)
      (fun _ => rfl) (fun _ _ => rfl) (fun y b => (dl.halted_write y b i v).symm) ?_ out out hbody
    intro b
    refine dl.halted_run_t M_T _ b ?_ ?_
    · refine dl.own_rest (wr i v (run_t n (base q.lag gb gb.cart))) _ rfl (dl.own_write _ _ _ ?_)
      exact dl.own_run_t n _ hown
    · show DmaPpu.hdma_enabled (DmaPpu.dma_write (run_t n (base q.lag gb gb.cart)).ppu i v) = false
      rw [dl.en_write, ← ppuF]
      exact hen
  have rr' := rest_real_w chunk law w
  refine ⟨1, Nat.one_pos, ?_, ?_, ?_⟩
  · show (real chunk q.lag g, out) = Ratboy.Gb.cycle m_cycle (real chunk q.lag gb) input out
    rw [whole_m_cycle _ input out (by rw [rr'.powered]; exact hpw) hi (by rw [rr'.joypad]; exact p.buttons),
      step]
  · intro j hj0 hj1
    omega
  · refine { lag := ⟨_, w'⟩, quiet := ?_, map := ?_, room := ?_, hold := ?_, vq := ?_, ifc := ?_ }
    · intro c j hj hr
      dsimp only at hj hr ⊢
      have tpt : ticks_per_t g = ticks_per_t gb := by rw [eg]; rfl
      rw [tpt] at hj hr
      have quiet := iquiet c j hj hr
      have eie : g.ie = gb.ie := by rw [eg]; rfl
      have eif : g.iflag = gb.iflag := by rw [eg]; rfl
      have efr : g.counters.frames = gb.counters.frames := by rw [eg]; rfl
      rw [hbase c, comm c j, eie, eif, efr]
      exact quiet
    · dsimp only
      rw [eg]
      exact imap
    · show g.counters.ticks.toNat < 2 ^ 59 - 2 ^ 18
      have t : g.counters.ticks = gb.counters.ticks + UInt64.ofNat (4 * ticks_per_t gb) := by
        rw [eg, ← m_ticks_eq gb]
      rw [t, UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := 4 * ticks_per_t gb) (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    · intro c j hj hr
      dsimp only at hj hr ⊢
      have tpt : ticks_per_t g = ticks_per_t gb := by rw [eg]; rfl
      rw [tpt] at hj hr
      have quiet := ihold c j hj hr
      have eie : g.ie = gb.ie := by rw [eg]; rfl
      have eho : g.ppu_irq_hold = gb.ppu_irq_hold := by rw [eg]; rfl
      rw [hbase c, comm c j, eie, eho]
      exact quiet
    · intro c b
      dsimp only
      have e : g = Gd gb i v := eg
      rw [e, vr_dma vl]
      exact win_dma dl i v (dl.own_rest (base q.lag (Stop.vr gb b) gb.cart) _ rfl (hov b)) hstop (ivq c b)
    · intro hv c b
      dsimp only
      have e : g = Gd gb i v := eg
      rw [e, vr_dma vl]
      exact win_dma dl i v (dl.own_rest (base q.lag (Stop.vr gb b) gb.cart) _ rfl (hov b)) hstop (iifc hv c b)

end Ratboy.Quick.CaseDmaStall
