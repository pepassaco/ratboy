/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.CaseBlockW
/-! # Facts about a block pass, for `quick_loop`

Where `CaseBlock.blk`'s M-cycles start (ticks, cycles), what the CPU is at inside a single
instruction, the real state at each intermediate M-cycle, and what `mstep` leaves alone. -/

namespace Ratboy.Quick.CaseRunBlk

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Cpu Ratboy.Quick.Behind Ratboy.Quick.Lib Ratboy.Quick.Loop
open Ratboy.Quick.Assembly Ratboy.Quick.CaseCart Ratboy.Quick.AssemblyW Ratboy.Quick.CaseIo
  Ratboy.Quick.CaseBlock Ratboy.Quick.CaseBlockW
open Ratboy.Quick.Block (Plan exec restore finalize busStep busRun)

variable {P A : Type} [LibPpu P] [QuickApu A]

/-! ## What the M-cycles leave alone -/

theorem mem_next_frame (q : Loop.Quick) (vbase : Nat) (g : Gb P A) :
    ∃ (p : P) (w h : ByteArray), mem_next q vbase g = { g with ppu := p, wram := w, hram := h } := by
  unfold mem_next
  split
  · unfold wr
    split
    · exact ⟨_, g.wram, g.hram, rfl⟩
    · split
      · exact ⟨g.ppu, _, g.hram, rfl⟩
      · exact ⟨g.ppu, g.wram, _, rfl⟩
  · exact ⟨g.ppu, g.wram, g.hram, rfl⟩

/-- `msteps` changes the CPU, VRAM (in the PPU), WRAM, HRAM and three counters only. -/
theorem msteps_frame (q : Loop.Quick) (vbase : Nat) :
    ∀ (j : Nat) (g : Gb P A), ∃ (c : Cpu.Cpu) (p : P) (w h : ByteArray) (cy ins t : UInt64),
      msteps q vbase j g = { g with cpu := c, ppu := p, wram := w, hram := h,
                                    counters := { g.counters with cycles := cy, instructions := ins,
                                                                  ticks := t } } := by
  intro j
  induction j with
  | zero => intro g; exact ⟨g.cpu, g.ppu, g.wram, g.hram, _, _, _, rfl⟩
  | succ j ih =>
    intro g
    have one : ∃ (c : Cpu.Cpu) (p : P) (w h : ByteArray) (cy ins t : UInt64),
        mstep q vbase g = { g with cpu := c, ppu := p, wram := w, hram := h,
                                   counters := { g.counters with cycles := cy, instructions := ins,
                                                                 ticks := t } } := by
      obtain ⟨p, w, h, e⟩ := mem_next_frame q vbase g
      unfold mstep
      rw [e]
      exact ⟨_, p, w, h, _, _, _, rfl⟩
    obtain ⟨c, p, w, h, cy, ins, t, e⟩ := one
    obtain ⟨c', p', w', h', cy', ins', t', e'⟩ := ih (mstep q vbase g)
    refine ⟨c', p', w', h', cy', ins', t', ?_⟩
    show msteps q vbase j (mstep q vbase g) = _
    rw [e', e]

/-- The fields of the console an `msteps` does not touch. -/
structure Kept (g g' : Gb P A) : Prop where
  config : g'.config = g.config
  boot : g'.boot = g.boot
  apu : g'.apu = g.apu
  cart : g'.cart = g.cart
  fea0 : g'.fea0 = g.fea0
  ie : g'.ie = g.ie
  iflag : g'.iflag = g.iflag
  timer : g'.timer = g.timer
  dma : g'.dma = g.dma
  hdma : g'.hdma = g.hdma
  serial : g'.serial = g.serial
  joypad : g'.joypad = g.joypad
  svbk : g'.svbk = g.svbk
  double_speed : g'.double_speed = g.double_speed
  switch_pause : g'.switch_pause = g.switch_pause
  stop_mode : g'.stop_mode = g.stop_mode
  stall : g'.stall = g.stall
  boot_mapped : g'.boot_mapped = g.boot_mapped
  cgb_mode : g'.cgb_mode = g.cgb_mode
  powered : g'.powered = g.powered
  tick_phase : g'.tick_phase = g.tick_phase
  lcd_off_dots : g'.lcd_off_dots = g.lcd_off_dots
  ppu_irq_hold : g'.ppu_irq_hold = g.ppu_irq_hold
  ppu_irq_due : g'.ppu_irq_due = g.ppu_irq_due
  blank_lcd : g'.blank_lcd = g.blank_lcd
  irq_time : g'.irq_time = g.irq_time
  halt_cycles : g'.halt_cycles = g.halt_cycles
  frames : g'.counters.frames = g.counters.frames
  vblanks : g'.counters.vblanks = g.counters.vblanks
  resets : g'.counters.resets = g.counters.resets

theorem msteps_kept (q : Loop.Quick) (vbase j : Nat) (g : Gb P A) : Kept g (msteps q vbase j g) := by
  obtain ⟨c, p, w, h, cy, ins, t, e⟩ := msteps_frame q vbase j g
  rw [e]
  constructor <;> rfl

theorem tpt_msteps (q : Loop.Quick) (vbase j : Nat) (g : Gb P A) :
    ticks_per_t (msteps q vbase j g) = ticks_per_t g := by
  unfold ticks_per_t; rw [(msteps_kept q vbase j g).double_speed]

theorem m_ticks_toNat (g : Gb P A) :
    (m_ticks g).toNat = 4 * ticks_per_t g ∧ (m_ticks g).toNat ≤ 8 := by
  have p12 : ticks_per_t g = 1 ∨ ticks_per_t g = 2 := by
    unfold ticks_per_t; split <;> first | exact Or.inl rfl | exact Or.inr rfl
  rw [m_ticks_eq g]
  rcases p12 with p | p <;> rw [p] <;> decide

theorem mstep_counts (q : Loop.Quick) (vbase : Nat) (g : Gb P A) :
    (mstep q vbase g).counters.ticks = g.counters.ticks + UInt64.ofNat (4 * ticks_per_t g) ∧
      (mstep q vbase g).counters.cycles = g.counters.cycles + 1 := by
  obtain ⟨p, w, h, e⟩ := mem_next_frame q vbase g
  unfold mstep
  rw [e]
  exact ⟨rfl, rfl⟩

/-- Every M-cycle adds `m_ticks` and one cycle (as `UInt64`, no hypothesis). -/
theorem msteps_counts (q : Loop.Quick) (vbase : Nat) :
    ∀ (j : Nat) (g : Gb P A),
      (msteps q vbase j g).counters.ticks = g.counters.ticks + UInt64.ofNat j * m_ticks g ∧
      (msteps q vbase j g).counters.cycles = g.counters.cycles + UInt64.ofNat j := by
  intro j
  induction j with
  | zero =>
    intro g
    refine ⟨?_, ?_⟩
    · show g.counters.ticks = _
      rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.zero_mul, UInt64.add_zero]
    · show g.counters.cycles = _
      rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]
  | succ j ih =>
    intro g
    have one := mstep_counts q vbase g
    have k := msteps_kept q vbase 1 g
    have mt : m_ticks (mstep q vbase g) = m_ticks g := by
      have d : (mstep q vbase g).double_speed = g.double_speed := k.double_speed
      unfold m_ticks; rw [d]
    obtain ⟨a, b⟩ := ih (mstep q vbase g)
    refine ⟨?_, ?_⟩
    · show (msteps q vbase j (mstep q vbase g)).counters.ticks = _
      rw [a, mt, one.1, ← m_ticks_eq g]
      exact sum_step _ _ j
    · show (msteps q vbase j (mstep q vbase g)).counters.cycles = _
      rw [b, one.2]
      exact sum_one _ j

theorem ofNat_mul_add_toNat (t mt : UInt64) (j : Nat) (hmt : mt.toNat ≤ 8) (hj : j ≤ 600006)
    (ht : t.toNat + 2 ^ 23 < 2 ^ 64) :
    (t + UInt64.ofNat j * mt).toNat = t.toNat + j * mt.toNat := by
  have h : j * mt.toNat ≤ 600006 * 8 := Nat.mul_le_mul hj hmt
  have hm : (UInt64.ofNat j * mt).toNat = j * mt.toNat := by
    rw [UInt64.toNat_mul, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := j) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [UInt64.toNat_add, hm, Nat.mod_eq_of_lt (by omega)]

/-! ## The loop -/

/-- What is known when `run_loop` accepts an instruction of `p` from `s`. -/
structure Accept (q : Loop.Quick) (e : Env) (s : St P A) (c' : Cpu.Cpu) (p : Plan) : Prop where
  ime : ¬ (s.c.ime && e.pending != 0) = true
  ticks : ¬ s.ticks ≥ e.limit
  room : ¬ s.cycles + 6 > e.room
  last : s.ticks + e.mt * 5 < e.limit ∨ s.ticks + (UInt64.ofNat p.n - 1) * e.mt < e.limit
  exec : ∃ v op, rd q s.g s.c.pc = some op ∧ exec ⟨rd q s.g⟩ s.c { vram := v } op = (c', p, true)
  oam : ¬ (e.dmg && Block.may_hit_oam s.c) = true

/-- One pass: the loop stops with the variables unchanged, or accepts an instruction and then
stops (`single`) or goes on. -/
theorem run_pass (q : Loop.Quick) (vbase : Nat) (e : Env) (fuel : Nat) (s : St P A) :
    run_loop q vbase e (fuel + 1) s = s ∨
      ∃ c' p, Accept q e s c' p ∧
        run_loop q vbase e (fuel + 1) s =
          if e.single = true then s.accept q vbase e c' p
          else run_loop q vbase e fuel (s.accept q vbase e c' p) := by
  rw [run_loop]
  split
  · exact Or.inl rfl
  rename_i hgo
  have hime : ¬ (s.c.ime && e.pending != 0) = true := by
    intro h; apply hgo; rw [h]; rfl
  have hticks : ¬ s.ticks ≥ e.limit := by
    intro h; apply hgo; rw [decide_eq_true h]; simp only [Bool.or_true, Bool.true_or]
  have hroom : ¬ s.cycles + 6 > e.room := by
    intro h; apply hgo; rw [decide_eq_true h]; simp only [Bool.or_true]
  split
  · exact Or.inl rfl
  rename_i hoam
  split
  · exact Or.inl rfl
  rename_i op hop
  dsimp only
  generalize hr : exec ⟨rd q s.g⟩ s.c
    { vram := decide (s.ticks + e.mt * 5 < e.vu) } op = r
  obtain ⟨c', p, b⟩ := r
  dsimp only
  split
  · rename_i hlast
    split
    · exact Or.inl rfl
    · rename_i h
      cases b
      · exact absurd rfl h
      refine Or.inr ⟨c', p, ⟨hime, hticks, hroom, Or.inr ?_, ⟨_, op, hop, hr⟩, hoam⟩, rfl⟩
      apply Decidable.byContradiction
      intro x
      apply h
      have y : decide (s.ticks + (UInt64.ofNat p.n - 1) * e.mt ≥ e.limit) = true := by
        apply decide_eq_true
        rw [ge_iff_le, UInt64.le_iff_toNat_le]
        rw [UInt64.lt_iff_toNat_lt] at x
        omega
      rw [y]; exact Bool.or_true _
  · rename_i hlast
    have hl : s.ticks + e.mt * 5 < e.limit := by
      apply Decidable.byContradiction
      intro x
      apply hlast
      apply decide_eq_true
      rw [ge_iff_le, UInt64.le_iff_toNat_le]
      rw [UInt64.lt_iff_toNat_lt] at x
      omega
    split
    · rename_i h
      have hb : b = false := by cases b <;> first | rfl | cases h
      subst hb
      have back : restore s.c c' = s.c := by
        have := Block.exec_reject ⟨rd q s.g⟩ s.c { vram := decide (s.ticks + e.mt * 5 < e.vu) } op
          (by rw [hr])
        rw [hr] at this
        exact this
      rw [back]
      exact Or.inl rfl
    · rename_i h
      cases b
      · exact absurd rfl h
      exact Or.inr ⟨c', p, ⟨hime, hticks, hroom, Or.inl hl, ⟨_, op, hop, hr⟩, hoam⟩, rfl⟩

/-- Induction over the loop, on the number of M-cycles run. -/
theorem loop_ind (q : Loop.Quick) (vbase : Nat) (g0 : Gb P A) (e : Env) (R : Nat → Prop)
    (step : ∀ (s : St P A) (total count : Nat) (c' : Cpu.Cpu) (p : Plan),
      Inv q vbase g0 e s total count → total + 6 ≤ 600000 → R total → Accept q e s c' p →
      0 < p.n → p.n ≤ 6 → R (total + p.n)) :
    ∀ (fuel : Nat) (s : St P A) (total count : Nat), Inv q vbase g0 e s total count →
    total + 6 * fuel ≤ 600000 → R total →
    ∃ total' count', Inv q vbase g0 e (run_loop q vbase e fuel s) total' count' ∧ R total' ∧
      total' ≤ total + 6 * fuel ∧ count' ≤ count + fuel := by
  intro fuel
  induction fuel with
  | zero => intro s total count I _ r; exact ⟨total, count, I, r, Nat.le_refl _, Nat.le_refl _⟩
  | succ fuel ih =>
    intro s total count I hb r
    rcases run_pass q vbase e fuel s with h | ⟨c', p, a, h⟩
    · rw [h]
      exact ⟨total, count, I, r, Nat.le_add_right _ _, Nat.le_add_right _ _⟩
    · obtain ⟨v, op, hop, hex⟩ := a.exec
      obtain ⟨h6, I'⟩ := inv_accept q vbase g0 e s total count I v op c' p a.ime hop hex
      have hirq : ¬(s.c.ime = true ∧ (((irq_of g0).pending &&& 0x1F) != 0) = true) := by
        intro ⟨x, y⟩
        apply a.ime
        have z : (irq_of g0).pending &&& 0x1F = e.pending := by
          rw [I.pend]; exact and_idem31 _
        rw [z] at y
        rw [x, y]; rfl
      have hn := (Block.block_eq (bus q vbase) v (fun _ => irq_of g0) s.g s.c c' p op
        I.halt_bug hirq hop hex).1
      have r' := step s total count c' p I (by omega) r a hn h6
      rw [h]
      split
      · exact ⟨_, _, I', r', by omega, by omega⟩
      · obtain ⟨t, k, J, rt, ht, hk⟩ := ih _ _ _ I' (by omega) r'
        exact ⟨t, k, J, rt, by omega, by omega⟩

theorem inv_start (q : Loop.Quick) (gb : Gb P A) (limit room : UInt64) (single : Bool)
    (hfin : finalize gb.cpu = gb.cpu) (hhb : gb.cpu.halt_bug = false) :
    Inv q (vram_base gb) gb (env q gb (m_ticks gb) limit room (gb.ie &&& gb.iflag &&& 0x1F) single)
      ⟨gb.cpu, gb, gb.counters.ticks, 0, 0⟩ 0 0 := by
  refine
    { mem := rfl, cpu := hfin.symm, counters := ?_, cycles := rfl, cnt := rfl,
      pos := fun _ => ⟨rfl, rfl, rfl⟩, ok := fun j hj => absurd hj (Nat.not_lt_zero j),
      halt_bug := hhb, mt := m_ticks_eq gb,
      pend := rfl, ie := rfl, iflag := rfl, ds := rfl, gc := rfl }
  show gb.counters = _
  dsimp only
  rw [UInt64.add_zero, UInt64.add_zero]

theorem finish_fst (g0 : Gb P A) (s : St P A) : (finish_run g0 s).1 = s.cycles.toNat := by
  unfold finish_run
  split <;> rfl

/-- A property of the number of M-cycles kept by every accepted instruction holds of `blk`'s `k`;
and the CPU `blk` leaves is at an instruction boundary. -/
theorem blk_ind (q : Loop.Quick) (gb : Gb P A) (limit room : UInt64) (single : Bool)
    (hfin : finalize gb.cpu = gb.cpu) (k : Nat) (gb' : Gb P A)
    (hb : blk q gb (m_ticks gb) limit room (gb.ie &&& gb.iflag &&& 0x1F) single = (k, gb'))
    (R : Nat → Prop) (r0 : R 0)
    (step : ∀ (s : St P A) (total count : Nat) (c' : Cpu.Cpu) (p : Plan),
      Inv q (vram_base gb) gb (env q gb (m_ticks gb) limit room (gb.ie &&& gb.iflag &&& 0x1F) single)
        s total count →
      total + 6 ≤ 600000 → R total →
      Accept q (env q gb (m_ticks gb) limit room (gb.ie &&& gb.iflag &&& 0x1F) single) s c' p →
      0 < p.n → p.n ≤ 6 → R (total + p.n)) :
    R k ∧ finalize gb'.cpu = gb'.cpu := by
  have e := (blk_msteps q gb limit room single hfin k gb' hb).1
  unfold blk at hb
  split at hb
  · injection hb with h1 h2
    subst h1 h2
    exact ⟨r0, hfin⟩
  rename_i hstart
  have hhb : gb.cpu.halt_bug = false := by
    cases x : gb.cpu.halt_bug
    · rfl
    · exact absurd (by rw [x, Bool.or_true]) hstart
  obtain ⟨total, count, I, r, ht, _⟩ := loop_ind q (vram_base gb) gb
    (env q gb (m_ticks gb) limit room (gb.ie &&& gb.iflag &&& 0x1F) single) R step 100000 _ 0 0
    (inv_start q gb limit room single hfin hhb) (by omega) r0
  have hk : k = total := by
    have h1 := congrArg Prod.fst hb
    rw [finish_fst] at h1
    dsimp only at h1
    rw [← h1, I.cycles, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  subst hk
  refine ⟨r, ?_⟩
  rw [e, I.cpu]
  rfl

/-! ## 1. Where the M-cycles start: ticks -/

/-- **Every M-cycle of the block starts before `limit`**, at `ticks + j * m_ticks`. -/
theorem blk_ticks (q : Loop.Quick) (gb : Gb P A) (limit room : UInt64) (single : Bool)
    (hfin : finalize gb.cpu = gb.cpu) (hfar : gb.counters.ticks.toNat + 2 ^ 23 < 2 ^ 64)
    (k : Nat) (gb' : Gb P A)
    (hb : blk q gb (m_ticks gb) limit room (gb.ie &&& gb.iflag &&& 0x1F) single = (k, gb')) :
    (∀ j, j < k →
      (msteps q (vram_base gb) j gb).counters.ticks.toNat =
          gb.counters.ticks.toNat + j * (m_ticks gb).toNat ∧
        (msteps q (vram_base gb) j gb).counters.ticks.toNat < limit.toNat) ∧
      gb'.counters.ticks.toNat = gb.counters.ticks.toNat + k * (m_ticks gb).toNat ∧ k ≤ 600000 := by
  have hmt := (m_ticks_toNat gb).2
  have at_ : ∀ j, j ≤ 600006 → (msteps q (vram_base gb) j gb).counters.ticks.toNat =
      gb.counters.ticks.toNat + j * (m_ticks gb).toNat := by
    intro j hj
    rw [(msteps_counts q (vram_base gb) j gb).1]
    exact ofNat_mul_add_toNat _ _ j hmt hj hfar
  have h := blk_ind q gb limit room single hfin k gb' hb
    (fun n => n ≤ 600000 ∧ ∀ j, j < n → gb.counters.ticks.toNat + j * (m_ticks gb).toNat < limit.toNat)
    ⟨Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    (by
      intro s total count c' p I hbnd r a hn h6
      refine ⟨by omega, ?_⟩
      intro j hj
      by_cases hlt : j < total
      · exact r.2 j hlt
      obtain ⟨i, hi⟩ : ∃ i, j = total + i := ⟨j - total, by omega⟩
      have hs : s.ticks.toNat = gb.counters.ticks.toNat + total * (m_ticks gb).toNat := by
        have : (msteps q (vram_base gb) total gb).counters.ticks = s.ticks := by rw [I.counters]
        rw [← this]
        exact at_ total (by omega)
      have htm : total * (m_ticks gb).toNat ≤ 600000 * 8 := Nat.mul_le_mul (by omega) hmt
      have expand : gb.counters.ticks.toNat + j * (m_ticks gb).toNat =
          s.ticks.toNat + i * (m_ticks gb).toNat := by
        rw [hs, hi, Nat.add_mul]; omega
      rw [expand]
      rcases a.last with x | x
      · change s.ticks + m_ticks gb * 5 < limit at x
        have h5 : (m_ticks gb * 5).toNat = (m_ticks gb).toNat * 5 := by
          rw [UInt64.toNat_mul, show (5 : UInt64).toNat = 5 from rfl, Nat.mod_eq_of_lt (by omega)]
        rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, h5, Nat.mod_eq_of_lt (by omega)] at x
        have : i * (m_ticks gb).toNat ≤ 5 * (m_ticks gb).toNat := Nat.mul_le_mul_right _ (by omega)
        omega
      · change s.ticks + (UInt64.ofNat p.n - 1) * m_ticks gb < limit at x
        have hn1 : (UInt64.ofNat p.n - 1).toNat = p.n - 1 := by
          have o : (UInt64.ofNat p.n).toNat = p.n := by
            rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          rw [UInt64.toNat_sub_of_le _ _ (by
            rw [UInt64.le_iff_toNat_le, o, show (1 : UInt64).toNat = 1 from rfl]; omega), o]
          rfl
        have hpm : (p.n - 1) * (m_ticks gb).toNat ≤ 5 * 8 := Nat.mul_le_mul (by omega) hmt
        have h5 : ((UInt64.ofNat p.n - 1) * m_ticks gb).toNat = (p.n - 1) * (m_ticks gb).toNat := by
          rw [UInt64.toNat_mul, hn1, Nat.mod_eq_of_lt (by omega)]
        rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, h5, Nat.mod_eq_of_lt (by omega)] at x
        have : i * (m_ticks gb).toNat ≤ (p.n - 1) * (m_ticks gb).toNat :=
          Nat.mul_le_mul_right _ (by omega)
        omega)
  obtain ⟨⟨hk, hl⟩, _⟩ := h
  refine ⟨?_, ?_, hk⟩
  · intro j hj
    have a := at_ j (by omega)
    exact ⟨a, by rw [a]; exact hl j hj⟩
  · rw [(blk_msteps q gb limit room single hfin k gb' hb).1]
    exact at_ k (by omega)

/-! ## 2. Cycles -/

/-- **At most `room` M-cycles**, each adding one to `cycles`. -/
theorem blk_cycles_le (q : Loop.Quick) (gb : Gb P A) (limit room : UInt64) (single : Bool)
    (hfin : finalize gb.cpu = gb.cpu) (k : Nat) (gb' : Gb P A)
    (hb : blk q gb (m_ticks gb) limit room (gb.ie &&& gb.iflag &&& 0x1F) single = (k, gb')) :
    k ≤ room.toNat ∧ k ≤ 600000 ∧ gb'.counters.cycles = gb.counters.cycles + UInt64.ofNat k := by
  have h := blk_ind q gb limit room single hfin k gb' hb
    (fun n => n ≤ room.toNat ∧ n ≤ 600000) ⟨Nat.zero_le _, Nat.zero_le _⟩
    (by
      intro s total count c' p I hbnd r a _ h6
      have x : ¬ s.cycles + 6 > room := a.room
      have hc : s.cycles.toNat = total := by
        rw [I.cycles, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.toNat_add, hc,
        show (6 : UInt64).toNat = 6 from rfl, Nat.mod_eq_of_lt (by omega)] at x
      exact ⟨by omega, by omega⟩)
  refine ⟨h.1.1, h.1.2, ?_⟩
  rw [(blk_msteps q gb limit room single hfin k gb' hb).1]
  exact (msteps_counts q (vram_base gb) k gb).2

/-- `blk_cycles_le` in `Nat`: with `room = stop.cycles - cycles`, every M-cycle of the block
starts before `stop.cycles`, and the block ends at or before it. -/
theorem blk_cycles_nat (q : Loop.Quick) (gb : Gb P A) (limit room : UInt64) (single : Bool)
    (hfin : finalize gb.cpu = gb.cpu) (hfit : gb.counters.cycles.toNat + room.toNat < 2 ^ 64)
    (k : Nat) (gb' : Gb P A)
    (hb : blk q gb (m_ticks gb) limit room (gb.ie &&& gb.iflag &&& 0x1F) single = (k, gb')) :
    (∀ j, j ≤ k →
      (msteps q (vram_base gb) j gb).counters.cycles.toNat = gb.counters.cycles.toNat + j) ∧
      (∀ j, j < k → (msteps q (vram_base gb) j gb).counters.cycles.toNat <
        gb.counters.cycles.toNat + room.toNat) ∧
      gb'.counters.cycles.toNat = gb.counters.cycles.toNat + k ∧
      gb'.counters.cycles.toNat ≤ gb.counters.cycles.toNat + room.toNat := by
  have h := blk_cycles_le q gb limit room single hfin k gb' hb
  have at_ : ∀ j, j ≤ k →
      (msteps q (vram_base gb) j gb).counters.cycles.toNat = gb.counters.cycles.toNat + j := by
    intro j hj
    have := h.1
    rw [(msteps_counts q (vram_base gb) j gb).2, UInt64.toNat_add, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (a := j) (by omega), Nat.mod_eq_of_lt (by omega)]
  have e : gb'.counters.cycles.toNat = gb.counters.cycles.toNat + k := by
    rw [(blk_msteps q gb limit room single hfin k gb' hb).1]
    exact at_ k (Nat.le_refl _)
  have := h.1
  refine ⟨at_, ?_, e, by omega⟩
  intro j hj
  rw [at_ j (by omega)]; omega

/-! ## 3. Inside a single instruction -/

/-- Inside one instruction's `busRun` the CPU is in phase `.exec`. -/
theorem run_exec (q : Loop.Quick) (vbase : Nat) (v : Bool) (irq : Irq) :
    ∀ (n : Nat) (g m : Gb P A) (cf : Cpu.Cpu) (mf : Gb P A), g = frame m g → irq_of g = irq →
    busRun (bus q vbase) v (fun _ => irq) n (g.cpu, m) = some (cf, mf) →
    ∀ j, 0 < j → j < n → (msteps q vbase j g).cpu.phase = .exec := by
  intro n
  induction n with
  | zero => intro g m cf mf _ _ _ j _ hj; exact absurd hj (Nat.not_lt_zero j)
  | succ n ih =>
    intro g m cf mf hg hirq hrun j hj0 hj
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
        rw [← hirq] at hs
        obtain ⟨_, hcpu, hfr, _, hie, hif, _⟩ := mstep_bus q vbase v g m hg c1 m1 hs
        have hph : c1.phase = .exec := by
          rw [Bool.or_eq_true] at hc
          rcases hc with h | h
          · have : n = 0 := of_decide_eq_true h
            omega
          · revert h; dsimp only; cases c1.phase <;> intro h <;> first | rfl | cases h
        have hirq1 : irq_of (mstep q vbase g) = irq := by
          rw [← hirq]; unfold irq_of; rw [hie, hif]
        have hrun1 : busRun (bus q vbase) v (fun _ => irq) n ((mstep q vbase g).cpu, m1) = some (cf, mf) := by
          rw [hcpu]; exact hrun
        cases j with
        | zero => exact absurd hj0 (Nat.lt_irrefl 0)
        | succ j =>
          cases j with
          | zero =>
            show (mstep q vbase g).cpu.phase = .exec
            rw [hcpu]; exact hph
          | succ j =>
            exact ih (mstep q vbase g) m1 cf mf hfr hirq1 hrun1 (j + 1) (Nat.succ_pos _) (by omega)

/-- **With `single`, the block is inside one instruction**: between its first and last M-cycle the
CPU is never at a fetch. -/
theorem blk_single_exec (q : Loop.Quick) (gb : Gb P A) (limit room : UInt64)
    (hfin : finalize gb.cpu = gb.cpu) (k : Nat) (gb' : Gb P A)
    (hb : blk q gb (m_ticks gb) limit room (gb.ie &&& gb.iflag &&& 0x1F) true = (k, gb')) :
    (∀ j, 0 < j → j < k → (msteps q (vram_base gb) j gb).cpu.phase = .exec) ∧ k ≤ 6 := by
  unfold blk at hb
  split at hb
  · injection hb with h1 h2
    subst h1
    exact ⟨fun j _ hj => absurd hj (Nat.not_lt_zero j), Nat.zero_le _⟩
  rename_i hstart
  have hhb : gb.cpu.halt_bug = false := by
    cases x : gb.cpu.halt_bug
    · rfl
    · exact absurd (by rw [x, Bool.or_true]) hstart
  have I0 := inv_start q gb limit room true hfin hhb
  have hk := congrArg Prod.fst hb
  rw [finish_fst] at hk
  dsimp only at hk
  have pass := run_pass q (vram_base gb)
    (env q gb (m_ticks gb) limit room (gb.ie &&& gb.iflag &&& 0x1F) true) 99999
    ⟨gb.cpu, gb, gb.counters.ticks, 0, 0⟩
  rw [show (99999 : Nat) + 1 = 100000 from rfl] at pass
  rcases pass with h | ⟨c', p, a, h⟩
  · rw [h] at hk
    have : k = 0 := hk.symm
    subst this
    exact ⟨fun j _ hj => absurd hj (Nat.not_lt_zero j), Nat.zero_le _⟩
  obtain ⟨v, op, hop, hex⟩ := a.exec
  obtain ⟨h6, _⟩ := inv_accept q _ gb _ _ 0 0 I0 v op c' p a.ime hop hex
  have hirq : ¬(gb.cpu.ime = true ∧ (((irq_of gb).pending &&& 0x1F) != 0) = true) := by
    intro ⟨x, y⟩
    apply a.ime
    have y' : ((gb.ie &&& gb.iflag &&& 0x1F) != 0) = true := by
      have z : (irq_of gb).pending &&& 0x1F = gb.ie &&& gb.iflag &&& 0x1F := and_idem31 _
      rw [z] at y; exact y
    show (gb.cpu.ime && (gb.ie &&& gb.iflag &&& 0x1F) != 0) = true
    rw [x, y']; rfl
  have hrun := (Block.block_eq (bus q (vram_base gb)) v (fun _ => irq_of gb) gb gb.cpu c' p op
    hhb hirq hop hex).2
  rw [hfin] at hrun
  have kn : k = p.n := by
    rw [h] at hk
    change (0 + UInt64.ofNat p.n : UInt64).toNat = k at hk
    rw [UInt64.zero_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hk
    exact hk.symm
  subst kn
  exact ⟨run_exec q (vram_base gb) v (irq_of gb) p.n gb gb _ _ rfl rfl hrun, h6⟩

/-! ## 4. The real state at each M-cycle -/

/-- **Each M-cycle of the block is at the real state after as many reference cycles.** The
hypotheses are `CaseBlockW.blk_cycles_w'`'s. -/
theorem blk_mid_real (chunk : Bool) {Good Idle : Gb P A → Prop} {Caught : P → Prop}
    (law : Laws Good Idle) (io : IoLaws Good Idle Caught) (pl : PutLaws P) (input : Input)
    (hi : input.power = true) (out : Output) (q : Loop.Quick) (gb : Gb P A) (n : Nat) (c0 : Cart.Cart)
    (h : LagW Good q.lag gb n) (hmap : Map q gb) (hpw : gb.powered = true)
    (hbt : gb.joypad.buttons = input.buttons) (hfin : finalize gb.cpu = gb.cpu)
    (hlt : LytOk gb.ppu)
    (limit room : UInt64) (single : Bool) (k : Nat) (gb' : Gb P A)
    (hb : blk q gb (m_ticks gb) limit room (gb.ie &&& gb.iflag &&& 0x1F) single = (k, gb'))
    (hat : ∀ j, j < k → LagW Good q.lag (msteps q (vram_base gb) j gb) (n + 4 * j) →
      (real chunk q.lag (msteps q (vram_base gb) j gb), out) =
        Sim.iter (fun s => Ratboy.Gb.cycle m_cycle s.1 input s.2) j (real chunk q.lag gb, out) →
      StepAtV chunk Idle Caught q c0 (msteps q (vram_base gb) j gb) (n + 4 * j)) :
    ∀ j, j ≤ k →
      (real chunk q.lag (msteps q (vram_base gb) j gb), out) =
          Sim.iter (fun s => Ratboy.Gb.cycle m_cycle s.1 input s.2) j (real chunk q.lag gb, out) ∧
        LagW Good q.lag (msteps q (vram_base gb) j gb) (n + 4 * j) ∧
        Map q (msteps q (vram_base gb) j gb) := by
  intro j hj
  have hv := blk_vram q gb limit room single hfin k gb' hb
  have ok := (blk_msteps q gb limit room single hfin k gb' hb).2
  exact msteps_real_v chunk law io pl input hi out q (vram_base gb) c0 j gb n h hmap hpw hbt
    (fun i hi => ok i (by omega)) rfl hlt (fun i hi => hv i (by omega)) (fun i hi => hat i (by omega))

/-! ## 5. The console `blk` returns -/

/-- **What `blk` leaves**: the untouched fields, and a CPU at an instruction boundary. -/
theorem blk_keeps (q : Loop.Quick) (gb : Gb P A) (limit room : UInt64) (single : Bool)
    (hfin : finalize gb.cpu = gb.cpu) (k : Nat) (gb' : Gb P A)
    (hb : blk q gb (m_ticks gb) limit room (gb.ie &&& gb.iflag &&& 0x1F) single = (k, gb')) :
    Kept gb gb' ∧ finalize gb'.cpu = gb'.cpu ∧ (k = 0 → gb' = gb) := by
  have e := (blk_msteps q gb limit room single hfin k gb' hb).1
  have h := blk_ind q gb limit room single hfin k gb' hb (fun _ => True) trivial
    (by intros; trivial)
  refine ⟨?_, h.2, ?_⟩
  · rw [e]; exact msteps_kept q (vram_base gb) k gb
  · intro hk
    rw [e, hk]; rfl

end Ratboy.Quick.CaseRunBlk
