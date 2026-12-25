/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
-- Derived from Gambatte-Speedrun r717 libgambatte/src/cpu.cpp (GPL-2.0-only),
-- Copyright (C) 2007 sinamas and contributors.
import RatboyModel.Quick.Loop
import RatboyModel.Quick.Assembly
import RatboyModel.Quick.Sim
import RatboyModel.Quick.BlockThm
import RatboyModel.Quick.BlockReject
/-! # The block case: `block::run` is that many reference M-cycles

`blk` is crates/quick block.rt `run` at the console level (`Loop.Blk`): `Block.exec` over the
console's plain memory, writes applied after each instruction. `blk_cycles` says that the `k`
M-cycles it reports are `k` reference `Gb::cycle`s of the real state.

The facts about each intermediate M-cycle are the hypothesis `StepAt`; its field `vram` is the one
M-cycle `Assembly.lean` has no lemma for (a write to VRAM). -/

namespace Ratboy.Quick.CaseBlock

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Cpu Ratboy.Quick.Behind Ratboy.Quick.Lib Ratboy.Quick.Loop
open Ratboy.Quick.Assembly
open Ratboy.Quick.Block (Plan exec restore finalize may_hit_oam writable busStep busRun)

variable {P A : Type} [LibPpu P] [QuickApu A]

/-! ## The plain bus of the console -/

/-- block.rt `mrd`: `Mem` built from the console and the map `q`. -/
def rd (q : Loop.Quick) (g : Gb P A) (a : UInt16) : Option UInt8 :=
  if a < 0x8000 then
    if q.boot = true ∧ a.toNat < g.boot.size ∧
        (¬ 0x100 < g.boot.size ∨ a.toNat < 0x100 ∨ 0x200 ≤ a.toNat) then
      some (g.boot.get! a.toNat)
    else
      let base := if a < 0x4000 then q.rom_lo else q.rom_hi
      some (g.cart.rom.get! (base + (a &&& 0x3FFF).toNat))
  else if decide (a ≥ 0xC000) && decide (a < 0xFE00) then some (g.wram.get! (wram_at q a))
  else if a ≥ 0xFF80 then
    if a == 0xFFFF then some g.ie else some (g.hram.get! (a - 0xFF80).toNat)
  else none

/-- block.rt `wr`; `vbase` is `Mem::vram_base`. -/
def wr (q : Loop.Quick) (vbase : Nat) (g : Gb P A) (a : UInt16) (v : UInt8) : Gb P A :=
  if a < 0xA000 then
    { g with ppu := PpuPort.set_vram g.ppu ((PpuPort.vram g.ppu).set! (vbase + (a &&& 0x1FFF).toNat) v) }
  else if a < 0xFE00 then { g with wram := g.wram.set! (wram_at q a) v }
  else { g with hram := g.hram.set! (a - 0xFF80).toNat v }

def bus (q : Loop.Quick) (vbase : Nat) : Block.Bus (Gb P A) := ⟨rd q, wr q vbase⟩

/-! ## `run` -/

/-- What `run` keeps across the instructions, and what it was called with. -/
structure Env where
  dmg : Bool
  vu : UInt64
  mt : UInt64
  limit : UInt64
  room : UInt64
  pending : UInt8
  single : Bool

/-- The loop's variables: the CPU, the console's memory, the sums. -/
structure St (P A : Type) where
  c : Cpu.Cpu
  g : Gb P A
  ticks : UInt64
  cycles : UInt64
  count : UInt64

/-- After an accepted instruction `(c', p)`. -/
def St.accept (q : Loop.Quick) (vbase : Nat) (e : Env) (s : St P A) (c' : Cpu.Cpu) (p : Plan) : St P A :=
  ⟨c', Block.apply_writes (bus q vbase) s.g p.writes, s.ticks + UInt64.ofNat p.n * e.mt,
    s.cycles + UInt64.ofNat p.n, s.count + 1⟩

def run_loop (q : Loop.Quick) (vbase : Nat) (e : Env) : Nat → St P A → St P A
  | 0, s => s
  | fuel + 1, s =>
    if (s.c.ime && e.pending != 0) || decide (s.ticks ≥ e.limit) || decide (s.cycles + 6 > e.room) then s
    else if e.dmg && may_hit_oam s.c then s
    else match rd q s.g s.c.pc with
      | none => s
      | some op =>
        let last := s.ticks + e.mt * 5
        let r := exec ⟨rd q s.g⟩ s.c { vram := decide (last < e.vu) } op
        let next := s.accept q vbase e r.1 r.2.1
        if decide (last ≥ e.limit) then
          if (!r.2.2) || decide (s.ticks + (UInt64.ofNat r.2.1.n - 1) * e.mt ≥ e.limit) then s
          else if e.single then next else run_loop q vbase e fuel next
        else
          if !r.2.2 then { s with c := restore s.c r.1 }
          else if e.single then next else run_loop q vbase e fuel next

/-- `run`'s end: `finalize` and the counters, if an instruction ran. -/
def finish_run (g0 : Gb P A) (s : St P A) : Nat × Gb P A :=
  if s.count > 0 then
    (s.cycles.toNat,
      { s.g with cpu := finalize s.c,
                 counters := { s.g.counters with cycles := g0.counters.cycles + s.cycles,
                                                 instructions := g0.counters.instructions + s.count,
                                                 ticks := s.ticks } })
  else (s.cycles.toNat, { s.g with cpu := s.c })

def env (q : Loop.Quick) (g : Gb P A) (mt limit room : UInt64) (pending : UInt8) (single : Bool) : Env :=
  ⟨!g.config.is_cgb, vram_until q g, mt, limit, room, pending, single⟩

def vram_base (g : Gb P A) : Nat := LibPpu.vram_index g.ppu 0x8000

/-- **block.rt `run`.** -/
def blk : Blk P A := fun q g mt limit room pending single =>
  if g.cpu.phase != .fetch || g.cpu.halt_bug then (0, g)
  else finish_run g (run_loop q (vram_base g) (env q g mt limit room pending single) 100000
    ⟨g.cpu, g, g.counters.ticks, 0, 0⟩)

/-! ## The map, and the reads against `read_other` -/

/-- `Quick`'s map is the console's (`remap`). -/
structure Map (q : Loop.Quick) (g : Gb P A) : Prop where
  boot : q.boot = g.boot_mapped
  lo : q.rom_lo = g.cart.rom_offset 0x0000
  hi : q.rom_hi = g.cart.rom_offset 0x4000
  wram : q.wram_hi = wram_index g 0xD000

theorem map_remap (q : Loop.Quick) (g : Gb P A) : Map (remap q g) g := ⟨rfl, rfl, rfl, rfl⟩

theorem rom_at (c : Cart.Cart) (a : UInt16) :
    c.rom_offset a = c.rom_offset (if a < 0x4000 then 0x0000 else 0x4000) + (a &&& 0x3FFF).toNat := by
  unfold Cart.Cart.rom_offset
  by_cases h : a < 0x4000
  · simp only [if_pos h]
    rw [if_pos (show (0x0000 : UInt16) < 0x4000 by decide),
      show ((0x0000 : UInt16) &&& 0x3FFF).toNat = 0 by decide, Nat.add_zero]
  · simp only [if_neg h]
    rw [if_neg (show ¬ (0x4000 : UInt16) < 0x4000 by decide),
      show ((0x4000 : UInt16) &&& 0x3FFF).toNat = 0 by decide, Nat.add_zero]

theorem wram_at_index {q : Loop.Quick} {g : Gb P A} (m : Map q g) (a : UInt16) :
    wram_at q a = wram_index g a := by
  rw [PlainBus.wram_index_split g a, ← m.wram]
  rfl

theorem rd_rom {q : Loop.Quick} {g : Gb P A} (m : Map q g) (a : UInt16) (ha : a.toNat < 0x8000) :
    rd q g a = some (read_other g a) := by
  have hlt : a < 0x8000 := by rw [UInt16.lt_iff_toNat_lt]; exact ha
  have hbase : (if a < 0x4000 then q.rom_lo else q.rom_hi) + (a &&& 0x3FFF).toNat = g.cart.rom_offset a := by
    rw [rom_at g.cart a, m.lo, m.hi]
    by_cases h : a < 0x4000
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
  have hcart : g.cart.read a = g.cart.rom.get! (g.cart.rom_offset a) := by
    unfold Cart.Cart.read Cart.Cart.read_driven; rw [if_pos hlt]; rfl
  unfold rd read_other
  rw [if_pos hlt, if_pos hlt]
  dsimp only
  rw [hbase, ← hcart, m.boot]
  unfold boot_read
  cases g.boot_mapped with
  | false =>
    rw [if_neg (fun h => Bool.false_ne_true h.1)]
    rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, if_false, true_and]
    by_cases hl : g.boot.size > 0x100
    · simp only [if_pos hl]
      by_cases h : a.toNat < 0x100
      · have c1 : a.toNat < g.boot.size := by omega
        rw [if_pos ⟨c1, Or.inr (Or.inl h)⟩, if_pos (by rw [decide_eq_true h]; rfl)]
      · by_cases h2 : a.toNat ≥ 0x200 ∧ a.toNat < g.boot.size
        · rw [if_pos ⟨h2.2, Or.inr (Or.inr h2.1)⟩,
            if_pos (by rw [decide_eq_true h2.1, decide_eq_true h2.2]; simp only [Bool.and_self, Bool.or_true])]
        · rw [if_neg (by
              intro c
              rcases c.2 with x | x | x
              · exact x hl
              · exact h x
              · exact h2 ⟨x, c.1⟩),
            if_neg (by
              intro c
              simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at c
              rcases c with x | x
              · exact h x
              · exact h2 x)]
    · simp only [if_neg hl]
      by_cases h : a.toNat < g.boot.size
      · rw [if_pos ⟨h, Or.inl hl⟩, if_pos (decide_eq_true h)]
      · rw [if_neg (fun c => h c.1), if_neg (fun c => h (of_decide_eq_true c))]

/-- What a plain read above $8000 can be, and it is `read_other`'s byte. -/
theorem rd_high {q : Loop.Quick} {g : Gb P A} (m : Map q g) (a : UInt16) (ha : ¬ a.toNat < 0x8000)
    (v : UInt8) (h : rd q g a = some v) :
    ((0xC000 ≤ a.toNat ∧ a.toNat < 0xFE00) ∨ (0xFF80 ≤ a.toNat ∧ a.toNat < 0xFFFF) ∨ a = 0xFFFF) ∧
      v = read_other g a := by
  have hlt : ¬ a < 0x8000 := by rw [UInt16.lt_iff_toNat_lt]; exact ha
  unfold rd at h
  rw [if_neg hlt] at h
  split at h
  · rename_i hw
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt16.le_iff_toNat_le,
      UInt16.lt_iff_toNat_lt, UInt16.reduceToNat] at hw
    refine ⟨Or.inl hw, ?_⟩
    injection h with h
    rw [← h, PlainBus.read_other_wram g a hw.1 hw.2, wram_at_index m]
  · split at h
    · rename_i hh
      simp only [ge_iff_le, UInt16.le_iff_toNat_le, UInt16.reduceToNat] at hh
      split at h
      · rename_i he
        have he : a = 0xFFFF := beq_iff_eq.mp he
        refine ⟨Or.inr (Or.inr he), ?_⟩
        injection h with h
        rw [← h, he, PlainBus.read_other_ie]
      · rename_i he
        have hne : a.toNat ≠ 0xFFFF := by
          intro c
          apply he
          exact beq_iff_eq.mpr (UInt16.toNat_inj.mp c)
        have h2 : a.toNat < 0xFFFF := by
          have : a.toNat < 65536 := a.toBitVec.isLt
          omega
        refine ⟨Or.inr (Or.inl ⟨hh, h2⟩), ?_⟩
        injection h with h
        rw [← h, PlainBus.read_other_hram g a hh h2]
    · cases h

/-- **The bus reads are `read_other`'s.** -/
theorem rd_read_other {q : Loop.Quick} {g : Gb P A} (m : Map q g) (a : UInt16) (v : UInt8)
    (h : rd q g a = some v) : v = read_other g a := by
  by_cases ha : a.toNat < 0x8000
  · rw [rd_rom m a ha] at h; injection h with h; exact h.symm
  · exact (rd_high m a ha v h).2

/-! ## One M-cycle of the console -/

def irq_of (g : Gb P A) : Irq := { pending := g.ie &&& g.iflag &&& 0x1F }

def ins_next (g : Gb P A) : UInt64 :=
  if Cpu.at_fetch g.cpu then g.counters.instructions + 1 else g.counters.instructions

/-- The byte the CPU completes this M-cycle with. -/
def data (q : Loop.Quick) (g : Gb P A) : UInt8 :=
  match g.cpu.next with
  | .read a => (rd q g a).getD 0xFF
  | _ => 0xFF

/-- The console's memory after this M-cycle's access. -/
def mem_next (q : Loop.Quick) (vbase : Nat) (g : Gb P A) : Gb P A :=
  match g.cpu.next with
  | .write a v => wr q vbase g a v
  | _ => g

/-- One quick M-cycle on plain memory. -/
def mstep (q : Loop.Quick) (vbase : Nat) (g : Gb P A) : Gb P A :=
  let m := mem_next q vbase g
  adv m (Cpu.clock g.cpu (data q g) (irq_of g)) m.wram m.hram (g.counters.cycles + 1) (ins_next g)

def msteps (q : Loop.Quick) (vbase : Nat) : Nat → Gb P A → Gb P A
  | 0, g => g
  | k + 1, g => msteps q vbase k (mstep q vbase g)

theorem msteps_add (q : Loop.Quick) (vbase : Nat) (a b : Nat) (g : Gb P A) :
    msteps q vbase (a + b) g = msteps q vbase b (msteps q vbase a g) := by
  induction a generalizing g with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.succ_add]; exact ih (mstep q vbase g)

/-- The access of this M-cycle is plain. -/
def NextOk (q : Loop.Quick) (g : Gb P A) : Prop :=
  match g.cpu.next with
  | .read a => (rd q g a).isSome = true
  | .write a _ => writable { vram := true } a = true
  | .idle => True

/-- All of the next `n` M-cycles are plain. -/
def AllOk (q : Loop.Quick) (vbase n : Nat) (g : Gb P A) : Prop :=
  ∀ j, j < n → NextOk q (msteps q vbase j g)

theorem allok_add {q : Loop.Quick} {vbase a b : Nat} {g : Gb P A} (x : AllOk q vbase a g)
    (y : AllOk q vbase b (msteps q vbase a g)) : AllOk q vbase (a + b) g := by
  intro j hj
  by_cases h : j < a
  · exact x j h
  · have := y (j - a) (by omega)
    rw [← msteps_add, show a + (j - a) = j by omega] at this
    exact this

/-- The console with memory `m`, CPU side and counters as `g`. -/
def frame (m g : Gb P A) : Gb P A := { m with cpu := g.cpu, counters := g.counters }

theorem wr_frame (q : Loop.Quick) (vbase : Nat) (m g : Gb P A) (a : UInt16) (v : UInt8) :
    wr q vbase (frame m g) a v = frame (wr q vbase m a v) g := by
  unfold wr frame
  split
  · rfl
  · split <;> rfl

theorem wr_keeps (q : Loop.Quick) (vbase : Nat) (g : Gb P A) (a : UInt16) (v : UInt8) :
    (wr q vbase g a v).ie = g.ie ∧ (wr q vbase g a v).iflag = g.iflag ∧
      (wr q vbase g a v).double_speed = g.double_speed ∧
      (wr q vbase g a v).counters = g.counters ∧ (wr q vbase g a v).cpu = g.cpu := by
  unfold wr
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem writable_true (v : Bool) (a : UInt16) (h : writable { vram := v } a = true) :
    writable { vram := true } a = true := by
  cases v
  · unfold writable at h ⊢
    simp only [Bool.false_and, Bool.or_false] at h
    rw [h]; rfl
  · exact h

/-- An M-cycle that leaves memory alone keeps the console a `frame` of it. -/
theorem frame_adv (g m : Gb P A) (hg : g = frame m g) (c : Cpu.Cpu) (cy ins : UInt64) :
    adv g c g.wram g.hram cy ins = frame m (adv g c g.wram g.hram cy ins) := by
  have e : g = { m with cpu := g.cpu, counters := g.counters } := hg
  generalize g.cpu = x, g.counters = k at e
  subst e
  rfl

/-- One `busStep` of the console's memory is one `mstep`. -/
theorem mstep_bus (q : Loop.Quick) (vbase : Nat) (v : Bool) (g m : Gb P A) (hg : g = frame m g)
    (c' : Cpu.Cpu) (m' : Gb P A)
    (h : busStep (bus q vbase) v (irq_of g) (g.cpu, m) = some (c', m')) :
    NextOk q g ∧ (mstep q vbase g).cpu = c' ∧ mstep q vbase g = frame m' (mstep q vbase g) ∧
      (mstep q vbase g).counters = { g.counters with
        cycles := g.counters.cycles + 1, instructions := ins_next g,
        ticks := g.counters.ticks + UInt64.ofNat (4 * ticks_per_t g) } ∧
      (mstep q vbase g).ie = g.ie ∧ (mstep q vbase g).iflag = g.iflag ∧
      (mstep q vbase g).double_speed = g.double_speed := by
  have hrd : ∀ a, rd q g a = rd q m a := fun a => by rw [hg]; rfl
  unfold busStep at h
  dsimp only at h
  unfold NextOk mstep mem_next data
  cases hn : g.cpu.next with
  | read a =>
    rw [hn] at h
    dsimp only at h ⊢
    change (match rd q m a with
      | some d => some (Cpu.clock g.cpu d (irq_of g), m)
      | none => none) = some (c', m') at h
    rw [← hrd a] at h
    cases hr : rd q g a with
    | none => rw [hr] at h; cases h
    | some d =>
      rw [hr] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      subst h2
      exact ⟨rfl, h1, frame_adv g m hg _ _ _, rfl, rfl, rfl, rfl⟩
  | write a d =>
    rw [hn] at h
    dsimp only at h ⊢
    split at h
    · rename_i hw
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have k := wr_keeps q vbase g a d
      refine ⟨writable_true v a hw, h1, ?_, ?_, k.1, k.2.1, k.2.2.1⟩
      · subst h2
        have e : wr q vbase g a d = frame (wr q vbase m a d) (wr q vbase g a d) := by
          have x : frame (wr q vbase m a d) (wr q vbase g a d) = frame (wr q vbase m a d) g := by
            unfold frame; rw [k.2.2.2.1, k.2.2.2.2]
          rw [x, ← wr_frame, ← hg]
        exact frame_adv _ _ e _ _ _
      · show ({ (wr q vbase g a d).counters with
          cycles := g.counters.cycles + 1, instructions := ins_next g,
          ticks := (wr q vbase g a d).counters.ticks + UInt64.ofNat (4 * ticks_per_t (wr q vbase g a d)) } : Counters) = _
        have t : ticks_per_t (wr q vbase g a d) = ticks_per_t g := by unfold ticks_per_t; rw [k.2.2.1]
        rw [k.2.2.2.1, t]
    · cases h
  | idle =>
    rw [hn] at h
    dsimp only at h ⊢
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h2
    exact ⟨trivial, h1, frame_adv g m hg _ _ _, rfl, rfl, rfl, rfl⟩

/-- `UInt64.one_mul` without its classical proof. -/
theorem one_mul64 (x : UInt64) : 1 * x = x := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_mul, show (1 : UInt64).toNat = 1 from rfl, Nat.one_mul]
  exact Nat.mod_eq_of_lt x.toBitVec.isLt

theorem sum_step (t x : UInt64) (n : Nat) :
    t + x + UInt64.ofNat n * x = t + UInt64.ofNat (n + 1) * x := by
  rw [UInt64.ofNat_add, UInt64.add_mul, show UInt64.ofNat 1 = 1 from rfl, one_mul64,
    UInt64.add_assoc, UInt64.add_comm x]

theorem sum_one (t : UInt64) (n : Nat) : t + 1 + UInt64.ofNat n = t + UInt64.ofNat (n + 1) := by
  rw [UInt64.ofNat_add, show UInt64.ofNat 1 = 1 from rfl, UInt64.add_assoc, UInt64.add_comm 1]

/-- **The M-cycles of one instruction**: a successful `busRun` is `n` `msteps`. -/
theorem msteps_run (q : Loop.Quick) (vbase : Nat) (v : Bool) (irq : Irq) :
    ∀ (n : Nat) (g m : Gb P A) (cf : Cpu.Cpu) (mf : Gb P A), 0 < n → g = frame m g → irq_of g = irq →
    busRun (bus q vbase) v (fun _ => irq) n (g.cpu, m) = some (cf, mf) →
    AllOk q vbase n g ∧ (msteps q vbase n g).cpu = cf ∧
      msteps q vbase n g = frame mf (msteps q vbase n g) ∧
      (msteps q vbase n g).counters = { g.counters with
        cycles := g.counters.cycles + UInt64.ofNat n, instructions := ins_next g,
        ticks := g.counters.ticks + UInt64.ofNat n * UInt64.ofNat (4 * ticks_per_t g) } ∧
      (msteps q vbase n g).ie = g.ie ∧ (msteps q vbase n g).iflag = g.iflag ∧
      (msteps q vbase n g).double_speed = g.double_speed := by
  intro n
  induction n with
  | zero => intro g m cf mf h; exact absurd h (Nat.lt_irrefl 0)
  | succ n ih =>
    intro g m cf mf _ hg hirq hrun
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
        obtain ⟨ok, hcpu, hfr, hcnt, hie, hif, hds⟩ := mstep_bus q vbase v g m hg c1 m1 hs
        have ok0 : AllOk q vbase 1 g := by
          intro j hj
          have : j = 0 := by omega
          subst this; exact ok
        by_cases hn : n = 0
        · subst hn
          unfold busRun at hrun
          injection hrun with hrun
          injection hrun with h1 h2
          subst h1 h2
          refine ⟨ok0, hcpu, hfr, ?_, hie, hif, hds⟩
          show (mstep q vbase g).counters = _
          rw [hcnt, show UInt64.ofNat (0 + 1) = 1 from rfl, one_mul64]
        · have hph : c1.phase = .exec := by
            rw [Bool.or_eq_true] at hc
            rcases hc with h | h
            · exact absurd (of_decide_eq_true h) hn
            · revert h; dsimp only; cases c1.phase <;> intro h <;> first | rfl | cases h
          have hirq1 : irq_of (mstep q vbase g) = irq := by
            rw [← hirq]; unfold irq_of; rw [hie, hif]
          have hrun1 : busRun (bus q vbase) v (fun _ => irq) n ((mstep q vbase g).cpu, m1) = some (cf, mf) := by
            rw [hcpu]; exact hrun
          obtain ⟨oks, a, b, c, d, e, f⟩ := ih (mstep q vbase g) m1 cf mf (by omega) hfr hirq1 hrun1
          have hnf : ins_next (mstep q vbase g) = (mstep q vbase g).counters.instructions := by
            unfold ins_next Cpu.at_fetch
            rw [hcpu, hph]; rfl
          have ht : ticks_per_t (mstep q vbase g) = ticks_per_t g := by unfold ticks_per_t; rw [hds]
          refine ⟨?_, a, b, ?_, d.trans hie, e.trans hif, f.trans hds⟩
          · rw [Nat.add_comm]; exact allok_add ok0 oks
          · show (msteps q vbase n (mstep q vbase g)).counters = _
            rw [c, hnf, ht, hcnt]
            simp only [sum_one, sum_step]

/-! ## `exec` keeps `halt_bug`, and an instruction is at most six M-cycles -/

def Sh (c : Cpu.Cpu) (r : Block.R) : Prop := r.1.halt_bug = c.halt_bug ∧ r.2.1.n ≤ 6

theorem set_rr_hb (c : Cpu.Cpu) (n : UInt8) (v : UInt16) : (Block.set_rr c n v).halt_bug = c.halt_bug := by
  unfold Block.set_rr; dsimp only; split <;> rfl
theorem set_r_hb (c : Cpu.Cpu) (n v : UInt8) : (Block.set_r c n v).halt_bug = c.halt_bug := by
  unfold Block.set_r; split <;> rfl
theorem arith_hb (c : Cpu.Cpu) (o v : UInt8) : (Block.arith c o v).halt_bug = c.halt_bug := by
  unfold Block.arith; dsimp only; split <;> first | rfl | (split <;> rfl)
theorem inc_dec_hb (c : Cpu.Cpu) (v : UInt8) (d : Bool) : (Block.inc_dec c v d).1.halt_bug = c.halt_bug := by
  unfold Block.inc_dec; dsimp only; split <;> rfl
theorem shift_hb (c : Cpu.Cpu) (o v : UInt8) : (Block.shift c o v).1.halt_bug = c.halt_bug := rfl
theorem apply_hb (c : Cpu.Cpu) (o v : UInt8) : (Block.apply c o v).1.halt_bug = c.halt_bug := by
  unfold Block.apply; dsimp only; split <;> rfl
theorem add_hl_hb (c : Cpu.Cpu) (v : UInt16) : (Block.add_hl c v).halt_bug = c.halt_bug := rfl
theorem sp_offset_hb (c : Cpu.Cpu) (e : UInt8) : (Block.sp_offset c e).1.halt_bug = c.halt_bug := rfl
theorem accumulator_hb (c : Cpu.Cpu) (o : UInt8) : (Block.accumulator c o).halt_bug = c.halt_bug := by
  unfold Block.accumulator; dsimp only
  split
  · unfold Block.daa; dsimp only; split <;> rfl
  all_goals rfl

/-- Splits the handler's branches and closes each. -/
macro "sh" : tactic => `(tactic| (
  repeat' (first | split | (dsimp only))
  all_goals refine ⟨?_, ?_⟩
  all_goals (try dsimp only [Block.add_write])
  all_goals (try simp only [set_rr_hb, set_r_hb, arith_hb, inc_dec_hb, shift_hb, apply_hb, add_hl_hb,
    sp_offset_hb, accumulator_hb])
  all_goals first | rfl | assumption | omega))

theorem low_sh (m : Block.Mem) (c : Cpu.Cpu) (p : Plan) (op : UInt8) (hp : p.n ≤ 6) :
    Sh c (Block.low m c p op) := by
  unfold Sh Block.low Block.row0 Block.indirect Block.inc_dec_op Block.imm2 Block.imm Block.with_rd
  sh

theorem load_sh (m : Block.Mem) (c : Cpu.Cpu) (p : Plan) (op : UInt8) (hp : p.n ≤ 6) :
    Sh c (Block.load m c p op) := by
  unfold Sh Block.load Block.with_rd
  sh

theorem alu_sh (m : Block.Mem) (c : Cpu.Cpu) (p : Plan) (op : UInt8) (hp : p.n ≤ 6) :
    Sh c (Block.alu_r m c p op) := by
  unfold Sh Block.alu_r Block.with_rd
  sh

theorem high0_sh (m : Block.Mem) (c : Cpu.Cpu) (p : Plan) (op : UInt8) (hp : p.n ≤ 6) :
    Sh c (Block.high0 m c p op) := by
  unfold Sh Block.high0 Block.pop2 Block.imm Block.with_rd
  sh

theorem high1_sh (m : Block.Mem) (c : Cpu.Cpu) (p : Plan) (op : UInt8) (hp : p.n ≤ 6) :
    Sh c (Block.high1 m c p op) := by
  unfold Sh Block.high1 Block.pop2 Block.with_rd
  sh

theorem high2_sh (m : Block.Mem) (c : Cpu.Cpu) (p : Plan) (op : UInt8) (hp : p.n ≤ 6) :
    Sh c (Block.high2 m c p op) := by
  unfold Sh Block.high2 Block.jump Block.imm2 Block.imm Block.with_rd
  sh

theorem high3_sh (m : Block.Mem) (c : Cpu.Cpu) (p : Plan) (op : UInt8) (hp : p.n ≤ 6) :
    Sh c (Block.high3 m c p op) := by
  unfold Sh Block.high3 Block.jump Block.prefixed Block.imm2 Block.imm Block.with_rd
  sh

theorem high_sh (m : Block.Mem) (c : Cpu.Cpu) (p : Plan) (op : UInt8) (hp : p.n ≤ 6) :
    Sh c (Block.high m c p op) := by
  unfold Block.high
  split
  · exact high0_sh m c p op hp
  · exact high1_sh m c p op hp
  · exact high2_sh m c p op hp
  · exact high3_sh m c p op hp
  all_goals (unfold Sh)
  all_goals (try unfold Block.call)
  all_goals (try unfold Block.push2)
  all_goals (try unfold Block.imm2)
  all_goals (try unfold Block.imm)
  all_goals (try unfold Block.with_rd)
  all_goals sh

theorem exec_sh (m : Block.Mem) (c : Cpu.Cpu) (p : Plan) (op : UInt8) (hp : p.n ≤ 6) :
    Sh c (exec m c p op) := by
  have hf : (Block.fetched c op).halt_bug = c.halt_bug := by
    unfold Block.fetched; dsimp only; split <;> rfl
  have h : Sh (Block.fetched c op) (Block.dispatch m (Block.fetched c op) p op) := by
    unfold Block.dispatch
    split
    · exact low_sh m _ p op hp
    · exact load_sh m _ p op hp
    · exact alu_sh m _ p op hp
    · exact high_sh m _ p op hp
  exact ⟨h.1.trans hf, h.2⟩

/-! ## The loop: `run` is `msteps` -/

/-- After `total` M-cycles in `count` instructions from `g0`, the loop's variables stand for
`msteps total g0`. -/
structure Inv (q : Loop.Quick) (vbase : Nat) (g0 : Gb P A) (e : Env) (s : St P A) (total count : Nat) : Prop where
  mem : msteps q vbase total g0 = frame s.g (msteps q vbase total g0)
  cpu : (msteps q vbase total g0).cpu = finalize s.c
  counters : (msteps q vbase total g0).counters = { g0.counters with
    cycles := g0.counters.cycles + s.cycles,
    instructions := g0.counters.instructions + s.count, ticks := s.ticks }
  cycles : s.cycles = UInt64.ofNat total
  cnt : s.count = UInt64.ofNat count
  pos : count = 0 → total = 0 ∧ s.c = g0.cpu ∧ s.g = g0
  ok : AllOk q vbase total g0
  halt_bug : s.c.halt_bug = false
  mt : e.mt = UInt64.ofNat (4 * ticks_per_t g0)
  pend : e.pending = g0.ie &&& g0.iflag &&& 0x1F
  ie : (msteps q vbase total g0).ie = g0.ie
  iflag : (msteps q vbase total g0).iflag = g0.iflag
  ds : (msteps q vbase total g0).double_speed = g0.double_speed
  gc : s.g.counters = g0.counters

theorem apply_writes_counters (q : Loop.Quick) (vbase : Nat) (w : List (UInt16 × UInt8)) (g : Gb P A) :
    (Block.apply_writes (bus q vbase) g w).counters = g.counters := by
  induction w generalizing g with
  | nil => rfl
  | cons x w ih => exact (ih _).trans (wr_keeps q vbase g x.1 x.2).2.2.2.1

theorem and_idem31 (x : UInt8) : (x &&& 0x1F) &&& 0x1F = x &&& 0x1F := by
  rw [UInt8.and_assoc]; congr 1

/-- An accepted instruction keeps the invariant. -/
theorem inv_accept (q : Loop.Quick) (vbase : Nat) (g0 : Gb P A) (e : Env) (s : St P A) (total count : Nat)
    (I : Inv q vbase g0 e s total count) (v : Bool) (op : UInt8) (c' : Cpu.Cpu) (p : Plan)
    (hime : ¬ (s.c.ime && e.pending != 0) = true)
    (hop : rd q s.g s.c.pc = some op)
    (hex : exec ⟨rd q s.g⟩ s.c { vram := v } op = (c', p, true)) :
    p.n ≤ 6 ∧ Inv q vbase g0 e (s.accept q vbase e c' p) (total + p.n) (count + 1) := by
  have sh := exec_sh ⟨rd q s.g⟩ s.c { vram := v } op (by show (0 : Nat) ≤ 6; omega)
  rw [hex] at sh
  have hirq : ¬(s.c.ime = true ∧ (((irq_of g0).pending &&& 0x1F) != 0) = true) := by
    intro ⟨a, b⟩
    apply hime
    have b' : (e.pending != 0) = true := by
      have x : (irq_of g0).pending &&& 0x1F = e.pending := by
        rw [I.pend]; exact and_idem31 _
      rw [x] at b; exact b
    rw [a, b']; rfl
  obtain ⟨hn, hrun⟩ := Block.block_eq (bus q vbase) v (fun _ => irq_of g0) s.g s.c c' p op
    I.halt_bug hirq hop hex
  have hirqg : irq_of (msteps q vbase total g0) = irq_of g0 := by
    unfold irq_of; rw [I.ie, I.iflag]
  rw [← I.cpu] at hrun
  obtain ⟨ok, hcpu, hfr, hcnt, hie, hif, hds⟩ :=
    msteps_run q vbase v (irq_of g0) p.n _ s.g _ _ hn I.mem hirqg hrun
  have hfetch : ins_next (msteps q vbase total g0) =
      (msteps q vbase total g0).counters.instructions + 1 := by
    unfold ins_next Cpu.at_fetch
    rw [I.cpu]
    rfl
  have ht : ticks_per_t (msteps q vbase total g0) = ticks_per_t g0 := by
    unfold ticks_per_t; rw [I.ds]
  refine ⟨sh.2, ?_⟩
  refine
    { mem := ?mem, cpu := ?cpu, counters := ?counters, cycles := ?cycles, cnt := ?cnt,
      pos := ?pos, ok := allok_add I.ok ok, halt_bug := sh.1.trans I.halt_bug, mt := I.mt,
      pend := I.pend, ie := ?ie, iflag := ?iflag, ds := ?ds,
      gc := (apply_writes_counters q vbase p.writes s.g).trans I.gc }
  case mem => rw [msteps_add]; exact hfr
  case cpu => rw [msteps_add]; exact hcpu
  case counters =>
    rw [msteps_add, hcnt, hfetch, ht, I.counters]
    dsimp only [St.accept]
    rw [← I.mt]
    simp only [UInt64.add_assoc]
  case cycles =>
    show s.cycles + UInt64.ofNat p.n = UInt64.ofNat (total + p.n)
    rw [I.cycles, UInt64.ofNat_add]
  case cnt =>
    show s.count + 1 = UInt64.ofNat (count + 1)
    rw [I.cnt, UInt64.ofNat_add]
    rfl
  case pos => intro h; exact absurd h (Nat.succ_ne_zero _)
  case ie => rw [msteps_add]; exact hie.trans I.ie
  case iflag => rw [msteps_add]; exact hif.trans I.iflag
  case ds => rw [msteps_add]; exact hds.trans I.ds

/-- **The loop keeps the invariant**, and runs at most six M-cycles a pass. -/
theorem inv_loop (q : Loop.Quick) (vbase : Nat) (g0 : Gb P A) (e : Env) :
    ∀ (fuel : Nat) (s : St P A) (total count : Nat), Inv q vbase g0 e s total count →
    ∃ total' count', Inv q vbase g0 e (run_loop q vbase e fuel s) total' count' ∧
      total' ≤ total + 6 * fuel ∧ count' ≤ count + fuel := by
  intro fuel
  induction fuel with
  | zero => intro s total count I; exact ⟨total, count, I, Nat.le_refl _, Nat.le_refl _⟩
  | succ fuel ih =>
    intro s total count I
    have stop : ∃ total' count', Inv q vbase g0 e s total' count' ∧
        total' ≤ total + 6 * (fuel + 1) ∧ count' ≤ count + (fuel + 1) :=
      ⟨total, count, I, Nat.le_add_right _ _, Nat.le_add_right _ _⟩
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
        total' ≤ total + 6 * (fuel + 1) ∧ count' ≤ count + (fuel + 1) := by
      intro hb
      subst hb
      obtain ⟨h6, I'⟩ := inv_accept q vbase g0 e s total count I _ op c' p hime hop hr
      split
      · exact ⟨_, _, I', Nat.add_le_add_left (Nat.le_trans h6 (Nat.le_mul_of_pos_right 6 (Nat.succ_pos _))) _,
          Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) _⟩
      · obtain ⟨t, k, J, ht, hk⟩ := ih _ _ _ I'
        refine ⟨t, k, J, Nat.le_trans ht ?_, Nat.le_trans hk ?_⟩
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

theorem ofNat_pos (n : Nat) (h : n < 2 ^ 64) : (UInt64.ofNat n > 0) ↔ 0 < n := by
  rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]
  rfl

/-- **`blk` is its `k` M-cycles** (no hypothesis on the hardware): the console it returns is
`msteps k`, and each of those M-cycles accesses plain memory only. -/
theorem blk_msteps (q : Loop.Quick) (gb : Gb P A) (limit room : UInt64) (single : Bool)
    (hfin : finalize gb.cpu = gb.cpu) (k : Nat) (gb' : Gb P A)
    (h : blk q gb (m_ticks gb) limit room (gb.ie &&& gb.iflag &&& 0x1F) single = (k, gb')) :
    gb' = msteps q (vram_base gb) k gb ∧ AllOk q (vram_base gb) k gb := by
  have none0 : AllOk q (vram_base gb) 0 gb := fun j hj => absurd hj (Nat.not_lt_zero j)
  unfold blk at h
  split at h
  · injection h with h1 h2
    subst h1 h2
    exact ⟨rfl, none0⟩
  rename_i hstart
  have hhb : gb.cpu.halt_bug = false := by
    cases x : gb.cpu.halt_bug
    · rfl
    · exact absurd (by rw [x, Bool.or_true]) hstart
  have I0 : Inv q (vram_base gb) gb (env q gb (m_ticks gb) limit room (gb.ie &&& gb.iflag &&& 0x1F) single)
      ⟨gb.cpu, gb, gb.counters.ticks, 0, 0⟩ 0 0 := by
    refine
      { mem := rfl, cpu := hfin.symm, counters := ?_, cycles := rfl, cnt := rfl,
        pos := fun _ => ⟨rfl, rfl, rfl⟩, ok := none0, halt_bug := hhb, mt := m_ticks_eq gb,
        pend := rfl, ie := rfl, iflag := rfl, ds := rfl, gc := rfl }
    show gb.counters = _
    dsimp only
    rw [UInt64.add_zero, UInt64.add_zero]
  obtain ⟨total, count, I, ht, hc⟩ := inv_loop q (vram_base gb) gb _ 100000 _ 0 0 I0
  generalize run_loop q (vram_base gb) (env q gb (m_ticks gb) limit room (gb.ie &&& gb.iflag &&& 0x1F) single)
    100000 ⟨gb.cpu, gb, gb.counters.ticks, 0, 0⟩ = s at I h
  have htot : total < 2 ^ 64 := by omega
  have hcyc : s.cycles.toNat = total := by
    rw [I.cycles, UInt64.toNat_ofNat', Nat.mod_eq_of_lt htot]
  unfold finish_run at h
  split at h
  · injection h with h1 h2
    rw [hcyc] at h1
    subst h1 h2
    refine ⟨?_, I.ok⟩
    rw [I.gc, ← I.cpu, ← I.counters]
    exact I.mem.symm
  · rename_i hz
    rw [I.cnt, ofNat_pos count (by omega)] at hz
    obtain ⟨t0, c0, g0'⟩ := I.pos (by omega)
    injection h with h1 h2
    rw [hcyc] at h1
    subst h1 h2
    refine ⟨?_, I.ok⟩
    rw [t0, c0, g0']
    rfl

/-! ## The M-cycles are reference M-cycles -/

/-- What must hold at an intermediate state `g`, `n` T-cycles behind. `vram` is the M-cycle that
writes VRAM, which `Assembly.lean` does not prove. -/
structure StepAt (chunk : Bool) (Good Idle : Gb P A → Prop) (q : Loop.Quick) (vbase : Nat)
    (cart0 : Cart.Cart) (g : Gb P A) (n : Nat) : Prop where
  cond : PlainCond g (data q g)
  room : g.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18
  owed : q.lag.apu_owed.toNat + hits g.tick_phase.toNat ((n + 4) * ticks_per_t g) 2 < 2 ^ 64
  pend : g.ie &&& (flushed chunk q.lag g).iflag &&& 0x1F = g.ie &&& g.iflag &&& 0x1F
  en : DmaPpu.hdma_enabled (flushed chunk q.lag g).ppu = false
  rq : DmaPpu.take_hdma_request (real chunk q.lag g).ppu = ((real chunk q.lag g).ppu, false)
  idle : Idle (base q.lag g cart0)
  vram : ∀ a v, g.cpu.next = .write a v → 0x8000 ≤ a.toNat → a.toNat < 0xA000 → ∀ out : Output,
    LagOk Good q.lag (mstep q vbase g) (n + 4) cart0 ∧
      m_cycle (real chunk q.lag g) out = (real chunk q.lag (mstep q vbase g), out)

theorem writable_ranges (a : UInt16) (h : writable { vram := true } a = true) :
    (0x8000 ≤ a.toNat ∧ a.toNat < 0xA000) ∨ (0xC000 ≤ a.toNat ∧ a.toNat < 0xFE00) ∨
      (0xFF80 ≤ a.toNat ∧ a.toNat < 0xFFFF) := by
  unfold writable at h
  simp only [Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le,
    UInt16.le_iff_toNat_le, UInt16.lt_iff_toNat_lt, UInt16.reduceToNat] at h
  rcases h with (h | h) | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact Or.inl h

/-- **One plain M-cycle** is a reference M-cycle of the real state. -/
theorem mstep_real (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Loop.Quick}
    {vbase : Nat} {g : Gb P A} {n : Nat} {cart0 : Cart.Cart} (h : LagOk Good q.lag g n cart0)
    (hmap : Map q g) (ok : NextOk q g) (s : StepAt chunk Good Idle q vbase cart0 g n) (out : Output) :
    LagOk Good q.lag (mstep q vbase g) (n + 4) cart0 ∧
      m_cycle (real chunk q.lag g) out = (real chunk q.lag (mstep q vbase g), out) := by
  have lag : ∀ c w hh cy ins, LagOk Good q.lag (adv g c w hh cy ins) (n + 4) cart0 :=
    fun c w hh cy ins => lagok_adv law h c w hh cy ins s.room s.owed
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
    refine ⟨lag _ _ _ _ _, ?_⟩
    by_cases ha : a.toNat < 0x8000
    · exact plain_rom_step chunk law h out a ha hn cond s.room s.owed s.pend s.en s.rq s.idle
    · exact plain_read_step chunk law h out a (rd_high hmap a ha d hd).1 hn cond s.room s.owed
        s.pend s.en s.rq s.idle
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
      exact ⟨lag _ _ _ _ _,
        plain_wram_step chunk law h out a v r.1 r.2 hn cond s.room s.owed s.pend s.en s.rq s.idle⟩
    · have h1 : ¬ a < 0xA000 := by
        simp only [UInt16.lt_iff_toNat_lt, UInt16.reduceToNat]; omega
      have h2 : ¬ a < 0xFE00 := by
        simp only [UInt16.lt_iff_toNat_lt, UInt16.reduceToNat]; omega
      have w : wr q vbase g a v = { g with hram := g.hram.set! (a - 0xFF80).toNat v } := by
        unfold wr; rw [if_neg h1, if_neg h2]
      rw [w] at e
      rw [e]
      exact ⟨lag _ _ _ _ _,
        plain_hram_step chunk law h out a v r.1 r.2 hn cond s.room s.owed s.pend s.en s.rq s.idle⟩
  | idle =>
    have hdata : data q g = 0xFF := by unfold data; rw [hn]
    rw [hdata] at cond
    have e : mstep q vbase g = adv g (Cpu.clock g.cpu 0xFF (irq_of g)) g.wram g.hram
        (g.counters.cycles + 1) (ins_next g) := by
      unfold mstep mem_next
      rw [hdata, hn]
    rw [e]
    exact ⟨lag _ _ _ _ _, plain_idle_step chunk law h out hn cond s.room s.owed s.pend s.en s.rq s.idle⟩

theorem size_set (b : ByteArray) (i : Nat) (v : UInt8) : (b.set! i v).size = b.size := by
  show (b.data.set! i v).size = b.data.size
  rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]

/-- A write moves no mapping. -/
theorem map_mstep {q : Loop.Quick} {vbase : Nat} {g : Gb P A} (m : Map q g) : Map q (mstep q vbase g) := by
  have k : (mem_next q vbase g).boot_mapped = g.boot_mapped ∧ (mem_next q vbase g).cart = g.cart ∧
      (mem_next q vbase g).cgb_mode = g.cgb_mode ∧ (mem_next q vbase g).svbk = g.svbk ∧
      (mem_next q vbase g).wram.size = g.wram.size := by
    unfold mem_next
    split
    · unfold wr
      split
      · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · split
        · exact ⟨rfl, rfl, rfl, rfl, size_set _ _ _⟩
        · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have w : wram_index (mstep q vbase g) 0xD000 = wram_index g 0xD000 := by
    have e1 : (mstep q vbase g).cgb_mode = g.cgb_mode := k.2.2.1
    have e2 : (mstep q vbase g).svbk = g.svbk := k.2.2.2.1
    have e3 : (mstep q vbase g).wram.size = g.wram.size := k.2.2.2.2
    unfold wram_index
    rw [e1, e2, e3]
  have c : (mstep q vbase g).cart = g.cart := k.2.1
  exact ⟨m.boot.trans k.1.symm, by rw [c]; exact m.lo, by rw [c]; exact m.hi, by rw [w]; exact m.wram⟩

theorem mstep_console (q : Loop.Quick) (vbase : Nat) (g : Gb P A) :
    (mstep q vbase g).powered = g.powered ∧ (mstep q vbase g).joypad = g.joypad := by
  have k : (mem_next q vbase g).powered = g.powered ∧ (mem_next q vbase g).joypad = g.joypad := by
    unfold mem_next
    split
    · unfold wr
      split
      · exact ⟨rfl, rfl⟩
      · split <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  exact k

/-- **`k` plain M-cycles** are `k` reference cycles of the real state. -/
theorem msteps_real (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) (input : Input)
    (hi : input.power = true) (out : Output) (q : Loop.Quick) (vbase : Nat) (cart0 : Cart.Cart) :
    ∀ (k : Nat) (g : Gb P A) (n : Nat), LagOk Good q.lag g n cart0 → Map q g →
    g.powered = true → g.joypad.buttons = input.buttons → AllOk q vbase k g →
    (∀ j, j < k → StepAt chunk Good Idle q vbase cart0 (msteps q vbase j g) (n + 4 * j)) →
    (real chunk q.lag (msteps q vbase k g), out) =
        Sim.iter (fun s => Ratboy.Gb.cycle m_cycle s.1 input s.2) k (real chunk q.lag g, out) ∧
      LagOk Good q.lag (msteps q vbase k g) (n + 4 * k) cart0 ∧ Map q (msteps q vbase k g) := by
  intro k
  induction k with
  | zero => intro g n h m _ _ _ _; exact ⟨rfl, h, m⟩
  | succ k ih =>
    intro g n h m hpw hbt ok hat
    have a0 := hat 0 (by omega)
    simp only [msteps, Nat.mul_zero, Nat.add_zero] at a0
    have ok0 := ok 0 (by omega)
    simp only [msteps] at ok0
    obtain ⟨h', step⟩ := mstep_real chunk law h m ok0 a0 out
    have rr := rest_real chunk law h
    have hw : Ratboy.Gb.cycle m_cycle (real chunk q.lag g) input out = m_cycle (real chunk q.lag g) out :=
      whole_m_cycle _ input out (by rw [rr.powered]; exact hpw) hi (by rw [rr.joypad]; exact hbt)
    have con := mstep_console q vbase g
    have ok' : AllOk q vbase k (mstep q vbase g) := fun j hj => ok (j + 1) (by omega)
    have hat' : ∀ j, j < k → StepAt chunk Good Idle q vbase cart0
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

/-- **`block::run` = that many reference `Gb::cycle`s** of the real state; the catch-up invariant
and the map are kept. -/
theorem blk_cycles (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) (input : Input)
    (hi : input.power = true) (out : Output) (q : Loop.Quick) (gb : Gb P A) (n : Nat) (cart0 : Cart.Cart)
    (h : LagOk Good q.lag gb n cart0) (hmap : Map q gb) (hpw : gb.powered = true)
    (hbt : gb.joypad.buttons = input.buttons) (hfin : finalize gb.cpu = gb.cpu)
    (limit room : UInt64) (single : Bool) (k : Nat) (gb' : Gb P A)
    (hb : blk q gb (m_ticks gb) limit room (gb.ie &&& gb.iflag &&& 0x1F) single = (k, gb'))
    (hat : ∀ j, j < k →
      StepAt chunk Good Idle q (vram_base gb) cart0 (msteps q (vram_base gb) j gb) (n + 4 * j)) :
    (real chunk q.lag gb', out) =
        Sim.iter (fun s => Ratboy.Gb.cycle m_cycle s.1 input s.2) k (real chunk q.lag gb, out) ∧
      LagOk Good q.lag gb' (n + 4 * k) cart0 ∧ Map q gb' := by
  obtain ⟨e, ok⟩ := blk_msteps q gb limit room single hfin k gb' hb
  subst e
  exact msteps_real chunk law input hi out q (vram_base gb) cart0 k gb n h hmap hpw hbt ok hat

end Ratboy.Quick.CaseBlock
