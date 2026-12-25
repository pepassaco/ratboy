/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.BehindStep
import RatboyModel.Quick.BodyTicks
import RatboyModel.Quick.Cases
/-! # quick = cycle: the `behind_cycle` step

lib.rt's `behind_cycle` catches everything up to the access (`pre`), runs `m_cycle_body` on the
console with the PPU told whether the CPU is held, and leaves the M-cycle's four T-cycles behind.

* `flushed_adv4`: after the body, the console with its tick count one M-cycle on stands for four
  T-cycles of the body's result;
* `ref_behind`: the reference M-cycle of the real state is the body on that same console, with the
  caught-up sound unit put in. -/

namespace Ratboy.Quick.BehindCase

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Quick.Behind Ratboy.Quick.Lib Ratboy.Quick.Loop
  Ratboy.Quick.Assembly Ratboy.Quick.CaseCart Ratboy.Quick.CaseBehind

variable {P A : Type} [LibPpu P] [QuickApu A]

/-- The console after the body, its tick count one M-cycle on (lib.rt `behind_cycle`). -/
def adv4 (B : Gb P A) : Gb P A :=
  { B with counters := { B.counters with ticks := B.counters.ticks + m_ticks B } }

theorem tpt_le (g : Gb P A) : ticks_per_t g ≤ 2 := by unfold ticks_per_t; split <;> omega

theorem m_ticks_toNat (g : Gb P A) : (m_ticks g).toNat = 4 * ticks_per_t g := by
  unfold m_ticks ticks_per_t; split <;> rfl

theorem adv4_ticks (B : Gb P A) (ht : B.counters.ticks.toNat + 8 < 2 ^ 62) :
    (adv4 B).counters.ticks.toNat = B.counters.ticks.toNat + 4 * ticks_per_t B := by
  show (B.counters.ticks + m_ticks B).toNat = _
  rw [UInt64.toNat_add, m_ticks_toNat]
  have := tpt_le B
  exact Nat.mod_eq_of_lt (by omega)

/-- The catch-up invariant after the body: four T-cycles behind. -/
theorem lagok_adv4 {Good Idle : Gb P A → Prop} (L : Lag) (B : Gb P A)
    (hs : L.synced = B.counters.ticks) (hc : L.cart_at = B.counters.ticks)
    (hg : Good (adv4 B)) (howe : L.apu_owed.toNat < 2 ^ 62)
    (hclock : (DmaPpu.cc B.ppu).toNat ≤ 2 * B.counters.ticks.toNat + 2 ^ 19)
    (ht : B.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18) (hw : QuickApu.wf B.apu) :
    LagOk Good L (adv4 B) 4 B.cart := by
  have hT := adv4_ticks B (by omega)
  have htpt : ticks_per_t (adv4 B) = ticks_per_t B := rfl
  have hle := tpt_le B
  exact {
    good := hg
    sync := by rw [hs, hc]; exact Nat.le_refl _
    cart := by rw [hc, hT]; omega
    len := by rw [hT, htpt, hs]; omega
    crystal := by
      show B.cart = _
      rw [hs, hc, Nat.sub_self, hits_zero _ _ (by omega)]; rfl
    owed := by
      have := CaseHalt.hits_two_le (adv4 B).tick_phase.toNat (4 * ticks_per_t (adv4 B))
      rw [htpt] at this ⊢
      omega
    clock := by
      show (DmaPpu.cc B.ppu).toNat ≤ 2 * L.synced.toNat + 2 ^ 19
      rw [hs]; exact hclock
    tick := by rw [hT]; omega
    apu := hw }

/-- **After the body, four T-cycles behind.** `B` is the body's result at the access's tick count
`T`; nothing but the sound unit lags at `T`. Then the console one M-cycle on stands for the four
T-cycles of `B` with the sound unit caught up. -/
theorem flushed_adv4 (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle)
    (L : Lag) (B : Gb P A) (hs : L.synced = B.counters.ticks) (hc : L.cart_at = B.counters.ticks)
    (hg : Good (adv4 B)) (howe : L.apu_owed.toNat < 2 ^ 62)
    (hclock : (DmaPpu.cc B.ppu).toNat ≤ 2 * B.counters.ticks.toNat + 2 ^ 19)
    (ht : B.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18) (hw : QuickApu.wf B.apu) :
    flushed chunk L (adv4 B) =
      run_t 4 { B with apu := iter ClockApu.tick L.apu_owed.toNat B.apu } := by
  rw [flushed_base chunk law (lagok_adv4 (Idle := Idle) L B hs hc hg howe hclock ht hw)]
  unfold base adv4
  rw [hs]

/-- `Apu::run` in `apu_flush` is that many ticks. -/
theorem apu_flush_apu (ap : BulkApu A) (L : Lag) (g : Gb P A) (hw : QuickApu.wf g.apu) :
    (apu_flush L g).2 = { g with apu := iter ClockApu.tick L.apu_owed.toNat g.apu } := by
  unfold apu_flush
  dsimp only
  split
  · rw [ap.run _ _ hw]
  · rename_i h
    have e : L.apu_owed = 0 := by
      simp only [gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.toNat_zero] at h
      exact UInt64.toNat_inj.mp (by rw [UInt64.toNat_zero]; omega)
    rw [e]
    rfl

/-! ## The normal form of `behind_cycle` -/

/-- Whether the M-cycle writes (lib.rt `behind_cycle`'s `wrote`). -/
def wrote (g : Gb P A) : Bool :=
  match g.cpu.next with
  | .write _ _ => g.stall == 0
  | _ => false

/-- `behind_cycle`, written with `pre`, `adv4` and projections. -/
def bnf (chunk : Bool) (q : Quick) (gb : Gb P A) (out : Output) : Quick × Gb P A × Output :=
  if (m_cycle_body (tail (pre chunk q.lag gb).2) out).2.2 then
    let g := adv4 (m_cycle_body (tail (pre chunk q.lag gb).2) out).1
    let s := if held g != held (pre chunk q.lag gb).2 then sync chunk (pre chunk q.lag gb).1 g
      else ((pre chunk q.lag gb).1, g)
    let qF : Quick := { q with if_valid := false, lag := s.1, next_event := next_event (m_cycle_tail s.2) s.1 }
    (if wrote (pre chunk q.lag gb).2 then remap qF (m_cycle_tail s.2) else qF, m_cycle_tail s.2,
      (m_cycle_body (tail (pre chunk q.lag gb).2) out).2.1)
  else
    let a := apu_flush (pre chunk q.lag gb).1 (m_cycle_body (tail (pre chunk q.lag gb).2) out).1
    (resynced { q with if_valid := false, lag := a.1 } (m_cycle_tail (m_cycle_hdma a.2)),
      m_cycle_tail (m_cycle_hdma a.2), (m_cycle_body (tail (pre chunk q.lag gb).2) out).2.1)

theorem behind_eq (chunk : Bool) (q : Quick) (gb : Gb P A) (out : Output) :
    behind_cycle chunk q gb out = bnf chunk q gb out := by
  unfold behind_cycle bnf pre
  rfl

/-! ## The reference M-cycle -/

theorem touches_flush (q : Lag) (g : Gb P A) : touches_apu (apu_flush q g).2 = touches_apu g := by
  rw [flush_snd]; rfl

theorem pre_calm (chunk : Bool) (q : Lag) (gb : Gb P A)
    (hc : q.synced.toNat ≤ q.cart_at.toNat ∧ q.cart_at.toNat ≤ gb.counters.ticks.toNat)
    (ht : touches_apu (pre chunk q gb).2 = false) : pre chunk q gb = sync chunk q gb := by
  rw [pre_eq chunk q gb hc] at ht ⊢
  by_cases h : touches_apu (sync chunk q gb).2 = true
  · rw [if_pos h, touches_flush, h] at ht; cases ht
  · rw [if_neg h]

theorem pre_touch_owed (chunk : Bool) (q : Lag) (gb : Gb P A)
    (hc : q.synced.toNat ≤ q.cart_at.toNat ∧ q.cart_at.toNat ≤ gb.counters.ticks.toNat)
    (ht : touches_apu (pre chunk q gb).2 = true) : (pre chunk q gb).1.apu_owed = 0 := by
  rw [pre_eq chunk q gb hc] at ht ⊢
  by_cases h : touches_apu (sync chunk q gb).2 = true
  · rw [if_pos h]; rfl
  · rw [if_neg h] at ht; exact absurd ht h

/-- **The body on the real state** is the body on the caught-up console, with the sound unit
caught up. -/
theorem body_real (chunk : Bool) (ap : BulkApu A) (q : Lag) (gb : Gb P A) (out out' : Output)
    (B : Gb P A) (ran : Bool)
    (hc : q.synced.toNat ≤ q.cart_at.toNat ∧ q.cart_at.toNat ≤ gb.counters.ticks.toNat)
    (hb : m_cycle_body (tail (pre chunk q gb).2) out = (B, out', ran)) (hw : QuickApu.wf gb.apu) :
    m_cycle_body (real chunk q gb) out =
      ({ B with apu := iter ClockApu.tick (pre chunk q gb).1.apu_owed.toNat B.apu }, out', ran) := by
  cases ht : touches_apu (pre chunk q gb).2
  · have hbs := body_real_calm chunk q gb out hc ht
    rw [hb] at hbs
    have hB : B.apu = (pre chunk q gb).2.apu := by
      have := body_apu (tail (pre chunk q gb).2) out (by rw [touches_tail]; exact ht)
      rw [hb] at this; exact this
    have ha : (flushed chunk q gb).apu = iter ClockApu.tick (pre chunk q gb).1.apu_owed.toNat B.apu := by
      rw [hB, pre_calm chunk q gb hc ht]
      show (apu_flush (sync chunk q gb).1 (sync chunk q gb).2).2.apu = _
      rw [apu_flush_apu ap _ _ (by rw [sync_apu]; exact hw)]
    rw [hbs, ← ha]
    rfl
  · rw [real_touch chunk q gb hc ht, pre_touch_owed chunk q gb hc ht, hb]
    rfl

/-! ## What the body must keep -/

/-- With HBlank DMA off the PPU holds no request. -/
def NoReq (g : Gb P A) : Prop :=
  DmaPpu.hdma_enabled g.ppu = false → DmaPpu.take_hdma_request g.ppu = (g.ppu, false)

/-- Two consoles with the same memory map, as quick caches it. -/
structure MapEq (g g' : Gb P A) : Prop where
  boot : g'.boot_mapped = g.boot_mapped
  rom : ∀ a, g'.cart.rom_offset a = g.cart.rom_offset a
  wram : wram_index g' 0xD000 = wram_index g 0xD000

theorem MapEq.trans {g g' g'' : Gb P A} (x : MapEq g g') (y : MapEq g' g'') : MapEq g g'' :=
  ⟨y.boot.trans x.boot, fun a => (y.rom a).trans (x.rom a), y.wram.trans x.wram⟩

theorem MapEq.symm {g g' : Gb P A} (x : MapEq g g') : MapEq g' g :=
  ⟨x.boot.symm, fun a => (x.rom a).symm, x.wram.symm⟩

theorem map_rest {g g' : Gb P A} (r : Frame.SameRest g g') (c : CartRom.SameRom g.cart g'.cart) :
    MapEq g g' := by
  refine ⟨r.boot_mapped, c.2, ?_⟩
  unfold wram_index
  rw [r.cgb_mode, r.svbk, r.wram]

/-- A lagging console has the memory map of the state it stands for. -/
theorem map_real (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag}
    {gb : Gb P A} {n : Nat} (w : LagW Good q gb n) : MapEq gb (real chunk q gb) :=
  map_rest (AssemblyW.rest_real_w chunk law w) (AssemblyW.rom_real_w chunk law w)

/-- What the behind step needs of `m_cycle_body` and of the catch-up, beyond `Assembly.Laws`.
The PPU parts come from lean-ppu's per-operation lemmas; the rest is the console. -/
structure BodyLaws (Good Pre : Gb P A → Prop) : Prop where
  /-- The body does not move the PPU's halt flag. -/
  keep_flag : ∀ (g : Gb P A) (out : Output),
    DmaPpu.set_halted (m_cycle_body (tail g) out).1.ppu (held g) = (m_cycle_body (tail g) out).1.ppu
  /-- The body keeps the PPU invariant, from a state `Pre` admits (for the concrete PPU: the
  catch-up's result from a reachable state). -/
  good_body : ∀ (g : Gb P A) (out : Output), Good g → Pre g → Good (m_cycle_body g out).1
  cc_body : ∀ (g : Gb P A) (out : Output), DmaPpu.cc (m_cycle_body g out).1.ppu = DmaPpu.cc g.ppu
  serial_body : ∀ (g : Gb P A) (out : Output), CaseObs.SerialOk g → CaseObs.SerialOk (m_cycle_body g out).1
  /-- An M-cycle that does not write keeps the memory map. -/
  map_body : ∀ (g : Gb P A) (out : Output), wrote g = false →
    MapEq g (m_cycle_body g out).1
  /-- The body keeps the sound unit well formed. -/
  apu_body : ∀ (g : Gb P A) (out : Output), QuickApu.wf g.apu → QuickApu.wf (m_cycle_body g out).1.apu

theorem cart_sync_owed (q : Lag) (g : Gb P A) : (cart_sync q g).1.apu_owed = q.apu_owed := by
  unfold cart_sync; dsimp only; split <;> rfl

theorem sync_owed (chunk : Bool) (q : Lag) (g : Gb P A) (hs : q.synced.toNat ≤ g.counters.ticks.toNat)
    (hb : q.apu_owed.toNat + g.counters.ticks.toNat < 2 ^ 63) :
    (sync chunk q g).1.apu_owed.toNat ≤ q.apu_owed.toNat + (g.counters.ticks.toNat - q.synced.toNat) := by
  have hsub : (g.counters.ticks - q.synced).toNat = g.counters.ticks.toNat - q.synced.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hs)
  have hd := CaseHalt.hits_two_le (cart_sync q g).2.tick_phase.toNat (g.counters.ticks - q.synced).toNat
  rw [hsub] at hd
  unfold sync
  dsimp only
  split
  · exact Nat.le_add_right _ _
  · split
    · dsimp only; rw [cart_sync_owed]; omega
    · dsimp only; rw [UInt64.toNat_add, cart_sync_owed, UInt64.toNat_ofNat', hsub]
      omega

/-- What the catch-up before the body keeps. -/
theorem pre_facts (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle)
    (ol : CaseObs.ObsLaws Good) {Pre : Gb P A → Prop} (BL : BodyLaws Good Pre) {q : Lag} {gb : Gb P A} {n : Nat}
    (w : LagW Good q gb n) (howe : q.apu_owed.toNat ≤ q.synced.toNat) :
    Good (pre chunk q gb).2 ∧
      (DmaPpu.cc (pre chunk q gb).2.ppu).toNat ≤ 2 * gb.counters.ticks.toNat + 2 ^ 19 ∧
      (pre chunk q gb).1.apu_owed.toNat ≤ gb.counters.ticks.toNat ∧
      (CaseObs.SerialOk gb → CaseObs.SerialOk (pre chunk q gb).2) := by
  have hc : q.synced.toNat ≤ q.cart_at.toNat ∧ q.cart_at.toNat ≤ gb.counters.ticks.toNat := ⟨w.sync, w.cart⟩
  have hsub : (gb.counters.ticks - q.synced).toNat = gb.counters.ticks.toNat - q.synced.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  have k1 := w.clock
  have k2 := w.tick
  have hroom : (DmaPpu.cc gb.ppu).toNat + 2 * (gb.counters.ticks - q.synced).toNat < ROOM := by
    rw [hsub]; show _ < 2 ^ 60; omega
  obtain ⟨g1, s1, c1⟩ := CaseObs.sync_keeps chunk law ol q gb w.good hroom
  rw [hsub] at c1
  have o1 := sync_owed chunk q gb (by omega) (by omega)
  rw [pre_eq chunk q gb hc]
  split
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [flush_snd]; exact ol.good_apu _ _ g1
    · rw [flush_snd]; show (DmaPpu.cc (sync chunk q gb).2.ppu).toNat ≤ _; omega
    · show (0 : UInt64).toNat ≤ _; exact Nat.zero_le _
    · intro h; rw [flush_snd]; exact s1 h
  · exact ⟨g1, by omega, by omega, s1⟩

/-- The catch-up before the body keeps the sound unit well formed. -/
theorem pre_wf (chunk : Bool) (ap : BulkApu A) (q : Lag) (gb : Gb P A)
    (hc : q.synced.toNat ≤ q.cart_at.toNat ∧ q.cart_at.toNat ≤ gb.counters.ticks.toNat)
    (hw : QuickApu.wf gb.apu) : QuickApu.wf (pre chunk q gb).2.apu := by
  rw [pre_eq chunk q gb hc]
  split
  · exact ap.flush_wf _ _ (by rw [sync_apu]; exact hw)
  · rw [sync_apu]; exact hw

theorem tail_tail (ht : ∀ (p : P) (a b : Bool), DmaPpu.set_halted (DmaPpu.set_halted p a) b = DmaPpu.set_halted p b)
    (g : Gb P A) : tail (tail g) = tail g := by
  unfold tail
  show ({ g with ppu := DmaPpu.set_halted (DmaPpu.set_halted g.ppu (held g)) (held g) } : Gb P A) = _
  rw [ht]

/-- The console the body runs on is the real state with another sound unit, told whether the
CPU is held. -/
theorem pre_form (ht : ∀ (p : P) (a b : Bool), DmaPpu.set_halted (DmaPpu.set_halted p a) b = DmaPpu.set_halted p b)
    (chunk : Bool) (q : Lag) (gb : Gb P A)
    (hc : q.synced.toNat ≤ q.cart_at.toNat ∧ q.cart_at.toNat ≤ gb.counters.ticks.toNat) :
    tail (pre chunk q gb).2 =
      tail { (real chunk q gb) with apu := (pre chunk q gb).2.apu, tick_phase := (real chunk q gb).tick_phase } := by
  have r := real_pre chunk q gb hc
  generalize real chunk q gb = R at r ⊢
  subst r
  show tail (pre chunk q gb).2 = tail (tail (pre chunk q gb).2)
  exact (tail_tail ht _).symm

/-! ## The behind step -/

/-- The invariant at a console `n` T-cycles behind with a fresh `next_event`. -/
theorem inv_after {Good : Gb P A → Prop} (quiet : CaseObs.Quiets Good) (ol : CaseObs.ObsLaws Good)
    {q' : Quick} {g : Gb P A} (out : Output) {n : Nat} (w : LagW Good q'.lag g n)
    (hne : q'.next_event = next_event g q'.lag)
    (hmap : q'.boot = g.boot_mapped ∧ q'.rom_lo = g.cart.rom_offset 0 ∧
      q'.rom_hi = g.cart.rom_offset 0x4000 ∧ q'.wram_hi = wram_index g 0xD000)
    (hv : q'.if_valid = false) :
    Sound.Inv Good (q', g, out) := by
  have k1 := w.sync; have k2 := w.cart; have k3 := w.tick
  exact { lag := ⟨n, w⟩, quiet := CaseObs.quiet_fresh quiet ol q' g w.good (by omega) w.clock hne,
          map := hmap, room := w.tick,
          hold := CaseObs.hold_fresh quiet ol q' g w.good (by omega) w.clock hne,
          vq := CaseObs.vq_fresh quiet ol q' g w.good (by omega) w.clock hne,
          ifc := fun h => by rw [hv] at h; cases h }

theorem map_inv {q : Quick} {g g' : Gb P A} (m : MapEq g g')
    (hmap : q.boot = g.boot_mapped ∧ q.rom_lo = g.cart.rom_offset 0 ∧
      q.rom_hi = g.cart.rom_offset 0x4000 ∧ q.wram_hi = wram_index g 0xD000) :
    q.boot = g'.boot_mapped ∧ q.rom_lo = g'.cart.rom_offset 0 ∧
      q.rom_hi = g'.cart.rom_offset 0x4000 ∧ q.wram_hi = wram_index g' 0xD000 :=
  ⟨hmap.1.trans m.boot.symm, hmap.2.1.trans (m.rom 0).symm, hmap.2.2.1.trans (m.rom 0x4000).symm,
    hmap.2.2.2.trans m.wram.symm⟩

theorem map_Sa_tail {g G : Gb P A} (a : A) (m : MapEq g (CaseObs.Sa a (tail G))) : MapEq g G :=
  ⟨m.boot, m.rom, m.wram⟩

theorem map_tail (g : Gb P A) : MapEq g (tail g) := ⟨rfl, fun _ => rfl, rfl⟩
theorem map_adv4 (g : Gb P A) : MapEq g (adv4 g) := ⟨rfl, fun _ => rfl, rfl⟩

theorem tail_mtail (ht : ∀ (p : P) (a b : Bool), DmaPpu.set_halted (DmaPpu.set_halted p a) b = DmaPpu.set_halted p b)
    (g : Gb P A) : tail (m_cycle_tail g) = m_cycle_tail g := by
  unfold tail m_cycle_tail
  show ({ g with ppu := DmaPpu.set_halted (DmaPpu.set_halted g.ppu (held g)) (held g) } : Gb P A) = _
  rw [ht]

theorem not_bne {a b : Bool} (h : ¬ ((a != b) = true)) : a = b := by
  cases a <;> cases b <;> simp_all

set_option maxHeartbeats 2000000 in
theorem case_behind (chunk : Bool) {input : Input} {stop : Stop} {Good Idle Owned Sane : Gb P A → Prop}
    (E : Cases.Env chunk input stop Good Idle Owned Sane) {Pre : Gb P A → Prop} (BL : BodyLaws Good Pre)
    (pre_ok : ∀ (g : Gb P A) (a : A) (ph : UInt8), Sane g → g.counters.ticks.toNat < 2 ^ 59 - 2 ^ 18 →
      Pre (tail { g with apu := a, tick_phase := ph }))
    (f0 : UInt64) (s0 : Nat)
    (q : Quick) (gb : Gb P A) (out : Output) (hx : Cases.InvX chunk Good Sane (q, gb, out))
    (hst : gb.counters.ticks.toNat < stop.ticks.toNat) (hi : input.power = true) (hpw : gb.powered = true)
    (hjb : gb.joypad.buttons = input.buttons) :
    Sound.CaseOk chunk input stop f0 s0 (Cases.InvX chunk Good Sane) (q, gb, out)
      (behind_cycle chunk q gb out) := by
  obtain ⟨n, w⟩ := hx.inv.lag
  dsimp only at w
  have hown : q.lag.apu_owed.toNat ≤ q.lag.synced.toNat := hx.owed
  have hmap0 : q.boot = gb.boot_mapped ∧ q.rom_lo = gb.cart.rom_offset 0 ∧
      q.rom_hi = gb.cart.rom_offset 0x4000 ∧ q.wram_hi = wram_index gb 0xD000 := hx.inv.map
  have hser0 : CaseObs.SerialOk gb := hx.serial
  have hc : q.lag.synced.toNat ≤ q.lag.cart_at.toNat ∧ q.lag.cart_at.toNat ≤ gb.counters.ticks.toNat :=
    ⟨w.sync, w.cart⟩
  have hT : gb.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18 := by
    have := hst; have := E.ticks; omega
  obtain ⟨pg, pc, po, ps⟩ := pre_facts chunk E.law E.obs BL w hown
  obtain ⟨pl1, pl2, pl3⟩ := pre_lag chunk q.lag gb hc
  have rr := AssemblyW.rest_real_w chunk E.law w
  have hwm : whole input (real chunk q.lag gb) out = m_cycle (real chunk q.lag gb) out :=
    Assembly.whole_m_cycle _ input out (by rw [rr.powered]; exact hpw) hi (by rw [rr.joypad]; exact hjb)
  have hRt : (real chunk q.lag gb).counters.ticks = gb.counters.ticks := Stop.real_ticks chunk _ _
  have hsane : Sane (whole input (real chunk q.lag gb) out).1 := E.sane _ out hx.sane (lt_of_eq_of_lt (congrArg UInt64.toNat hRt) (by have := w.tick; omega))
  have hstep : (whole input (real chunk q.lag gb) out).1.counters.ticks.toNat ≤
      (real chunk q.lag gb).counters.ticks.toNat + 8 := E.step_ticks (real chunk q.lag gb) out (by rw [hRt]; omega)
  have m0 : MapEq gb (pre chunk q.lag gb).2 := by
    have m := map_real chunk E.law w
    rw [real_pre chunk q.lag gb hc] at m
    exact map_Sa_tail _ m
  rw [behind_eq]
  unfold bnf
  rcases hbody : m_cycle_body (tail (pre chunk q.lag gb).2) out with ⟨B, out', ran⟩
  have hbr := body_real chunk E.law.apu q.lag gb out out' B ran hc hbody w.apu
  have hwB : QuickApu.wf B.apu := by
    have := BL.apu_body (tail (pre chunk q.lag gb).2) out (pre_wf chunk E.law.apu q.lag gb hc w.apu)
    rw [hbody] at this; exact this
  cases ran
  · -- an HDMA service: quick takes the reference M-cycle whole
    rw [if_neg (show ¬ ((B, out', false).2.2 = true) from Bool.false_ne_true)]
    dsimp only
    have hfl := apu_flush_apu E.law.apu (pre chunk q.lag gb).1 B hwB
    generalize hgF : m_cycle_tail (m_cycle_hdma (apu_flush (pre chunk q.lag gb).1 B).2) = gF
    have href : m_cycle (real chunk q.lag gb) out = (gF, out') := by
      unfold m_cycle; rw [hbr, ← hgF, hfl]; rfl
    have hflag : tail gF = gF := by
      rw [← hgF]; exact tail_mtail E.law.halted_twice _
    have hreal' := Final.real_resynced chunk
      { q with if_valid := false, lag := (apu_flush (pre chunk q.lag gb).1 B).1 } gF hflag
    rw [hwm, href] at hsane hstep
    dsimp only at hsane hstep
    have sfF := E.facts _ hsane
    refine ⟨1, Nat.one_pos, ?_, fun j h1 h2 => absurd h2 (by omega), ?_⟩
    · show (real chunk _ gF, out') = whole input (real chunk q.lag gb) out
      rw [hreal', hwm, href]
    · refine { inv := CaseObs.resynced_inv E.quiet E.obs _ gF out' sfF.good ?_ sfF.clock sfF.apu,
               sane := ?_, serial := sfF.serial, owed := ?_ }
      · rw [hRt] at hstep; omega
      · show Sane (real chunk _ gF); rw [hreal']; exact hsane
      · show (0 : UInt64).toNat ≤ _; exact Nat.zero_le _
  · rw [if_pos (show (B, out', true).2.2 = true from rfl)]
    dsimp only
    have hBt : B.counters.ticks = gb.counters.ticks := by
      have := BodyTicks.body_ticks (tail (pre chunk q.lag gb).2) out
      rw [hbody] at this; exact this.trans pl3
    have hBt' := congrArg UInt64.toNat hBt
    have hgB : Good B := by
      have hpre : Pre (tail (pre chunk q.lag gb).2) := by
        rw [pre_form E.law.halted_twice chunk q.lag gb hc]
        exact pre_ok _ _ _ hx.sane (by rw [hRt]; omega)
      have := BL.good_body (tail (pre chunk q.lag gb).2) out (E.law.good_halted _ _ pg) hpre
      rw [hbody] at this; exact this
    have hgA : Good (adv4 B) :=
      E.law.good_cpu B B.cpu B.wram B.hram B.counters.cycles B.counters.instructions
        (B.counters.ticks + m_ticks B) hgB
    have hcB : (DmaPpu.cc B.ppu).toNat ≤ 2 * B.counters.ticks.toNat + 2 ^ 19 := by
      have := BL.cc_body (tail (pre chunk q.lag gb).2) out
      rw [hbody] at this
      rw [this, hBt]
      show (DmaPpu.cc (DmaPpu.set_halted _ _)).toNat ≤ _
      rw [E.law.cc_halted]; exact pc
    have howA : (pre chunk q.lag gb).1.apu_owed.toNat < 2 ^ 62 := Nat.lt_of_le_of_lt po (by omega)
    have hs1 : (pre chunk q.lag gb).1.synced = B.counters.ticks := by rw [pl1, hBt]
    have hc1 : (pre chunk q.lag gb).1.cart_at = B.counters.ticks := by rw [pl2, hBt]
    have hT1 : B.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18 := by rw [hBt]; exact hT
    have hfl := flushed_adv4 chunk E.law _ B hs1 hc1 hgA howA hcB hT1 hwB
    have w4 := lagw_of_lagok (lagok_adv4 (Idle := Idle) _ B hs1 hc1 hgA howA hcB hT1 hwB)
    have href : m_cycle (real chunk q.lag gb) out =
        (m_cycle_tail (run_t 4 { B with apu := iter ClockApu.tick (pre chunk q.lag gb).1.apu_owed.toNat B.apu }), out') := by
      unfold m_cycle; rw [hbr]; rfl
    rw [hwm, href] at hsane hstep
    have mB : MapEq gb (adv4 B) ∨ wrote (pre chunk q.lag gb).2 = true := by
      cases hwr : wrote (pre chunk q.lag gb).2
      · left
        have := BL.map_body (tail (pre chunk q.lag gb).2) out hwr
        rw [hbody] at this
        exact ((m0.trans (map_tail _)).trans this).trans (map_adv4 B)
      · right; rfl
    have hser : CaseObs.SerialOk B := by
      have := BL.serial_body (tail (pre chunk q.lag gb).2) out (ps hser0)
      rw [hbody] at this; exact this
    by_cases hheld : (held (adv4 B) != held (pre chunk q.lag gb).2) = true
    · rw [if_pos hheld]
      -- the M-cycle changed whether the CPU is held: quick catches up before the tail
      have k4a := w4.sync
      have k4b := w4.cart
      have hc4 : (pre chunk q.lag gb).1.synced.toNat ≤ (pre chunk q.lag gb).1.cart_at.toNat ∧
          (pre chunk q.lag gb).1.cart_at.toNat ≤ (adv4 B).counters.ticks.toNat := ⟨k4a, k4b⟩
      obtain ⟨sb1, sb2⟩ := Final.sync_bounds chunk _ (adv4 B) hc4
      obtain ⟨st1, st2⟩ := Final.sync_ticks chunk (pre chunk q.lag gb).1 (adv4 B)
      have hA := adv4_ticks B (by omega)
      have hsub : ((adv4 B).counters.ticks - (pre chunk q.lag gb).1.synced).toNat = 4 * ticks_per_t B := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hA, hs1]; omega
      have hle := tpt_le B
      have hroom : (DmaPpu.cc (adv4 B).ppu).toNat +
          2 * ((adv4 B).counters.ticks - (pre chunk q.lag gb).1.synced).toNat < ROOM := by
        rw [hsub]; show (DmaPpu.cc B.ppu).toNat + _ < 2 ^ 60; omega
      obtain ⟨g2, s2, c2⟩ := CaseObs.sync_keeps chunk E.law E.obs _ (adv4 B) hgA hroom
      rw [hsub] at c2
      have o2 := sync_owed chunk (pre chunk q.lag gb).1 (adv4 B) (by omega) (by omega)
      have hw2 : QuickApu.wf (sync chunk (pre chunk q.lag gb).1 (adv4 B)).2.apu := by
        rw [sync_apu]; exact hwB
      generalize hS : sync chunk (pre chunk q.lag gb).1 (adv4 B) = S at sb1 sb2 st1 st2 g2 s2 c2 o2 hw2 ⊢
      obtain ⟨L2, G2⟩ := S
      dsimp only at sb1 sb2 st1 st2 g2 s2 c2 o2 hw2 ⊢
      have hflS : flushed chunk L2 G2 = run_t 4 { B with apu := iter ClockApu.tick (pre chunk q.lag gb).1.apu_owed.toNat B.apu } := by
        have := Final.flushed_sync chunk (pre chunk q.lag gb).1 (adv4 B)
        rw [hS] at this; rw [this, hfl]
      have hreal : real chunk L2 (m_cycle_tail G2) = (whole input (real chunk q.lag gb) out).1 := by
        rw [hwm, href]
        unfold real
        rw [Final.flushed_apu chunk L2 _ (by rw [sb1]; rfl), apu_flush_apu E.law.apu L2 (m_cycle_tail G2) hw2]
        rw [Final.flushed_apu chunk L2 _ sb1, apu_flush_apu E.law.apu L2 G2 hw2] at hflS
        rw [← hflS]
        unfold tail m_cycle_tail
        simp only [E.law.halted_twice]
        rfl
      have wF : LagW Good L2 (m_cycle_tail G2) 0 := {
        good := E.law.good_halted _ _ g2
        sync := by rw [sb1, sb2]; exact Nat.le_refl _
        cart := by show L2.cart_at.toNat ≤ G2.counters.ticks.toNat; rw [sb2]; exact Nat.le_refl _
        len := by show G2.counters.ticks.toNat - L2.synced.toNat = 0 * _; rw [sb1]; omega
        owed := by rw [Nat.zero_mul, hits_zero _ _ (by omega)]; have := L2.apu_owed.toNat_lt; omega
        clock := by
          show (DmaPpu.cc (DmaPpu.set_halted G2.ppu _)).toNat ≤ _
          rw [E.law.cc_halted, sb1, st1, hA]
          show (DmaPpu.cc G2.ppu).toNat ≤ _
          have : (DmaPpu.cc (adv4 B).ppu).toNat = (DmaPpu.cc B.ppu).toNat := rfl
          omega
        tick := by show G2.counters.ticks.toNat < _; rw [st1, hA]; omega
        apu := hw2 }
      have mF : MapEq (adv4 B) (m_cycle_tail G2) := by
        have m1 := map_real chunk E.law w4
        have m2 := map_real chunk E.law wF
        have e : real chunk (pre chunk q.lag gb).1 (adv4 B) = real chunk L2 (m_cycle_tail G2) := by
          rw [hreal, hwm, href]; unfold real; rw [hfl]; rfl
        rw [e] at m1
        exact m1.trans m2.symm
      have key : ∀ q' : Quick, q'.lag = L2 → q'.next_event = next_event (m_cycle_tail G2) L2 →
          q'.if_valid = false →
          (q'.boot = (m_cycle_tail G2).boot_mapped ∧ q'.rom_lo = (m_cycle_tail G2).cart.rom_offset 0 ∧
            q'.rom_hi = (m_cycle_tail G2).cart.rom_offset 0x4000 ∧
            q'.wram_hi = wram_index (m_cycle_tail G2) 0xD000) →
          Sound.CaseOk chunk input stop f0 s0 (Cases.InvX chunk Good Sane) (q, gb, out)
            (q', m_cycle_tail G2, out') := by
        intro q' hl hn hv hm
        refine ⟨1, Nat.one_pos, ?_, fun j h1 h2 => absurd h2 (by omega), ?_⟩
        · show (real chunk q'.lag (m_cycle_tail G2), out') = whole input (real chunk q.lag gb) out
          rw [hl, hreal, hwm, href]
        · refine { inv := inv_after E.quiet E.obs out' (n := 0) (by rw [hl]; exact wF) (by rw [hn, hl]) hm hv,
                   sane := ?_, serial := s2 hser, owed := ?_ }
          · show Sane (real chunk q'.lag (m_cycle_tail G2)); rw [hl, hreal, hwm, href]; exact hsane
          · show q'.lag.apu_owed.toNat ≤ q'.lag.synced.toNat
            rw [hl, sb1, st1, hA]
            rw [hA, hs1] at o2
            omega
      by_cases hwr : wrote (pre chunk q.lag gb).2 = true
      · rw [if_pos hwr]; exact key _ rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
      · rw [if_neg hwr]
        rcases mB with mB | mB
        · refine key _ rfl rfl rfl ?_
          exact map_inv (mB.trans mF) hmap0
        · exact absurd mB hwr
    · rw [if_neg hheld]
      have heq := not_bne hheld
      have hkf := BL.keep_flag (pre chunk q.lag gb).2 out
      rw [hbody] at hkf
      have htl : m_cycle_tail (adv4 B) = adv4 B := by
        unfold m_cycle_tail
        rw [heq]
        show ({ adv4 B with ppu := DmaPpu.set_halted B.ppu (held (pre chunk q.lag gb).2) } : Gb P A) = adv4 B
        rw [hkf]; rfl
      rw [htl]
      have hreal : real chunk (pre chunk q.lag gb).1 (adv4 B) = (whole input (real chunk q.lag gb) out).1 := by
        rw [hwm, href]; unfold real; rw [hfl]; rfl
      have key : ∀ q' : Quick, q'.lag = (pre chunk q.lag gb).1 →
          q'.next_event = next_event (adv4 B) (pre chunk q.lag gb).1 → q'.if_valid = false →
          (q'.boot = (adv4 B).boot_mapped ∧ q'.rom_lo = (adv4 B).cart.rom_offset 0 ∧
            q'.rom_hi = (adv4 B).cart.rom_offset 0x4000 ∧ q'.wram_hi = wram_index (adv4 B) 0xD000) →
          Sound.CaseOk chunk input stop f0 s0 (Cases.InvX chunk Good Sane) (q, gb, out) (q', adv4 B, out') := by
        intro q' hl hn hv hm
        refine ⟨1, Nat.one_pos, ?_, fun j h1 h2 => absurd h2 (by omega), ?_⟩
        · show (real chunk q'.lag (adv4 B), out') = whole input (real chunk q.lag gb) out
          rw [hl, hreal, hwm, href]
        · refine { inv := inv_after E.quiet E.obs out' (n := 4) (by rw [hl]; exact w4) (by rw [hn, hl]) hm hv,
                   sane := ?_, serial := hser, owed := ?_ }
          · show Sane (real chunk q'.lag (adv4 B)); rw [hl, hreal, hwm, href]; exact hsane
          · show q'.lag.apu_owed.toNat ≤ q'.lag.synced.toNat
            rw [hl, pl1]; exact po
      by_cases hwr : wrote (pre chunk q.lag gb).2 = true
      · rw [if_pos hwr]; exact key _ rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
      · rw [if_neg hwr]
        rcases mB with mB | mB
        · exact key _ rfl rfl rfl (map_inv mB hmap0)
        · exact absurd mB hwr

end Ratboy.Quick.BehindCase
