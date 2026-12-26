/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.CaseCart
/-! # quick = cycle: the step lemmas under `LagW`

The step lemmas of `Assembly.lean` with the crystal-free invariant `CaseCart.LagW`, so that they
apply after a cartridge write. -/

namespace Ratboy.Quick.AssemblyW

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Quick.Behind Ratboy.Quick.Frame Ratboy.Quick.Assembly
  Ratboy.Quick.CaseCart

variable {P A : Type} [QuickPpu P] [QuickApu A]

/-! ## The real state -/

/-- The real state has the lagging console's CPU side. -/
theorem rest_real_w (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag}
    {gb : Gb P A} {n : Nat} (h : LagW Good q gb n) : SameRest gb (real chunk q gb) := by
  have f := flushed_lagW chunk law h gb.cart
  have r := run_t_rest n (base q gb gb.cart)
  have r' : SameRest gb (flushed chunk q gb) := by
    rw [f]
    exact ⟨r.1, r.2, r.3, r.4, r.5, r.6, r.7, r.8, r.9, r.10, r.11, r.12, r.13, r.14, r.15, r.16,
      r.17, r.18, r.19, r.20, r.21⟩
  exact ⟨r'.1, r'.2, r'.3, r'.4, r'.5, r'.6, r'.7, r'.8, r'.9, r'.10, r'.11, r'.12, r'.13, r'.14,
    r'.15, r'.16, r'.17, r'.18, r'.19, r'.20, r'.21⟩

/-- The real state's cartridge is the lagging console's with its crystal caught up. -/
theorem real_cart_w (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag}
    {gb : Gb P A} {n : Nat} (h : LagW Good q gb n) :
    (real chunk q gb).cart = iter Cart.Cart.tick (hits (phase_at gb q q.cart_at)
      (gb.counters.ticks - q.cart_at).toNat 256) gb.cart := by
  show (flushed chunk q gb).cart = _
  rw [flushed_lagW chunk law h gb.cart, cart_sync_eq]
  rfl

/-- The real state's cartridge maps ROM as the lagging console's does. -/
theorem rom_real_w (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag}
    {gb : Gb P A} {n : Nat} (h : LagW Good q gb n) :
    CartRom.SameRom gb.cart (real chunk q gb).cart := by
  rw [real_cart_w chunk law h]
  exact CartRom.iter_rom _ _

/-- The real state's view of the lagging console: same CPU side, same `IE & IF`. -/
theorem real_view_w (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag}
    {gb : Gb P A} {n : Nat} (h : LagW Good q gb n)
    (hpend : gb.ie &&& (flushed chunk q gb).iflag &&& 0x1F = gb.ie &&& gb.iflag &&& 0x1F) :
    SameRest gb (real chunk q gb) ∧
      (real chunk q gb).ie &&& (real chunk q gb).iflag &&& 0x1F = gb.ie &&& gb.iflag &&& 0x1F := by
  have rr := rest_real_w chunk law h
  refine ⟨rr, ?_⟩
  show (real chunk q gb).ie &&& (flushed chunk q gb).iflag &&& 0x1F = _
  rw [rr.ie, hpend]

/-- Telling the lagging console's PPU whether the CPU is held changes no real state. -/
theorem real_set_halted_w (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag}
    {gb : Gb P A} {n : Nat} {c0 : Cart.Cart} (b : Bool)
    (h : LagW Good q gb n) (h' : LagW Good q { gb with ppu := DmaPpu.set_halted gb.ppu b } n)
    (hidle : Idle (base q gb c0)) (hen : DmaPpu.hdma_enabled (base q gb c0).ppu = false) :
    real chunk q { gb with ppu := DmaPpu.set_halted gb.ppu b } = real chunk q gb := by
  unfold real tail
  rw [flushed_lagW chunk law h' c0, flushed_lagW chunk law h c0]
  have e : base q { gb with ppu := DmaPpu.set_halted gb.ppu b } c0 =
      { base q gb c0 with ppu := DmaPpu.set_halted (base q gb c0).ppu b } := rfl
  have k : (cart_sync q { gb with ppu := DmaPpu.set_halted gb.ppu b }).2.cart =
      (cart_sync q gb).2.cart := by
    rw [cart_sync_eq, cart_sync_eq]; rfl
  rw [e, law.halt_flag n _ b hidle hen, k]
  simp only [Sc, law.halted_twice]
  rfl

/-! ## Any CPU-side update -/

/-- **A quick M-cycle with a CPU-side update `U` is a reference M-cycle of the real state**, the
common core of `step_generic_w` and its variants that may write the PPU: `hR0` moves `U` across the
`n` T-cycles behind, `hsh` and `hhalt` move the halt flag across `U` and the M-cycle. -/
theorem step_core (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag}
    {gb gb' : Gb P A} {n : Nat} (h : LagW Good q gb n) (h' : LagW Good q gb' (n + 4))
    (U : Gb P A → Gb P A) (c : Cart.Cart)
    (hcart : gb'.cart = gb.cart) (hphase : gb'.tick_phase = gb.tick_phase)
    (hticks : gb'.counters.ticks = gb.counters.ticks + UInt64.ofNat (4 * ticks_per_t gb))
    (hUs : ∀ (g : Gb P A) (k : Cart.Cart), U (Sc k g) = Sc k (U g))
    (hR0 : U (run_t n (base q gb c)) = run_t n (base q gb' c))
    (hsh : ∀ b : Bool, U { run_t n (base q gb c) with
          ppu := DmaPpu.set_halted (run_t n (base q gb c)).ppu b } =
        { U (run_t n (base q gb c)) with ppu := DmaPpu.set_halted (U (run_t n (base q gb c))).ppu b })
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
    rw [hsh]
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

/-- **A quick M-cycle with any CPU-side update `U` is a reference M-cycle of the real state.**
As `Assembly.step_generic`; `U` neither reads nor writes the cartridge. -/
theorem step_generic_w (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag}
    {gb gb' : Gb P A} {n : Nat} (h : LagW Good q gb n) (h' : LagW Good q gb' (n + 4))
    (U : Gb P A → Gb P A) (c : Cart.Cart)
    (hcart : gb'.cart = gb.cart) (hphase : gb'.tick_phase = gb.tick_phase)
    (hticks : gb'.counters.ticks = gb.counters.ticks + UInt64.ofNat (4 * ticks_per_t gb))
    (_hUc : ∀ g : Gb P A, (U g).cart = g.cart)
    (hUs : ∀ (g : Gb P A) (k : Cart.Cart), U (Sc k g) = Sc k (U g))
    (hbase : base q gb' c = U (base q gb c))
    (hrun : ∀ k, run_t k (U (base q gb c)) = U (run_t k (base q gb c)))
    (hppu : ∀ g : Gb P A, (U g).ppu = g.ppu)
    (hset : ∀ (g : Gb P A) (p : P), U { g with ppu := p } = { U g with ppu := p })
    (hidle : Idle (U (run_t n (base q gb c))))
    (hen : DmaPpu.hdma_enabled (flushed chunk q gb).ppu = false) (out out' : Output)
    (hbody : m_cycle_body (real chunk q gb) out = (U (real chunk q gb), out', true)) :
    m_cycle (real chunk q gb) out = (real chunk q gb', out') := by
  have hR0 : U (run_t n (base q gb c)) = run_t n (base q gb' c) := by rw [hbase, hrun]
  have hen' : DmaPpu.hdma_enabled (U (run_t n (base q gb c))).ppu = false := by
    have ppuF : (flushed chunk q gb).ppu = (run_t n (base q gb c)).ppu := by
      rw [flushed_lagW chunk law h c]; rfl
    rw [hppu, ← ppuF]; exact hen
  exact step_core chunk law h h' U c hcart hphase hticks hUs hR0
    (fun b => by rw [hset, hppu]) (fun b => law.halt_flag M_T _ b hidle hen') out out' hbody

/-! ## Plain M-cycles -/

/-- The core of every plain step. -/
theorem plain_core_w (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag}
    {gb : Gb P A} {n : Nat} (h : LagW Good q gb n) (out : Output)
    (d : UInt8) (w' h' : ByteArray) (c : PlainCond gb d)
    (hroom : gb.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18)
    (howed : q.apu_owed.toNat + hits gb.tick_phase.toNat ((n + 4) * ticks_per_t gb) 2 < 2 ^ 64)
    (hen : DmaPpu.hdma_enabled (flushed chunk q gb).ppu = false) (c0 : Cart.Cart)
    (hidle : Idle (base q gb c0))
    (hbody : m_cycle_body (real chunk q gb) out =
      (Gc (Cpu.clock gb.cpu d { pending := gb.ie &&& gb.iflag &&& 0x1F }) w' h' (gb.counters.cycles + 1)
        (if Cpu.at_fetch gb.cpu then gb.counters.instructions + 1 else gb.counters.instructions)
        (real chunk q gb), out, true)) :
    m_cycle (real chunk q gb) out =
      (real chunk q (adv gb (Cpu.clock gb.cpu d { pending := gb.ie &&& gb.iflag &&& 0x1F }) w' h'
          (gb.counters.cycles + 1)
          (if Cpu.at_fetch gb.cpu then gb.counters.instructions + 1 else gb.counters.instructions)), out) ∧
    LagW Good q (adv gb (Cpu.clock gb.cpu d { pending := gb.ie &&& gb.iflag &&& 0x1F }) w' h'
          (gb.counters.cycles + 1)
          (if Cpu.at_fetch gb.cpu then gb.counters.instructions + 1 else gb.counters.instructions)) (n + 4) := by
  have hstop' : ((Cpu.clock gb.cpu d { pending := gb.ie &&& gb.iflag &&& 0x1F }).phase
      == .stopped) = (gb.cpu.phase == .stopped) := by
    have e2 : (gb.cpu.phase == .stopped) = false := by
      have := c.phase2; revert this; cases gb.cpu.phase <;> intro this <;> first | rfl | exact absurd rfl this
    rw [e2]
    have := c.cstop
    revert this
    cases (Cpu.clock gb.cpu d { pending := gb.ie &&& gb.iflag &&& 0x1F }).phase <;>
      intro this <;> first | rfl | exact absurd rfl this
  have w := lagw_adv law h (Cpu.clock gb.cpu d { pending := gb.ie &&& gb.iflag &&& 0x1F }) w' h'
    (gb.counters.cycles + 1)
    (if Cpu.at_fetch gb.cpu then gb.counters.instructions + 1 else gb.counters.instructions) hroom howed
  refine ⟨?_, w⟩
  exact step_generic_w chunk law h w (Gc (Cpu.clock gb.cpu d { pending := gb.ie &&& gb.iflag &&& 0x1F })
      w' h' (gb.counters.cycles + 1)
      (if Cpu.at_fetch gb.cpu then gb.counters.instructions + 1 else gb.counters.instructions))
    c0 rfl rfl rfl (fun _ => rfl) (fun _ _ => rfl) rfl
    (fun k => Behind.run_t_Gc k _ _ _ _ _ _ hstop') (fun _ => rfl) (fun _ _ => rfl)
    (law.idle_gc _ _ _ _ _ _ (law.idle_run_t n _ hidle)) hen out out hbody

/-- **A plain read M-cycle of WRAM, HRAM or IE.** -/
theorem plain_read_step_w (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag}
    {gb : Gb P A} {n : Nat} (h : LagW Good q gb n) (out : Output)
    (a : UInt16)
    (ha : (0xC000 ≤ a.toNat ∧ a.toNat < 0xFE00) ∨ (0xFF80 ≤ a.toNat ∧ a.toNat < 0xFFFF) ∨ a = 0xFFFF)
    (hpins : gb.cpu.next = .read a) (c : PlainCond gb (read_other gb a))
    (hroom : gb.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18)
    (howed : q.apu_owed.toNat + hits gb.tick_phase.toNat ((n + 4) * ticks_per_t gb) 2 < 2 ^ 64)
    (hpend : gb.ie &&& (flushed chunk q gb).iflag &&& 0x1F = gb.ie &&& gb.iflag &&& 0x1F)
    (hen : DmaPpu.hdma_enabled (flushed chunk q gb).ppu = false)
    (hrq : DmaPpu.take_hdma_request (real chunk q gb).ppu = ((real chunk q gb).ppu, false))
    (c0 : Cart.Cart) (hidle : Idle (base q gb c0)) :
    m_cycle (real chunk q gb) out =
      (real chunk q (adv gb (Cpu.clock gb.cpu (read_other gb a) { pending := gb.ie &&& gb.iflag &&& 0x1F })
          gb.wram gb.hram (gb.counters.cycles + 1)
          (if Cpu.at_fetch gb.cpu then gb.counters.instructions + 1 else gb.counters.instructions)), out) ∧
    LagW Good q (adv gb (Cpu.clock gb.cpu (read_other gb a) { pending := gb.ie &&& gb.iflag &&& 0x1F })
          gb.wram gb.hram (gb.counters.cycles + 1)
          (if Cpu.at_fetch gb.cpu then gb.counters.instructions + 1 else gb.counters.instructions)) (n + 4) := by
  obtain ⟨rr, hp⟩ := real_view_w chunk law h hpend
  have hrd : read_other (real chunk q gb) a = read_other gb a := read_other_rest gb _ rr a ha
  have cR := c.transfer rr hp
  rw [← hrd] at cR
  have ha' : a.toNat < 0x8000 ∨ (0xA000 ≤ a.toNat ∧ a.toNat < 0xFE00) ∨ 0xFF80 ≤ a.toNat := by
    rcases ha with ⟨h1, h2⟩ | ⟨h1, _⟩ | e
    · exact Or.inr (Or.inl ⟨by omega, h2⟩)
    · exact Or.inr (Or.inr h1)
    · subst e; exact Or.inr (Or.inr (by decide))
  have hbody := Equiv.plain_read_body _ out a (cR.quiet hrq) cR.phase cR.phase2 cR.was cR.copy cR.stall
    cR.halt cR.req (by rw [rr.cpu]; exact hpins) ha' cR.plain
  rw [rr.cpu, hrd, hp, rr.wram, rr.hram, rr.cycles, rr.instructions] at hbody
  exact plain_core_w chunk law h out _ _ _ c hroom howed hen c0 hidle hbody

/-- **A plain write M-cycle to WRAM.** -/
theorem plain_wram_step_w (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag}
    {gb : Gb P A} {n : Nat} (h : LagW Good q gb n) (out : Output)
    (a : UInt16) (v : UInt8) (h1 : 0xC000 ≤ a.toNat) (h2 : a.toNat < 0xFE00)
    (hpins : gb.cpu.next = .write a v) (c : PlainCond gb 0xFF)
    (hroom : gb.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18)
    (howed : q.apu_owed.toNat + hits gb.tick_phase.toNat ((n + 4) * ticks_per_t gb) 2 < 2 ^ 64)
    (hpend : gb.ie &&& (flushed chunk q gb).iflag &&& 0x1F = gb.ie &&& gb.iflag &&& 0x1F)
    (hen : DmaPpu.hdma_enabled (flushed chunk q gb).ppu = false)
    (hrq : DmaPpu.take_hdma_request (real chunk q gb).ppu = ((real chunk q gb).ppu, false))
    (c0 : Cart.Cart) (hidle : Idle (base q gb c0)) :
    m_cycle (real chunk q gb) out =
      (real chunk q (adv gb (Cpu.clock gb.cpu 0xFF { pending := gb.ie &&& gb.iflag &&& 0x1F })
          (gb.wram.set! (wram_index gb a) v) gb.hram (gb.counters.cycles + 1)
          (if Cpu.at_fetch gb.cpu then gb.counters.instructions + 1 else gb.counters.instructions)), out) ∧
    LagW Good q (adv gb (Cpu.clock gb.cpu 0xFF { pending := gb.ie &&& gb.iflag &&& 0x1F })
          (gb.wram.set! (wram_index gb a) v) gb.hram (gb.counters.cycles + 1)
          (if Cpu.at_fetch gb.cpu then gb.counters.instructions + 1 else gb.counters.instructions)) (n + 4) := by
  obtain ⟨rr, hp⟩ := real_view_w chunk law h hpend
  have cR := c.transfer rr hp
  have hbody := Equiv.plain_wram_body _ out a v (cR.quiet hrq) cR.phase cR.phase2 cR.was cR.copy cR.stall
    cR.halt cR.req (by rw [rr.cpu]; exact hpins) h1 h2 cR.plain
  have hwi : wram_index (real chunk q gb) a = wram_index gb a := by
    unfold wram_index; rw [rr.cgb_mode, rr.svbk, rr.wram]
  rw [rr.cpu, hp, hwi, rr.wram, rr.hram, rr.cycles, rr.instructions] at hbody
  exact plain_core_w chunk law h out _ _ _ c hroom howed hen c0 hidle hbody

/-- **A plain write M-cycle to HRAM.** -/
theorem plain_hram_step_w (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag}
    {gb : Gb P A} {n : Nat} (h : LagW Good q gb n) (out : Output)
    (a : UInt16) (v : UInt8) (h1 : 0xFF80 ≤ a.toNat) (h2 : a.toNat < 0xFFFF)
    (hpins : gb.cpu.next = .write a v) (c : PlainCond gb 0xFF)
    (hroom : gb.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18)
    (howed : q.apu_owed.toNat + hits gb.tick_phase.toNat ((n + 4) * ticks_per_t gb) 2 < 2 ^ 64)
    (hpend : gb.ie &&& (flushed chunk q gb).iflag &&& 0x1F = gb.ie &&& gb.iflag &&& 0x1F)
    (hen : DmaPpu.hdma_enabled (flushed chunk q gb).ppu = false)
    (hrq : DmaPpu.take_hdma_request (real chunk q gb).ppu = ((real chunk q gb).ppu, false))
    (c0 : Cart.Cart) (hidle : Idle (base q gb c0)) :
    m_cycle (real chunk q gb) out =
      (real chunk q (adv gb (Cpu.clock gb.cpu 0xFF { pending := gb.ie &&& gb.iflag &&& 0x1F })
          gb.wram (gb.hram.set! (a - 0xFF80).toNat v) (gb.counters.cycles + 1)
          (if Cpu.at_fetch gb.cpu then gb.counters.instructions + 1 else gb.counters.instructions)), out) ∧
    LagW Good q (adv gb (Cpu.clock gb.cpu 0xFF { pending := gb.ie &&& gb.iflag &&& 0x1F })
          gb.wram (gb.hram.set! (a - 0xFF80).toNat v) (gb.counters.cycles + 1)
          (if Cpu.at_fetch gb.cpu then gb.counters.instructions + 1 else gb.counters.instructions)) (n + 4) := by
  obtain ⟨rr, hp⟩ := real_view_w chunk law h hpend
  have cR := c.transfer rr hp
  have hbody := Equiv.plain_hram_body _ out a v (cR.quiet hrq) cR.phase cR.phase2 cR.was cR.copy cR.stall
    cR.halt cR.req (by rw [rr.cpu]; exact hpins) h1 h2 cR.plain
  rw [rr.cpu, hp, rr.wram, rr.hram, rr.cycles, rr.instructions] at hbody
  exact plain_core_w chunk law h out _ _ _ c hroom howed hen c0 hidle hbody

/-- **An idle M-cycle of a running CPU.** -/
theorem plain_idle_step_w (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag}
    {gb : Gb P A} {n : Nat} (h : LagW Good q gb n) (out : Output)
    (hpins : gb.cpu.next = .idle) (c : PlainCond gb 0xFF)
    (hroom : gb.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18)
    (howed : q.apu_owed.toNat + hits gb.tick_phase.toNat ((n + 4) * ticks_per_t gb) 2 < 2 ^ 64)
    (hpend : gb.ie &&& (flushed chunk q gb).iflag &&& 0x1F = gb.ie &&& gb.iflag &&& 0x1F)
    (hen : DmaPpu.hdma_enabled (flushed chunk q gb).ppu = false)
    (hrq : DmaPpu.take_hdma_request (real chunk q gb).ppu = ((real chunk q gb).ppu, false))
    (c0 : Cart.Cart) (hidle : Idle (base q gb c0)) :
    m_cycle (real chunk q gb) out =
      (real chunk q (adv gb (Cpu.clock gb.cpu 0xFF { pending := gb.ie &&& gb.iflag &&& 0x1F })
          gb.wram gb.hram (gb.counters.cycles + 1)
          (if Cpu.at_fetch gb.cpu then gb.counters.instructions + 1 else gb.counters.instructions)), out) ∧
    LagW Good q (adv gb (Cpu.clock gb.cpu 0xFF { pending := gb.ie &&& gb.iflag &&& 0x1F })
          gb.wram gb.hram (gb.counters.cycles + 1)
          (if Cpu.at_fetch gb.cpu then gb.counters.instructions + 1 else gb.counters.instructions)) (n + 4) := by
  obtain ⟨rr, hp⟩ := real_view_w chunk law h hpend
  have cR := c.transfer rr hp
  have hbody := Equiv.plain_idle_body _ out (cR.quiet hrq) cR.phase cR.phase2 cR.was cR.copy cR.stall
    cR.halt cR.req (by rw [rr.cpu]; exact hpins) cR.plain
  rw [rr.cpu, hp, rr.wram, rr.hram, rr.cycles, rr.instructions] at hbody
  exact plain_core_w chunk law h out _ _ _ c hroom howed hen c0 hidle hbody

/-- **A plain read M-cycle of ROM or the boot ROM.** -/
theorem plain_rom_step_w (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag}
    {gb : Gb P A} {n : Nat} (h : LagW Good q gb n) (out : Output)
    (a : UInt16) (ha : a.toNat < 0x8000)
    (hpins : gb.cpu.next = .read a) (c : PlainCond gb (read_other gb a))
    (hroom : gb.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18)
    (howed : q.apu_owed.toNat + hits gb.tick_phase.toNat ((n + 4) * ticks_per_t gb) 2 < 2 ^ 64)
    (hpend : gb.ie &&& (flushed chunk q gb).iflag &&& 0x1F = gb.ie &&& gb.iflag &&& 0x1F)
    (hen : DmaPpu.hdma_enabled (flushed chunk q gb).ppu = false)
    (hrq : DmaPpu.take_hdma_request (real chunk q gb).ppu = ((real chunk q gb).ppu, false))
    (c0 : Cart.Cart) (hidle : Idle (base q gb c0)) :
    m_cycle (real chunk q gb) out =
      (real chunk q (adv gb (Cpu.clock gb.cpu (read_other gb a) { pending := gb.ie &&& gb.iflag &&& 0x1F })
          gb.wram gb.hram (gb.counters.cycles + 1)
          (if Cpu.at_fetch gb.cpu then gb.counters.instructions + 1 else gb.counters.instructions)), out) ∧
    LagW Good q (adv gb (Cpu.clock gb.cpu (read_other gb a) { pending := gb.ie &&& gb.iflag &&& 0x1F })
          gb.wram gb.hram (gb.counters.cycles + 1)
          (if Cpu.at_fetch gb.cpu then gb.counters.instructions + 1 else gb.counters.instructions)) (n + 4) := by
  obtain ⟨rr, hp⟩ := real_view_w chunk law h hpend
  have hrd : read_other (real chunk q gb) a = read_other gb a :=
    read_other_rom gb _ rr (rom_real_w chunk law h) a ha
  have cR := c.transfer rr hp
  rw [← hrd] at cR
  have hbody := Equiv.plain_read_body _ out a (cR.quiet hrq) cR.phase cR.phase2 cR.was cR.copy cR.stall
    cR.halt cR.req (by rw [rr.cpu]; exact hpins) (Or.inl ha) cR.plain
  rw [rr.cpu, hrd, hp, rr.wram, rr.hram, rr.cycles, rr.instructions] at hbody
  exact plain_core_w chunk law h out _ _ _ c hroom howed hen c0 hidle hbody

/-! ## Halted M-cycles -/

theorem lagw_advh {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag} {gb : Gb P A} {n : Nat}
    (h : LagW Good q gb n) (hroom : gb.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18)
    (howed : q.apu_owed.toNat + hits gb.tick_phase.toNat ((n + 4) * ticks_per_t gb) 2 < 2 ^ 64) :
    LagW Good q (advh gb) (n + 4) := by
  have a := lagok_advh law (lagok_lagcart law h gb.cart) hroom howed
  exact lagw_Sc law (lagw_of_lagok a) gb.cart

/-- **A halted M-cycle with nothing pending is a reference M-cycle of the real state.** -/
theorem halted_step_w (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag} {gb : Gb P A}
    {n : Nat} (h : LagW Good q gb n)
    (hroom : gb.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18)
    (howed : q.apu_owed.toNat + hits gb.tick_phase.toNat ((n + 4) * ticks_per_t gb) 2 < 2 ^ 64)
    (c0 : Cart.Cart) (hidle : Idle (base q gb c0)) (hen : DmaPpu.hdma_enabled (flushed chunk q gb).ppu = false)
    (out : Output)
    (hbody : m_cycle_body (real chunk q gb) out =
      ({ real chunk q gb with
          counters := { (real chunk q gb).counters with cycles := (real chunk q gb).counters.cycles + 1 },
          halt_cycles := Lib.sat_add (real chunk q gb).halt_cycles 1 }, out, true)) :
    m_cycle (real chunk q gb) out = (real chunk q (advh gb), out) := by
  have rr := rest_real_w chunk law h
  have e1 : ({ real chunk q gb with
          counters := { (real chunk q gb).counters with cycles := (real chunk q gb).counters.cycles + 1 },
          halt_cycles := Lib.sat_add (real chunk q gb).halt_cycles 1 } : Gb P A) =
      Commute.Hc (Lib.sat_add gb.halt_cycles 1)
        (Gc gb.cpu gb.wram gb.hram (gb.counters.cycles + 1) gb.counters.instructions (real chunk q gb)) := by
    rw [← rr.cpu, ← rr.wram, ← rr.hram, ← rr.cycles, ← rr.instructions, ← rr.halt_cycles]
    rfl
  have hs : (gb.cpu.phase == .stopped) = ((base q gb c0).cpu.phase == .stopped) := rfl
  exact step_generic_w chunk law h (lagw_advh law h hroom howed)
    (fun g => Commute.Hc (Lib.sat_add gb.halt_cycles 1)
      (Gc gb.cpu gb.wram gb.hram (gb.counters.cycles + 1) gb.counters.instructions g))
    c0 rfl rfl rfl (fun _ => rfl) (fun _ _ => rfl) rfl
    (fun k => by rw [Commute.run_t_Hc, Behind.run_t_Gc k _ _ _ _ _ _ hs])
    (fun _ => rfl) (fun _ _ => rfl)
    (law.idle_hc _ _ (law.idle_gc _ _ _ _ _ _ (law.idle_run_t n _ hidle))) hen out out
    (by rw [hbody, e1])

/-- **A halted M-cycle of `skip_halt`**, from the lagging console's conditions. -/
theorem halted_plain_step_w (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag}
    {gb : Gb P A} {n : Nat} (h : LagW Good q gb n) (out : Output)
    (hroom : gb.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18)
    (howed : q.apu_owed.toNat + hits gb.tick_phase.toNat ((n + 4) * ticks_per_t gb) 2 < 2 ^ 64)
    (hl : gb.joypad.lines_now = gb.joypad.lines) (hh : gb.cpu.joypad_held = (gb.joypad.lines != 0x0F))
    (hs : gb.stop_mode = false)
    (hph : gb.cpu.phase = .halted) (hnext : gb.cpu.next = .idle) (hidu : gb.cpu.idu_addr = none)
    (hack : gb.cpu.irq_ack = none) (hwas : gb.hdma.was_halted = true) (hcopy : gb.hdma.copying = false)
    (hstall : gb.stall = 0) (hreq : gb.hdma.request = .None) (hnoirq : gb.hdma.no_irq = false)
    (hpre : gb.hdma.prefetched = false) (hdma : gb.dma.running = false)
    (hbefore : gb.dma.halted_before = true) (hpause : gb.switch_pause = 0)
    (hpend0 : gb.ie &&& gb.iflag &&& 0x1F = 0)
    (hpend : gb.ie &&& (flushed chunk q gb).iflag &&& 0x1F = gb.ie &&& gb.iflag &&& 0x1F)
    (hen : DmaPpu.hdma_enabled (flushed chunk q gb).ppu = false)
    (hrq : DmaPpu.take_hdma_request (real chunk q gb).ppu = ((real chunk q gb).ppu, false))
    (c0 : Cart.Cart) (hidle : Idle (base q gb c0)) :
    m_cycle (real chunk q gb) out = (real chunk q (advh gb), out) := by
  obtain ⟨rr, hp⟩ := real_view_w chunk law h hpend
  have hbody := Steps.body_halted (real chunk q gb) out
    ⟨by rw [rr.joypad]; exact hl, by rw [rr.cpu, rr.joypad]; exact hh, by rw [rr.stop_mode]; exact hs, hrq⟩
    (by rw [rr.cpu]; exact hph) (by rw [rr.cpu]; exact hnext) (by rw [rr.cpu]; exact hidu)
    (by rw [rr.cpu]; exact hack) (by rw [rr.hdma]; exact hwas) (by rw [rr.hdma]; exact hcopy)
    (by rw [rr.stall]; exact hstall) (by rw [rr.hdma]; exact hreq) (by rw [rr.hdma]; exact hnoirq)
    (by rw [rr.hdma]; exact hpre) (by rw [rr.dma]; exact hdma) (by rw [rr.dma]; exact hbefore)
    (by rw [rr.switch_pause]; exact hpause) (by rw [hp, hpend0])
  exact halted_step_w chunk law h hroom howed c0 hidle hen out hbody

/-- **`k` halted M-cycles** (`skip_halt`) move the real state by `k` reference cycles. -/
theorem halted_iter_w (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) (input : Input)
    (hi : input.power = true) (out : Output) :
    ∀ (k : Nat) (q : Lag) (gb : Gb P A) (n : Nat) (c0 : Cart.Cart), LagW Good q gb n →
    gb.powered = true → gb.joypad.buttons = input.buttons →
    gb.joypad.lines_now = gb.joypad.lines → gb.cpu.joypad_held = (gb.joypad.lines != 0x0F) →
    gb.stop_mode = false → gb.cpu.phase = .halted → gb.cpu.next = .idle → gb.cpu.idu_addr = none →
    gb.cpu.irq_ack = none → gb.hdma.was_halted = true → gb.hdma.copying = false → gb.stall = 0 →
    gb.hdma.request = .None → gb.hdma.no_irq = false → gb.hdma.prefetched = false →
    gb.dma.running = false → gb.dma.halted_before = true → gb.switch_pause = 0 →
    gb.ie &&& gb.iflag &&& 0x1F = 0 → Idle (base q gb c0) →
    (∀ j, j < k → HaltedAt chunk q (advhN j gb) (n + 4 * j)) →
    (real chunk q (advhN k gb), out) =
      Sim.iter (fun s => Ratboy.Gb.cycle m_cycle s.1 input s.2) k (real chunk q gb, out) := by
  intro k
  induction k with
  | zero => intro q gb n c0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; rfl
  | succ k ih =>
    intro q gb n c0 h hpw hbt hl hh hs hph hnext hidu hack hwas hcopy hstall hreq hnoirq hpre hdma
      hbefore hpause hpend0 hidle hat
    have a0 := hat 0 (by omega)
    simp only [advhN, Nat.mul_zero, Nat.add_zero] at a0
    have rr := rest_real_w chunk law h
    have step := halted_plain_step_w chunk law h out a0.room a0.owed hl hh hs hph hnext hidu hack hwas
      hcopy hstall hreq hnoirq hpre hdma hbefore hpause hpend0 a0.pend a0.en a0.rq c0 hidle
    have hw : Ratboy.Gb.cycle m_cycle (real chunk q gb) input out = m_cycle (real chunk q gb) out :=
      whole_m_cycle _ input out (by rw [rr.powered]; exact hpw) hi (by rw [rr.joypad]; exact hbt)
    show (real chunk q (advhN k (advh gb)), out) =
      Sim.iter (fun s => Ratboy.Gb.cycle m_cycle s.1 input s.2) k
        (Ratboy.Gb.cycle m_cycle (real chunk q gb) input out)
    rw [hw, step]
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, _, _⟩ := advh_fields gb
    have h' := lagw_advh law h a0.room a0.owed
    refine ih q (advh gb) (n + 4) c0 h' (by rw [f10]; exact hpw) (by rw [f2]; exact hbt)
      (by rw [f2]; exact hl) (by rw [f1, f2]; exact hh) (by rw [f3]; exact hs) (by rw [f1]; exact hph)
      (by rw [f1]; exact hnext) (by rw [f1]; exact hidu) (by rw [f1]; exact hack)
      (by rw [f4]; exact hwas) (by rw [f4]; exact hcopy) (by rw [f5]; exact hstall)
      (by rw [f4]; exact hreq) (by rw [f4]; exact hnoirq) (by rw [f4]; exact hpre)
      (by rw [f6]; exact hdma) (by show (advh gb).dma.halted_before = true; exact hbefore)
      (by rw [f7]; exact hpause) (by rw [f8, f9]; exact hpend0)
      (by rw [base_advh]; exact law.idle_hc _ _ (law.idle_gc _ _ _ _ _ _ hidle)) ?_
    intro j hj
    have := hat (j + 1) (by omega)
    rw [show n + 4 * (j + 1) = n + 4 + 4 * j by omega] at this
    exact this

/-! ## `halted_cycle` -/

theorem lagw_advhc {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag} {gb : Gb P A} {n : Nat}
    (h : LagW Good q gb n) (hroom : gb.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18)
    (howed : q.apu_owed.toNat + hits gb.tick_phase.toNat ((n + 4) * ticks_per_t gb) 2 < 2 ^ 64) :
    LagW Good q (advhc gb) (n + 4) := by
  have a := lagok_advhc law (lagok_lagcart law h gb.cart) hroom howed
  exact lagw_Sc law (lagw_of_lagok a) gb.cart

/-- The console `halted_cycle` returns keeps `LagW`. -/
theorem lagw_halted_cycle {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag} {gb : Gb P A}
    {n : Nat} (h : LagW Good q gb n) (hroom : gb.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18)
    (howed : q.apu_owed.toNat + hits gb.tick_phase.toNat ((n + 4) * ticks_per_t gb) 2 < 2 ^ 64)
    (hph : gb.cpu.phase = .halted) (g' : Gb P A) (hc : Lib.halted_cycle gb = some g') :
    LagW Good q g' (n + 4) := by
  rw [halted_cycle_some gb g' hc hph]
  have ha := lagw_advhc law h hroom howed
  exact { good := law.good_halted _ _ ha.good, sync := ha.sync, cart := ha.cart, len := ha.len,
          owed := ha.owed, tick := ha.tick, apu := ha.apu,
          clock := by show (DmaPpu.cc (DmaPpu.set_halted (advhc gb).ppu _)).toNat ≤ _; rw [law.cc_halted]; exact ha.clock }

/-- **`halted_cycle` is a reference M-cycle of the real state.** -/
theorem halted_cycle_step_w (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag}
    {gb : Gb P A} {n : Nat} (h : LagW Good q gb n) (out : Output)
    (hroom : gb.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18)
    (howed : q.apu_owed.toNat + hits gb.tick_phase.toNat ((n + 4) * ticks_per_t gb) 2 < 2 ^ 64)
    (hl : gb.joypad.lines_now = gb.joypad.lines) (hh : gb.cpu.joypad_held = (gb.joypad.lines != 0x0F))
    (hs : gb.stop_mode = false) (hph : gb.cpu.phase = .halted) (hidu : gb.cpu.idu_addr = none)
    (hack : gb.cpu.irq_ack = none) (hcopy : gb.hdma.copying = false) (hstall : gb.stall = 0)
    (hreq : gb.hdma.request = .None) (hpre : gb.hdma.prefetched = false) (hdma : gb.dma.running = false)
    (hpause : gb.switch_pause = 0)
    (hpend : gb.ie &&& (flushed chunk q gb).iflag &&& 0x1F = gb.ie &&& gb.iflag &&& 0x1F)
    (hen : DmaPpu.hdma_enabled (flushed chunk q gb).ppu = false)
    (hen0 : DmaPpu.hdma_enabled gb.ppu = false)
    (hrq : DmaPpu.take_hdma_request (real chunk q gb).ppu = ((real chunk q gb).ppu, false))
    (c0 : Cart.Cart) (hidle : Idle (base q gb c0)) (g' : Gb P A) (hc : Lib.halted_cycle gb = some g') :
    m_cycle (real chunk q gb) out = (real chunk q g', out) := by
  have hcond : gb.hdma.no_irq = false ∧ (gb.config.is_cgb = false → gb.ie &&& gb.iflag &&& 0x1F = 0) ∧
      gb.cpu.next = .idle := by
    unfold Lib.halted_cycle at hc
    dsimp only at hc
    split at hc
    · cases hc
    · rename_i hn
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, bne_eq_false_iff_eq] at hn
      obtain ⟨⟨h1, h2⟩, h3⟩ := hn
      refine ⟨h1, fun hcg => ?_, h3⟩
      rw [hcg] at h2
      simpa using h2
  obtain ⟨hnoirq, hdmg, hnext⟩ := hcond
  rw [halted_cycle_some gb g' hc hph]
  have ha := lagw_advhc law h hroom howed
  have hflag : LagW Good q { advhc gb with ppu := DmaPpu.set_halted (advhc gb).ppu (held (advhc gb)) }
      (n + 4) := { good := law.good_halted _ _ ha.good, sync := ha.sync, cart := ha.cart,
                   len := ha.len, owed := ha.owed, tick := ha.tick, apu := ha.apu,
                   clock := by show (DmaPpu.cc (DmaPpu.set_halted (advhc gb).ppu _)).toNat ≤ _; rw [law.cc_halted]; exact ha.clock }
  have hidle' : Idle (base q (advhc gb) c0) := by
    show Idle (Uh gb (base q gb c0))
    exact law.idle_wr _ _ _ _ _ _ (law.idle_gc _ _ _ _ _ _ hidle)
  rw [real_set_halted_w chunk law _ ha hflag hidle' hen0]
  obtain ⟨rr, hp⟩ := real_view_w chunk law h hpend
  have hbody := Steps.body_halted_any (real chunk q gb) out
    ⟨by rw [rr.joypad]; exact hl, by rw [rr.cpu, rr.joypad]; exact hh, by rw [rr.stop_mode]; exact hs, hrq⟩
    (by rw [rr.cpu]; exact hph) (by rw [rr.cpu]; exact hnext) (by rw [rr.cpu]; exact hidu)
    (by rw [rr.cpu]; exact hack) (by rw [rr.hdma]; exact hcopy) (by rw [rr.stall]; exact hstall)
    (by rw [rr.hdma]; exact hreq) (by rw [rr.hdma]; exact hnoirq) (by rw [rr.hdma]; exact hpre)
    (by rw [rr.dma]; exact hdma) (by rw [rr.switch_pause]; exact hpause)
    (by rw [rr.config, hp]; exact hdmg)
  have hU : m_cycle_body (real chunk q gb) out = (Uh gb (real chunk q gb), out, true) := by
    rw [hbody]
    unfold Uh Commute.Wr Gc
    rw [← hp, ← rr.wram, ← rr.hram, ← rr.cycles, ← rr.instructions, ← rr.ie, ← rr.joypad, ← rr.hdma,
      ← rr.dma, ← rr.halt_cycles, ← rr.cpu]
  have hs' : ((Cpu.clock gb.cpu 0xFF { pending := gb.ie &&& gb.iflag &&& 0x1F }).phase == .stopped) =
      ((base q gb c0).cpu.phase == .stopped) := by
    show _ = (gb.cpu.phase == .stopped)
    simp only [Cpu.clock, hph, Cpu.halted_done]
    split
    · rfl
    · rw [hph]
  exact step_generic_w chunk law h ha (Uh gb) c0 rfl rfl rfl (fun _ => rfl) (fun _ _ => rfl) rfl
    (fun k => by
      unfold Uh
      rw [Commute.run_t_Wr, Behind.run_t_Gc k _ _ _ _ _ _ hs'])
    (fun _ => rfl) (fun _ _ => rfl)
    (law.idle_wr _ _ _ _ _ _ (law.idle_gc _ _ _ _ _ _ (law.idle_run_t n _ hidle))) hen out out hU

end Ratboy.Quick.AssemblyW
