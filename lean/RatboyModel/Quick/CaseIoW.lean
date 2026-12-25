/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.AssemblyW
import RatboyModel.Quick.CaseIo
/-! # quick = cycle: IF read, LY read, VRAM write under `LagW`

The three step lemmas of `CaseIo.lean` with the crystal-free invariant `CaseCart.LagW`. -/

namespace Ratboy.Quick.CaseIoW

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Quick.Behind Ratboy.Quick.Frame Ratboy.Quick.Lib
open Ratboy.Quick.Assembly Ratboy.Quick.Loop Ratboy.Quick.CaseCart Ratboy.Quick.AssemblyW
open Ratboy.Quick.CaseIo

variable {P A : Type} [LibPpu P] [QuickApu A]

/-- **quick's IF read is a reference M-cycle of the real state.** -/
theorem if_read_step_w (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag}
    {gb : Gb P A} {n : Nat} (h : LagW Good q gb n) (out : Output)
    (hpins : gb.cpu.next = .read 0xFF0F) (c : PlainCond gb (0xE0 ||| gb.iflag))
    (hroom : gb.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18)
    (howed : q.apu_owed.toNat + hits gb.tick_phase.toNat ((n + 4) * ticks_per_t gb) 2 < 2 ^ 64)
    (hif : (flushed chunk q gb).iflag &&& 0x1F = gb.iflag &&& 0x1F)
    (hen : DmaPpu.hdma_enabled (flushed chunk q gb).ppu = false)
    (hrq : DmaPpu.take_hdma_request (real chunk q gb).ppu = ((real chunk q gb).ppu, false))
    (c0 : Cart.Cart) (hidle : Idle (base q gb c0)) :
    m_cycle (real chunk q gb) out =
      (real chunk q (adv gb (Cpu.clock gb.cpu (0xE0 ||| gb.iflag) { pending := gb.ie &&& gb.iflag &&& 0x1F })
          gb.wram gb.hram (gb.counters.cycles + 1)
          (if Cpu.at_fetch gb.cpu then gb.counters.instructions + 1 else gb.counters.instructions)), out) ∧
    LagW Good q (adv gb (Cpu.clock gb.cpu (0xE0 ||| gb.iflag) { pending := gb.ie &&& gb.iflag &&& 0x1F })
          gb.wram gb.hram (gb.counters.cycles + 1)
          (if Cpu.at_fetch gb.cpu then gb.counters.instructions + 1 else gb.counters.instructions)) (n + 4) := by
  have hpend : gb.ie &&& (flushed chunk q gb).iflag &&& 0x1F = gb.ie &&& gb.iflag &&& 0x1F := by
    rw [UInt8.and_assoc, hif, ← UInt8.and_assoc]
  obtain ⟨rr, hp⟩ := real_view_w chunk law h hpend
  have hifr : (real chunk q gb).iflag &&& 0x1F = gb.iflag &&& 0x1F := hif
  have cR := c.transfer rr hp
  have hread : ∀ g : Gb P A, g.iflag &&& 0x1F = gb.iflag &&& 0x1F → g.dma = (real chunk q gb).dma →
      cpu_read Hdma.hooks g 0xFF0F = (g, 0xE0 ||| gb.iflag) := by
    intro g e1 e2
    have hb : g.dma.busy = false := by rw [e2]; simp only [OamDma.busy, cR.dma]; rfl
    have hh : compat_hidden g 0xFF0F = false := by
      unfold compat_hidden
      rw [show (((0xFF0F : UInt16) == 0xFF6B) || ((0xFF0F : UInt16) == 0xFF6C)) = false by decide,
        Bool.false_and, Bool.false_and, Bool.false_and]
    have hro : read_other g 0xFF0F = 0xE0 ||| g.iflag := rfl
    unfold cpu_read
    rw [if_neg (by rw [hb]; exact Bool.false_ne_true), if_neg (by rw [hb]; exact Bool.false_ne_true)]
    unfold read_plain
    rw [if_neg (by rw [hh]; exact Bool.false_ne_true),
      if_neg (by rw [show ppu_owned 0xFF0F = false by decide]; exact Bool.false_ne_true),
      if_neg (by decide), hro, e0_eq e1]
  have hbody := read_body (real chunk q gb) out 0xFF0F (0xE0 ||| gb.iflag) (cR.quiet hrq) cR.phase
    cR.phase2 cR.was cR.copy cR.stall cR.halt cR.req (by rw [rr.cpu]; exact hpins) (by decide)
    (fun g _ e2 e3 _ _ _ => hread g ((congrArg (· &&& 0x1F) e2).trans hifr) e3) cR.plain
  rw [rr.cpu, hp, rr.wram, rr.hram, rr.cycles, rr.instructions] at hbody
  exact plain_core_w chunk law h out _ _ _ c hroom howed hen c0 hidle hbody

/-- The real state's PPU is that of `lagcart`'s real state, which has `LagOk`. -/
theorem real_ppu_w (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag}
    {gb : Gb P A} {n : Nat} (h : LagW Good q gb n) (c : Cart.Cart) :
    (real chunk q gb).ppu = (real chunk q (lagcart q gb c)).ppu := by
  unfold real tail
  rw [flushed_lagW chunk law h c, flushed_base chunk law (lagok_lagcart law h c)]
  rfl

/-- **quick's LY read is a reference M-cycle of the real state.** -/
theorem ly_read_step_w (chunk : Bool) {Good Idle : Gb P A → Prop} {Caught : P → Prop} (law : Laws Good Idle)
    (io : IoLaws Good Idle Caught) {Q : Quick} {gb : Gb P A} {n : Nat}
    (h : LagW Good Q.lag gb n) (out : Output) (v : UInt8) (hly : ly_now Q gb = some v)
    (hclk : (DmaPpu.cc gb.ppu).toNat + ds_step gb * lag_dots gb n < 2 ^ 64)
    (hpins : gb.cpu.next = .read 0xFF44) (c : PlainCond gb v)
    (hroom : gb.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18)
    (howed : Q.lag.apu_owed.toNat + hits gb.tick_phase.toNat ((n + 4) * ticks_per_t gb) 2 < 2 ^ 64)
    (hpend : gb.ie &&& (flushed chunk Q.lag gb).iflag &&& 0x1F = gb.ie &&& gb.iflag &&& 0x1F)
    (hen : DmaPpu.hdma_enabled (flushed chunk Q.lag gb).ppu = false)
    (hrq : DmaPpu.take_hdma_request (real chunk Q.lag gb).ppu = ((real chunk Q.lag gb).ppu, false))
    (c0 : Cart.Cart) (hidle : Idle (base Q.lag gb c0)) (hcR : Caught (real chunk Q.lag gb).ppu) :
    m_cycle (real chunk Q.lag gb) out =
      (real chunk Q.lag (adv gb (Cpu.clock gb.cpu v { pending := gb.ie &&& gb.iflag &&& 0x1F })
          gb.wram gb.hram (gb.counters.cycles + 1)
          (if Cpu.at_fetch gb.cpu then gb.counters.instructions + 1 else gb.counters.instructions)), out) ∧
    LagW Good Q.lag (adv gb (Cpu.clock gb.cpu v { pending := gb.ie &&& gb.iflag &&& 0x1F })
          gb.wram gb.hram (gb.counters.cycles + 1)
          (if Cpu.at_fetch gb.cpu then gb.counters.instructions + 1 else gb.counters.instructions)) (n + 4) := by
  obtain ⟨rr, hp⟩ := real_view_w chunk law h hpend
  have cR := c.transfer rr hp
  have hrd : PpuPort.read (real chunk Q.lag gb).ppu 0xFF44 = ((real chunk Q.lag gb).ppu, v) := by
    rw [real_ppu_w chunk law h gb.cart]
    exact ly_real chunk law io (lagok_lagcart law h gb.cart) v hly hclk (real_ppu_w chunk law h gb.cart ▸ hcR)
  have hread : ∀ g : Gb P A, g.ppu = (real chunk Q.lag gb).ppu → g.dma = (real chunk Q.lag gb).dma →
      cpu_read Hdma.hooks g 0xFF44 = (g, v) := by
    intro g e1 e2
    have hb : g.dma.busy = false := by rw [e2]; simp only [OamDma.busy, cR.dma]; rfl
    have hh : compat_hidden g 0xFF44 = false := by
      unfold compat_hidden
      rw [show (((0xFF44 : UInt16) == 0xFF6B) || ((0xFF44 : UInt16) == 0xFF6C)) = false by decide,
        Bool.false_and, Bool.false_and, Bool.false_and]
    unfold cpu_read
    rw [if_neg (by rw [hb]; exact Bool.false_ne_true), if_neg (by rw [hb]; exact Bool.false_ne_true)]
    unfold read_plain
    rw [if_neg (by rw [hh]; exact Bool.false_ne_true),
      if_pos (show ppu_owned 0xFF44 = true by decide), e1, hrd]
    dsimp only
    rw [← e1]
  have hbody := read_body (real chunk Q.lag gb) out 0xFF44 v (cR.quiet hrq) cR.phase
    cR.phase2 cR.was cR.copy cR.stall cR.halt cR.req (by rw [rr.cpu]; exact hpins) (by decide)
    (fun g e1 _ e3 _ _ _ => hread g e1 e3) cR.plain
  rw [rr.cpu, hp, rr.wram, rr.hram, rr.cycles, rr.instructions] at hbody
  exact plain_core_w chunk law h out _ _ _ c hroom howed hen c0 hidle hbody

/-! ## The VRAM store -/

/-- `AssemblyW.step_generic_w` for an update `U` that may write the PPU: `hR0` moves `U` across the
`n` T-cycles behind, `hhalt` across the halt flag. -/
theorem step_ppu_w (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag}
    {gb gb' : Gb P A} {n : Nat} (h : LagW Good q gb n) (h' : LagW Good q gb' (n + 4))
    (U : Gb P A → Gb P A) (c : Cart.Cart)
    (hcart : gb'.cart = gb.cart) (hphase : gb'.tick_phase = gb.tick_phase)
    (hticks : gb'.counters.ticks = gb.counters.ticks + UInt64.ofNat (4 * ticks_per_t gb))
    (hUs : ∀ (g : Gb P A) (k : Cart.Cart), U (Sc k g) = Sc k (U g))
    (hR0 : U (run_t n (base q gb c)) = run_t n (base q gb' c))
    (hhalt : ∀ (g : Gb P A) (b : Bool), U { g with ppu := DmaPpu.set_halted g.ppu b } =
      { U g with ppu := DmaPpu.set_halted (U g).ppu b })
    (hidle : Idle (U (run_t n (base q gb c))))
    (hen : DmaPpu.hdma_enabled (U (run_t n (base q gb c))).ppu = false) (out out' : Output)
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
  have ppuF : (flushed chunk q gb).ppu = (run_t n (base q gb c)).ppu := by rw [F]; rfl
  have rR : real chunk q gb = Sc (cart_sync q gb).2.cart (tail (run_t n (base q gb c))) := by
    unfold real; rw [F]; rfl
  simp only [m_cycle, hbody, if_true]
  have e1 : U (real chunk q gb) = Sc (cart_sync q gb).2.cart
      { U (run_t n (base q gb c)) with
        ppu := DmaPpu.set_halted (U (run_t n (base q gb c))).ppu (held (run_t n (base q gb c))) } := by
    rw [rR, hUs]
    unfold tail
    rw [hhalt]
  have e2 := law.halt_flag M_T _ (held (run_t n (base q gb c))) hidle hen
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

/-- **quick's direct VRAM store is a reference M-cycle of the real state.** -/
theorem vram_write_step_w (chunk : Bool) {Good Idle : Gb P A → Prop} {Caught : P → Prop} (law : Laws Good Idle)
    (io : IoLaws Good Idle Caught) {Q : Quick} {gb : Gb P A} {n : Nat}
    (h : LagW Good Q.lag gb n) (out : Output) (a : UInt16) (v : UInt8)
    (h1 : 0x8000 ≤ a.toNat) (h2 : a.toNat < 0xA000)
    (hv : gb.counters.ticks < vram_until Q gb)
    (hlt : LytOk gb.ppu)
    (hpins : gb.cpu.next = .write a v) (c : PlainCond gb 0xFF)
    (hroom : gb.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18)
    (howed : Q.lag.apu_owed.toNat + hits gb.tick_phase.toNat ((n + 4) * ticks_per_t gb) 2 < 2 ^ 64)
    (hpend : gb.ie &&& (flushed chunk Q.lag gb).iflag &&& 0x1F = gb.ie &&& gb.iflag &&& 0x1F)
    (hen : DmaPpu.hdma_enabled (flushed chunk Q.lag gb).ppu = false)
    (hrq : DmaPpu.take_hdma_request (real chunk Q.lag gb).ppu = ((real chunk Q.lag gb).ppu, false))
    (c0 : Cart.Cart) (hidle : Idle (base Q.lag gb c0)) (hcR : Caught (real chunk Q.lag gb).ppu) :
    m_cycle (real chunk Q.lag gb) out =
      (real chunk Q.lag (advv gb a v (Cpu.clock gb.cpu 0xFF { pending := gb.ie &&& gb.iflag &&& 0x1F })
          (gb.counters.cycles + 1)
          (if Cpu.at_fetch gb.cpu then gb.counters.instructions + 1 else gb.counters.instructions)), out) ∧
    LagW Good Q.lag (advv gb a v (Cpu.clock gb.cpu 0xFF { pending := gb.ie &&& gb.iflag &&& 0x1F })
          (gb.counters.cycles + 1)
          (if Cpu.at_fetch gb.cpu then gb.counters.instructions + 1 else gb.counters.instructions)) (n + 4) := by
  obtain ⟨rr, hp⟩ := real_view_w chunk law h hpend
  have cR := c.transfer rr hp
  obtain ⟨hrender, hcase⟩ := vram_until_cases (Q := Q) (lagok_lagcart law h gb.cart) hv hlt
  change LibPpu.render gb.ppu = false at hrender
  change (QuickPpu.lcdc gb.ppu &&& 0x80 == 0) = true ∨ (144 ≤ (LibPpu.ly gb.ppu).toNat ∧
    (DmaPpu.cc gb.ppu).toNat + ds_step gb * lag_dots gb n < (LibPpu.ly_time gb.ppu).toNat ∧
    (DmaPpu.cc gb.ppu).toNat + ds_step gb * lag_dots gb n < (LibPpu.wake gb.ppu).toNat) at hcase
  have hstop : ((Cpu.clock gb.cpu 0xFF { pending := gb.ie &&& gb.iflag &&& 0x1F }).phase
      == .stopped) = (gb.cpu.phase == .stopped) := by
    have e2 : (gb.cpu.phase == .stopped) = false := by
      have := c.phase2; cases e : gb.cpu.phase <;> first | rfl | exact absurd e this
    rw [e2]
    have := c.cstop
    cases e : (Cpu.clock gb.cpu 0xFF { pending := gb.ie &&& gb.iflag &&& 0x1F }).phase <;>
      first | rfl | exact absurd e this
  generalize hcpu : Cpu.clock gb.cpu 0xFF { pending := gb.ie &&& gb.iflag &&& 0x1F } = cpu' at hstop ⊢
  generalize hins : (if Cpu.at_fetch gb.cpu then gb.counters.instructions + 1
    else gb.counters.instructions) = ins
  generalize hcy : gb.counters.cycles + 1 = cy
  have ha := lagw_adv law h cpu' gb.wram gb.hram cy ins hroom howed
  have h' : LagW Good Q.lag (advv gb a v cpu' cy ins) (n + 4) :=
    { good := io.good_put (adv gb cpu' gb.wram gb.hram cy ins) _ _ ha.good, sync := ha.sync,
      cart := ha.cart, len := ha.len, owed := ha.owed, tick := ha.tick, apu := ha.apu,
      clock := by show (DmaPpu.cc (PpuPort.set_vram _ _)).toNat ≤ _; rw [law.cc_vram]; exact ha.clock }
  refine ⟨?_, h'⟩
  have hR : (flushed chunk Q.lag gb).ppu = (run_t n (base Q.lag gb c0)).ppu := by
    rw [flushed_lagW chunk law h c0]; rfl
  have keep := io.run_keep Q.lag gb c0 n a h.good (room_of h.clock h.tick h.len h.sync h.cart)
  have hk := io.halted_keep (run_t n (base Q.lag gb c0)).ppu (held (flushed chunk Q.lag gb)) a
  have hF : (real chunk Q.lag gb).ppu = DmaPpu.set_halted (flushed chunk Q.lag gb).ppu
      (held (flushed chunk Q.lag gb)) := rfl
  have hw : PpuPort.write (real chunk Q.lag gb).ppu a v =
      put (real chunk Q.lag gb).ppu (LibPpu.vram_index gb.ppu a) v := by
    rw [hF, hR]
    have hi := hk.2.2.2.2.2.trans keep.2
    rw [← hi]
    refine io.vram_write _ a v (by have c := hcR; rw [hF, hR] at c; exact c) h1 h2 ?_
    rcases hcase with off | ⟨hy, hcl, _⟩
    · exact Or.inl (by rw [hk.1, keep.1]; exact off)
    · cases off : (QuickPpu.lcdc gb.ppu &&& 0x80 == 0)
      rotate_left
      · exact Or.inl (by rw [hk.1, keep.1]; exact off)
      have line := io.run_line Q.lag gb c0 n h.good off (room_of h.clock h.tick h.len h.sync h.cart) hcl
      have hclk : (DmaPpu.cc gb.ppu).toNat + ds_step gb * lag_dots gb n < 2 ^ 64 := by
        have := hlt off; omega
      refine Or.inr ⟨by rw [hk.2.2.1, line.2.1]; exact hy, ?_⟩
      rw [hk.2.1, hk.2.2.2.1, line.1, line.2.2.1, UInt64.lt_iff_toNat_lt, cc_add gb _ hclk]
      exact hcl
  generalize hidx : LibPpu.vram_index gb.ppu a = i at hw
  have hbody : m_cycle_body (real chunk Q.lag gb) out =
      ({ Gc cpu' gb.wram gb.hram cy ins (real chunk Q.lag gb) with
          ppu := put (real chunk Q.lag gb).ppu i v }, out, true) := by
    have hq := cR.quiet hrq
    rw [Steps.body_running _ out hq cR.phase cR.phase2 cR.was cR.copy cR.stall cR.halt cR.req]
    have key : ∀ g : Gb P A, g = { real chunk Q.lag gb with counters :=
          { (real chunk Q.lag gb).counters with cycles := (real chunk Q.lag gb).counters.cycles + 1 } } →
        cpu_access g out = (Steps.plain_done g { count_fetch g with
          ppu := put (real chunk Q.lag gb).ppu i v } 0xFF, out) := by
      intro g e
      have hpl : Steps.PlainCpu g 0xFF := by rw [e]; exact cR.plain
      have hpins' : g.cpu.next = .write a v := by rw [e]; show (real chunk Q.lag gb).cpu.next = _; rw [rr.cpu]; exact hpins
      have hppu : (count_fetch g).ppu = (real chunk Q.lag gb).ppu := by
        rw [e]; unfold count_fetch; split <;> rfl
      have hbusy : (count_fetch g).dma.busy = false := by
        rw [show (count_fetch g).dma = g.dma from (Steps.count_fetch_fields g).2.1]
        simp only [OamDma.busy, hpl.dma]; rfl
      have hcw := PlainBus.cpu_write_vram Hdma.hooks (count_fetch g) a v out hbusy h1 h2
      rw [hppu, hw] at hcw
      have hx : (decide (a ≥ 0xFE00) && decide (a ≤ 0xFEFF)) = false := by
        rw [Bool.eq_false_iff]; intro hc
        rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, ge_iff_le, UInt16.le_iff_toNat_le,
          UInt16.le_iff_toNat_le, show (0xFE00 : UInt16).toNat = 65024 from rfl] at hc
        have := hc.1; omega
      exact Steps.cpu_access_write g out a v hpins' hx _ hcw
        { cpu := rfl, hdma := rfl, dma := rfl, pause := rfl, ie := rfl, iflag := rfl, config := rfl } hpl
    rw [key _ rfl]
    have hpd : (Cpu.clock (real chunk Q.lag gb).cpu 0xFF
        { pending := (real chunk Q.lag gb).ie &&& (real chunk Q.lag gb).iflag &&& 0x1F }) = cpu' := by
      rw [hp, rr.cpu, hcpu]
    have hins' : (if Cpu.at_fetch (real chunk Q.lag gb).cpu then
        (real chunk Q.lag gb).counters.instructions + 1 else (real chunk Q.lag gb).counters.instructions)
        = ins := by rw [rr.cpu, rr.instructions, hins]
    have hcy' : (real chunk Q.lag gb).counters.cycles + 1 = cy := by rw [rr.cycles, hcy]
    rw [show gb.wram = (real chunk Q.lag gb).wram from rr.wram.symm,
      show gb.hram = (real chunk Q.lag gb).hram from rr.hram.symm, ← hins', ← hcy', ← hpd]
    simp only [Steps.plain_done, count_fetch, Gc]
    split <;> rfl
  have hput : run_t n (base Q.lag (advv gb a v cpu' cy ins) c0) =
      { Gc cpu' gb.wram gb.hram cy ins (run_t n (base Q.lag gb c0)) with
        ppu := put (run_t n (base Q.lag gb c0)).ppu i v } := by
    have e : base Q.lag (advv gb a v cpu' cy ins) c0 = Gc cpu' gb.wram gb.hram cy ins
        { base Q.lag gb c0 with ppu := put (base Q.lag gb c0).ppu i v } := by
      rw [← hidx]; rfl
    rw [e, run_t_Gc n cpu' gb.wram gb.hram cy ins
        { base Q.lag gb c0 with ppu := put (base Q.lag gb c0).ppu i v } hstop,
      io.run_put Q.lag gb c0 n i v h.good hrender hcase
        (by have := h.clock; have := h.len; have := h.sync; have := h.cart; have := h.tick; show _ < 2 ^ 60; omega)]
    rfl
  refine step_ppu_w chunk law h h' (fun g => { Gc cpu' gb.wram gb.hram cy ins g with ppu := put g.ppu i v })
    c0 rfl rfl rfl (fun _ _ => rfl) hput.symm ?_ ?_ ?_ out out hbody
  · intro g b
    show ({ Gc cpu' gb.wram gb.hram cy ins g with ppu := put (DmaPpu.set_halted g.ppu b) i v } : Gb P A) = _
    rw [io.halted_put]
  · exact io.idle_put (Gc cpu' gb.wram gb.hram cy ins (run_t n (base Q.lag gb c0))) i v
      (law.idle_gc _ _ _ _ _ _ (law.idle_run_t n _ hidle))
  · show DmaPpu.hdma_enabled (put (run_t n (base Q.lag gb c0)).ppu i v) = false
    rw [io.hdma_put, ← hR]; exact hen

end Ratboy.Quick.CaseIoW
