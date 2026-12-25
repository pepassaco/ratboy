/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.Assembly
import RatboyModel.Quick.Loop
/-! # quick = cycle: IF read, LY read, VRAM write without catching up the PPU

The three quick M-cycles of `quick_cycle` that look at or write state the T-cycles behind also
own. Each is a reference M-cycle of the real state (`Assembly.real`). The PPU facts they need
beyond `Assembly.Laws` are the fields of `IoLaws`. -/

namespace Ratboy.Quick.CaseIo

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Quick.Behind Ratboy.Quick.Frame Ratboy.Quick.Lib
open Ratboy.Quick.Assembly Ratboy.Quick.Loop

variable {P A : Type} [LibPpu P] [QuickApu A]

/-- quick's direct VRAM store (lib.rt `quick_write`): byte `i` of the PPU's VRAM set to `v`. -/
def put (p : P) (i : Nat) (v : UInt8) : P := PpuPort.set_vram p ((PpuPort.vram p).set! i v)

/-- The dots in the `n` T-cycles a console lags behind. -/
def lag_dots (gb : Gb P A) (n : Nat) : Nat := hits gb.tick_phase.toNat (n * ticks_per_t gb) 2

/-- What the three cases need of the PPU beyond `Assembly.Laws`. `Caught p`: the PPU has run
every event due at its clock and its `ev_next` cache is exact (for the concrete PPU:
`Lcd.update p.toCore p.cc = p.toCore` and `Ppu.refresh_ev_next p.toCore = p.toCore`). -/
structure IoLaws (Good Idle : Gb P A → Prop) (Caught : P → Prop) : Prop where
  /-- The T-cycles behind keep LCDC and the VRAM bank mapping. (That the PPU of the real state is
  caught up comes from the reachable machine: `hcs` of `AssembleRun.casesL`.) -/
  run_keep : ∀ (q : Lag) (gb : Gb P A) (cart0 : Cart.Cart) (n : Nat) (a : UInt16), Good gb →
    (DmaPpu.cc gb.ppu).toNat + 2 * (n * ticks_per_t gb) < ROOM →
    QuickPpu.lcdc (run_t n (base q gb cart0)).ppu = QuickPpu.lcdc gb.ppu ∧
    LibPpu.vram_index (run_t n (base q gb cart0)).ppu a = LibPpu.vram_index gb.ppu a
  /-- With the LCD on, dots that end before `ly_time` advance the clock and keep the line. -/
  run_line : ∀ (q : Lag) (gb : Gb P A) (cart0 : Cart.Cart) (n : Nat), Good gb →
    (QuickPpu.lcdc gb.ppu &&& 0x80 == 0) = false →
    (DmaPpu.cc gb.ppu).toNat + 2 * (n * ticks_per_t gb) < ROOM →
    (DmaPpu.cc gb.ppu).toNat + ds_step gb * lag_dots gb n < (LibPpu.ly_time gb.ppu).toNat →
    DmaPpu.cc (run_t n (base q gb cart0)).ppu =
      DmaPpu.cc gb.ppu + (if QuickPpu.ds gb.ppu then 2 else 1) * UInt64.ofNat (lag_dots gb n) ∧
    LibPpu.ly (run_t n (base q gb cart0)).ppu = LibPpu.ly gb.ppu ∧
    LibPpu.ly_time (run_t n (base q gb cart0)).ppu = LibPpu.ly_time gb.ppu ∧
    (∀ cc, LibPpu.ly_value (run_t n (base q gb cart0)).ppu cc = LibPpu.ly_value gb.ppu cc)
  /-- Telling the PPU whether the CPU is held changes none of this. -/
  halted_keep : ∀ (p : P) (b : Bool) (a : UInt16),
    QuickPpu.lcdc (DmaPpu.set_halted p b) = QuickPpu.lcdc p ∧
    DmaPpu.cc (DmaPpu.set_halted p b) = DmaPpu.cc p ∧
    LibPpu.ly (DmaPpu.set_halted p b) = LibPpu.ly p ∧
    LibPpu.ly_time (DmaPpu.set_halted p b) = LibPpu.ly_time p ∧
    (∀ cc, LibPpu.ly_value (DmaPpu.set_halted p b) cc = LibPpu.ly_value p cc) ∧
    LibPpu.vram_index (DmaPpu.set_halted p b) a = LibPpu.vram_index p a
  /-- A CPU read of LY before the line's end changes nothing. -/
  ly_read : ∀ (p : P), Caught p → (QuickPpu.lcdc p &&& 0x80 == 0) = false →
    DmaPpu.cc p < LibPpu.ly_time p →
    PpuPort.read p 0xFF44 = (p, LibPpu.ly_value p (DmaPpu.cc p))
  /-- Nor with the LCD off, where it reads 0. -/
  ly_read_off : ∀ (p : P), Caught p → (QuickPpu.lcdc p &&& 0x80 == 0) = true →
    PpuPort.read p 0xFF44 = (p, 0)
  /-- With the LCD off, or in VBlank before the line's end, a CPU write to VRAM stores the byte. -/
  vram_write : ∀ (p : P) (a : UInt16) (v : UInt8), Caught p → 0x8000 ≤ a.toNat → a.toNat < 0xA000 →
    ((QuickPpu.lcdc p &&& 0x80 == 0) = true ∨
      (144 ≤ (LibPpu.ly p).toNat ∧ DmaPpu.cc p < LibPpu.ly_time p)) →
    PpuPort.write p a v = put p (LibPpu.vram_index p a) v
  /-- With the pixel pipeline off, and the LCD off or the dots ending in VBlank before `ly_time`,
  the T-cycles do not read VRAM: the store commutes with them. -/
  run_put : ∀ (q : Lag) (gb : Gb P A) (cart0 : Cart.Cart) (n i : Nat) (v : UInt8), Good gb →
    LibPpu.render gb.ppu = false →
    ((QuickPpu.lcdc gb.ppu &&& 0x80 == 0) = true ∨
      (144 ≤ (LibPpu.ly gb.ppu).toNat ∧
        (DmaPpu.cc gb.ppu).toNat + ds_step gb * lag_dots gb n < (LibPpu.ly_time gb.ppu).toNat ∧
        (DmaPpu.cc gb.ppu).toNat + ds_step gb * lag_dots gb n < (LibPpu.wake gb.ppu).toNat)) →
    (DmaPpu.cc gb.ppu).toNat + 2 * (n * ticks_per_t gb) < ROOM →
    run_t n { base q gb cart0 with ppu := put (base q gb cart0).ppu i v } =
      { run_t n (base q gb cart0) with ppu := put (run_t n (base q gb cart0)).ppu i v }
  /-- The store and the halt flag are independent; the store keeps HBlank DMA's enable, `Good`
  and `Idle`. -/
  halted_put : ∀ (p : P) (b : Bool) (i : Nat) (v : UInt8),
    put (DmaPpu.set_halted p b) i v = DmaPpu.set_halted (put p i v) b
  hdma_put : ∀ (p : P) (i : Nat) (v : UInt8), DmaPpu.hdma_enabled (put p i v) = DmaPpu.hdma_enabled p
  good_put : ∀ (gb : Gb P A) (i : Nat) (v : UInt8), Good gb → Good { gb with ppu := put gb.ppu i v }
  idle_put : ∀ (gb : Gb P A) (i : Nat) (v : UInt8), Idle gb → Idle { gb with ppu := put gb.ppu i v }

/-! ## Reads that change nothing -/

/-- A read M-cycle whose access changes nothing and returns `d` (`Steps.cpu_access_read` for any
address outside $FE00-$FEFF). -/
theorem read_body (R : Gb P A) (out : Output) (a : UInt16) (d : UInt8) (hq : Steps.Quiet R)
    (hph : R.cpu.phase ≠ .halted) (hph2 : R.cpu.phase ≠ .stopped)
    (hwas : R.hdma.was_halted = false) (hcopy : R.hdma.copying = false) (hstall : R.stall = 0)
    (hhalt : R.halt_cycles = 0) (hreq : R.hdma.request = .None)
    (hpins : R.cpu.next = .read a)
    (ha : (decide (a ≥ 0xFE00) && decide (a ≤ 0xFEFF)) = false)
    (hread : ∀ g : Gb P A, g.ppu = R.ppu → g.iflag = R.iflag → g.dma = R.dma → g.config = R.config →
      g.cgb_mode = R.cgb_mode → g.boot_mapped = R.boot_mapped → cpu_read Hdma.hooks g a = (g, d))
    (hp : Steps.PlainCpu { R with counters := { R.counters with cycles := R.counters.cycles + 1 } } d) :
    m_cycle_body R out =
      (Gc (Cpu.clock R.cpu d { pending := R.ie &&& R.iflag &&& 0x1F }) R.wram R.hram
        (R.counters.cycles + 1)
        (if Cpu.at_fetch R.cpu then R.counters.instructions + 1 else R.counters.instructions) R,
       out, true) := by
  rw [Steps.body_running R out hq hph hph2 hwas hcopy hstall hhalt hreq]
  have key : ∀ gb : Gb P A, gb = { R with counters := { R.counters with cycles := R.counters.cycles + 1 } } →
      cpu_access gb out = (Steps.plain_done gb (count_fetch gb) d, out) := by
    intro gb e
    have hpins' : gb.cpu.next = .read a := by rw [e]; exact hpins
    rw [← e] at hp
    obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := Steps.count_fetch_fields gb
    have hb : Dma.begin (count_fetch gb) = count_fetch gb :=
      Steps.begin_idle _ (by rw [c2]; exact hp.dma) (by rw [c2]; exact hp.before)
        (by rw [Steps.held_count_fetch]; exact hp.held)
    have hr : cpu_read Hdma.hooks (count_fetch gb) a = (count_fetch gb, d) := by
      apply hread
      all_goals (rw [e]; unfold count_fetch; split <;> rfl)
    have hoam : (count_fetch gb).config.model = .Dmg →
        oam_bug (count_fetch gb) (Cpu.Access.read a) = count_fetch gb := by
      intro hm
      apply Steps.oam_bug_plain _ _ _ _ hm
      · rw [c1]; intro hm x hx; exact hp.oam (by rw [← c7]; exact hm) x hx
      · exact ha
    have hcomp := Steps.complete_plain (count_fetch gb) d (by rw [c3]; exact hp.noirq)
      (by rw [c1]; exact hp.check) (by rw [c1, c5, c6]; exact hp.ack) (by rw [c1, c5, c6]; exact hp.stop)
      (by rw [c4]; exact hp.pause)
    have hpre : (count_fetch gb).hdma.prefetched = false := by rw [c3]; exact hp.prefetched
    simp only [cpu_access, Cpu.pins, hpins', hb, hpre, Bool.false_and, Bool.false_eq_true, if_false,
      access, hr]
    split
    · rename_i hm; rw [hoam (by simpa using hm), hcomp, Steps.plain_done, c1, c5, c6]
    · rw [hcomp, Steps.plain_done, c1, c5, c6]
  rw [key _ rfl]
  simp only [Steps.plain_done, count_fetch, Gc]
  split <;> rfl

/-- IF reads back with its top three bits set: only the low five bits matter. -/
theorem e0_low (x : UInt8) : (0xE0 : UInt8) ||| x = 0xE0 ||| (x &&& 0x1F) := by
  apply UInt8.toBitVec_inj.mp
  simp only [UInt8.toBitVec_or, UInt8.toBitVec_and]
  ext i hi
  simp only [BitVec.getElem_or, BitVec.getElem_and]
  match i, hi with
  | 0, _ => cases x.toBitVec[0] <;> decide +revert
  | 1, _ => cases x.toBitVec[1] <;> decide +revert
  | 2, _ => cases x.toBitVec[2] <;> decide +revert
  | 3, _ => cases x.toBitVec[3] <;> decide +revert
  | 4, _ => cases x.toBitVec[4] <;> decide +revert
  | 5, _ => cases x.toBitVec[5] <;> decide +revert
  | 6, _ => cases x.toBitVec[6] <;> decide +revert
  | 7, _ => cases x.toBitVec[7] <;> decide +revert

theorem e0_eq {x y : UInt8} (h : x &&& 0x1F = y &&& 0x1F) : (0xE0 : UInt8) ||| x = 0xE0 ||| y := by
  rw [e0_low x, e0_low y, h]

/-- What a VRAM store needs of `ly_time`: with the LCD on, no wrap two dots past it. -/
def LytOk (p : P) : Prop :=
  (QuickPpu.lcdc p &&& 0x80 == 0) = false → (LibPpu.ly_time p).toNat + 2 < 2 ^ 64

/-- **quick's IF read is a reference M-cycle of the real state** (`if_exact`: IF is exact in its
five interrupt bits, `hif`; the read sets the other three). -/
theorem if_read_step (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag}
    {gb : Gb P A} {n : Nat} {cart0 : Cart.Cart} (h : LagOk Good q gb n cart0) (out : Output)
    (hpins : gb.cpu.next = .read 0xFF0F) (c : PlainCond gb (0xE0 ||| gb.iflag))
    (hroom : gb.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18)
    (howed : q.apu_owed.toNat + hits gb.tick_phase.toNat ((n + 4) * ticks_per_t gb) 2 < 2 ^ 64)
    (hif : (flushed chunk q gb).iflag &&& 0x1F = gb.iflag &&& 0x1F)
    (hen : DmaPpu.hdma_enabled (flushed chunk q gb).ppu = false)
    (hrq : DmaPpu.take_hdma_request (real chunk q gb).ppu = ((real chunk q gb).ppu, false))
    (hidle : Idle (base q gb cart0)) :
    m_cycle (real chunk q gb) out =
      (real chunk q (adv gb (Cpu.clock gb.cpu (0xE0 ||| gb.iflag) { pending := gb.ie &&& gb.iflag &&& 0x1F })
          gb.wram gb.hram (gb.counters.cycles + 1)
          (if Cpu.at_fetch gb.cpu then gb.counters.instructions + 1 else gb.counters.instructions)), out) := by
  have hpend : gb.ie &&& (flushed chunk q gb).iflag &&& 0x1F = gb.ie &&& gb.iflag &&& 0x1F := by
    rw [UInt8.and_assoc, hif, ← UInt8.and_assoc]
  obtain ⟨rr, hp⟩ := real_view chunk law h hpend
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
  exact plain_core chunk law h out _ _ _ c hroom howed hen hidle hbody

theorem lag_len {Good : Gb P A → Prop} {q : Lag} {gb : Gb P A} {n : Nat} {cart0 : Cart.Cart}
    (h : LagOk Good q gb n cart0) : (gb.counters.ticks - q.synced).toNat = n * ticks_per_t gb := by
  have hle : q.synced ≤ gb.counters.ticks := by
    rw [UInt64.le_iff_toNat_le]; have := h.sync; have := h.cart; omega
  rw [UInt64.toNat_sub_of_le _ _ hle]; exact h.len

/-- `cc + step * dots` without overflow. -/
theorem cc_add (gb : Gb P A) (d : Nat)
    (hclk : (DmaPpu.cc gb.ppu).toNat + ds_step gb * d < 2 ^ 64) :
    (DmaPpu.cc gb.ppu + (if QuickPpu.ds gb.ppu then 2 else 1) * UInt64.ofNat d).toNat =
      (DmaPpu.cc gb.ppu).toNat + ds_step gb * d := by
  have hs : (if QuickPpu.ds gb.ppu then (2 : UInt64) else 1).toNat = ds_step gb := by
    unfold ds_step; cases QuickPpu.ds gb.ppu <;> rfl
  have h1 : 1 ≤ ds_step gb := by unfold ds_step; split <;> omega
  have hd : d ≤ ds_step gb * d := Nat.le_mul_of_pos_left _ h1
  have e : (UInt64.ofNat d).toNat = d := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [UInt64.toNat_add, UInt64.toNat_mul, hs, e, Nat.mod_eq_of_lt (a := ds_step gb * d) (by omega),
    Nat.mod_eq_of_lt hclk]

/-- The byte `ly_now` gives is what the reference reads on the real state, and that read leaves the
PPU as it was. -/
theorem ly_real (chunk : Bool) {Good Idle : Gb P A → Prop} {Caught : P → Prop} (law : Laws Good Idle)
    (io : IoLaws Good Idle Caught) {Q : Quick} {gb : Gb P A} {n : Nat} {cart0 : Cart.Cart}
    (h : LagOk Good Q.lag gb n cart0) (v : UInt8) (hly : ly_now Q gb = some v)
    (hclk : (DmaPpu.cc gb.ppu).toNat + ds_step gb * lag_dots gb n < 2 ^ 64)
    (hcR : Caught (real chunk Q.lag gb).ppu) :
    PpuPort.read (real chunk Q.lag gb).ppu 0xFF44 = ((real chunk Q.lag gb).ppu, v) := by
  have hppu : (real chunk Q.lag gb).ppu = DmaPpu.set_halted (run_t n (base Q.lag gb cart0)).ppu
      (held (run_t n (base Q.lag gb cart0))) := by
    unfold real tail; rw [flushed_base chunk law h]
  rw [hppu] at hcR ⊢
  have keep := io.run_keep Q.lag gb cart0 n 0 h.good (room_of h.clock h.tick h.len h.sync h.cart)
  have hk := io.halted_keep (run_t n (base Q.lag gb cart0)).ppu (held (run_t n (base Q.lag gb cart0))) 0
  have hcaught := hcR
  have hlcdc := hk.1.trans keep.1
  unfold ly_now at hly
  cases off : (QuickPpu.lcdc gb.ppu &&& 0x80 == 0)
  · rw [if_neg (by rw [off]; exact Bool.false_ne_true)] at hly
    dsimp only at hly
    have hcc : ppu_cc_now Q gb =
        DmaPpu.cc gb.ppu + (if QuickPpu.ds gb.ppu then 2 else 1) * UInt64.ofNat (lag_dots gb n) := by
      unfold ppu_cc_now lag_dots
      dsimp only
      rw [lag_len h]
    by_cases hge : ppu_cc_now Q gb ≥ LibPpu.ly_time gb.ppu
    · rw [if_pos hge] at hly; cases hly
    rw [if_neg hge] at hly
    injection hly with hly
    have hlt : (DmaPpu.cc gb.ppu).toNat + ds_step gb * lag_dots gb n < (LibPpu.ly_time gb.ppu).toNat := by
      rw [ge_iff_le, UInt64.le_iff_toNat_le, hcc, cc_add gb _ hclk] at hge
      exact Nat.lt_of_not_le hge
    have line := io.run_line Q.lag gb cart0 n h.good off (room_of h.clock h.tick h.len h.sync h.cart) hlt
    have ecc : DmaPpu.cc (DmaPpu.set_halted (run_t n (base Q.lag gb cart0)).ppu
        (held (run_t n (base Q.lag gb cart0)))) = ppu_cc_now Q gb := by
      rw [hk.2.1, line.1, hcc]
    have elt := hk.2.2.2.1.trans line.2.2.1
    have ev : ∀ cc, LibPpu.ly_value (DmaPpu.set_halted (run_t n (base Q.lag gb cart0)).ppu
        (held (run_t n (base Q.lag gb cart0)))) cc = LibPpu.ly_value gb.ppu cc :=
      fun cc => (hk.2.2.2.2.1 cc).trans (line.2.2.2 cc)
    have hcl : DmaPpu.cc (DmaPpu.set_halted (run_t n (base Q.lag gb cart0)).ppu
        (held (run_t n (base Q.lag gb cart0)))) < LibPpu.ly_time (DmaPpu.set_halted
          (run_t n (base Q.lag gb cart0)).ppu (held (run_t n (base Q.lag gb cart0)))) := by
      rw [ecc, elt, UInt64.lt_iff_toNat_lt, hcc, cc_add gb _ hclk]; exact hlt
    rw [io.ly_read _ hcaught (by rw [hlcdc]; exact off) hcl, ev, ecc, hly]
  · rw [if_pos off] at hly
    injection hly with hly
    subst hly
    exact io.ly_read_off _ hcaught (by rw [hlcdc]; exact off)

/-- **quick's LY read is a reference M-cycle of the real state.** -/
theorem ly_read_step (chunk : Bool) {Good Idle : Gb P A → Prop} {Caught : P → Prop} (law : Laws Good Idle)
    (io : IoLaws Good Idle Caught) {Q : Quick} {gb : Gb P A} {n : Nat} {cart0 : Cart.Cart}
    (h : LagOk Good Q.lag gb n cart0) (out : Output) (v : UInt8) (hly : ly_now Q gb = some v)
    (hclk : (DmaPpu.cc gb.ppu).toNat + ds_step gb * lag_dots gb n < 2 ^ 64)
    (hpins : gb.cpu.next = .read 0xFF44) (c : PlainCond gb v)
    (hroom : gb.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18)
    (howed : Q.lag.apu_owed.toNat + hits gb.tick_phase.toNat ((n + 4) * ticks_per_t gb) 2 < 2 ^ 64)
    (hpend : gb.ie &&& (flushed chunk Q.lag gb).iflag &&& 0x1F = gb.ie &&& gb.iflag &&& 0x1F)
    (hen : DmaPpu.hdma_enabled (flushed chunk Q.lag gb).ppu = false)
    (hrq : DmaPpu.take_hdma_request (real chunk Q.lag gb).ppu = ((real chunk Q.lag gb).ppu, false))
    (hidle : Idle (base Q.lag gb cart0)) (hcR : Caught (real chunk Q.lag gb).ppu) :
    m_cycle (real chunk Q.lag gb) out =
      (real chunk Q.lag (adv gb (Cpu.clock gb.cpu v { pending := gb.ie &&& gb.iflag &&& 0x1F })
          gb.wram gb.hram (gb.counters.cycles + 1)
          (if Cpu.at_fetch gb.cpu then gb.counters.instructions + 1 else gb.counters.instructions)), out) := by
  obtain ⟨rr, hp⟩ := real_view chunk law h hpend
  have cR := c.transfer rr hp
  have hrd := ly_real chunk law io h v hly hclk hcR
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
  exact plain_core chunk law h out _ _ _ c hroom howed hen hidle hbody

/-! ## The VRAM store -/

/-- `ticks < dot_tick now p k`: fewer than `k` dots in `(now, ticks]`. -/
theorem hits_lt_of_dot_tick (now ticks k : UInt64) (p : Nat) (hle : now.toNat ≤ ticks.toNat)
    (hk : 1 ≤ k.toNat) (h : ticks < dot_tick now p k) : hits p (ticks - now).toNat 2 < k.toNat := by
  have hlen : (ticks - now).toNat = ticks.toNat - now.toNat :=
    UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; exact hle)
  have hfirst : (if (p % 2 == 0) = true then (2 : UInt64) else 1).toNat = 2 - p % 2 := by
    by_cases e : p % 2 = 0
    · rw [if_pos (by rw [e]; rfl), e]; rfl
    · rw [if_neg (by rw [beq_iff_eq]; exact e)]
      have : p % 2 = 1 := by omega
      rw [this]; rfl
  have hk1 : (k - 1).toNat = k.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; exact hk)]; rfl
  have hb : ticks.toNat - now.toNat < (2 - p % 2) + 2 * (k.toNat - 1) := by
    rw [UInt64.lt_iff_toNat_lt] at h
    unfold dot_tick at h
    dsimp only at h
    rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, hfirst, hk1,
      show (2 : UInt64).toNat = 2 from rfl] at h
    have := ticks.toNat_lt
    have := now.toNat_lt
    omega
  rw [hlen]
  unfold hits
  dsimp only
  split <;> omega

/-- `vram_until` allows the store only with the pixel pipeline off, and the LCD off or in VBlank
with every dot behind ending before `ly_time` and before the renderer wakes. -/
theorem vram_until_cases {Good : Gb P A → Prop} {Q : Quick} {gb : Gb P A} {n : Nat} {cart0 : Cart.Cart}
    (h : LagOk Good Q.lag gb n cart0) (hv : gb.counters.ticks < vram_until Q gb)
    (hlt : LytOk gb.ppu) :
    LibPpu.render gb.ppu = false ∧ ((QuickPpu.lcdc gb.ppu &&& 0x80 == 0) = true ∨
      (144 ≤ (LibPpu.ly gb.ppu).toNat ∧
        (DmaPpu.cc gb.ppu).toNat + ds_step gb * lag_dots gb n < (LibPpu.ly_time gb.ppu).toNat ∧
        (DmaPpu.cc gb.ppu).toNat + ds_step gb * lag_dots gb n < (LibPpu.wake gb.ppu).toNat)) := by
  have no0 : ¬ gb.counters.ticks < 0 := by
    rw [UInt64.lt_iff_toNat_lt]; exact Nat.not_lt_zero _
  unfold vram_until at hv
  dsimp only at hv
  by_cases hr : LibPpu.render gb.ppu = true
  · rw [if_pos hr] at hv; exact absurd hv no0
  rw [if_neg hr] at hv
  refine ⟨Bool.eq_false_iff.mpr hr, ?_⟩
  cases off : (QuickPpu.lcdc gb.ppu &&& 0x80 == 0)
  rotate_left
  · exact Or.inl rfl
  have hlt := hlt off
  rw [if_neg (by rw [off]; exact Bool.false_ne_true)] at hv
  have hH : (if LibPpu.ly_time gb.ppu ≤ LibPpu.wake gb.ppu then LibPpu.ly_time gb.ppu
      else LibPpu.wake gb.ppu).toNat ≤ (LibPpu.ly_time gb.ppu).toNat ∧
      (if LibPpu.ly_time gb.ppu ≤ LibPpu.wake gb.ppu then LibPpu.ly_time gb.ppu
      else LibPpu.wake gb.ppu).toNat ≤ (LibPpu.wake gb.ppu).toNat := by
    split
    · rename_i x; exact ⟨Nat.le_refl _, UInt64.le_iff_toNat_le.mp x⟩
    · rename_i x
      have := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp x)
      exact ⟨Nat.le_of_lt this, Nat.le_refl _⟩
  generalize (if LibPpu.ly_time gb.ppu ≤ LibPpu.wake gb.ppu then LibPpu.ly_time gb.ppu
      else LibPpu.wake gb.ppu) = H at hv hH
  suffices key : (DmaPpu.cc gb.ppu).toNat + ds_step gb * lag_dots gb n < H.toNat by
    refine Or.inr ⟨?_, by omega, by omega⟩
    apply Nat.le_of_not_lt
    intro x
    have hy : ¬ (LibPpu.ly gb.ppu).toUInt64 < Loop.VRES := by
      intro y
      rw [if_pos (by rw [Bool.or_eq_true, decide_eq_true_eq]; exact Or.inl y)] at hv
      exact absurd hv no0
    exact hy (by rw [UInt64.lt_iff_toNat_lt, UInt8.toNat_toUInt64]; exact x)
  by_cases hc : (decide ((LibPpu.ly gb.ppu).toUInt64 < Loop.VRES) ||
      decide (H ≤ DmaPpu.cc gb.ppu)) = true
  · rw [if_pos hc] at hv; exact absurd hv no0
  rw [if_neg hc] at hv
  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
  have hcc : (DmaPpu.cc gb.ppu).toNat < H.toNat := by
    apply Nat.lt_of_not_le
    intro x
    exact hc (Or.inr (by rw [UInt64.le_iff_toNat_le]; exact x))
  have hlt : H.toNat + 2 < 2 ^ 64 := by omega
  have hs : (if QuickPpu.ds gb.ppu then (2 : UInt64) else 1).toNat = ds_step gb := by
    unfold ds_step; cases QuickPpu.ds gb.ppu <;> rfl
  have h12 : ds_step gb = 1 ∨ ds_step gb = 2 := by
    unfold ds_step; split
    · exact Or.inr rfl
    · exact Or.inl rfl
  generalize hst : (if QuickPpu.ds gb.ppu then (2 : UInt64) else 1) = step at hv hs
  have hd : (H - DmaPpu.cc gb.ppu).toNat =
      H.toNat - (DmaPpu.cc gb.ppu).toNat :=
    UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega)
  have hk : ((H - DmaPpu.cc gb.ppu + step - 1) / step).toNat =
      (H.toNat - (DmaPpu.cc gb.ppu).toNat + ds_step gb - 1) / ds_step gb := by
    have hadd : (H - DmaPpu.cc gb.ppu + step).toNat =
        H.toNat - (DmaPpu.cc gb.ppu).toNat + ds_step gb := by
      rw [UInt64.toNat_add, hd, hs, Nat.mod_eq_of_lt (by omega)]
    rw [UInt64.toNat_div, UInt64.toNat_sub_of_le _ _ (by
      rw [UInt64.le_iff_toNat_le, hadd, show (1 : UInt64).toNat = 1 from rfl]; omega), hadd, hs]
    rfl
  have hk1 : 1 ≤ ((H - DmaPpu.cc gb.ppu + step - 1) / step).toNat := by
    rw [hk]; rcases h12 with e | e <;> rw [e] <;> omega
  have hdots := hits_lt_of_dot_tick Q.lag.synced gb.counters.ticks _ gb.tick_phase.toNat
    (by have := h.sync; have := h.cart; omega) hk1 hv
  rw [lag_len h, hk] at hdots
  unfold lag_dots
  rcases h12 with e | e <;> rw [e] at hdots ⊢ <;> omega

/-- The lagging console after quick's direct VRAM store. -/
def advv (gb : Gb P A) (a : UInt16) (v : UInt8) (c : Cpu.Cpu) (cy ins : UInt64) : Gb P A :=
  { adv gb c gb.wram gb.hram cy ins with ppu := put gb.ppu (LibPpu.vram_index gb.ppu a) v }

/-- **quick's direct VRAM store is a reference M-cycle of the real state.** -/
theorem vram_write_step (chunk : Bool) {Good Idle : Gb P A → Prop} {Caught : P → Prop} (law : Laws Good Idle)
    (io : IoLaws Good Idle Caught) {Q : Quick} {gb : Gb P A} {n : Nat} {cart0 : Cart.Cart}
    (h : LagOk Good Q.lag gb n cart0) (out : Output) (a : UInt16) (v : UInt8)
    (h1 : 0x8000 ≤ a.toNat) (h2 : a.toNat < 0xA000)
    (hv : gb.counters.ticks < vram_until Q gb)
    (hlt : LytOk gb.ppu)
    (hpins : gb.cpu.next = .write a v) (c : PlainCond gb 0xFF)
    (hroom : gb.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18)
    (howed : Q.lag.apu_owed.toNat + hits gb.tick_phase.toNat ((n + 4) * ticks_per_t gb) 2 < 2 ^ 64)
    (hpend : gb.ie &&& (flushed chunk Q.lag gb).iflag &&& 0x1F = gb.ie &&& gb.iflag &&& 0x1F)
    (hen : DmaPpu.hdma_enabled (flushed chunk Q.lag gb).ppu = false)
    (hrq : DmaPpu.take_hdma_request (real chunk Q.lag gb).ppu = ((real chunk Q.lag gb).ppu, false))
    (hidle : Idle (base Q.lag gb cart0)) (hcR : Caught (real chunk Q.lag gb).ppu) :
    m_cycle (real chunk Q.lag gb) out =
      (real chunk Q.lag (advv gb a v (Cpu.clock gb.cpu 0xFF { pending := gb.ie &&& gb.iflag &&& 0x1F })
          (gb.counters.cycles + 1)
          (if Cpu.at_fetch gb.cpu then gb.counters.instructions + 1 else gb.counters.instructions)), out) := by
  obtain ⟨rr, hp⟩ := real_view chunk law h hpend
  have cR := c.transfer rr hp
  obtain ⟨hrender, hcase⟩ := vram_until_cases h hv hlt
  -- the console after the quick M-cycle, and the invariant for it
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
  have ha := lagok_adv law h cpu' gb.wram gb.hram cy ins hroom howed
  have h' : LagOk Good Q.lag (advv gb a v cpu' cy ins) (n + 4) cart0 :=
    ⟨io.good_put (adv gb cpu' gb.wram gb.hram cy ins) _ _ ha.good, ha.sync, ha.cart, ha.len,
      ha.crystal, ha.owed, by show (DmaPpu.cc (PpuPort.set_vram _ _)).toNat ≤ _; rw [law.cc_vram]; exact ha.clock,
      ha.tick, ha.apu⟩
  -- the reference write on the real state
  have hR := flushed_base chunk law h
  have hR' := flushed_base chunk law h'
  have keep := io.run_keep Q.lag gb cart0 n a h.good (room_of h.clock h.tick h.len h.sync h.cart)
  have hk := io.halted_keep (run_t n (base Q.lag gb cart0)).ppu (held (run_t n (base Q.lag gb cart0))) a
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
      have line := io.run_line Q.lag gb cart0 n h.good off (room_of h.clock h.tick h.len h.sync h.cart) hcl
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
  -- the T-cycles
  have hput : run_t n (base Q.lag (advv gb a v cpu' cy ins) cart0) =
      { Gc cpu' gb.wram gb.hram cy ins (run_t n (base Q.lag gb cart0)) with
        ppu := put (run_t n (base Q.lag gb cart0)).ppu i v } := by
    have e : base Q.lag (advv gb a v cpu' cy ins) cart0 = Gc cpu' gb.wram gb.hram cy ins
        { base Q.lag gb cart0 with ppu := put (base Q.lag gb cart0).ppu i v } := by
      rw [← hidx]; rfl
    rw [e, run_t_Gc n cpu' gb.wram gb.hram cy ins
        { base Q.lag gb cart0 with ppu := put (base Q.lag gb cart0).ppu i v } hstop,
      io.run_put Q.lag gb cart0 n i v h.good hrender hcase
        (by have := h.clock; have := h.len; have := h.sync; have := h.cart; have := h.tick; show _ < 2 ^ 60; omega)]
    rfl
  simp only [m_cycle, hbody, if_true]
  have e1 : ({ Gc cpu' gb.wram gb.hram cy ins (real chunk Q.lag gb) with
        ppu := put (real chunk Q.lag gb).ppu i v } : Gb P A) =
      { ({ Gc cpu' gb.wram gb.hram cy ins (flushed chunk Q.lag gb) with
            ppu := put (flushed chunk Q.lag gb).ppu i v } : Gb P A) with
        ppu := DmaPpu.set_halted (put (flushed chunk Q.lag gb).ppu i v)
          (held (flushed chunk Q.lag gb)) } := by
    rw [hF, io.halted_put]; rfl
  have hd : Idle ({ Gc cpu' gb.wram gb.hram cy ins (flushed chunk Q.lag gb) with
      ppu := put (flushed chunk Q.lag gb).ppu i v } : Gb P A) := by
    rw [hR]
    exact io.idle_put (Gc cpu' gb.wram gb.hram cy ins (run_t n (base Q.lag gb cart0))) i v
      (law.idle_gc _ _ _ _ _ _ (law.idle_run_t n _ hidle))
  have hen' : DmaPpu.hdma_enabled (put (flushed chunk Q.lag gb).ppu i v) = false := by
    rw [io.hdma_put]; exact hen
  rw [e1, law.halt_flag M_T _ (held (flushed chunk Q.lag gb)) hd hen']
  have e3 : run_t M_T ({ Gc cpu' gb.wram gb.hram cy ins (flushed chunk Q.lag gb) with
      ppu := put (flushed chunk Q.lag gb).ppu i v } : Gb P A) =
      flushed chunk Q.lag (advv gb a v cpu' cy ins) := by
    rw [hR', Equiv.run_t_add, hput, hR]
    rfl
  rw [e3]
  simp only [m_cycle_tail, real, tail, law.halted_twice]
  rfl

end Ratboy.Quick.CaseIo
