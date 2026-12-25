/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Gb.Dma
import RatboyModel.Mem
/-! OAM DMA copies the 160 bytes of the source page to OAM, one per M-cycle. -/

namespace Ratboy.Gb.Dma

open Ratboy.Gb

variable {P A : Type} [DmaPpu P]

/-- What the proofs assume of the PPU: `dma_write` writes OAM, the DMA flag touches neither memory,
and writing OAM leaves VRAM and the bank alone. -/
structure PpuLaws (P : Type) [DmaPpu P] : Prop where
  oam_write : ∀ (p : P) i v, i < 160 →
    PpuPort.oam (DmaPpu.dma_write p i v) = (PpuPort.oam p).set! i.toNat v
  vram_write : ∀ (p : P) i v, PpuPort.vram (DmaPpu.dma_write p i v) = PpuPort.vram p
  bank_write : ∀ (p : P) i v, DmaPpu.vram_bank (DmaPpu.dma_write p i v) = DmaPpu.vram_bank p
  oam_flag : ∀ (p : P) b, PpuPort.oam (DmaPpu.set_oam_dma p b) = PpuPort.oam p
  vram_flag : ∀ (p : P) b, PpuPort.vram (DmaPpu.set_oam_dma p b) = PpuPort.vram p
  bank_flag : ∀ (p : P) b, DmaPpu.vram_bank (DmaPpu.set_oam_dma p b) = DmaPpu.vram_bank p

/-- As `beq_self_eq_true`, by the decidable equality (that lemma finds its instance through `Ord`,
which brings in `Classical.choice`). -/
theorem beq8 (a : UInt8) : (a == a) = true := decide_eq_true rfl

/-- `n` M-cycles of `begin`. -/
def cycles : Nat → Gb P A → Gb P A
  | 0, gb => gb
  | n + 1, gb => «begin» (cycles n gb)

/-- OAM with the first `k` bytes replaced by `f`. -/
def filled (o : ByteArray) (f : UInt8 → UInt8) : Nat → ByteArray
  | 0 => o
  | k + 1 => (filled o f k).set! k (f k.toUInt8)

theorem size_filled (o : ByteArray) (f) (k) : (filled o f k).size = o.size := by
  induction k with
  | zero => rfl
  | succ k ih => simp [filled, Mem.size_set!, ih]

theorem get!_filled (o : ByteArray) (f : UInt8 → UInt8) (k i : Nat) (hk : k ≤ o.size) :
    (filled o f k).get! i = if i < k then f i.toUInt8 else o.get! i := by
  induction k with
  | zero => simp [filled]
  | succ k ih =>
    simp only [filled]
    by_cases h : k = i
    · subst h
      rw [Mem.get!_set!_eq _ _ _ (by rw [size_filled]; omega), if_pos (by omega)]
    · rw [Mem.get!_set!_ne _ _ _ _ h, ih (by omega)]
      by_cases h2 : i < k
      · rw [if_pos h2, if_pos (by omega)]
      · rw [if_neg h2, if_neg (by omega)]

/-- Everything `source_byte` reads is as in `g0`. -/
structure SameSource (g0 gb : Gb P A) : Prop where
  cart : gb.cart = g0.cart
  wram : gb.wram = g0.wram
  svbk : gb.svbk = g0.svbk
  cgb_mode : gb.cgb_mode = g0.cgb_mode
  reg : gb.dma.reg = g0.dma.reg
  vram : PpuPort.vram gb.ppu = PpuPort.vram g0.ppu
  bank : DmaPpu.vram_bank gb.ppu = DmaPpu.vram_bank g0.ppu

theorem source_byte_same {g0 gb : Gb P A} (h : SameSource g0 gb) (hsrc : gb.dma.src = g0.dma.src)
    (i : UInt8) : source_byte gb i = source_byte g0 i := by
  simp only [source_byte, hsrc, h.reg, h.cart, h.vram, h.bank, h.wram, wram_index, h.cgb_mode, h.svbk]

/-- The state after `n` cycles of a transfer requested while idle, while it is running. -/
structure Running (g0 gb : Gb P A) (k : Nat) : Prop where
  same : SameSource g0 gb
  src : gb.dma.src = g0.dma.src
  running : gb.dma.running = true
  start : gb.dma.start_pos = 0
  pos : gb.dma.pos = (k + 255).toUInt8
  oam : PpuPort.oam gb.ppu = filled (PpuPort.oam g0.ppu) (source_byte g0) k
  notheld : held gb = false
  notskip : gb.dma.halted_before = false

theorem begin_eq_step {gb : Gb P A} (h : held gb = false) (hb : gb.dma.halted_before = false)
    (hr : gb.dma.running = true) : «begin» gb = step gb := by
  have e : ({ reg := gb.dma.reg, pos := gb.dma.pos, start_pos := gb.dma.start_pos, running := true,
              src := gb.dma.src } : OamDma) = gb.dma := by
    rw [← hr, ← hb]
  unfold «begin»
  simp only [h, hb, hr, Bool.not_true, Bool.or_false, Bool.false_eq_true, if_false]
  exact congrArg (fun d => step { gb with dma := d }) e

theorem pos_add (k : Nat) : (k + 255).toUInt8 + 1 = (k + 1 + 255).toUInt8 := by
  apply UInt8.toNat_inj.mp
  simp [Nat.toUInt8, UInt8.toNat_add]

theorem pos_val (k : Nat) (h : k < 256) : (k + 1 + 255).toUInt8 = k.toUInt8 := by
  apply UInt8.toNat_inj.mp
  simp [Nat.toUInt8]
  omega

theorem pos_lt (k : Nat) (h : k < 160) : k.toUInt8 < OAM_SIZE := by
  rw [UInt8.lt_iff_toNat_lt]
  simp [Nat.toUInt8, OAM_SIZE]
  omega

theorem pos_ne_zero (k : Nat) (h : 0 < k) (h' : k < 256) : k.toUInt8 ≠ 0 := by
  intro e
  have := congrArg UInt8.toNat e
  simp [Nat.toUInt8] at this
  omega

/-- The step that copies byte `k` leaves `k + 1` bytes copied. -/
theorem running_step (laws : PpuLaws P) {g0 gb : Gb P A} {k : Nat} (hk : k < 160)
    (h : Running g0 gb k) :
    Running g0 (step gb) (k + 1) := by
  have hpos : gb.dma.pos + 1 = k.toUInt8 := by
    rw [h.pos, pos_add, pos_val k (by omega)]
  have adv : ∃ p : P, advance gb = { gb with dma := { gb.dma with pos := k.toUInt8 }, ppu := p } ∧
      PpuPort.oam p = PpuPort.oam gb.ppu ∧ PpuPort.vram p = PpuPort.vram gb.ppu ∧
      DmaPpu.vram_bank p = DmaPpu.vram_bank gb.ppu := by
    by_cases hz : k = 0
    · subst hz
      refine ⟨DmaPpu.set_oam_dma gb.ppu true, ?_, laws.oam_flag _ _, laws.vram_flag _ _,
        laws.bank_flag _ _⟩
      have z : (Nat.toUInt8 0) = 0 := rfl
      simp only [advance, hpos, h.start, z, beq8, if_true]
    · refine ⟨gb.ppu, ?_, rfl, rfl, rfl⟩
      have nz : (k.toUInt8 == 0) = false := beq_false_of_ne (pos_ne_zero k (by omega) (by omega))
      simp only [advance, hpos, h.start, nz, Bool.false_eq_true, if_false]
  obtain ⟨p, ea, hoam, hvram, hbank⟩ := adv
  have lt := pos_lt k hk
  let g1 : Gb P A := { gb with dma := { gb.dma with pos := k.toUInt8 }, ppu := p }
  have same1 : SameSource g0 g1 :=
    { cart := h.same.cart, wram := h.same.wram, svbk := h.same.svbk, cgb_mode := h.same.cgb_mode,
      reg := h.same.reg, vram := hvram.trans h.same.vram, bank := hbank.trans h.same.bank }
  have sb : source_byte g1 k.toUInt8 = source_byte g0 k.toUInt8 := source_byte_same same1 h.src _
  have es : step gb =
      { g1 with ppu := DmaPpu.dma_write p k.toUInt8 (source_byte g0 k.toUInt8) } := by
    unfold step
    rw [ea]
    simp only [lt, if_true]
    rw [sb]
  rw [es]
  have lt' : k.toUInt8 < 160 := lt
  refine
    { same := { cart := h.same.cart, wram := h.same.wram, svbk := h.same.svbk,
                cgb_mode := h.same.cgb_mode, reg := h.same.reg,
                vram := (laws.vram_write _ _ _).trans (hvram.trans h.same.vram),
                bank := (laws.bank_write _ _ _).trans (hbank.trans h.same.bank) }
      src := h.src, running := h.running, start := h.start
      pos := (pos_val k (by omega)).symm
      oam := ?_
      notheld := h.notheld, notskip := h.notskip }
  show PpuPort.oam (DmaPpu.dma_write p k.toUInt8 _) = _
  rw [laws.oam_write _ _ _ lt', hoam, h.oam]
  have : k.toUInt8.toNat = k := by simp [Nat.toUInt8]; omega
  rw [this]
  rfl

/-- A state in which `$FF46` was written while the DMA was idle. -/
structure Requested (gb : Gb P A) : Prop where
  running : gb.dma.running = true
  start : gb.dma.start_pos = 0
  pos : gb.dma.pos = 0xFE
  notheld : held gb = false
  notskip : gb.dma.halted_before = false

/-- `write` on an idle DMA gives such a state. -/
theorem requested_write (gb : Gb P A) (v : UInt8) (h : gb.dma.pos = 0xFE) (hh : held gb = false)
    (hs : gb.dma.halted_before = false) : Requested (write gb v) := by
  refine { running := rfl, start := ?_, pos := h, notheld := hh, notskip := hs }
  simp [write, h]

/-- The first M-cycle copies nothing: the transfer starts two steps after the write. -/
theorem first_cycle {g0 : Gb P A} (h : Requested g0) : Running g0 (cycles 1 g0) 0 := by
  have e : cycles 1 g0 = { g0 with dma := { g0.dma with pos := 0xFF } } := by
    show «begin» g0 = _
    rw [begin_eq_step h.notheld h.notskip h.running]
    have a : advance g0 = { g0 with dma := { g0.dma with pos := 0xFF } } := by
      have p1 : g0.dma.pos + 1 = 0xFF := by rw [h.pos]; rfl
      have n : ((0xFF : UInt8) == 0) = false := by decide
      simp only [advance, p1, h.start, n, Bool.false_eq_true, if_false]
    unfold step
    rw [a]
    have n1 : ¬ ((0xFF : UInt8) < OAM_SIZE) := by decide
    have n2 : ((0xFF : UInt8) == OAM_SIZE) = false := by decide
    simp only [n1, n2, Bool.false_eq_true, if_false]
  rw [e]
  exact
    { same := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, src := rfl, running := h.running, start := h.start
      pos := rfl, oam := rfl, notheld := h.notheld, notskip := h.notskip }

/-- After `k + 1` M-cycles, the first `k` bytes are in OAM: one byte in each M-cycle. -/
theorem running_after (laws : PpuLaws P) {g0 : Gb P A} (h : Requested g0) (k : Nat) (hk : k ≤ 160) :
    Running g0 (cycles (k + 1) g0) k := by
  induction k with
  | zero => exact first_cycle h
  | succ k ih =>
    have r := ih (by omega)
    have e : cycles (k + 1 + 1) g0 = step (cycles (k + 1) g0) := by
      show «begin» (cycles (k + 1) g0) = _
      exact begin_eq_step r.notheld r.notskip r.running
    rw [e]
    exact running_step laws (by omega) r

theorem cycles_succ (n : Nat) (g : Gb P A) : cycles (n + 1) g = «begin» (cycles n g) := rfl

/-- The M-cycle after the last byte ends the transfer. `n` is 160; it is a variable so that the
elaborator does not unfold `cycles`. -/
theorem ends_after (laws : PpuLaws P) {g0 : Gb P A} (h : Requested g0) (n : Nat) (hn : n = 160) :
    let g := cycles (n + 2) g0
    g.dma.running = false ∧ g.dma.pos = 0xFE ∧ g.dma.src = .Off ∧
      PpuPort.oam g.ppu = filled (PpuPort.oam g0.ppu) (source_byte g0) n := by
  intro g
  have r := running_after laws h n (by omega)
  have e : g = step (cycles (n + 1) g0) := by
    show cycles ((n + 1) + 1) g0 = _
    rw [cycles_succ]
    exact begin_eq_step r.notheld r.notskip r.running
  have p1 : (cycles (n + 1) g0).dma.pos + 1 = OAM_SIZE := by
    rw [r.pos, pos_add, pos_val n (by omega), hn]; decide
  have n0 : (OAM_SIZE == 0) = false := by decide
  have a : advance (cycles (n + 1) g0) =
      { cycles (n + 1) g0 with dma := { (cycles (n + 1) g0).dma with pos := OAM_SIZE } } := by
    simp only [advance, p1, r.start, n0, Bool.false_eq_true, if_false]
  have nlt : ¬ (OAM_SIZE < OAM_SIZE) := by decide
  have s : g = finish_dma
      { cycles (n + 1) g0 with dma := { (cycles (n + 1) g0).dma with pos := OAM_SIZE } } := by
    rw [e]; unfold step; rw [a]; simp only [nlt, if_false, beq8, if_true]
  rw [s]
  simp only [finish_dma, r.start, beq8, if_true]
  refine ⟨trivial, trivial, trivial, ?_⟩
  rw [laws.oam_flag]
  exact r.oam

/-- **OAM DMA copies exactly 160 bytes of the source page to OAM.** Written while idle and not
restarted or halted: M-cycle `k + 1` leaves the first `k` bytes in OAM (`running_after`, one byte
in each M-cycle), and after 162 M-cycles the DMA is idle again and OAM is the 160 source bytes. -/
theorem oam_dma_copies (laws : PpuLaws P) {g0 : Gb P A} (h : Requested g0) :
    let g := cycles (160 + 2) g0
    g.dma.running = false ∧ g.dma.pos = 0xFE ∧ g.dma.src = .Off ∧
      PpuPort.oam g.ppu = filled (PpuPort.oam g0.ppu) (source_byte g0) 160 :=
  ends_after laws h 160 rfl

/-- The bytes, cell by cell. -/
theorem oam_dma_bytes (laws : PpuLaws P) {g0 : Gb P A} (h : Requested g0)
    (hsize : (PpuPort.oam g0.ppu).size = 160) (i : Nat) (hi : i < 160) :
    (PpuPort.oam (cycles (160 + 2) g0).ppu).get! i = source_byte g0 i.toUInt8 := by
  rw [(oam_dma_copies laws h).2.2.2, get!_filled _ _ _ _ (by omega), if_pos hi]

end Ratboy.Gb.Dma
