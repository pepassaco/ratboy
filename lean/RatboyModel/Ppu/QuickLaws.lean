/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.HaltPpu
import RatboyModel.Ppu.Fifo
/-! PPU laws for the quick engine (the halt flag law is in `HaltPpu.lean` / `HaltGb.lean`):
reading LY before the next line, a VRAM write with the LCD off or in VBlank, the pipeline's OAM
read during OAM DMA, and quietness before the next event. -/

namespace Ratboy.Ppu

/-! ## LY before `ly_time` -/

theorem get_ly_reg_before (p : Core) (cc : UInt64) (on : (p.lcdc &&& 0x80 == 0) = false)
    (h : cc < p.ly_time) : Lcd.get_ly_reg p cc = (p, Lcd.ly_value p cc) := by
  have h' : ¬ cc ≥ p.ly_time := by
    rw [ge_iff_le, UInt64.le_iff_toNat_le]; rw [UInt64.lt_iff_toNat_lt] at h; omega
  unfold Lcd.get_ly_reg
  rw [if_neg (by rw [on]; decide)]
  show ((if cc ≥ p.ly_time then Lcd.update p cc else p), Lcd.ly_value (if cc ≥ p.ly_time then Lcd.update p cc else p) cc) = _
  rw [if_neg h']

theorem get_ly_reg_off (p : Core) (cc : UInt64) (off : (p.lcdc &&& 0x80 == 0) = true) :
    Lcd.get_ly_reg p cc = (p, 0) := by
  simp only [Lcd.get_ly_reg, off, if_true]

attribute [local irreducible] Lcd.get_ly_reg in
theorem read_reg_ly (p : Core) (cc : UInt64) : Lcd.read_reg p 0xFF44 cc = Lcd.get_ly_reg p cc := by
  delta Lcd.read_reg
  rfl

theorem cpu_read_ly (p : Core) : Lcd.cpu_read p 0xFF44 = Lcd.get_ly_reg p p.cc := by
  have h1 : ((0xFF44 : UInt16) ≥ 0x8000 && (0xFF44 : UInt16) ≤ 0x9FFF) = false := by decide
  have h2 : ((0xFF44 : UInt16) ≥ 0xFE00 && (0xFF44 : UInt16) ≤ 0xFEFF) = false := by decide
  unfold Lcd.cpu_read
  rw [← read_reg_ly]
  simp only [h1, h2, Bool.false_eq_true, if_false]

/-- A CPU read of LY before the line's end: only `ev_next` may change. -/
theorem read_ly_before (p : Ppu) (on : (p.lcdc &&& 0x80 == 0) = false) (h : p.cc < p.ly_time) :
    Ppu.read p 0xFF44 =
      ({ p with toCore := Ppu.refresh_ev_next p.toCore }, Lcd.ly_value p.toCore p.cc) := by
  simp only [Ppu.read, cpu_read_ly, get_ly_reg_before p.toCore p.cc on h]

theorem read_ly_off (p : Ppu) (off : (p.lcdc &&& 0x80 == 0) = true) :
    Ppu.read p 0xFF44 = ({ p with toCore := Ppu.refresh_ev_next p.toCore }, 0) := by
  simp only [Ppu.read, cpu_read_ly, get_ly_reg_off p.toCore p.cc off]

/-! ## A VRAM write with the LCD off or in VBlank -/

theorem update_off (p : Core) (cc : UInt64) (off : (p.lcdc &&& 0x80 == 0) = true) :
    Lcd.update p cc = p := by
  simp only [Lcd.update, off, if_true]

theorem write_vram_addr (p : Ppu) (addr : UInt16) (v : UInt8) (h2 : addr ≤ 0x9FFF) :
    Ppu.write p addr v =
      { p with toCore := Ppu.refresh_ev_next (Lcd.cpu_write p.toCore addr v) } := by
  have h : (decide (addr ≥ 0xFF40) && decide (addr ≤ 0xFF4B)) = false := by
    have a : ¬ addr ≥ 0xFF40 := by
      have e1 : (0xFF40 : UInt16).toNat = 65344 := rfl
      have e2 : (0x9FFF : UInt16).toNat = 40959 := rfl
      rw [UInt16.le_iff_toNat_le, e2] at h2
      rw [ge_iff_le, UInt16.le_iff_toNat_le, e1]; omega
    simp only [a, decide_false, Bool.false_and]
  simp only [Ppu.write, h, Bool.false_eq_true, if_false]

theorem write_vram_off (p : Ppu) (addr : UInt16) (v : UInt8) (h1 : 0x8000 ≤ addr) (h2 : addr ≤ 0x9FFF)
    (off : (p.lcdc &&& 0x80 == 0) = true) :
    Ppu.write p addr v =
      { p with toCore := Ppu.refresh_ev_next
                          { p.toCore with vram := p.vram.set! (Lcd.vram_index p.toCore addr) v } } := by
  have h : (decide (addr ≥ 0x8000) && decide (addr ≤ 0x9FFF)) = true := by
    simp only [ge_iff_le, h1, h2, decide_true, Bool.and_self]
  rw [write_vram_addr p addr v h2]
  have e : Lcd.cpu_write p.toCore addr v =
      { p.toCore with vram := p.vram.set! (Lcd.vram_index p.toCore addr) v } := by
    simp only [Lcd.cpu_write, h, if_true, Lcd.vram_writable, update_off _ _ off, off, Bool.true_or]
  rw [e]

/-- LCD on, the caught-up PPU in VBlank: the events run (twice, `vram_writable` and `cpu_write`),
then the byte is stored. -/
theorem write_vram_vblank (p : Ppu) (addr : UInt16) (v : UInt8) (h1 : 0x8000 ≤ addr) (h2 : addr ≤ 0x9FFF)
    (hly : (Lcd.update p.toCore p.cc).ly.toUInt64 ≥ VRES) :
    Ppu.write p addr v =
      (let q := Lcd.update (Lcd.update p.toCore p.cc) p.cc
       { p with toCore := Ppu.refresh_ev_next
                           { q with vram := q.vram.set! (Lcd.vram_index q addr) v } }) := by
  have h : (decide (addr ≥ 0x8000) && decide (addr ≤ 0x9FFF)) = true := by
    simp only [ge_iff_le, h1, h2, decide_true, Bool.and_self]
  rw [write_vram_addr p addr v h2]
  have e : Lcd.cpu_write p.toCore addr v =
      (let q := Lcd.update (Lcd.update p.toCore p.cc) p.cc
       { q with vram := q.vram.set! (Lcd.vram_index q addr) v }) := by
    simp only [Lcd.cpu_write, h, if_true, Lcd.vram_writable, hly, decide_true, Bool.or_true]
  rw [e]

/-! ## The pipeline's OAM read while OAM DMA runs -/

/-- The byte the DMA writes next, at the pipeline's time (`obj_oam`'s `dest`). -/
def dmaDest (f : Fifo) : Nat :=
  let done : UInt64 := if f.cc < f.dma_t0 then 0 else (f.cc - f.dma_t0) / 4 + 1
  if done > 160 then 160 else done.toNat

/-- `obj_oam` reads at most one byte of live OAM, the last one the DMA has written at the
pipeline's time (`dest - 1`), and only for an even `addr` with `dest` odd. Every other byte comes
from the snapshot `oam_old`. -/
theorem obj_oam_dma (p p' : Ppu) (f : Fifo) (addr : Nat) (h : p.oam_dma = true) (h' : p'.oam_dma = true)
    (same : ∀ a, a + 1 = dmaDest f → addr % 2 = 0 → p.oam.get! a = p'.oam.get! a) :
    Fifo.Mode3.obj_oam p f addr = Fifo.Mode3.obj_oam p' f addr := by
  unfold Fifo.Mode3.obj_oam
  simp only [h, h', Bool.not_true, Bool.false_eq_true, if_false]
  change (if dmaDest f / 2 * 2 + addr % 2 ≥ 160 then (0xFF : UInt8)
      else if dmaDest f / 2 * 2 + addr % 2 < dmaDest f then p.oam.get! (dmaDest f / 2 * 2 + addr % 2)
      else f.oam_old.get! (dmaDest f / 2 * 2 + addr % 2)) =
    (if dmaDest f / 2 * 2 + addr % 2 ≥ 160 then (0xFF : UInt8)
      else if dmaDest f / 2 * 2 + addr % 2 < dmaDest f then p'.oam.get! (dmaDest f / 2 * 2 + addr % 2)
      else f.oam_old.get! (dmaDest f / 2 * 2 + addr % 2))
  split
  · rfl
  · split
    · exact same _ (by omega) (by omega)
    · rfl

/-! ## Quiet before the next event -/

theorem next_mem_event_go_val (p : Core) (n i : Nat) (best : UInt64) (x : Nat) :
    ((Lcd.next_mem_event_go p n i best x).1 = best ∧ (Lcd.next_mem_event_go p n i best x).2 = x) ∨
      (Lcd.next_mem_event_go p n i best x).1 = p.evAt (Lcd.next_mem_event_go p n i best x).2 ∧
        (Lcd.next_mem_event_go p n i best x).2 < i + n := by
  induction n generalizing i best x with
  | zero => exact Or.inl ⟨rfl, rfl⟩
  | succ n ih =>
    unfold Lcd.next_mem_event_go
    split
    · rcases ih (i + 1) (p.evAt i) i with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inr ⟨by rw [a, b], by rw [b]; omega⟩
      · exact Or.inr ⟨a, by omega⟩
    · rcases ih (i + 1) best x with h | ⟨a, b⟩
      · exact Or.inl h
      · exact Or.inr ⟨a, by omega⟩

theorem next_mem_event_val (p : Core) :
    ((Lcd.next_mem_event p).1 = DISABLED ∧ (Lcd.next_mem_event p).2 = 0) ∨
      (Lcd.next_mem_event p).1 = p.evAt (Lcd.next_mem_event p).2 ∧ (Lcd.next_mem_event p).2 < 8 := by
  have := next_mem_event_go_val p 8 0 DISABLED 0
  simpa only [Nat.zero_add] using this

theorem lt_disabled_of_lt {a b : UInt64} (h : a < b) : a < DISABLED := by
  have e : DISABLED.toNat = 2 ^ 64 - 1 := by unfold DISABLED; rfl
  have hb := b.toNat_lt
  rw [UInt64.lt_iff_toNat_lt] at h ⊢; omega

/-- Every event after `cc`. -/
def AllAfter (p : Core) (cc : UInt64) : Prop := ∀ i, i < 8 → cc < p.evAt i

theorem next_mem_event_after {p : Core} {cc : UInt64} (h : AllAfter p cc) : cc < (Lcd.next_mem_event p).1 := by
  rcases next_mem_event_val p with ⟨a, _⟩ | ⟨a, b⟩
  · rw [a]; exact lt_disabled_of_lt (h 0 (by decide))
  · rw [a]; exact h _ b

/-- What a dot without an event keeps. -/
structure Silent (p q : Core) : Prop where
  irq : q.irq = p.irq
  irq_time : q.irq_time = p.irq_time
  vblank_edge : q.vblank_edge = p.vblank_edge
  hdma_request : q.hdma_request = p.hdma_request
  hblank_edge : q.hblank_edge = p.hblank_edge
  ev : q.ev = p.ev
  cc : q.cc = p.cc
  lcdc : q.lcdc = p.lcdc
  ds : q.ds = p.ds

theorem Silent.refl (p : Core) : Silent p p := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Silent.trans {p q r : Core} (a : Silent p q) (b : Silent q r) : Silent p r :=
  ⟨b.irq.trans a.irq, b.irq_time.trans a.irq_time, b.vblank_edge.trans a.vblank_edge,
   b.hdma_request.trans a.hdma_request, b.hblank_edge.trans a.hblank_edge, b.ev.trans a.ev,
   b.cc.trans a.cc, b.lcdc.trans a.lcdc, b.ds.trans a.ds⟩

theorem Silent.of_view {p q : Core} (h : q.lcdView = p.lcdView) : Silent p q :=
  ⟨congrArg LcdView.irq h, congrArg LcdView.irq_time h, congrArg LcdView.vblank_edge h,
   congrArg LcdView.hdma_request h, congrArg LcdView.hblank_edge h, congrArg LcdView.ev h,
   congrArg LcdView.cc h, congrArg LcdView.lcdc h, congrArg LcdView.ds h⟩

theorem AllAfter.of_ev {p q : Core} {cc : UInt64} (h : AllAfter p cc) (e : q.ev = p.ev) : AllAfter q cc := by
  intro i hi; unfold Core.evAt; rw [e]; exact h i hi

attribute [local irreducible] Render.update Lcd.mem_event

theorem update_loop_silent (cc : UInt64) (fuel : Nat) (p : Core) (h : AllAfter p cc) :
    Silent p (Lcd.update_loop fuel p cc) := by
  induction fuel generalizing p with
  | zero => simp only [Lcd.update_loop]; exact Silent.refl p
  | succ fuel ih =>
    unfold Lcd.update_loop
    have hn := next_mem_event_after h
    generalize Lcd.next_mem_event p = me at hn ⊢
    by_cases h1 : p.ev_ly ≤ me.1
    · simp only [h1, if_true, decide_true]
      split
      · exact Silent.refl p
      · have s1 : Silent p { Lycnt.ly_event (Render.update p p.ev_ly) with
            ev_ly := (Lycnt.ly_event (Render.update p p.ev_ly)).ly_time } :=
          Silent.trans (Silent.of_view (Render.update_lcdView p p.ev_ly))
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact s1.trans (ih _ (h.of_ev s1.ev))
    · simp only [h1, if_false, decide_false, Bool.false_eq_true, hn, if_true]
      exact Silent.refl p

theorem update_silent (p : Core) (cc : UInt64) (h : AllAfter p cc) : Silent p (Lcd.update p cc) := by
  unfold Lcd.update
  split
  · exact Silent.refl p
  · exact (update_loop_silent cc _ p h).trans (Silent.of_view (Render.update_lcdView _ cc))

theorem refresh_silent (p : Core) : Silent p (Ppu.refresh_ev_next p) := by
  unfold Ppu.refresh_ev_next; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

attribute [local irreducible] Lcd.update Ppu.flush

/-- **A dot before every event** (LCD on): no IF bit, no frame end, the schedule unchanged.
`ev_ly` (the line's end) may pass: it raises nothing. -/
theorem dot_core_silent (p : Core) (v : Video) (on : (p.lcdc &&& 0x80 == 0) = false)
    (h : AllAfter p (p.cc + (if p.ds then 2 else 1))) :
    let q := (Ppu.dot_core p v).1
    q.irq = p.irq ∧ q.irq_time = p.irq_time ∧ q.vblank_edge = false ∧ q.hdma_request = p.hdma_request ∧
      q.ev = p.ev ∧ q.cc = p.cc + (if p.ds then 2 else 1) ∧ q.lcdc = p.lcdc ∧ q.ds = p.ds := by
  intro q
  have key : ∀ r : Core, AllAfter r r.cc → Silent r
      (Ppu.flush (if r.cc < r.ev_next then Render.update r r.cc
        else Ppu.refresh_ev_next (Lcd.update r r.cc)) v).1 := by
    intro r hr
    refine Silent.trans ?_ (Silent.of_view (flush_view _ v))
    split
    · exact Silent.of_view (Render.update_lcdView r r.cc)
    · exact (update_silent r r.cc hr).trans (refresh_silent _)
  have e : q = (Ppu.flush (if p.cc + (if p.ds then 2 else 1) <
        ({ p with hblank_edge := false, vblank_edge := false, cc := p.cc + (if p.ds then 2 else 1) } : Core).ev_next
      then Render.update { p with hblank_edge := false, vblank_edge := false, cc := p.cc + (if p.ds then 2 else 1) }
        (p.cc + (if p.ds then 2 else 1))
      else Ppu.refresh_ev_next (Lcd.update
        { p with hblank_edge := false, vblank_edge := false, cc := p.cc + (if p.ds then 2 else 1) }
        (p.cc + (if p.ds then 2 else 1)))) v).1 := by
    show (Ppu.dot_core p v).1 = _
    unfold Ppu.dot_core
    simp only [on, Bool.false_eq_true, if_false]
  have s := key { p with hblank_edge := false, vblank_edge := false, cc := p.cc + (if p.ds then 2 else 1) }
    (h.of_ev rfl)
  rw [e]
  exact ⟨s.irq, s.irq_time, s.vblank_edge, s.hdma_request, s.ev, s.cc, s.lcdc, s.ds⟩

/-- **A dot with the LCD off, before the frame's end**: nothing raised, the counters advance. -/
theorem dot_core_off (p : Core) (v : Video) (off : (p.lcdc &&& 0x80 == 0) = true)
    (h : ¬ p.off_cycles + (if p.ds then 2 else 1) ≥ (if p.ds then FRAME_CYCLES * 2 else FRAME_CYCLES)) :
    (Ppu.dot_core p v).1 =
      { p with hblank_edge := false, vblank_edge := false, cc := p.cc + (if p.ds then 2 else 1),
               off_cycles := p.off_cycles + (if p.ds then 2 else 1) } := by
  unfold Ppu.dot_core
  simp only [off, if_true, h, if_false]

/-- `n` dots. -/
def dots : Nat → Ppu → Video → Ppu × Video
  | 0, p, v => (p, v)
  | n + 1, p, v => dots n (Ppu.dot p v).1 (Ppu.dot p v).2

theorem toNat_add_of_lt (a b c : UInt64) (h : a.toNat + b.toNat < c.toNat) : (a + b).toNat = a.toNat + b.toNat := by
  have := c.toNat_lt
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]

/-- **Quiet before the next event** (LCD on): `d` dots with `cc + step * d` before every `ev[i]`
raise nothing. (`next_event_cc` is the smallest `ev[i]` when `irq = 0`.) -/
theorem dots_quiet (d : Nat) (p : Ppu) (v : Video) (on : (p.lcdc &&& 0x80 == 0) = false)
    (h : ∀ i, i < 8 → p.cc.toNat + (if p.ds then 2 else 1) * d < (p.evAt i).toNat) :
    let q := (dots d p v).1
    q.irq = p.irq ∧ q.irq_time = p.irq_time ∧ q.hdma_request = p.hdma_request ∧ q.ev = p.ev ∧
      q.lcdc = p.lcdc ∧ q.ds = p.ds ∧ q.cc.toNat = p.cc.toNat + (if p.ds then 2 else 1) * d ∧
      (0 < d → q.vblank_edge = false) := by
  induction d generalizing p v with
  | zero => simp only [dots, Nat.mul_zero, Nat.add_zero, Nat.lt_irrefl, false_implies, and_self]
  | succ d ih =>
    intro q
    have hs : (if p.ds then (2 : UInt64) else 1).toNat = (if p.ds then 2 else 1) := by
      cases p.ds <;> rfl
    have hcc : ∀ i, i < 8 → (p.cc + (if p.ds then 2 else 1)).toNat = p.cc.toNat + (if p.ds then 2 else 1) ∧
        p.cc.toNat + (if p.ds then 2 else 1) < (p.evAt i).toNat := by
      intro i hi
      have := h i hi
      have hle : (if p.ds then 2 else 1) ≤ (if p.ds then 2 else 1) * (d + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos d)
      have lt : p.cc.toNat + (if p.ds then 2 else 1) < (p.evAt i).toNat := by omega
      refine ⟨?_, lt⟩
      rw [toNat_add_of_lt _ _ (p.evAt i) (by rw [hs]; exact lt), hs]
    have ha : AllAfter p.toCore (p.cc + (if p.ds then 2 else 1)) := by
      intro i hi
      rw [UInt64.lt_iff_toNat_lt, (hcc i hi).1]; exact (hcc i hi).2
    have one := dot_core_silent p.toCore v on ha
    rw [← Ppu.dot_toCore] at one
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := one
    have ev' : ∀ i, (Ppu.dot p v).1.evAt i = p.evAt i := fun i => by unfold Core.evAt; rw [a5]
    have c' : (Ppu.dot p v).1.cc.toNat = p.cc.toNat + (if p.ds then 2 else 1) := by
      rw [a6]; exact (hcc 0 (by decide)).1
    have r := ih (Ppu.dot p v).1 (Ppu.dot p v).2 (by rw [a7]; exact on) (fun i hi => by
      rw [c', a8, ev']; have := h i hi; rw [Nat.mul_succ] at this; omega)
    obtain ⟨b1, b2, b4, b5, b7, b8, b6, b3⟩ := r
    refine ⟨b1.trans a1, b2.trans a2, b4.trans a4, b5.trans a5, b7.trans a7, b8.trans a8, ?_, fun _ => ?_⟩
    · show (dots d (Ppu.dot p v).1 (Ppu.dot p v).2).1.cc.toNat = _
      rw [b6, c', a8, Nat.mul_succ]; omega
    · show (dots d (Ppu.dot p v).1 (Ppu.dot p v).2).1.vblank_edge = false
      cases d with
      | zero => exact a3
      | succ d => exact b3 (Nat.succ_pos d)

end Ratboy.Ppu
