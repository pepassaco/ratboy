/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.GoodSpeed
import RatboyModel.Ppu.GoodOps
/-! How far the LY event is past the clock at double speed: the graded fact `G k` the speed switch
needs (`GoodSpeed.speed_vc_lt` wants `G 0`). A dot lowers the grade by 2; an operation whose catch-ups
all target the clock keeps it; one that catches up to `cc + 2` (a register write, `sync_ahead`) can
raise it to 2; the switch into double speed leaves 8. -/

namespace Ratboy.Ppu.GoodLy
open Ratboy.Ppu Ratboy.Ppu.CatchUp Ratboy.Ppu.GoodDot Ratboy.Ppu.GoodSpeed Ratboy.Ppu.GoodPpu
open Ratboy.Quick.Behind Ratboy.Gb

/-- At double speed with the LCD on, the LY event is at most `912 + k` after the clock. -/
def G (k : Nat) (u : Unit) : Prop :=
  u.ppu.ds = true → (u.ppu.lcdc &&& 0x80 == 0) = false → u.ppu.ly_time.toNat ≤ u.ppu.cc.toNat + 912 + k

theorem G.mono {k l : Nat} {u : Unit} (h : G k u) (hk : k ≤ l) : G l u := fun a b => by
  have := h a b; omega

theorem G.congr {k : Nat} {u v : Unit} (h : G k u) (a : v.ppu.ds = u.ppu.ds) (b : v.ppu.lcdc = u.ppu.lcdc)
    (c : v.ppu.ly_time = u.ppu.ly_time) (d : v.ppu.cc = u.ppu.cc) : G k v := by
  intro x y; rw [a] at x; rw [b] at y; rw [c, d]; exact h x y

theorem refresh_ly (p : Core) : (Ppu.refresh_ev_next p).ly_time = p.ly_time := by
  simp only [Ppu.refresh_ev_next]

theorem flush_ly (p : Core) (v : Video) : (Ppu.flush p v).1.ly_time = p.ly_time := by
  obtain ⟨px, e⟩ := flush_shape p v; rw [e]

/-- **A dot lowers the grade by 2.** -/
theorem G_dot (u : Unit) (g : Good u) (room : u.ppu.cc.toNat + 2 < ROOM) {k : Nat} (h : G k u) :
    G (k - 2) (DmaPpu.dot u) := by
  have hR : ROOM = 2 ^ 60 := rfl
  intro hd hl
  have hT : (DmaPpu.dot u).ppu.toCore = (Ppu.dot_core u.ppu.toCore u.video).1 := dot_toCore u.ppu u.video
  have hc := dot_core_cc u.ppu.toCore u.video
  have e1 : (DmaPpu.dot u).ppu.cc = u.ppu.cc + (if u.ppu.ds then 2 else 1) := by
    show (DmaPpu.dot u).ppu.toCore.cc = _; rw [hT]; exact hc.1
  have e2 : (DmaPpu.dot u).ppu.lcdc = u.ppu.lcdc := by
    show (DmaPpu.dot u).ppu.toCore.lcdc = _; rw [hT]; exact hc.2.1
  have e3 : (DmaPpu.dot u).ppu.ds = u.ppu.ds := by
    show (DmaPpu.dot u).ppu.toCore.ds = _; rw [hT]; exact hc.2.2
  rw [e3] at hd; rw [e2] at hl
  have h0 := h hd hl
  have hcN : (DmaPpu.dot u).ppu.cc.toNat = u.ppu.cc.toNat + 2 := by
    rw [e1, hd]; simp only [if_true]; rw [UInt64.toNat_add]; show (_ + 2) % _ = _; omega
  rw [hcN]
  have hly : (DmaPpu.dot u).ppu.ly_time = (Ppu.dot_core u.ppu.toCore u.video).1.ly_time := by
    show (DmaPpu.dot u).ppu.toCore.ly_time = _; rw [hT]
  rw [hly, dot_core_on u.ppu.toCore u.video hl, flush_ly]
  have hE : EvLy u.ppu.toCore := g.1.evly hl
  have hdc : (dotIn u.ppu.toCore).cc.toNat = u.ppu.cc.toNat + 2 := by
    show (u.ppu.cc + (if u.ppu.ds then 2 else 1)).toNat = _
    rw [hd]; simp only [if_true]; rw [UInt64.toNat_add]; show (_ + 2) % _ = _; omega
  have hs : stepN (dotIn u.ppu.toCore) = 2 := by unfold stepN; show (if u.ppu.ds then 2 else 1) = 2; rw [hd]; rfl
  split
  · show (Render.update (dotIn u.ppu.toCore) _).ly_time.toNat ≤ _
    rw [LinkLcdOk.render_lt]
    show u.ppu.ly_time.toNat ≤ _; omega
  · rw [refresh_ly, LinkLcdOk.render_lt]
    have hlt : u.ppu.ly_time.toNat < 2 ^ 64 := u.ppu.ly_time.toNat_lt
    have S := loop_soon (dotIn u.ppu.toCore).cc (max u.ppu.ly_time.toNat (u.ppu.cc.toNat + 2 + 912))
      (by omega) 10000 (dotIn u.ppu.toCore) hE (by rw [hs, hdc]; omega) (by show u.ppu.ly_time.toNat ≤ _; omega)
    have := S.1; omega


/-! ## The bound through the timing core -/

/-- Double speed, and with the LCD on the LY event is synchronised and at most `M`. -/
def LB (M : Nat) (q : Core) : Prop :=
  q.ds = true ∧ ((q.lcdc &&& 0x80 == 0) = false → q.ev_ly = q.ly_time ∧ q.ly_time.toNat ≤ M)

theorem LB.keep {M : Nat} {p q : Core} (h : LB M p) (a : q.ds = p.ds) (b : q.lcdc = p.lcdc)
    (c : q.ly_time = p.ly_time) (d : q.ev_ly = p.ev_ly) : LB M q :=
  ⟨a.trans h.1, fun l => by rw [b] at l; rw [c, d]; exact h.2 l⟩

theorem LB.mono {M N : Nat} {q : Core} (h : LB M q) (k : M ≤ N) : LB N q :=
  ⟨h.1, fun l => let x := h.2 l; ⟨x.1, by have := x.2; omega⟩⟩

theorem LB.ite {M : Nat} {c : Prop} [Decidable c] {x y : Core} (hx : LB M x) (hy : LB M y) :
    LB M (if c then x else y) := by
  split <;> assumption

/-- **The catch-up to `c` keeps the bound** when the bound leaves a line after `c`. -/
theorem LB.update {M : Nat} {q : Core} (h : LB M q) (c : UInt64) (hc : c.toNat + 912 ≤ M)
    (hc2 : c.toNat < 2 ^ 60) : LB M (Lcd.update q c) ∧ (Lcd.update q c).lcdc = q.lcdc := by
  unfold Lcd.update
  split
  · exact ⟨h, rfl⟩
  · rename_i hl
    have hl' : (q.lcdc &&& 0x80 == 0) = false := by simpa using hl
    obtain ⟨E, B⟩ := h.2 hl'
    have hs : stepN q = 2 := by unfold stepN; rw [h.1]; rfl
    have S := loop_soon c M hc2 10000 q E (by rw [hs]; omega) B
    have hlc := LinkLcdOk.loop_lcdc c 10000 q
    obtain ⟨e1, e2, e3, _, e5, _, _, e8⟩ := kept_fields (Render.update_kept (Lcd.update_loop 10000 q c) c)
    refine ⟨⟨by rw [e5, S.2.2]; exact h.1, fun _ => ⟨by rw [e2, e3]; exact S.2.1, by rw [e2]; exact S.1⟩⟩,
      by rw [e8, hlc]⟩

/-- `G` gives the bound at the clock plus the grade. -/
theorem lb_of_G {k : Nat} {u : Unit} (g : Good u) (h : G k u) (hd : u.ppu.ds = true) :
    LB (u.ppu.cc.toNat + 912 + k) u.ppu.toCore :=
  ⟨hd, fun l => ⟨g.1.evly l, h hd l⟩⟩

theorem G_of_lb {k : Nat} {u v : Unit} (h : LB (u.ppu.cc.toNat + 912 + k) v.ppu.toCore) (hc : v.ppu.cc = u.ppu.cc) :
    G k v := fun _ l => by rw [hc]; exact (h.2 l).2


/-! ## Operations that leave the timing fields alone keep the grade exactly -/

theorem G_same {k : Nat} {u v : Unit} (h : G k u) (s : SameUpTo u.ppu v.ppu) : G k v :=
  h.congr (by have := congrArg Core.ds s.1; exact this) (by have := congrArg Core.lcdc s.1; exact this)
    (by have := congrArg Core.ly_time s.1; exact this) (by have := congrArg Core.cc s.1; exact this)

theorem G_set_halted {k : Nat} (u : Unit) (b : Bool) (h : G k u) : G k (DmaPpu.set_halted u b) :=
  h.congr rfl rfl rfl rfl
theorem G_set_stopped {k : Nat} (u : Unit) (b : Bool) (h : G k u) : G k (DmaPpu.set_stopped u b) :=
  h.congr rfl rfl rfl rfl
theorem G_set_hdma_in_progress {k : Nat} (u : Unit) (b : Bool) (h : G k u) :
    G k (DmaPpu.set_hdma_in_progress u b) := h.congr rfl rfl rfl rfl
theorem G_irq_lines {k : Nat} (u : Unit) (h : G k u) : G k (DmaPpu.irq_lines u).1 := h.congr rfl rfl rfl rfl
theorem G_take_hdma_request {k : Nat} (u : Unit) (h : G k u) : G k (DmaPpu.take_hdma_request u).1 :=
  h.congr rfl rfl rfl rfl
theorem G_dma_write {k : Nat} (u : Unit) (i v : UInt8) (h : G k u) : G k (DmaPpu.dma_write u i v) :=
  G_same h (dma_write_same u.ppu i v)
theorem G_vram_dma_write {k : Nat} (u : Unit) (off : UInt16) (v : UInt8) (h : G k u) :
    G k { u with ppu := Ppu.vram_dma_write u.ppu off v } := G_same h (vram_dma_write_same u.ppu off v)
theorem G_set_vram {k : Nat} (u : Unit) (b : ByteArray) (h : G k u) : G k (PpuPort.set_vram u b) :=
  h.congr rfl rfl rfl rfl
theorem G_set_oam {k : Nat} (u : Unit) (b : ByteArray) (h : G k u) : G k (PpuPort.set_oam u b) :=
  h.congr rfl rfl rfl rfl
theorem G_load_extra_oam {k : Nat} (u : Unit) (b : ByteArray) (h : G k u) : G k (PpuPort.load_extra_oam u b) :=
  G_same h (load_extra_oam_go_same b 96 0 u.ppu)
theorem G_load_palettes {k : Nat} (u : Unit) (bg obj : ByteArray) (h : G k u) :
    G k (PpuPort.load_palettes u bg obj) := G_same h (load_palettes_same u.ppu bg obj)
theorem G_set_compat {k : Nat} (u : Unit) (on : Bool) (h : G k u) : G k (PpuPort.set_compat u on) :=
  G_same h (set_compat_same u.ppu on)
theorem G_paint {k : Nat} (u : Unit) (c : UInt16) (h : G k u) : G k (u.paint c) :=
  h.congr rfl rfl rfl rfl

theorem G_disable_hdma {k : Nat} (u : Unit) (h : G k u) : G k (DmaPpu.disable_hdma u) :=
  h.congr rfl rfl rfl rfl

end Ratboy.Ppu.GoodLy
