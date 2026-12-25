/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.GoodLy
import RatboyModel.Ppu.GoodFields
import RatboyModel.Machine.ReachCc
/-! The grade `G k` through the operations that catch up to the clock: they keep it exactly. -/

namespace Ratboy.Ppu.GoodLy
open Ratboy.Ppu Ratboy.Ppu.CatchUp Ratboy.Ppu.GoodDot Ratboy.Ppu.GoodPpu Ratboy.Quick.Behind Ratboy.Gb Ratboy.Machine

set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

/-- Room for a catch-up to `c` under the bound `M`. -/
structure Room (M : Nat) (c : UInt64) : Prop where
  c1 : c.toNat + 912 ≤ M
  c2 : c.toNat < 2 ^ 60

theorem LB.upd {M : Nat} {q : Core} (h : LB M q) {c : UInt64} (r : Room M c) : LB M (Lcd.update q c) :=
  (h.update c r.c1 r.c2).1

theorem LB.pred {M : Nat} {q : Core} (h : LB M q) (x : UInt32) : LB M (Predict.predicted_next_xpos_time q x).1 :=
  h.keep (Predict.predicted_next_xpos_time_ds _ _) (Predict.predicted_next_xpos_time_lcdc _ _)
    (Predict.predicted_next_xpos_time_ly_time _ _) (Predict.predicted_next_xpos_time_ev_ly _ _)

theorem LB.fst_ite {α : Type} {M : Nat} {c : Prop} [Decidable c] {x y : Core × α} (hx : LB M x.1) (hy : LB M y.1) :
    LB M (if c then x else y).1 := by
  split <;> assumption

variable {M : Nat} {c : UInt64}

theorem lb_m0 {q : Core} (h : LB M q) (r : Room M c) : LB M (Lcd.m0_time_of_current_line q c).1 := by
  unfold Lcd.m0_time_of_current_line
  dsimp only
  split
  · exact ((h.upd r).pred 167).keep rfl rfl rfl rfl
  · exact h

theorem lb_is_hdma {q : Core} (h : LB M q) (r : Room M c) : LB M (Lcd.is_hdma_period q c).1 := by
  unfold Lcd.is_hdma_period
  split
  · exact h
  · exact lb_m0 (h.upd r) r

theorem lb_vram_readable {q : Core} (h : LB M q) (r : Room M c) : LB M (Lcd.vram_readable q c).1 := by
  unfold Lcd.vram_readable; dsimp only; repeat' split
  all_goals first | exact h | exact LB.upd h r | exact lb_m0 (LB.upd h r) r

theorem lb_vram_writable {q : Core} (h : LB M q) (r : Room M c) : LB M (Lcd.vram_writable q c).1 := by
  unfold Lcd.vram_writable; dsimp only; repeat' split
  all_goals first | exact h | exact LB.upd h r | exact lb_m0 (LB.upd h r) r

theorem lb_cgbp {q : Core} (h : LB M q) (r : Room M c) : LB M (Lcd.cgbp_accessible q c).1 := by
  unfold Lcd.cgbp_accessible; dsimp only; repeat' split
  all_goals first | exact h | exact LB.upd h r | exact lb_m0 (LB.upd h r) r

theorem lb_oam_readable {q : Core} (h : LB M q) (r : Room M c) : LB M (Lcd.oam_readable q c).1 := by
  unfold Lcd.oam_readable; dsimp only; repeat' split
  all_goals first | exact h | exact LB.upd h r | exact lb_m0 (LB.upd h r) r

theorem lb_oam_writable {q : Core} (h : LB M q) (r : Room M c) : LB M (Lcd.oam_writable q c).1 := by
  unfold Lcd.oam_writable; dsimp only; repeat' split
  all_goals first | exact h | exact LB.upd h r | exact lb_m0 (LB.upd h r) r

theorem lb_get_stat {q : Core} (lyc : UInt8) (h : LB M q) (r : Room M c) : LB M (Lcd.get_stat q lyc c).1 := by
  unfold Lcd.get_stat; dsimp only; split
  · exact h
  · exact LB.fst_ite (lb_m0 (h.upd r) r) (h.upd r)

theorem lb_get_ly_reg {q : Core} (h : LB M q) (r : Room M c) : LB M (Lcd.get_ly_reg q c).1 := by
  unfold Lcd.get_ly_reg; dsimp only; split
  · exact h
  · exact LB.ite (h.upd r) h

theorem lb_read_color {q : Core} (bg : Bool) (h : LB M q) (r : Room M c) : LB M (Lcd.read_color q bg c).1 := by
  unfold Lcd.read_color; dsimp only; repeat' split
  all_goals first | exact h | exact lb_cgbp h r

theorem lb_dite1 {β : Type} {cnd : Prop} [Decidable cnd] {t : cnd → Core × β} {e : ¬cnd → Core × β}
    (h1 : ∀ h, LB M (t h).1) (h2 : ∀ h, LB M (e h).1) : LB M (dite cnd t e).1 := by
  split
  · exact h1 _
  · exact h2 _

theorem lb_read_reg {q : Core} (addr : UInt16) (h : LB M q) (r : Room M c) : LB M (Lcd.read_reg q addr c).1 := by
  unfold Lcd.read_reg Lcd.read_reg.match_1
  repeat' refine lb_dite1 (fun hh => ?_) (fun _ => ?_)
  · subst hh; exact h
  · subst hh; exact lb_get_stat _ h r
  · subst hh; exact h
  · subst hh; exact h
  · subst hh; exact lb_get_ly_reg h r
  · subst hh; exact h
  · subst hh; exact h
  · subst hh; exact h
  · subst hh; exact h
  · subst hh; exact h
  · subst hh; exact h
  · subst hh; exact h
  · subst hh; exact h
  · subst hh; exact h
  · subst hh; exact h
  · subst hh; exact lb_read_color _ h r
  · subst hh; exact lb_read_color _ h r
  · subst hh; exact h
  · exact h

theorem lb_cpu_read {q : Core} (addr : UInt16) (h : LB M q) (r : Room M q.cc) : LB M (Lcd.cpu_read q addr).1 := by
  unfold Lcd.cpu_read; dsimp only
  split
  · exact LB.fst_ite (lb_vram_readable h r) (lb_vram_readable h r)
  · split
    · exact LB.fst_ite (lb_oam_readable h r) (lb_oam_readable h r)
    · exact lb_read_reg _ h r

theorem lb_enable_hdma {q : Core} (h : LB M q) (r : Room M q.cc) : LB M (Lcd.enable_hdma q) := by
  unfold Lcd.enable_hdma; dsimp only; split
  · exact h.keep rfl rfl rfl rfl
  · have k := lb_m0 (h.upd r) r
    generalize Lcd.m0_time_of_current_line (Lcd.update q q.cc) q.cc = m at k ⊢
    have kz : ∀ b : Bool, LB M (if b = true then Lcd.flag_hdma_video m.1 else m.1) := fun _ =>
      LB.ite (k.keep (by simp) (by simp) (by simp) (by simp)) k
    exact (kz (Lcd.hdma_period m.1 m.2 (q.cc + 4))).keep (by simp) (by simp) (by simp) (by simp)

theorem lb_refresh {q : Core} (h : LB M q) : LB M (Ppu.refresh_ev_next q) := h.keep (by simp) (by simp) (by simp) (by simp)

/-! ## The Unit-level operations -/

theorem room_of (k : Nat) (u : Unit) (room : u.ppu.cc.toNat + 8 < ROOM) : Room (u.ppu.cc.toNat + 912 + k) u.ppu.cc :=
  ⟨by omega, by have : ROOM = 2 ^ 60 := rfl; omega⟩

/-- Reduce `G k` of an operation to the bound on its new core. -/
theorem G_of_core {k : Nat} (u : Unit) (g : Good u) (h : G k u) (v : Unit)
    (hd : v.ppu.ds = u.ppu.ds) (hc : v.ppu.cc = u.ppu.cc)
    (step : LB (u.ppu.cc.toNat + 912 + k) u.ppu.toCore → LB (u.ppu.cc.toNat + 912 + k) v.ppu.toCore) : G k v := by
  intro d l
  exact G_of_lb (step (lb_of_G g h (hd ▸ d))) hc d l

theorem G_read {k : Nat} (u : Unit) (a : UInt16) (g : Good u) (room : u.ppu.cc.toNat + 8 < ROOM) (h : G k u) :
    G k (PpuPort.read u a).1 :=
  G_of_core u g h _ (by show (Ppu.refresh_ev_next _).ds = _; simp) (by show (Ppu.refresh_ev_next _).cc = _; simp)
    (fun L => lb_refresh (lb_cpu_read a L (room_of k u room)))

theorem G_hdma_period {k : Nat} (u : Unit) (g : Good u) (room : u.ppu.cc.toNat + 8 < ROOM) (h : G k u) :
    G k (DmaPpu.hdma_period u).1 :=
  G_of_core u g h _ (by show (Ppu.refresh_ev_next _).ds = _; simp) (by show (Ppu.refresh_ev_next _).cc = _; simp)
    (fun L => lb_refresh (lb_is_hdma L (room_of k u room)))

theorem G_oam_read_blocked {k : Nat} (u : Unit) (g : Good u) (room : u.ppu.cc.toNat + 8 < ROOM) (h : G k u) :
    G k (PpuPort.oam_read_blocked u).1 :=
  G_of_core u g h _ (by show (Ppu.refresh_ev_next _).ds = _; simp) (by show (Ppu.refresh_ev_next _).cc = _; simp)
    (fun L => lb_refresh (lb_oam_readable L (room_of k u room)))

theorem G_oam_write_blocked {k : Nat} (u : Unit) (g : Good u) (room : u.ppu.cc.toNat + 8 < ROOM) (h : G k u) :
    G k (PpuPort.oam_write_blocked u).1 :=
  G_of_core u g h _ (by show (Ppu.refresh_ev_next _).ds = _; simp) (by show (Ppu.refresh_ev_next _).cc = _; simp)
    (fun L => lb_refresh (lb_oam_writable L (room_of k u room)))

theorem G_enable_hdma {k : Nat} (u : Unit) (g : Good u) (room : u.ppu.cc.toNat + 8 < ROOM) (h : G k u) :
    G k (DmaPpu.enable_hdma u) :=
  G_of_core u g h _ (by show (Ppu.refresh_ev_next _).ds = _; simp) (by show (Ppu.refresh_ev_next _).cc = _; simp)
    (fun L => lb_refresh (lb_enable_hdma L (room_of k u room)))


theorem lb_trigger {q : Core} (addr : UInt16) (kind : UInt8) (h : LB M q) (r : Room M q.cc) :
    LB M (OamBug.trigger q addr kind) := by
  unfold OamBug.trigger; dsimp only
  split
  · exact h
  · have h1 : LB M { q with accessed_oam_row := OamBug.accessed_row q } := h.keep rfl rfl rfl rfl
    have r1 : Room M ({ q with accessed_oam_row := OamBug.accessed_row q } : Core).cc := r
    have k := lb_oam_readable (lb_oam_writable h1 r1) r1
    generalize (Lcd.oam_readable (Lcd.oam_writable _ _).1 _) = R at k ⊢
    repeat' split
    all_goals first | exact k | exact k.keep (by simp) (by simp) (by simp) (by simp)

theorem lb_set_oam_dma {p : Ppu} (active : Bool) (h : LB M p.toCore) (r : Room M p.cc) :
    LB M (Ppu.set_oam_dma p active).toCore := by
  unfold Ppu.set_oam_dma; dsimp only
  split
  · exact h
  · apply lb_refresh
    have kx := (LB.upd h r).keep (q := Sprites.oam_change_source (Lcd.update p.toCore p.cc) active p.cc)
      (by simp) (by simp) (by simp) (by simp)
    split
    · exact kx.keep (by simp) (by simp) (by simp) (by simp)
    · exact kx

theorem set_oam_dma_cc (p : Ppu) (active : Bool) : (Ppu.set_oam_dma p active).cc = p.cc := by
  unfold Ppu.set_oam_dma; dsimp only; split
  · rfl
  · show (Ppu.refresh_ev_next _).cc = _; simp only [refresh_ev_next_cc]; split <;> simp

theorem G_set_oam_dma {k : Nat} (u : Unit) (on : Bool) (g : Good u) (room : u.ppu.cc.toNat + 8 < ROOM) (h : G k u) :
    G k (DmaPpu.set_oam_dma u on) :=
  G_of_core u g h _ (Ppu_set_oam_dma_ds u.ppu on) (set_oam_dma_cc u.ppu on)
    (fun L => lb_set_oam_dma on L (room_of k u room))

theorem G_oam_bug {k : Nat} (u : Unit) (a : UInt16) (kind : UInt8) (g : Good u) (room : u.ppu.cc.toNat + 8 < ROOM)
    (h : G k u) : G k (DmaPpu.oam_bug u a kind) :=
  G_of_core u g h _ (by show (Ppu.refresh_ev_next _).ds = _; simp) (by show (Ppu.refresh_ev_next _).cc = _; simp)
    (fun L => lb_refresh (lb_trigger a kind L (room_of k u room)))

end Ratboy.Ppu.GoodLy
