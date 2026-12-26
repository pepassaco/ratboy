/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.LinkLemmas
import RatboyModel.Ppu.GoodCall
import RatboyModel.Ppu.BulkKeeps
namespace Ratboy.Ppu.GoodKeeps
open Ratboy.Ppu Ratboy.Ppu.RunBounds Ratboy.Ppu.LinkRenderRun

/-! ## Sprite masks and the renderer fields -/

/-- Every sprite-count entry is at most 10 (after masking the flag bit). -/
abbrev NB (p : Core) : Prop := ∀ i, (p.sprite_num.get! i &&& 0x7F).toNat ≤ 10

/-- The fields the renderer reads, with the clock and the cycle count. -/
def rp (q : Core) := (q.sp_x, q.next_sprite, q.xpos, q.endx, q.current_sprite, q.state, q.now,
  q.cycles)

theorem rp_sp {p q : Core} (e : rp q = rp p) : q.sp_x = p.sp_x := congrArg (fun t => t.1) e
theorem rp_ns {p q : Core} (e : rp q = rp p) : q.next_sprite = p.next_sprite :=
  congrArg (fun t => t.2.1) e
theorem rp_xp {p q : Core} (e : rp q = rp p) : q.xpos = p.xpos := congrArg (fun t => t.2.2.1) e
theorem rp_ex {p q : Core} (e : rp q = rp p) : q.endx = p.endx :=
  congrArg (fun t => t.2.2.2.1) e
theorem rp_cs {p q : Core} (e : rp q = rp p) : q.current_sprite = p.current_sprite :=
  congrArg (fun t => t.2.2.2.2.1) e
theorem rp_st {p q : Core} (e : rp q = rp p) : q.state = p.state :=
  congrArg (fun t => t.2.2.2.2.2.1) e
theorem rp_nw {p q : Core} (e : rp q = rp p) : q.now = p.now :=
  congrArg (fun t => t.2.2.2.2.2.2.1) e
theorem rp_cy {p q : Core} (e : rp q = rp p) : q.cycles = p.cycles :=
  congrArg (fun t => t.2.2.2.2.2.2.2) e

/-- Preservation of the renderer fields and of the sprite-count bound. -/
structure Pres (p q : Core) : Prop where
  ren : rp q = rp p
  nb : NB p → NB q

theorem pres_of {p q : Core} (h : rp q = rp p) (a : q.sprite_num = p.sprite_num) : Pres p q :=
  ⟨h, fun k i => by rw [a]; exact k i⟩

theorem Pres.refl (p : Core) : Pres p p := ⟨rfl, id⟩

theorem Pres.trans {p q r : Core} (a : Pres p q) (b : Pres q r) : Pres p r :=
  ⟨b.ren.trans a.ren, fun k => b.nb (a.nb k)⟩

theorem ite_pres {c : Prop} [Decidable c] {p a b : Core} (ha : Pres p a) (hb : Pres p b) :
    Pres p (if c then a else b) := by
  split <;> assumption

/-! ## The invariant transported -/

theorem F.of_num {n : Nat} {p q : Core} (h : F n p) (a : ∀ i, (q.sprite_num.get! i &&& 0x7F).toNat ≤ 10)
    (b : q.sp_x = p.sp_x) (c : q.next_sprite = p.next_sprite) : F n q where
  num := a
  sz := by rw [b]; exact h.sz
  le := h.le
  sent := by rw [b]; exact h.sent
  ns := by rw [c]; exact h.ns

theorem Bnd.congr_num {p q : Core} (h : Bnd p) (a : ∀ i, (q.sprite_num.get! i &&& 0x7F).toNat ≤ 10)
    (b : q.sp_x = p.sp_x) (c : q.next_sprite = p.next_sprite) (d : q.xpos = p.xpos)
    (e : q.endx = p.endx) (f : q.current_sprite = p.current_sprite) (g : q.state = p.state) :
    Bnd q := by
  refine ⟨a, by rw [b]; exact h.sz, by rw [d]; exact h.x, by rw [c]; exact h.ns, ?_⟩
  have s : Shape q p.state = Shape p p.state := by
    have fe : ∀ n, F n q = F n p := fun n => propext
      ⟨fun k => F.of_num k h.num b.symm c.symm, fun k => F.of_num k a b c⟩
    cases p.state <;> simp only [Shape, Tl, Ld, Mid, Pre, Sent, fe, d, e, f]
  rw [g, s]
  exact h.shape

theorem Bnd.pres {p q : Core} (h : Bnd p) (k : Pres p q) : Bnd q :=
  Bnd.congr_num h (k.nb h.num) (rp_sp k.ren) (rp_ns k.ren) (rp_xp k.ren) (rp_ex k.ren)
    (rp_cs k.ren) (rp_st k.ren)

/-! ## The sprite-count bound of `map_sprites` -/

/-- Entries are either unused or in the range `0x80 ..= 0x8A`. -/
abbrev JB (a : ByteArray) : Prop := ∀ i, i < a.size → 0x80 ≤ a.get! i ∧ a.get! i ≤ 0x8A

set_option maxRecDepth 100000 in
theorem n_mask : ∀ n : Nat, n < 256 → 128 ≤ n → n ≤ 138 → (n &&& 127) ≤ 10 := by decide

theorem u8_mask (x : UInt8) (h1 : 0x80 ≤ x) (h2 : x ≤ 0x8A) : (x &&& 0x7F).toNat ≤ 10 := by
  rw [UInt8.toNat_and]
  have a : 128 ≤ x.toNat := UInt8.le_iff_toNat_le.mp h1
  have b : x.toNat ≤ 138 := UInt8.le_iff_toNat_le.mp h2
  exact n_mask _ (UInt8.toNat_lt x) a b

theorem u8_inc (x : UInt8) (h1 : 0x80 ≤ x) (h2 : x < 0x80 + 10) :
    0x80 ≤ x + 1 ∧ x + 1 ≤ 0x80 + 10 := by
  have a : 128 ≤ x.toNat := UInt8.le_iff_toNat_le.mp h1
  have b : x.toNat < 138 := UInt8.lt_iff_toNat_lt.mp h2
  have c : (x + 1).toNat = x.toNat + 1 := by
    rw [UInt8.toNat_add]
    have := UInt8.toNat_lt x
    have e : (1 : UInt8).toNat = 1 := rfl
    rw [e, Nat.mod_eq_of_lt (by omega)]
  constructor
  · apply UInt8.le_iff_toNat_le.mpr
    show 128 ≤ (x + 1).toNat
    omega
  · apply UInt8.le_iff_toNat_le.mpr
    show (x + 1).toNat ≤ 138
    omega

theorem nb_of (a : ByteArray) (h : JB a) : ∀ i, (a.get! i &&& 0x7F).toNat ≤ 10 := by
  intro i
  by_cases hi : i < a.size
  · exact u8_mask _ (h i hi).1 (h i hi).2
  · have z : a.get! i = 0 := by
      cases a with
      | mk d =>
        show d.get! i = 0
        unfold Array.get! Array.getD
        rw [dif_neg (by exact hi)]
        rfl
    rw [z]
    decide

theorem jb_bytes : JB (bytes 144 0x80) := by
  intro i hi
  have hs : (bytes 144 0x80).size = 144 := rfl
  rw [hs] at hi
  have z : (bytes 144 0x80).get! i = 0x80 := by
    have e : (bytes 144 0x80).get! i = (Array.replicate 144 (0x80 : UInt8))[i]! := rfl
    rw [e, getElem!_pos _ _ (by simp [hi])]
    simp
  rw [z]
  exact ⟨UInt8.le_refl _, by decide⟩

theorem jb_set_inc (a : ByteArray) (h : JB a) (ly : Nat) (hl : a.get! ly < 0x80 + 10) :
    JB (a.set! ly (a.get! ly + 1)) := by
  by_cases l : ly < a.size
  · intro i hi
    have hi' : i < a.size := by rw [Ratboy.Mem.size_set!] at hi; exact hi
    by_cases e : ly = i
    · subst e
      rw [Ratboy.Mem.get!_set!_eq _ _ _ l]
      exact u8_inc _ (h ly l).1 hl
    · rw [Ratboy.Mem.get!_set!_ne _ _ _ _ e]
      exact h i hi'
  · have : a.set! ly (a.get! ly + 1) = a := by
      cases hb : a with
      | mk d =>
        have l' : ¬ ly < d.size := by rw [hb] at l; exact l
        simp only [ByteArray.set!, Array.set!_eq_setIfInBounds, Array.setIfInBounds, l',
          dif_neg, not_false_eq_true]
    rw [this]
    exact h

theorem map_lines_jb : ∀ (n i ly e : Nat) (p : Core), JB p.sprite_num →
    JB (Sprites.map_lines n i ly e p).sprite_num := by
  intro n
  induction n with
  | zero => intros; assumption
  | succ n ih =>
    intro i ly e p h
    simp only [Sprites.map_lines]
    split
    · split <;> first
        | exact jb_set_inc _ h ly ‹_›
        | exact h
    · split <;> first
        | exact ih _ _ _ _ (jb_set_inc _ h ly ‹_›)
        | exact ih _ _ _ _ h

theorem map_entries_jb : ∀ (n i : Nat) (p : Core), JB p.sprite_num →
    JB (Sprites.map_entries n i p).sprite_num := by
  intro n
  induction n with
  | zero => intros; assumption
  | succ n ih =>
    intro i p h
    unfold Sprites.map_entries
    split
    · extract_lets height bottom top ly e q
      have hq : JB q.sprite_num := by
        simp only [q]
        split
        · exact map_lines_jb _ _ _ _ _ h
        · exact h
      clear_value q
      exact ih _ _ hq
    · exact h

theorem rp_nm (Y : Core) (v : UInt64) : rp { Y with next_m0_time := v } = rp Y := rfl

theorem nb_nm (Y : Core) (h : NB Y) : NB { Y with next_m0_time := 0 } := h

theorem map_sprites_eq (p : Core) : Sprites.map_sprites p =
    { Sprites.map_entries 40 0 { p with sprite_num := bytes 144 0x80 } with next_m0_time := 0 } :=
  rfl

theorem map_sprites_nb (p : Core) : NB (Sprites.map_sprites p) := by
  rw [map_sprites_eq]
  have hb : JB ({ p with sprite_num := bytes 144 0x80 } : Core).sprite_num := jb_bytes
  have h := map_entries_jb 40 0 _ hb
  have hN : NB (Sprites.map_entries 40 0 { p with sprite_num := bytes 144 0x80 }) := nb_of _ h
  exact nb_nm _ hN

theorem map_sprites_num (p : Core) : ∀ i, ((Sprites.map_sprites p).sprite_num.get! i &&& 0x7F).toNat ≤ 10 :=
  map_sprites_nb p

/-! ## Renderer-field preservation of the sprite and oam helpers -/

theorem copy_rp : ∀ (left : Nat) (pos : UInt32) (p : Core),
    rp (Sprites.copy_scanned_loop left pos p) = rp p
  | 0, _, _ => rfl
  | left + 1, pos, p => by
    rw [Sprites.copy_scanned_loop]
    split
    · dsimp only
      refine (copy_rp left _ _).trans ?_
      repeat' split
      all_goals rfl
    · exact (copy_rp left _ _).trans rfl

theorem map_lines_rp : ∀ (n i ly e : Nat) (p : Core),
    rp (Sprites.map_lines n i ly e p) = rp p := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro i ly e p
    simp only [Sprites.map_lines]
    split
    · split <;> rfl
    · refine (ih _ _ _ _).trans ?_
      split <;> rfl

theorem map_entries_rp : ∀ (n i : Nat) (p : Core), rp (Sprites.map_entries n i p) = rp p := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro i p
    unfold Sprites.map_entries
    split
    · extract_lets height bottom top ly e q
      have h : rp q = rp p := by
        simp only [q]
        split
        · exact map_lines_rp _ _ _ _ _
        · rfl
      clear_value q
      exact (ih _ _).trans h
    · rfl

theorem map_sprites_rp (p : Core) : rp (Sprites.map_sprites p) = rp p := by
  rw [map_sprites_eq, rp_nm]
  exact map_entries_rp _ _ _

theorem reader_rp (p : Core) (cc : UInt64) : rp (Sprites.reader_update p cc) = rp p := by
  unfold Sprites.reader_update
  split
  · rfl
  · dsimp only
    have u : ∀ (c : Prop) [Decidable c],
        rp (if c then { p with oam_last_change := 0xFF } else p) = rp p := by
      intro c _
      split <;> rfl
    split
    · unfold Sprites.copy_scanned
      exact (copy_rp _ _ _).trans (u _)
    · rfl

theorem do_event_rp (p : Core) (t : UInt64) : rp (Sprites.do_event p t).1 = rp p :=
  (map_sprites_rp _).trans (reader_rp p t)

/-! ## Preservation through the helpers -/

theorem ensure_rp (p : Core) (ly : Nat) : rp (Sprites.ensure_sorted p ly) = rp p := by
  unfold Sprites.ensure_sorted
  dsimp only
  split
  · rfl
  · have k := sort_loop_keep ly
      (({ p with sprite_num := p.sprite_num.set! ly (p.sprite_num.get! ly &&& 0x7F) } : Core).sprite_num.get! ly).toNat
      (({ p with sprite_num := p.sprite_num.set! ly (p.sprite_num.get! ly &&& 0x7F) } : Core).sprite_num.get! ly).toNat
      1 { p with sprite_num := p.sprite_num.set! ly (p.sprite_num.get! ly &&& 0x7F) }
    obtain ⟨m, e⟩ := k
    rw [e]
    rfl

theorem ensure_pres (p : Core) (ly : Nat) : Pres p (Sprites.ensure_sorted p ly) :=
  ⟨ensure_rp p ly, fun k => (sorted_num p ly k).1⟩

/-- A conditional whose two branches keep the renderer fields of `p`. -/
theorem pres_ite_fst {α : Type} {c : Prop} [Decidable c] {p : Core} {a b : Core × α}
    (ha : Pres p a.1) (hb : Pres p b.1) : Pres p (if c then a else b).1 := by
  split <;> assumption

theorem set_cong {p q : Core} (h : Pres p q) (i : Nat) (v : UInt64) :
    Pres p (Lcd.set_ev q i v) :=
  h.trans (pres_of rfl rfl)

theorem flag_cong {p q : Core} (h : Pres p q) (bits : UInt8) (t : UInt64) :
    Pres p (Lcd.flag_irq q bits t) :=
  h.trans (pres_of rfl rfl)

theorem flagh_cong {p q : Core} (h : Pres p q) : Pres p (Lcd.flag_hdma_video q) := by
  unfold Lcd.flag_hdma_video
  split
  · exact h.trans (pres_of rfl rfl)
  · exact h

theorem ms0_cong {p q : Core} (h : Pres p q) (ly stat lyc : UInt8) :
    Pres p (Irqs.ms_do_m0 q ly stat lyc).1 :=
  h.trans (pres_of rfl rfl)

theorem ms1_cong {p q : Core} (h : Pres p q) (stat : UInt8) :
    Pres p (Irqs.ms_do_m1 q stat).1 :=
  h.trans (pres_of rfl rfl)

theorem ms2_cong {p q : Core} (h : Pres p q) (ly stat lyc : UInt8) :
    Pres p (Irqs.ms_do_m2 q ly stat lyc).1 :=
  h.trans (pres_of rfl rfl)

theorem lyc_cong {p q : Core} (h : Pres p q) : Pres p (Irqs.lyc_do_event q).1 :=
  h.trans (pres_of rfl rfl)

theorem do_cong {p q : Core} (h : Pres p q) (t : UInt64) : Pres p (Sprites.do_event q t).1 :=
  ⟨(do_event_rp q t).trans h.ren, fun _ => map_sprites_nb _⟩

theorem nm_cong {p q : Core} (h : Pres p q) (v : UInt64) :
    Pres p { q with next_m0_time := v } :=
  h.trans (pres_of rfl rfl)

theorem vb_cong {p q : Core} (h : Pres p q) : Pres p { q with vblank_edge := true } :=
  h.trans (pres_of rfl rfl)

theorem wy_cong {p q : Core} (h : Pres p q) (v : UInt8) : Pres p { q with wy2 := v } :=
  h.trans (pres_of rfl rfl)

theorem pn_cong {p q : Core} (h : Pres p q) : Pres p { q with pend_n := 0 } :=
  h.trans (pres_of rfl rfl)

theorem tile_sprites_pres (p : Core) (pos : Predict.Pos) (nwx tx : Int32) (c : UInt32) :
    Pres p (Predict.tile_sprites p pos nwx tx c).1 := by
  have h := ensure_pres p pos.ly.toNat
  unfold Predict.tile_sprites
  dsimp only
  repeat' split
  all_goals exact h

attribute [local irreducible] Predict.tile_sprites

/-- All the mutually recursive predictors at once, by induction on their fuel. -/
theorem rec_pres (n : Nat) :
    (∀ p pos tx c, Pres p (Predict.tile n p pos tx c).1) ∧
    (∀ p pos tx c, Pres p (Predict.win n p pos tx c).1) ∧
    (∀ p wds tx, Pres p (Predict.next_line n p wds tx).1) ∧
    (∀ p x ly wm wds tx c, Pres p (Predict.m3_start_f1 n p x ly wm wds tx c).1) ∧
    (∀ p ly wm wds tx c, Pres p (Predict.m3_start_f0 n p ly wm wds tx c).1) ∧
    (∀ p wds tx c, Pres p (Predict.m2_ly0 n p wds tx c).1) ∧
    (∀ p wm wds tx c, Pres p (Predict.m2_lynon0_f1 n p wm wds tx c).1) ∧
    (∀ p wds tx c, Pres p (Predict.m2_lynon0_f0 n p wds tx c).1) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
      simp only [Predict.tile, Predict.win, Predict.next_line, Predict.m3_start_f1,
        Predict.m3_start_f0, Predict.m2_ly0, Predict.m2_lynon0_f1, Predict.m2_lynon0_f0] <;>
      exact Pres.refl _
  | succ n ih =>
    obtain ⟨htile, hwin, hnext, hf1, hf0, hly0, hn1, hn0⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p pos tx c
      simp only [Predict.tile]
      exact pres_ite_fst (hwin _ _ _ _) (pres_ite_fst (hnext _ _ _)
        (pres_ite_fst (tile_sprites_pres _ _ _ _ _) (Pres.refl _)))
    · intro p pos tx c
      simp only [Predict.win]
      exact pres_ite_fst (hnext _ _ _) (pres_ite_fst (htile _ _ _ _) (Pres.refl _))
    · intro p wds tx
      simp only [Predict.next_line]
      exact pres_ite_fst (hly0 _ _ _ _) (hn0 _ _ _ _)
    · intro p x ly wm wds tx c
      simp only [Predict.m3_start_f1]
      exact Pres.trans (ensure_pres _ _) (htile _ _ _ _)
    · intro p ly wm wds tx c
      simp only [Predict.m3_start_f0]
      exact hf1 _ _ _ _ _ _ _
    · intro p wds tx c
      simp only [Predict.m2_ly0]
      exact hf0 _ _ _ _ _ _
    · intro p wm wds tx c
      simp only [Predict.m2_lynon0_f1]
      exact hf0 _ _ _ _ _ _
    · intro p wds tx c
      simp only [Predict.m2_lynon0_f0]
      exact hn1 _ _ _ _ _

theorem tile_cur_pres (p : Core) (endx fno tx : Int32) (c : UInt32) :
    Pres p (Predict.tile_cur p endx fno tx c).1 :=
  (rec_pres Predict.FUEL).1 _ _ _ _

attribute [local irreducible] Predict.tile_cur

theorem win_cur_pres (p : Core) (endx fno tx : Int32) (c : UInt32) :
    Pres p (Predict.win_cur p endx fno tx c).1 :=
  (rec_pres Predict.FUEL).2.1 _ _ _ _

attribute [local irreducible] Predict.win_cur

theorem load_pres (p : Core) (fno tx : Int32) (c : UInt32) : Pres p (Predict.load p fno tx c).1 :=
  (rec_pres Predict.FUEL).1 _ _ _ _

attribute [local irreducible] Predict.load

theorem from_state_pres (p : Core) (tx : Int32) (c : UInt32) :
    Pres p (Predict.from_state p tx c).1 := by
  obtain ⟨_, _, _, hf1, hf0, hly0, hn1, hn0⟩ := rec_pres Predict.FUEL
  unfold Predict.from_state
  dsimp only
  split
  · exact hly0 _ _ _ _
  · exact hn0 _ _ _ _
  · exact hn1 _ _ _ _ _
  · exact hf0 _ _ _ _ _ _
  · exact hf1 _ _ _ _ _ _ _
  all_goals first
    | exact tile_cur_pres _ _ _ _ _
    | exact load_pres _ _ _ _
    | exact win_cur_pres _ _ _ _ _

attribute [local irreducible] Predict.from_state

theorem predicted_pres (p : Core) (x : UInt32) :
    Pres p (Predict.predicted_next_xpos_time p x).1 :=
  from_state_pres _ _ _

theorem pred_cong {p q : Core} (h : Pres p q) (x : UInt32) :
    Pres p (Predict.predicted_next_xpos_time q x).1 :=
  h.trans (predicted_pres q x)

theorem ite_bnd {c : Prop} [Decidable c] {a b : Core} (ha : Bnd a) (hb : Bnd b) :
    Bnd (if c then a else b) := by
  split <;> assumption

set_option maxHeartbeats 400000 in
theorem mode2_cong {p q : Core} (h : Pres p q) (t : UInt64) :
    Pres p (Lcd.mode2_irq_event q t) := by
  unfold Lcd.mode2_irq_event
  try dsimp only
  exact set_cong (ite_pres (flag_cong (ms2_cong h _ _ _) _ _) (ms2_cong h _ _ _)) _ _

set_option maxHeartbeats 400000 in
theorem mode3_cong {p q : Core} (h : Pres p q) : Pres p (Lcd.mode3_cycles_change q) := by
  unfold Lcd.mode3_cycles_change
  try dsimp only
  exact ite_pres (set_cong (nm_cong (pred_cong (ite_pres (set_cong (pred_cong (nm_cong h 0) 166) _ _)
    (nm_cong h 0)) 167) _) _ _) (ite_pres (set_cong (pred_cong (nm_cong h 0) 166) _ _) (nm_cong h 0))

set_option maxHeartbeats 400000 in
theorem mem_event_pres (p : Core) (idx : Nat) (t : UInt64) : Pres p (Lcd.mem_event p idx t) := by
  unfold Lcd.mem_event
  split
  · try dsimp only
    exact vb_cong (set_cong (flag_cong (ms1_cong (Pres.refl p) _) _ _) _ _)
  · try dsimp only
    exact set_cong (ite_pres (flag_cong (lyc_cong (Pres.refl p)) _ _) (lyc_cong (Pres.refl p))) _ _
  · try dsimp only
    exact mode3_cong (set_cong (do_cong (Pres.refl p) _) _ _)
  · try dsimp only
    exact set_cong (nm_cong (pred_cong (flagh_cong (Pres.refl p)) _) _) _ _
  · exact mode2_cong (Pres.refl p) t
  · try dsimp only
    exact ite_pres (set_cong (pred_cong (ite_pres (flag_cong (ms0_cong (Pres.refl p) _ _ _) _ _)
      (ms0_cong (Pres.refl p) _ _ _)) 166) _ _)
      (set_cong (ite_pres (flag_cong (ms0_cong (Pres.refl p) _ _ _) _ _)
      (ms0_cong (Pres.refl p) _ _ _)) _ _)
  · try dsimp only
    exact set_cong (flag_cong (Pres.refl p) _ _) _ _
  · try dsimp only
    exact set_cong (mode3_cong (wy_cong (Pres.refl p) _)) _ _

theorem mem_event_bnd (p : Core) (idx : Nat) (t : UInt64) (h : Bnd p) :
    Bnd (Lcd.mem_event p idx t) :=
  Bnd.pres h (mem_event_pres p idx t)

theorem mem_event_now (p : Core) (idx : Nat) (t : UInt64) :
    (Lcd.mem_event p idx t).now = p.now :=
  rp_nw (mem_event_pres p idx t).ren

theorem mem_event_cycles (p : Core) (idx : Nat) (t : UInt64) :
    (Lcd.mem_event p idx t).cycles = p.cycles :=
  rp_cy (mem_event_pres p idx t).ren

theorem mem_event_rend (p : Core) (idx : Nat) (t : UInt64) :
    (Lcd.mem_event p idx t).sp_x = p.sp_x ∧ (Lcd.mem_event p idx t).next_sprite = p.next_sprite ∧
      (Lcd.mem_event p idx t).xpos = p.xpos ∧ (Lcd.mem_event p idx t).endx = p.endx ∧
      (Lcd.mem_event p idx t).current_sprite = p.current_sprite ∧
      (Lcd.mem_event p idx t).state = p.state :=
  ⟨rp_sp (mem_event_pres p idx t).ren, rp_ns (mem_event_pres p idx t).ren,
    rp_xp (mem_event_pres p idx t).ren, rp_ex (mem_event_pres p idx t).ren,
    rp_cs (mem_event_pres p idx t).ren, rp_st (mem_event_pres p idx t).ren⟩

theorem ly_event_bnd (p : Core) (h : Bnd p) : Bnd (Lycnt.ly_event p) :=
  Bnd.pres h (pres_of rfl rfl)

theorem ly_event_now (p : Core) : (Lycnt.ly_event p).now = p.now := rfl

theorem ly_event_cycles (p : Core) : (Lycnt.ly_event p).cycles = p.cycles := rfl

theorem refresh_bnd (p : Core) (h : Bnd p) : Bnd (Ratboy.Ppu.Ppu.refresh_ev_next p) := by
  have e : rp (Ratboy.Ppu.Ppu.refresh_ev_next p) = rp p := by
    unfold Ratboy.Ppu.Ppu.refresh_ev_next rp
    rfl
  have a : (Ratboy.Ppu.Ppu.refresh_ev_next p).sprite_num = p.sprite_num := by
    unfold Ratboy.Ppu.Ppu.refresh_ev_next
    rfl
  exact Bnd.pres h (pres_of e a)

theorem flush_go_pres : ∀ (n i : Nat) (p : Core) (v : Video),
    Pres p (Ratboy.Ppu.Ppu.flush_go n i p v).1 := by
  intro n
  induction n with
  | zero => intros; exact Pres.refl _
  | succ n ih =>
    intro i p v
    unfold Ratboy.Ppu.Ppu.flush_go
    dsimp only
    split
    · exact Pres.trans (pres_of (q := { p with pend_px := p.pend_px.set! i 0 }) rfl rfl) (ih (i + 1) _ _)
    · exact Pres.refl _

theorem flush_pres (p : Core) (v : Video) : Pres p (Ratboy.Ppu.Ppu.flush p v).1 := by
  unfold Ratboy.Ppu.Ppu.flush
  dsimp only
  exact pn_cong (flush_go_pres _ _ _ _)

theorem flush_bnd (p : Core) (v : Video) (h : Bnd p) : Bnd (Ratboy.Ppu.Ppu.flush p v).1 :=
  Bnd.pres h (flush_pres p v)

theorem update_loop_bnd (f : Nat) : ∀ (p : Core) (c : UInt64), Bnd p →
    Bnd (Lcd.update_loop f p c) := by
  induction f with
  | zero => intro p c h; exact h
  | succ f ih =>
    intro p c h
    unfold Lcd.update_loop
    dsimp only
    refine ite_bnd h ?_
    exact ih _ _ (ite_bnd (Bnd.pres (ly_event_bnd _ (update_bnd _ _ h)) (pres_of rfl rfl))
      (mem_event_bnd _ _ _ (update_bnd _ _ h)))

theorem lcd_update_bnd (p : Core) (c : UInt64) (h : Bnd p) : Bnd (Lcd.update p c) := by
  unfold Lcd.update
  split
  · exact h
  · exact update_bnd _ _ (update_loop_bnd 10000 p c h)

theorem ite_bnd_fst {α : Type} {c : Prop} [Decidable c] {a b : Core × α} (ha : Bnd a.1)
    (hb : Bnd b.1) : Bnd (if c then a else b).1 := by
  split <;> assumption

theorem dot_core_bnd (p : Core) (v : Video) (h : Bnd p) :
    Bnd (Ratboy.Ppu.Ppu.dot_core p v).1 := by
  unfold Ratboy.Ppu.Ppu.dot_core
  dsimp only
  refine ite_bnd_fst ?_ ?_
  · refine ite_bnd_fst ?_ ?_
    · exact Bnd.pres h (pres_of rfl rfl)
    · exact Bnd.pres h (pres_of rfl rfl)
  · refine flush_bnd _ _ ?_
    refine ite_bnd ?_ ?_
    · exact update_bnd _ _ (Bnd.pres h (pres_of rfl rfl))
    · exact refresh_bnd _ (lcd_update_bnd _ _ (Bnd.pres h (pres_of rfl rfl)))

end Ratboy.Ppu.GoodKeeps
