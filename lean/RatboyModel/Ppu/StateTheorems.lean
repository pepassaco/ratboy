/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.Ppu
/-! The save/load round trip of the flat state encoding (`Ppu/State.lean`).

The encoding is restated as lists of bytes (`enc*`); the writer is shown to append exactly these
(`put*_eq`) and the reader to read them back (`get*_reads`). -/

namespace Ratboy.Ppu.State

open Ratboy.Ppu

/-! ## Readers on a list of bytes -/

/-- `r` reads exactly the bytes `l`, wherever they stand, and gives `v`. -/
def Reads {α : Type} (r : R α) (l : List UInt8) (v : α) : Prop :=
  ∀ pre suf : List UInt8,
    r ⟨(pre ++ (l ++ suf)).toArray⟩ pre.length = some (v, pre.length + l.length)

theorem Reads.pure' {α : Type} {x y : α} (h : x = y) : Reads (pure x : R α) [] y := by
  intro pre suf
  subst h
  rfl

theorem Reads.bind {α β : Type} {x : R α} {f : α → R β} {l₁ l₂ : List UInt8} {a : α} {b : β}
    (h₁ : Reads x l₁ a) (h₂ : Reads (f a) l₂ b) : Reads (x >>= f) (l₁ ++ l₂) b := by
  intro pre suf
  have e₁ := h₁ pre (l₂ ++ suf)
  have e₂ := h₂ (pre ++ l₁) suf
  simp only [List.append_assoc, List.length_append] at e₁ e₂ ⊢
  show (match x _ _ with | none => none | some (a, at') => f a _ at') = _
  rw [e₁]
  simp only [e₂, Nat.add_assoc]

theorem u8_reads (v : UInt8) : Reads R.u8 [v] v := by
  intro pre suf
  have hsize : pre.length < (ByteArray.mk (pre ++ ([v] ++ suf)).toArray).size := by
    show pre.length < (pre ++ ([v] ++ suf)).toArray.size
    simp
  have hget : (ByteArray.mk (pre ++ ([v] ++ suf)).toArray).get! pre.length = v := by
    show (pre ++ ([v] ++ suf)).toArray[pre.length]! = v
    simp
  unfold R.u8
  rw [if_pos hsize, hget]
  rfl

def encB (v : Bool) : List UInt8 := [if v then 1 else 0]

theorem b_reads (v : Bool) : Reads R.b (encB v) v := by
  have : encB v = [if v then 1 else 0] ++ [] := rfl
  rw [this]
  unfold R.b
  refine Reads.bind (u8_reads _) ?_
  cases v <;> exact Reads.pure' rfl

/-! ### Little-endian integers -/

def le_go (v : UInt64) : Nat → Nat → List UInt8
  | 0, _ => []
  | n + 1, i => (v >>> (8 * i).toUInt64).toUInt8 :: le_go v n (i + 1)

def acc_go (v : UInt64) : Nat → Nat → UInt64 → UInt64
  | 0, _, x => x
  | n + 1, i, x =>
    acc_go v n (i + 1) (x ||| ((v >>> (8 * i).toUInt64).toUInt8.toUInt64 <<< (8 * i).toUInt64))

theorem u64n_go_reads (v : UInt64) (n i : Nat) (x : UInt64) :
    Reads (R.u64n_go n i x) (le_go v n i) (acc_go v n i x) := by
  induction n generalizing i x with
  | zero => exact Reads.pure' rfl
  | succ n ih =>
    show Reads (R.u8 >>= fun w => R.u64n_go n (i + 1) (x ||| (w.toUInt64 <<< (8 * i).toUInt64)))
      ([(v >>> (8 * i).toUInt64).toUInt8] ++ le_go v n (i + 1)) _
    exact Reads.bind (u8_reads _) (ih _ _)

theorem testBit_255 (i : Nat) : Nat.testBit 255 i = decide (i < 8) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  | k + 8 =>
    have h : Nat.testBit 255 (k + 8) = Nat.testBit 0 k := by
      simp only [Nat.testBit_succ]
    rw [h, Nat.zero_testBit]
    exact (decide_eq_false (by omega)).symm

theorem byte_eq (x : UInt64) : x.toUInt8.toUInt64 = x &&& 255 := by
  apply UInt64.toNat.inj
  simp only [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, UInt64.toNat_and]
  show x.toNat % 2 ^ 8 = x.toNat &&& 255
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, testBit_255, Nat.testBit_mod_two_pow, Bool.and_comm]

theorem acc2 (v : UInt16) : (acc_go v.toUInt64 2 0 0).toUInt16 = v := by
  simp only [acc_go, byte_eq]
  apply UInt16.eq_of_toBitVec_eq
  ext i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
      i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst h <;> simp

theorem acc4 (v : UInt32) : (acc_go v.toUInt64 4 0 0).toUInt32 = v := by
  simp only [acc_go, byte_eq]
  apply UInt32.eq_of_toBitVec_eq
  ext i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
      i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨
      i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨
      i = 30 ∨ i = 31 := by omega
  rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst h <;> simp

theorem acc8 (v : UInt64) : acc_go v 8 0 0 = v := by
  simp only [acc_go, byte_eq]
  apply UInt64.eq_of_toBitVec_eq
  ext i hi
  have : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 ∨ i / 8 = 4 ∨ i / 8 = 5 ∨ i / 8 = 6 ∨
      i / 8 = 7 := by omega
  have hm : i % 8 = 0 ∨ i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 4 ∨ i % 8 = 5 ∨ i % 8 = 6 ∨
      i % 8 = 7 := by omega
  have hd := Nat.div_add_mod i 8
  rcases this with h | h | h | h | h | h | h | h <;>
    rcases hm with g | g | g | g | g | g | g | g <;>
    (rw [h, g] at hd; subst hd; simp)

def enc16 (v : UInt16) : List UInt8 := le_go v.toUInt64 2 0
def enc32 (v : UInt32) : List UInt8 := le_go v.toUInt64 4 0
def enc64 (v : UInt64) : List UInt8 := le_go v 8 0
def enc_i64 (v : Int64) : List UInt8 := le_go v.toUInt64 8 0

theorem u16_reads (v : UInt16) : Reads R.u16 (enc16 v) v := by
  have : enc16 v = enc16 v ++ [] := (List.append_nil _).symm
  rw [this]
  exact Reads.bind (u64n_go_reads v.toUInt64 2 0 0) (Reads.pure' (acc2 v))

theorem u32_reads (v : UInt32) : Reads R.u32 (enc32 v) v := by
  have : enc32 v = enc32 v ++ [] := (List.append_nil _).symm
  rw [this]
  exact Reads.bind (u64n_go_reads v.toUInt64 4 0 0) (Reads.pure' (acc4 v))

theorem u64_reads (v : UInt64) : Reads R.u64 (enc64 v) v := by
  have h := u64n_go_reads v 8 0 0
  rw [acc8] at h
  exact h

theorem i64_reads (v : Int64) : Reads R.i64 (enc_i64 v) v := by
  have : enc_i64 v = enc_i64 v ++ [] := (List.append_nil _).symm
  rw [this]
  refine Reads.bind (u64n_go_reads v.toUInt64 8 0 0) (Reads.pure' ?_)
  rw [acc8]
  simp

/-! ### Sequences -/

theorem many_go_reads {α : Type} (r : R α) (enc : α → List UInt8) (h : ∀ x, Reads r (enc x) x)
    (l : List α) (acc : Array α) :
    Reads (R.many_go r l.length acc) (l.flatMap enc) (acc ++ l.toArray) := by
  induction l generalizing acc with
  | nil => exact Reads.pure' (by simp)
  | cons x l ih =>
    have e : acc ++ (x :: l).toArray = acc.push x ++ l.toArray := by
      apply Array.toList_inj.mp
      simp
    rw [e, List.flatMap_cons]
    exact Reads.bind (h x) (ih _)

theorem many_reads {α : Type} {r : R α} {enc : α → List UInt8} (h : ∀ x, Reads r (enc x) x)
    {v : Array α} {n : Nat} (hn : v.size = n) : Reads (R.many r n) (v.toList.flatMap enc) v := by
  subst hn
  have := many_go_reads r enc h v.toList #[]
  simpa [R.many] using this

theorem bytes_reads {v : ByteArray} {n : Nat} (hn : v.size = n) :
    Reads (R.bytes n) v.data.toList v := by
  have e : v.data.toList = v.data.toList.flatMap (fun x => [x]) ++ [] := by simp
  rw [e]
  refine Reads.bind (a := v.data) (many_reads u8_reads hn) (Reads.pure' ?_)
  rfl

/-! ## The writer appends the encoding -/

/-- The writer after appending `l`. -/
def app (w : W) (l : List UInt8) : W := { w with out := ⟨w.out.data ++ l.toArray⟩ }

@[simp] theorem app_key (w : W) (l : List UInt8) : (app w l).key = w.key := by
  unfold app; exact (rfl)

@[simp] theorem app_app (w : W) (l₁ l₂ : List UInt8) : app (app w l₁) l₂ = app w (l₁ ++ l₂) := by
  simp [app, Array.append_assoc]

theorem app_nil (w : W) : app w [] = w := by
  cases w with
  | mk out key base => cases out; simp [app]

theorem u8_eq (w : W) (v : UInt8) : w.u8 v = app w [v] := by
  simp [W.u8, app, ByteArray.push]

theorem b_eq (w : W) (v : Bool) : w.b v = app w (encB v) := u8_eq _ _

theorem u64n_go_eq (v : UInt64) (n i : Nat) (w : W) :
    W.u64n_go v n i w = app w (le_go v n i) := by
  induction n generalizing i w with
  | zero => exact (app_nil w).symm
  | succ n ih => simp [W.u64n_go, le_go, ih, u8_eq]

theorem u16_eq (w : W) (v : UInt16) : w.u16 v = app w (enc16 v) := u64n_go_eq _ _ _ _
theorem u32_eq (w : W) (v : UInt32) : w.u32 v = app w (enc32 v) := u64n_go_eq _ _ _ _
theorem u64_eq (w : W) (v : UInt64) : w.u64 v = app w (enc64 v) := u64n_go_eq _ _ _ _
theorem i64_eq (w : W) (v : Int64) : w.i64 v = app w (enc_i64 v) := u64n_go_eq _ _ _ _

theorem time_eq (w : W) (v : UInt64) (h : w.key = false) : w.time v = app w (enc64 v) := by
  simp [W.time, h, u64_eq]

theorem foldl_eq {α : Type} (f : W → α → W) (enc : α → List UInt8)
    (h : ∀ w x, w.key = false → f w x = app w (enc x)) (l : List α) (w : W) (hk : w.key = false) :
    l.foldl f w = app w (l.flatMap enc) := by
  induction l generalizing w with
  | nil => exact (app_nil w).symm
  | cons x l ih =>
    rw [List.foldl_cons, h w x hk, ih _ (by simpa using hk), app_app, List.flatMap_cons]

theorem byteArray_foldl_loop {β : Type} (f : β → UInt8 → β) (as : ByteArray) (i j : Nat) (b : β)
    (hij : i + j = as.size) :
    ByteArray.foldlM.loop (m := Id) (fun x y => pure (f x y)) as as.size (Nat.le_refl _) i j b
      = (as.data.toList.drop j).foldl f b := by
  induction i generalizing j b with
  | zero =>
    have hj : as.data.toList.length ≤ j := by
      have : as.data.toList.length = as.size := by simp [ByteArray.size]
      omega
    rw [List.drop_eq_nil_of_le hj]
    unfold ByteArray.foldlM.loop
    split <;> rfl
  | succ i ih =>
    have hlt : j < as.size := by omega
    have hl : j < as.data.toList.length := by simpa [ByteArray.size] using hlt
    unfold ByteArray.foldlM.loop
    rw [dif_pos hlt, List.drop_eq_getElem_cons hl, List.foldl_cons]
    exact ih (j + 1) (f b as[j]) (by omega)

theorem byteArray_foldl {β : Type} (f : β → UInt8 → β) (b : β) (as : ByteArray) :
    as.foldl f b = as.data.toList.foldl f b := by
  unfold ByteArray.foldl ByteArray.foldlM
  rw [dif_pos (Nat.le_refl _)]
  exact byteArray_foldl_loop f as (as.size - 0) 0 b (by omega)

theorem bytes_eq (w : W) (v : ByteArray) (h : w.key = false) : w.bytes v = app w v.data.toList := by
  unfold W.bytes
  rw [byteArray_foldl, foldl_eq _ (fun x => [x]) (fun w x _ => u8_eq w x) _ _ h]
  simp

theorem bools_eq (w : W) (v : Array Bool) (h : w.key = false) :
    w.bools v = app w (v.toList.flatMap encB) := by
  unfold W.bools
  rw [← Array.foldl_toList, foldl_eq _ encB (fun w x _ => b_eq w x) _ _ h]

theorem u16s_eq (w : W) (v : Array UInt16) (h : w.key = false) :
    w.u16s v = app w (v.toList.flatMap enc16) := by
  unfold W.u16s
  rw [← Array.foldl_toList, foldl_eq _ enc16 (fun w x _ => u16_eq w x) _ _ h]

theorem u32s_eq (w : W) (v : Array UInt32) (h : w.key = false) :
    w.u32s v = app w (v.toList.flatMap enc32) := by
  unfold W.u32s
  rw [← Array.foldl_toList, foldl_eq _ enc32 (fun w x _ => u32_eq w x) _ _ h]

theorem u64s_eq (w : W) (v : Array UInt64) (h : w.key = false) :
    w.u64s v = app w (v.toList.flatMap enc64) := by
  unfold W.u64s
  rw [← Array.foldl_toList, foldl_eq _ enc64 (fun w x _ => u64_eq w x) _ _ h]

theorem times_eq (w : W) (v : Array UInt64) (h : w.key = false) :
    w.times v = app w (v.toList.flatMap enc64) := by
  unfold W.times
  rw [← Array.foldl_toList, foldl_eq _ enc64 (fun w x hw => time_eq w x hw) _ _ h]

-- From here the writers are only rewritten, never unfolded.
attribute [local irreducible] app W.u8 W.b W.u16 W.u32 W.u64 W.i64 W.time W.bytes W.bools W.u16s
  W.u32s W.u64s W.times

/-! ## The encoding, section by section -/

def encMemories (p : Ppu) : List UInt8 :=
  enc32 p.vram.size.toUInt32 ++ (p.vram.data.toList ++ (p.oam.data.toList ++
  (p.extra_oam.data.toList ++ (p.bg_pal.data.toList ++ (p.obj_pal.data.toList ++
  (p.dmg_colors.toList.flatMap enc16 ++ (p.bg_palette.toList.flatMap enc16 ++
  (p.sp_palette.toList.flatMap enc16 ++ []))))))))

def encRegisters (p : Ppu) : List UInt8 :=
  [p.io_lcdc] ++ ([p.io_stat] ++ ([p.io_scy] ++ ([p.io_scx] ++ ([p.io_lyc] ++ ([p.io_dma] ++
  ([p.io_bgp] ++ ([p.io_obp0] ++ ([p.io_obp1] ++ ([p.io_wy] ++ ([p.io_wx] ++ ([p.io_vbk] ++
  ([p.io_bcps] ++ ([p.io_ocps] ++ ([p.io_opri] ++ ([p.vram_bank] ++ [])))))))))))))))

def encLcd (p : Ppu) : List UInt8 :=
  [p.stat_reg] ++ (p.ev.toList.flatMap enc64 ++ (enc64 p.ev_ly ++ (enc64 p.ev_next ++
  (enc64 p.next_m0_time ++ ([p.ms_lyc] ++ ([p.ms_stat] ++ (enc64 p.lyc_time ++ ([p.lyc_src] ++
  ([p.lyc_stat_src] ++ ([p.lyc_cur] ++ ([p.lyc_stat_cur] ++ ([p.ly] ++ (enc64 p.ly_time ++
  (encB p.ds ++ []))))))))))))))

def encRender (p : Ppu) : List UInt8 :=
  [pstate_code p.state] ++ (enc64 p.now ++ (enc64 p.last_m0_time ++ (enc_i64 p.cycles ++
  (enc32 p.tileword ++ (enc32 p.ntileword ++ ([p.lcdc] ++ ([p.scy] ++ ([p.scx] ++ ([p.wy] ++
  ([p.wy2] ++ ([p.wx] ++ ([p.win_draw_state] ++ ([p.wscx] ++ ([p.win_ypos] ++ ([p.reg0] ++
  ([p.reg1] ++ ([p.attrib] ++ ([p.nattrib] ++ ([p.xpos] ++ ([p.endx] ++
  (encB p.we_master ++ [])))))))))))))))))))))

def encSprites (p : Ppu) : List UInt8 :=
  p.sp_x.data.toList ++ (p.sp_oampos.data.toList ++ (p.sp_line.data.toList ++
  (p.sp_attrib.data.toList ++ (p.sp_word.toList.flatMap enc32 ++ ([p.next_sprite] ++
  ([p.current_sprite] ++ ([p.fb_line] ++ (p.oam_buf.data.toList ++
  (p.oam_lsbuf.toList.flatMap encB ++ (enc64 p.oam_lu ++ ([p.oam_last_change] ++
  (encB p.large_sprites_src ++ (p.sprite_map.data.toList ++
  (p.sprite_num.data.toList ++ []))))))))))))))

def encWindow (f : Fifo) : List UInt8 :=
  encB f.wy_triggered ++ (encB f.wx_triggered ++ ([f.window_y] ++ ([f.window_tile_x] ++
  (encB f.window_is_being_fetched ++ (encB f.cgb_wx_glitch ++
  (encB f.disable_window_pixel_insertion_glitch ++ (encB f.insert_bg_pixel ++
  ([f.win_pending] ++ (encB f.win_start_req ++ ([f.n_vis] ++ (f.vis_idx.data.toList ++
  (f.vis_x.data.toList ++ (f.vis_y.data.toList ++ ([f.obj_tile] ++ ([f.obj_flags] ++
  (enc16 f.obj_addr ++ (f.obj_data.data.toList ++ (encB f.during_object_fetch ++
  (encB f.object_fetch_aborted ++ [])))))))))))))))))))

def encPipeline (f : Fifo) : List UInt8 :=
  [f.fetcher_state] ++ (enc16 f.tile_index_addr ++ (enc16 f.tile_data_addr ++ ([f.cur_tile] ++
  ([f.cur_attr] ++ (f.cur_data.data.toList ++ (encB f.last_tileset ++ ([f.data_for_sel_glitch] ++
  (enc64 f.dma_t0 ++ (f.oam_old.data.toList ++ ([f.scan_y] ++ ([f.scan_x] ++ (f.bg_px.data.toList ++
  (f.bg_pal.data.toList ++ (f.bg_pri.toList.flatMap encB ++ ([f.bg_read] ++ ([f.bg_size] ++
  (f.ob_px.data.toList ++ (f.ob_pal.data.toList ++ (f.ob_pri.toList.flatMap encB ++
  (f.ob_order.data.toList ++ ([f.ob_read] ++ ([f.ob_size] ++ (encB f.m3 ++ ([f.step] ++
  (enc16 f.wait ++ ([f.position_in_line] ++ ([f.lcd_x] ++
  (encB f.line_has_fractional_scrolling ++ (enc16 f.last_color ++
  (enc16 f.m3_end ++ []))))))))))))))))))))))))))))))

def encFifo (f : Fifo) : List UInt8 :=
  enc64 f.cc ++ ([f.line] ++ (enc16 f.dot ++ (encB f.synced ++ ([f.lcdc] ++ ([f.scx] ++
  ([f.scy] ++ ([f.bgp] ++ ([f.obp0] ++ ([f.obp1] ++ ([f.wy] ++ ([f.wx] ++
  (f.q_due.toList.flatMap enc64 ++ (f.q_kind.data.toList ++ (f.q_val.data.toList ++ ([f.q_n] ++
  ([f.lcdc_conflict_old] ++ (encB f.wx_just_changed ++ (encB f.tile_sel_glitch ++
  (encB f.wy_check_pending ++ (encB f.wy_just_checked ++ (encB f.first_line ++
  (encWindow f ++ (encPipeline f ++ [])))))))))))))))))))))))

/-- The bytes of a saved PPU. -/
def encPpu (p : Ppu) : List UInt8 :=
  [chip_code p.chip] ++ (encB p.cgb ++ (encB p.cgb_dmg ++ (encB p.cpu_halted ++ (encB p.oam_dma ++
  (encB p.render ++ (encB p.r717_pixels ++ (enc64 p.cc ++ ([p.accessed_oam_row] ++
  (encMemories p ++ (encRegisters p ++ (encLcd p ++ (encRender p ++ (encSprites p ++
  ([p.irq] ++ (enc64 p.irq_time ++ (encB p.hdma_request ++ (encB p.hblank_edge ++
  (encB p.vblank_edge ++ (enc64 p.off_cycles ++ (p.pend_px.toList.flatMap enc64 ++
  ([p.pend_n] ++ (encFifo p.fifo ++ []))))))))))))))))))))))

theorem put_memories_eq (w : W) (p : Ppu) (h : w.key = false) :
    put_memories w p = app w (encMemories p) := by
  simp [put_memories, encMemories, u32_eq, bytes_eq, u16s_eq, h]

theorem put_registers_eq (w : W) (p : Ppu) :
    put_registers w p = app w (encRegisters p) := by
  simp [put_registers, encRegisters, u8_eq]

theorem put_lcd_eq (w : W) (p : Ppu) (h : w.key = false) :
    put_lcd w p = app w (encLcd p) := by
  simp [put_lcd, encLcd, u8_eq, b_eq, times_eq, time_eq, h]

theorem put_render_state_eq (w : W) (p : Ppu) (h : w.key = false) :
    put_render_state w p = app w (encRender p) := by
  simp [put_render_state, encRender, u8_eq, b_eq, u32_eq, i64_eq, time_eq, h]

theorem put_sprite_state_eq (w : W) (p : Ppu) (h : w.key = false) :
    put_sprite_state w p = app w (encSprites p) := by
  simp [put_sprite_state, encSprites, u8_eq, b_eq, bytes_eq, u32s_eq, bools_eq, time_eq, h]

theorem put_window_eq (w : W) (f : Fifo) (h : w.key = false) :
    put_fifo_window_objects w f = app w (encWindow f) := by
  simp only [put_fifo_window_objects, encWindow, u8_eq, b_eq, u16_eq, bytes_eq, h, app_key,
    app_app, List.append_assoc, List.append_nil]

theorem put_pipeline_eq (w : W) (f : Fifo) (h : w.key = false) :
    put_fifo_pipeline w f = app w (encPipeline f) := by
  simp only [put_fifo_pipeline, encPipeline, u8_eq, b_eq, u16_eq, u64_eq, bytes_eq, bools_eq, h,
    app_key, app_app, List.append_assoc, List.append_nil]

theorem put_fifo_eq (w : W) (f : Fifo) (h : w.key = false) :
    put_fifo w f = app w (encFifo f) := by
  simp only [put_fifo, encFifo, u8_eq, b_eq, u16_eq, u64_eq, bytes_eq, u64s_eq, put_window_eq,
    put_pipeline_eq, h, app_key, app_app, List.append_assoc, List.append_nil]

theorem put_eq (w : W) (p : Ppu) (h : w.key = false) : put w p = app w (encPpu p) := by
  simp [put, encPpu, u8_eq, b_eq, u64_eq, time_eq, u64s_eq, put_memories_eq, put_registers_eq,
    put_lcd_eq, put_render_state_eq, put_sprite_state_eq, put_fifo_eq, h]

/-! The core lemmas on `Array.extract` rest on `Classical.choice`; these do not. -/

theorem extract_loop_toList (as : Array UInt8) (i j : Nat) (bs : Array UInt8)
    (hij : i + j = as.size) :
    (Array.extract.loop as i j bs).toList = bs.toList ++ as.toList.drop j := by
  induction i generalizing j bs with
  | zero =>
    have hj : as.toList.length ≤ j := by rw [Array.length_toList]; omega
    rw [List.drop_eq_nil_of_le hj, List.append_nil]
    unfold Array.extract.loop
    split <;> rfl
  | succ i ih =>
    have hlt : j < as.size := by omega
    have hl : j < as.toList.length := by rw [Array.length_toList]; exact hlt
    unfold Array.extract.loop
    rw [dif_pos hlt, List.drop_eq_getElem_cons hl]
    show (Array.extract.loop as i (j + 1) (bs.push as[j])).toList = _
    rw [ih (j + 1) (bs.push as[j]) (by omega), Array.toList_push, List.append_assoc]
    rfl

theorem extract_all (as : Array UInt8) : as.extract 0 (0 + as.size) = as := by
  apply Array.toList_inj.mp
  unfold Array.extract
  rw [Nat.zero_add, Nat.min_self]
  exact extract_loop_toList as as.size 0 _ (Nat.add_zero _)

theorem empty_append (b : ByteArray) : ByteArray.empty ++ b = b := by
  cases b with
  | mk d =>
    show ByteArray.copySlice ⟨d⟩ 0 ByteArray.empty ByteArray.empty.size d.size false = ⟨d⟩
    unfold ByteArray.copySlice
    apply congrArg ByteArray.mk
    show (#[] : Array UInt8).extract 0 0 ++ d.extract 0 (0 + d.size)
      ++ (#[] : Array UInt8).extract (0 + min d.size (d.size - 0)) 0 = d
    have h0 : ∀ k, (#[] : Array UInt8).extract k 0 = #[] := by
      intro k
      unfold Array.extract
      rw [Nat.zero_min]
      show Array.extract.loop #[] (0 - k) k _ = _
      rw [Nat.zero_sub]
      unfold Array.extract.loop
      split <;> rfl
    rw [h0, h0, extract_all, Array.empty_append, Array.append_empty]

theorem save_state_eq (p : Ppu) (out : ByteArray) :
    Ppu.save_state p out = out ++ ⟨(encPpu p).toArray⟩ := by
  unfold Ppu.save_state
  rw [put_eq _ _ rfl]
  simp [app, ByteArray.empty, ByteArray.emptyWithCapacity]

/-! ## What the encoding needs of a PPU -/

/-- The pipeline: the array sizes the reader assumes and the counters it checks. -/
structure WellFormedFifo (f : Fifo) : Prop where
  q_due : f.q_due.size = 16
  q_kind : f.q_kind.size = 16
  q_val : f.q_val.size = 16
  q_n : f.q_n ≤ 16
  n_vis : f.n_vis ≤ 10
  vis_idx : f.vis_idx.size = 10
  vis_x : f.vis_x.size = 10
  vis_y : f.vis_y.size = 10
  obj_data : f.obj_data.size = 2
  cur_data : f.cur_data.size = 2
  oam_old : f.oam_old.size = 160
  bg_px : f.bg_px.size = 8
  bg_pal : f.bg_pal.size = 8
  bg_pri : f.bg_pri.size = 8
  bg_read : f.bg_read ≤ 7
  bg_size : f.bg_size ≤ 8
  ob_px : f.ob_px.size = 8
  ob_pal : f.ob_pal.size = 8
  ob_pri : f.ob_pri.size = 8
  ob_order : f.ob_order.size = 8
  ob_read : f.ob_read ≤ 7
  ob_size : f.ob_size ≤ 8

/-- The sizes of the chip's arrays. -/
structure WellFormedCore (p : Core) : Prop where
  vram : p.vram.size = 0x2000 ∨ p.vram.size = 0x4000
  oam : p.oam.size = 160
  extra_oam : p.extra_oam.size = 96
  bg_pal : p.bg_pal.size = 64
  obj_pal : p.obj_pal.size = 64
  dmg_colors : p.dmg_colors.size = 12
  bg_palette : p.bg_palette.size = 32
  sp_palette : p.sp_palette.size = 32
  ev : p.ev.size = 8
  sp_x : p.sp_x.size = 11
  sp_oampos : p.sp_oampos.size = 11
  sp_line : p.sp_line.size = 11
  sp_attrib : p.sp_attrib.size = 11
  sp_word : p.sp_word.size = 11
  oam_buf : p.oam_buf.size = 80
  oam_lsbuf : p.oam_lsbuf.size = 40
  sprite_map : p.sprite_map.size = 1440
  sprite_num : p.sprite_num.size = 144
  pend_px : p.pend_px.size = 32

/-- Exactly what the save/load round trip needs. The registers, clocks, flags, `chip`, `cgb` and
`state` may have any value. -/
structure WellFormed (p : Ppu) : Prop extends WellFormedCore p.toCore where
  fifo : WellFormedFifo p.fifo

/-! ## The reader reads the encoding back -/

theorem chip_of_code (c : Chip) : chip_of (chip_code c) = some c := by cases c <;> rfl

theorem pstate_lt (s : PState) : ¬ (pstate_code s).toNat ≥ 23 := by cases s <;> decide

theorem pstate_get (s : PState) : PSTATES.getD (pstate_code s).toNat .M2Ly0 = s := by
  cases s <;> rfl

/-- One step of a reader's `do` block. -/
local macro "step " h:term : tactic => `(tactic| (refine Reads.bind $h ?_; dsimp only))

theorem get_memories_reads (p q : Ppu) (h : WellFormedCore p.toCore) :
    Reads (get_memories q) (encMemories p)
      { q with vram := p.vram, oam := p.oam, extra_oam := p.extra_oam, bg_pal := p.bg_pal,
               obj_pal := p.obj_pal, dmg_colors := p.dmg_colors, bg_palette := p.bg_palette,
               sp_palette := p.sp_palette } := by
  unfold get_memories encMemories
  step (u32_reads _)
  have hn : (p.vram.size.toUInt32 != 0x2000 && p.vram.size.toUInt32 != 0x4000) = false := by
    rcases h.vram with e | e <;> rw [e] <;> rfl
  have ht : p.vram.size.toUInt32.toNat = p.vram.size := by
    rcases h.vram with e | e <;> rw [e] <;> rfl
  rw [if_neg (by rw [hn]; decide)]
  step (bytes_reads ht.symm)
  step (bytes_reads h.oam)
  step (bytes_reads h.extra_oam)
  step (bytes_reads h.bg_pal)
  step (bytes_reads h.obj_pal)
  step (many_reads u16_reads h.dmg_colors)
  step (many_reads u16_reads h.bg_palette)
  step (many_reads u16_reads h.sp_palette)
  exact Reads.pure' rfl

theorem get_registers_reads (p q : Ppu) :
    Reads (get_registers q) (encRegisters p)
      { q with io_lcdc := p.io_lcdc, io_stat := p.io_stat, io_scy := p.io_scy, io_scx := p.io_scx,
               io_lyc := p.io_lyc, io_dma := p.io_dma, io_bgp := p.io_bgp, io_obp0 := p.io_obp0,
               io_obp1 := p.io_obp1, io_wy := p.io_wy, io_wx := p.io_wx, io_vbk := p.io_vbk,
               io_bcps := p.io_bcps, io_ocps := p.io_ocps, io_opri := p.io_opri,
               vram_bank := p.vram_bank } := by
  unfold get_registers encRegisters
  repeat step (u8_reads _)
  exact Reads.pure' rfl

theorem get_lcd_reads (p q : Ppu) (h : WellFormedCore p.toCore) :
    Reads (get_lcd q) (encLcd p)
      { q with stat_reg := p.stat_reg, ev := p.ev, ev_ly := p.ev_ly, ev_next := p.ev_next,
               next_m0_time := p.next_m0_time, ms_lyc := p.ms_lyc, ms_stat := p.ms_stat,
               lyc_time := p.lyc_time, lyc_src := p.lyc_src, lyc_stat_src := p.lyc_stat_src,
               lyc_cur := p.lyc_cur, lyc_stat_cur := p.lyc_stat_cur, ly := p.ly,
               ly_time := p.ly_time, ds := p.ds } := by
  unfold get_lcd encLcd
  step (u8_reads _)
  step (many_reads u64_reads h.ev)
  step (u64_reads _)
  step (u64_reads _)
  step (u64_reads _)
  step (u8_reads _)
  step (u8_reads _)
  step (u64_reads _)
  step (u8_reads _)
  step (u8_reads _)
  step (u8_reads _)
  step (u8_reads _)
  step (u8_reads _)
  step (u64_reads _)
  step (b_reads _)
  exact Reads.pure' rfl

theorem get_render_state_reads (p q : Ppu) :
    Reads (get_render_state q) (encRender p)
      { q with state := p.state, now := p.now, last_m0_time := p.last_m0_time, cycles := p.cycles,
               tileword := p.tileword, ntileword := p.ntileword, lcdc := p.lcdc, scy := p.scy,
               scx := p.scx, wy := p.wy, wy2 := p.wy2, wx := p.wx,
               win_draw_state := p.win_draw_state, wscx := p.wscx, win_ypos := p.win_ypos,
               reg0 := p.reg0, reg1 := p.reg1, attrib := p.attrib, nattrib := p.nattrib,
               xpos := p.xpos, endx := p.endx, we_master := p.we_master } := by
  unfold get_render_state encRender
  step (u8_reads _)
  rw [if_neg (pstate_lt _)]
  step (u64_reads _)
  step (u64_reads _)
  step (i64_reads _)
  step (u32_reads _)
  step (u32_reads _)
  repeat step (u8_reads _)
  step (b_reads _)
  refine Reads.pure' ?_
  rw [pstate_get]

theorem get_sprite_state_reads (p q : Ppu) (h : WellFormedCore p.toCore) :
    Reads (get_sprite_state q) (encSprites p)
      { q with sp_x := p.sp_x, sp_oampos := p.sp_oampos, sp_line := p.sp_line,
               sp_attrib := p.sp_attrib, sp_word := p.sp_word, next_sprite := p.next_sprite,
               current_sprite := p.current_sprite, fb_line := p.fb_line, oam_buf := p.oam_buf,
               oam_lsbuf := p.oam_lsbuf, oam_lu := p.oam_lu,
               oam_last_change := p.oam_last_change, large_sprites_src := p.large_sprites_src,
               sprite_map := p.sprite_map, sprite_num := p.sprite_num } := by
  unfold get_sprite_state encSprites
  step (bytes_reads h.sp_x)
  step (bytes_reads h.sp_oampos)
  step (bytes_reads h.sp_line)
  step (bytes_reads h.sp_attrib)
  step (many_reads u32_reads h.sp_word)
  step (u8_reads _)
  step (u8_reads _)
  step (u8_reads _)
  step (bytes_reads h.oam_buf)
  step (many_reads b_reads h.oam_lsbuf)
  step (u64_reads _)
  step (u8_reads _)
  step (b_reads _)
  step (bytes_reads h.sprite_map)
  step (bytes_reads h.sprite_num)
  exact Reads.pure' rfl

theorem get_window_reads (g f : Fifo) (h : WellFormedFifo g) :
    Reads (get_fifo_window_objects f) (encWindow g)
      { f with wy_triggered := g.wy_triggered, wx_triggered := g.wx_triggered,
               window_y := g.window_y, window_tile_x := g.window_tile_x,
               window_is_being_fetched := g.window_is_being_fetched,
               cgb_wx_glitch := g.cgb_wx_glitch,
               disable_window_pixel_insertion_glitch := g.disable_window_pixel_insertion_glitch,
               insert_bg_pixel := g.insert_bg_pixel, win_pending := g.win_pending,
               win_start_req := g.win_start_req, n_vis := g.n_vis, vis_idx := g.vis_idx,
               vis_x := g.vis_x, vis_y := g.vis_y, obj_tile := g.obj_tile,
               obj_flags := g.obj_flags, obj_addr := g.obj_addr, obj_data := g.obj_data,
               during_object_fetch := g.during_object_fetch,
               object_fetch_aborted := g.object_fetch_aborted } := by
  unfold get_fifo_window_objects encWindow
  step (b_reads _)
  step (b_reads _)
  step (u8_reads _)
  step (u8_reads _)
  step (b_reads _)
  step (b_reads _)
  step (b_reads _)
  step (b_reads _)
  step (u8_reads _)
  step (b_reads _)
  step (u8_reads _)
  rw [if_neg (UInt8.not_lt.mpr h.n_vis)]
  step (bytes_reads h.vis_idx)
  step (bytes_reads h.vis_x)
  step (bytes_reads h.vis_y)
  step (u8_reads _)
  step (u8_reads _)
  step (u16_reads _)
  step (bytes_reads h.obj_data)
  step (b_reads _)
  step (b_reads _)
  exact Reads.pure' rfl

theorem get_pipeline_reads (g f : Fifo) (h : WellFormedFifo g) :
    Reads (get_fifo_pipeline f) (encPipeline g)
      { f with fetcher_state := g.fetcher_state, tile_index_addr := g.tile_index_addr,
               tile_data_addr := g.tile_data_addr, cur_tile := g.cur_tile, cur_attr := g.cur_attr,
               cur_data := g.cur_data, last_tileset := g.last_tileset,
               data_for_sel_glitch := g.data_for_sel_glitch, dma_t0 := g.dma_t0,
               oam_old := g.oam_old, scan_y := g.scan_y, scan_x := g.scan_x, bg_px := g.bg_px,
               bg_pal := g.bg_pal, bg_pri := g.bg_pri, bg_read := g.bg_read,
               bg_size := g.bg_size, ob_px := g.ob_px, ob_pal := g.ob_pal, ob_pri := g.ob_pri,
               ob_order := g.ob_order, ob_read := g.ob_read, ob_size := g.ob_size, m3 := g.m3,
               step := g.step, wait := g.wait, position_in_line := g.position_in_line,
               lcd_x := g.lcd_x,
               line_has_fractional_scrolling := g.line_has_fractional_scrolling,
               last_color := g.last_color, m3_end := g.m3_end } := by
  unfold get_fifo_pipeline encPipeline
  step (u8_reads _)
  step (u16_reads _)
  step (u16_reads _)
  step (u8_reads _)
  step (u8_reads _)
  step (bytes_reads h.cur_data)
  step (b_reads _)
  step (u8_reads _)
  step (u64_reads _)
  step (bytes_reads h.oam_old)
  step (u8_reads _)
  step (u8_reads _)
  step (bytes_reads h.bg_px)
  step (bytes_reads h.bg_pal)
  step (many_reads b_reads h.bg_pri)
  step (u8_reads _)
  step (u8_reads _)
  step (bytes_reads h.ob_px)
  step (bytes_reads h.ob_pal)
  step (many_reads b_reads h.ob_pri)
  step (bytes_reads h.ob_order)
  step (u8_reads _)
  step (u8_reads _)
  step (b_reads _)
  step (u8_reads _)
  step (u16_reads _)
  step (u8_reads _)
  step (u8_reads _)
  step (b_reads _)
  step (u16_reads _)
  step (u16_reads _)
  have h1 : ¬ g.bg_read > 7 := UInt8.not_lt.mpr h.bg_read
  have h2 : ¬ g.bg_size > 8 := UInt8.not_lt.mpr h.bg_size
  have h3 : ¬ g.ob_read > 7 := UInt8.not_lt.mpr h.ob_read
  have h4 : ¬ g.ob_size > 8 := UInt8.not_lt.mpr h.ob_size
  rw [if_neg (by simp only [h1, h2, h3, h4, decide_false, Bool.or_self]; decide)]
  exact Reads.pure' rfl

theorem get_fifo_reads (g f : Fifo) (h : WellFormedFifo g) :
    Reads (get_fifo f) (encFifo g) g := by
  unfold get_fifo encFifo
  step (u64_reads _)
  step (u8_reads _)
  step (u16_reads _)
  step (b_reads _)
  step (u8_reads _)
  step (u8_reads _)
  step (u8_reads _)
  step (u8_reads _)
  step (u8_reads _)
  step (u8_reads _)
  step (u8_reads _)
  step (u8_reads _)
  step (many_reads u64_reads h.q_due)
  step (bytes_reads h.q_kind)
  step (bytes_reads h.q_val)
  step (u8_reads _)
  rw [if_neg (UInt8.not_lt.mpr h.q_n)]
  step (u8_reads _)
  step (b_reads _)
  step (b_reads _)
  step (b_reads _)
  step (b_reads _)
  step (b_reads _)
  step (get_window_reads g _ h)
  rw [List.append_nil]
  exact get_pipeline_reads g _ h

theorem get_reads (p q : Ppu) (h : WellFormed p) : Reads (get q) (encPpu p) p := by
  have hc := h.toWellFormedCore
  unfold get encPpu
  step (u8_reads _)
  rw [chip_of_code]
  dsimp only
  step (b_reads _)
  step (b_reads _)
  step (b_reads _)
  step (b_reads _)
  step (b_reads _)
  step (b_reads _)
  step (u64_reads _)
  step (u8_reads _)
  step (get_memories_reads p _ hc)
  step (get_registers_reads p _)
  step (get_lcd_reads p _ hc)
  step (get_render_state_reads p _)
  step (get_sprite_state_reads p _ hc)
  step (u8_reads _)
  step (u64_reads _)
  step (b_reads _)
  step (b_reads _)
  step (b_reads _)
  step (u64_reads _)
  step (many_reads u64_reads hc.pend_px)
  step (u8_reads _)
  step (get_fifo_reads p.fifo _ h.fifo)
  exact Reads.pure' rfl

/-! ## The round trip -/

/-- Loading what `save_state` wrote, into any PPU, gives back the saved one and consumes it all
(`load_state` refuses a state with `r717_pixels` set, more than 32 queued pixels or a value
`in_bounds` refuses; the console makes none of these). -/
theorem load_save (p q : Ppu) (h : WellFormed p) (hr : p.r717_pixels = false)
    (hp : p.pend_n ≤ 32)
    (hb : Ppu.in_bounds p = true)
    (ht : Ppu.times_ok p = true) :
    Ppu.load_state q (Ppu.save_state p .empty) 0
      = some (p, (Ppu.save_state p .empty).size) := by
  have e : Ppu.save_state p .empty = ⟨(encPpu p).toArray⟩ := by
    rw [save_state_eq, empty_append]
  have := get_reads p q h [] []
  simp only [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add] at this
  rw [e]
  unfold Ppu.load_state
  rw [this]
  have hn : ¬ p.pend_n > 32 := UInt8.not_lt.mpr hp
  simp [ByteArray.size, hr, hn, hb, ht]

/-- The result of loading a saved state does not depend on the PPU it is loaded into. -/
theorem load_save_independent (p q q' : Ppu) (h : WellFormed p) (hr : p.r717_pixels = false)
    (hp : p.pend_n ≤ 32)
    (hb : Ppu.in_bounds p = true)
    (ht : Ppu.times_ok p = true) :
    Ppu.load_state q (Ppu.save_state p .empty) 0
      = Ppu.load_state q' (Ppu.save_state p .empty) 0 := by
  rw [load_save p q h hr hp hb ht, load_save p q' h hr hp hb ht]

/-- A state `load_state` accepts has `r717_pixels` off, at most 32 queued pixels and passes
`in_bounds`. -/
theorem load_accepts (p : Ppu) (bytes : ByteArray) (at_ : Nat) (q : Ppu) (n : Nat)
    (h : Ppu.load_state p bytes at_ = some (q, n)) : q.r717_pixels = false ∧ q.pend_n ≤ 32 ∧ Ppu.in_bounds q = true
      ∧ Ppu.times_ok q = true := by
  unfold Ppu.load_state at h
  split at h
  · rename_i q' n' _
    split at h
    · cases h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      simp only [Bool.or_eq_true, not_or, decide_eq_true_eq, Bool.not_eq_true'] at hc
      rw [← h.1]
      exact ⟨Bool.eq_false_iff.mpr hc.1.1.1, UInt8.not_lt.mp hc.1.1.2, by simpa using hc.1.2,
        by simpa using hc.2⟩
  · cases h

/-- A state `load_state` accepts has `r717_pixels` off. -/
theorem load_r717 (p : Ppu) (bytes : ByteArray) (at_ : Nat) (q : Ppu) (n : Nat)
    (h : Ppu.load_state p bytes at_ = some (q, n)) : q.r717_pixels = false :=
  (load_accepts p bytes at_ q n h).1

/-! ### A fresh PPU is well formed -/

theorem size_set_bytes (b : ByteArray) (i : Nat) (v : UInt8) : (b.set! i v).size = b.size := by
  cases b
  simp [ByteArray.set!, ByteArray.size]

theorem size_bytes (n : Nat) (v : UInt8) : (Ratboy.Ppu.bytes n v).size = n := by
  simp [Ratboy.Ppu.bytes, ByteArray.size]

section Palettes
open Ratboy.Ppu.Palette

theorem set_dmg_wf (p : Core) (which data : UInt8) (h : WellFormedCore p) :
    WellFormedCore (set_dmg p which data) := by
  have go_wf : ∀ fuel i q, WellFormedCore q → WellFormedCore (set_dmg.go which data fuel i q) := by
    intro fuel
    induction fuel with
    | zero => intro i q hq; exact hq
    | succ n ih =>
      intro i q hq
      unfold set_dmg.go
      split
      · apply ih
        split
        · exact { hq with bg_palette := by simpa using hq.bg_palette }
        · exact { hq with sp_palette := by simpa using hq.sp_palette }
        · exact { hq with sp_palette := by simpa using hq.sp_palette }
      · exact hq
  exact go_wf 4 0 p h

theorem refresh_cgb_wf (fuel i : Nat) (p : Core) (h : WellFormedCore p) :
    WellFormedCore (refresh_cgb fuel i p) := by
  induction fuel generalizing i p with
  | zero => exact h
  | succ n ih =>
    unfold refresh_cgb
    split
    · apply ih
      exact { h with bg_palette := by simpa using h.bg_palette,
                     sp_palette := by simpa using h.sp_palette }
    · exact h

theorem refresh_palettes_wf (p : Core) (h : WellFormedCore p) :
    WellFormedCore (refresh_palettes p) := by
  unfold refresh_palettes
  split
  · exact refresh_cgb_wf _ _ _ h
  · exact set_dmg_wf _ _ _ (set_dmg_wf _ _ _ (set_dmg_wf _ _ _ h))

theorem power_on_bg_wf (fuel i : Nat) (p : Core) (h : WellFormedCore p) :
    WellFormedCore (power_on_bg fuel i p) := by
  induction fuel generalizing i p with
  | zero => exact h
  | succ n ih =>
    unfold power_on_bg
    split
    · exact ih _ _ { h with bg_pal := by simpa [size_set_bytes] using h.bg_pal }
    · exact h

theorem power_on_dmg_wf (fuel i : Nat) (p : Core) (h : WellFormedCore p) :
    WellFormedCore (power_on_dmg fuel i p) := by
  induction fuel generalizing i p with
  | zero => exact h
  | succ n ih =>
    unfold power_on_dmg
    split
    · exact ih _ _ { h with dmg_colors := by simpa using h.dmg_colors }
    · exact h

/-- The DMG registers copied into the palette memory. -/
theorem dmg_regs_wf (p : Core) (h : WellFormedCore p) :
    WellFormedCore (if !p.cgb then
      { p with bg_pal := p.bg_pal.set! 0 p.io_bgp,
               obj_pal := (p.obj_pal.set! 0 p.io_obp0).set! 1 p.io_obp1 }
    else p) := by
  split
  · exact { h with
      bg_pal := by simpa [size_set_bytes] using h.bg_pal,
      obj_pal := by simpa [size_set_bytes] using h.obj_pal }
  · exact h

theorem power_on_palettes_wf (p : Core) (h : WellFormedCore p) :
    WellFormedCore (power_on_palettes p) :=
  refresh_palettes_wf _ (dmg_regs_wf _ (power_on_dmg_wf 12 0 _ (power_on_bg_wf 64 0 p h)))

end Palettes

theorem wellFormedFifo_new : WellFormedFifo Fifo.new := by
  constructor <;> first | rfl | decide

theorem wellFormed_with_chip (chip : Chip) : WellFormed (Ppu.with_chip chip) := by
  unfold Ppu.with_chip
  refine { toWellFormedCore := power_on_palettes_wf _ ?_, fifo := wellFormedFifo_new }
  constructor <;> dsimp only <;> (try simp only [size_bytes, Array.size_replicate])
  cases chip <;> simp

/-- A PPU fresh from power-on is well formed. -/
theorem wellFormed_power_on (cgb : Bool) : WellFormed (Ppu.power_on cgb) :=
  wellFormed_with_chip _

end Ratboy.Ppu.State
