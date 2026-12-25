/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.LinkRender
import RatboyModel.Ppu.LinkRenderLoops
/-! The formal link of the state functions of `crates/ppu/src/render.rt` (`Tile`, `LoadSprites`,
`StartWindowDraw`): the model of `Ppu/Render.lean` is equal to the exported
`specs/PpuRender.antt`, under bounds that keep the model's machine words from wrapping. -/

namespace Ratboy.Ppu.LinkRenderStates

open Ratboy.Ppu Ratboy.Ppu.PortLink Ratboy.Ppu.Render
open RatboyModel.Spec
open RatboyModel.Prelude
open Ratboy.Ppu.LinkRender
open Ratboy.Ppu.LinkRenderLoops
open Ratboy.Ppu.LinkCore (bit_ne bit_eq u8_beq)
open Ratboy.Ppu.LinkLcd (nblt nble nbeq intAdd_eq intSub_eq)
open Ratboy.Ppu.LinkPalette (at_bytes bytes_set!)

/-! ## What the pixel steps keep -/

/-- The fields that no pixel step writes. -/
def glob (p : Core) : UInt8 × UInt64 × Bool × Bool × UInt64 × Int64 × UInt8 × UInt8 × UInt8 × ByteArray :=
  (p.ly, p.ly_time, p.ds, p.cgb, p.now, p.cycles, p.next_sprite, p.current_sprite, p.endx, p.sp_x)

theorem shift_loop_glob (x : Int32) : ∀ (fuel : Nat) (i : Int32) (p : Core),
    glob (shift_loop x fuel i p) = glob p
  | 0, _, _ => rfl
  | f + 1, i, p => by
    rw [shift_loop]
    split
    · exact shift_loop_glob x f _ _
    · rfl

theorem mix_loop_glob (x : Int32) : ∀ (fuel : Nat) (i : Int32) (p : Core) (a : UInt32) (b : UInt8)
    (c : UInt32), glob (mix_loop x fuel i p a b c).1 = glob p
  | 0, _, _, _, _, _ => rfl
  | f + 1, i, p, a, b, c => by
    rw [mix_loop]
    split
    · exact mix_loop_glob x f _ _ _ _ _
    · rfl

theorem mix_sprites_glob (p : Core) (f x : Int32) (tw : UInt32) (bg : UInt16) :
    glob (mix_sprites p f x tw bg).1 = glob p := by
  have k := mix_loop_glob x (f.toInt.toNat + 1) f p 0 0 0xFF
  unfold mix_sprites
  dsimp only
  repeat' split
  all_goals exact k

theorem push_glob (p : Core) (x y : UInt32) (c : UInt16) : glob (p.push_pixel x y c) = glob p := by
  unfold Core.push_pixel
  split <;> rfl

theorem window_glob (p : Core) : glob (loops_plot_window p) = glob p := by
  unfold loops_plot_window
  dsimp only
  repeat' split
  all_goals rfl

theorem rest_glob (q : Core) (x : Int32) (tw : UInt32) : glob (loops_plot_rest q x tw) = glob q := by
  unfold loops_plot_rest
  dsimp only
  generalize (tw &&& if (q.lcdc &&& 1 != 0 || q.cgb) = true then 3 else 0) = d
  generalize q.bg_palette[d.toNat + (q.attrib &&& 7).toNat * 4]! = px
  split
  · exact shift_loop_glob _ _ _ _
  · have m : ∀ (c : Prop) [Decidable c],
        glob (if c then mix_sprites q (q.next_sprite.toNat.toInt32 - 1) x d px else (q, px)).1
          = glob q := by
      intro c _
      split
      · exact mix_sprites_glob _ _ _ _ _
      · rfl
    split
    · rw [push_glob]; exact m _
    · exact m _

theorem plot_glob (p : Core) : glob (plot_pixel p) = glob p := by
  rw [loops_plot_pixel_eq]
  show glob (loops_plot_rest (loops_plot_window p) _ _) = _
  rw [rest_glob, window_glob]

theorem plot_n_glob : ∀ (n : Nat) (p : Core), glob (plot_n n p) = glob p
  | 0, _ => rfl
  | n + 1, p => by rw [plot_n, plot_n_glob n, plot_glob]

theorem check_win_glob (p : Core) :
    glob (check_win p).1 = glob p ∧ (check_win p).1.xpos = p.xpos := by
  unfold check_win
  dsimp only
  repeat' split
  all_goals exact ⟨rfl, rfl⟩

/-- The `xpos_end` hypotheses, and a budget that is not negative. -/
structure Base (p : Core) : Prop where
  c : 0 ≤ p.cycles.toInt
  ly : p.ly.toNat ≤ 154
  m2 : (next_m2_time p).toNat < p.now.toNat + 9223372036854775808

theorem Base.of_glob {p q : Core} (h : Base p) (g : glob q = glob p) : Base q := by
  simp only [glob, Prod.mk.injEq] at g
  obtain ⟨a, b, d, e, f, k, _⟩ := g
  have n : next_m2_time q = next_m2_time p := by
    unfold next_m2_time Lycnt.line_time Render.shl_ds we_master_check_ly0
    rw [a, b, d, e]
  exact ⟨k ▸ h.c, a ▸ h.ly, by rw [n, f]; exact h.m2⟩

theorem Base.of_glob_except {p q : Core} (h : Base p)
    (g : q.ly = p.ly ∧ q.ly_time = p.ly_time ∧ q.ds = p.ds ∧ q.cgb = p.cgb ∧ q.now = p.now ∧
      q.cycles = p.cycles) : Base q := by
  obtain ⟨a, b, d, e, f, k⟩ := g
  have n : next_m2_time q = next_m2_time p := by
    unfold next_m2_time Lycnt.line_time Render.shl_ds we_master_check_ly0
    rw [a, b, d, e]
  exact ⟨k ▸ h.c, a ▸ h.ly, by rw [n, f]; exact h.m2⟩

/-! ## Small links -/

theorem next_call_small (p : Core) (c : Int64) (s : PState) (h : 0 ≤ p.cycles.toInt)
    (h0 : 0 ≤ c.toInt) (h1 : c.toInt ≤ 1000000) :
    absCore (next_call p c s) = PpuRender.next_call (absCore p) c.toInt (absPState s) := by
  have := i64_range p.cycles
  exact next_call_link p c s (by omega) (by omega)

theorem next_call_one (p : Core) (s : PState) (h : 0 ≤ p.cycles.toInt) :
    absCore (next_call p 1 s) = PpuRender.next_call (absCore p) (Int.ofNat 1) (absPState s) := by
  have o : (1 : Int64).toInt = 1 := by decide
  rw [next_call_small p 1 s h (by rw [o]; omega) (by rw [o]; omega), o]
  rfl

theorem next_call_two (p : Core) (s : PState) (h : 0 ≤ p.cycles.toInt) :
    absCore (next_call p 2 s) = PpuRender.next_call (absCore p) (Int.ofNat 2) (absPState s) := by
  have o : (2 : Int64).toInt = 2 := by decide
  rw [next_call_small p 2 s h (by rw [o]; omega) (by rw [o]; omega), o]
  rfl

theorem end_of_tile_base (p : Core) (b : Base p) :
    absCore (end_of_tile p) = PpuRender.end_of_tile (absCore p) := by
  have := b.c
  exact end_of_tile_link p (by omega) b.ly b.m2

theorem xpos_end_base (p : Core) (b : Base p) :
    absCore (xpos_end p) = PpuRender.xpos_end (absCore p) :=
  xpos_end_link p b.ly b.m2

theorem x168 (x : UInt8) : (x.toUInt32 == XPOS_END) = Nat.beq x.toNat 168 := by
  rw [loops_u32_beq, UInt8.toNat_toUInt32]; rfl

theorem oam_at_link (p : Core) (i : Nat) :
    (Render.oam_at p i).toNat = PpuRender.oam_at (absCore p) i := by
  have o : PpuPalette.at (absCore p).oam i = (p.oam.get! i).toNat := at_bytes _ _
  have e : (absCore p).oam_dma = p.oam_dma := rfl
  have g : decide (i ≥ 160) = Nat.ble 160 i := by rw [nble]
  unfold Render.oam_at
  simp only [PpuRender.oam_at]
  rw [o, e, ← g]
  cases (p.oam_dma || decide (i ≥ 160)) <;> rfl

/-! ## `plot_pixel_if_no_sprite`, then a test -/

theorem skip_at_glob : ∀ (k : Nat) (p : Core), (skip_sprites_at_x k p).current_sprite = p.current_sprite ∧
    (skip_sprites_at_x k p).endx = p.endx ∧ (skip_sprites_at_x k p).sp_x = p.sp_x ∧
    (skip_sprites_at_x k p).ly = p.ly ∧ (skip_sprites_at_x k p).ly_time = p.ly_time ∧
    (skip_sprites_at_x k p).ds = p.ds ∧ (skip_sprites_at_x k p).cgb = p.cgb ∧
    (skip_sprites_at_x k p).now = p.now ∧ (skip_sprites_at_x k p).cycles = p.cycles ∧
    (skip_sprites_at_x k p).next_sprite.toNat ≤ p.next_sprite.toNat + k
  | 0, _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩
  | k + 1, p => by
    rw [skip_sprites_at_x]
    split
    · have ih := skip_at_glob k { p with next_sprite := p.next_sprite + 1 }
      refine ⟨ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2.1, ih.2.2.2.2.2.1, ih.2.2.2.2.2.2.1,
        ih.2.2.2.2.2.2.2.1, ih.2.2.2.2.2.2.2.2.1, ?_⟩
      have h := ih.2.2.2.2.2.2.2.2.2
      have : (p.next_sprite + 1).toNat ≤ p.next_sprite.toNat + 1 := by
        rw [UInt8.toNat_add]; exact Nat.mod_le _ _
      exact Nat.le_trans h (by show (p.next_sprite + 1).toNat + k ≤ _; omega)
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega⟩

/-- What `plot_pixel_if_no_sprite` keeps. -/
structure Kept (p q : Core) : Prop where
  cur : q.current_sprite = p.current_sprite
  endx : q.endx = p.endx
  sp_x : q.sp_x = p.sp_x
  ns : q.next_sprite.toNat ≤ p.next_sprite.toNat + 11
  base : Base p → Base q

theorem kept_of_glob {p q : Core} (g : glob q = glob p) : Kept p q := by
  have b : Base p → Base q := fun h => h.of_glob g
  simp only [glob, Prod.mk.injEq] at g
  obtain ⟨_, _, _, _, _, _, n, c, e, s⟩ := g
  exact ⟨c, e, s, by rw [n]; omega, b⟩

theorem ifns_kept (p : Core) : Kept p (plot_pixel_if_no_sprite p) := by
  unfold plot_pixel_if_no_sprite
  split
  · split
    · have g := plot_glob (skip_sprites_at_x 11 p)
      have s := skip_at_glob 11 p
      obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ := s
      have k := kept_of_glob g
      refine ⟨k.cur.trans s1, k.endx.trans s2, k.sp_x.trans s3, ?_, fun h => k.base ?_⟩
      · have := k.ns
        simp only [glob, Prod.mk.injEq] at g
        rw [g.2.2.2.2.2.2.1]; exact s10
      · have n : next_m2_time (skip_sprites_at_x 11 p) = next_m2_time p := by
          unfold next_m2_time Lycnt.line_time Render.shl_ds we_master_check_ly0
          rw [s4, s5, s6, s7]
        exact ⟨s9 ▸ h.c, s4 ▸ h.ly, by rw [n, s8]; exact h.m2⟩
    · exact ⟨rfl, rfl, rfl, by omega, id⟩
  · exact kept_of_glob (plot_glob p)

theorem tile_inc_link (p : Core) (nx : PState) (b : Base p) (hx : p.xpos.toNat < 255)
    (hs : p.next_sprite.toNat < 245) :
    absCore (tile_inc p nx) = PpuRender.tile_inc (absCore p) (absPState nx) := by
  have k := ifns_kept p
  have l := plot_pixel_if_no_sprite_link p hs hx
  unfold Render.tile_inc PpuRender.tile_inc
  dsimp only
  rw [← l, x168]
  have ex : ∀ q : Core, (absCore q).xpos = q.xpos.toNat := fun _ => rfl
  rw [ex]
  generalize plot_pixel_if_no_sprite p = q at k ⊢
  have b' := k.base b
  cases Nat.beq q.xpos.toNat 168
  · exact next_call_one q nx b'.c
  · exact xpos_end_base q b'

theorem load_inc_link (p : Core) (nx : PState) (b : Base p) (hx : p.xpos.toNat < 255)
    (hs : p.next_sprite.toNat < 245) :
    absCore (load_inc p nx) = PpuRender.load_inc (absCore p) (absPState nx) := by
  have k := ifns_kept p
  have l := plot_pixel_if_no_sprite_link p hs hx
  unfold Render.load_inc PpuRender.load_inc
  dsimp only
  rw [← l, loops_u8_beq]
  have ex : ∀ q : Core, (absCore q).xpos = q.xpos.toNat := fun _ => rfl
  have ee : ∀ q : Core, (absCore q).endx = q.endx.toNat := fun _ => rfl
  rw [ex, ee]
  generalize plot_pixel_if_no_sprite p = q at k ⊢
  have b' := k.base b
  cases Nat.beq q.xpos.toNat q.endx.toNat
  · exact next_call_one q nx b'.c
  · exact end_of_tile_base q b'

theorem win_inc_link (p : Core) (nx : PState) (b : Base p) (hx : p.xpos.toNat < 255)
    (hs : p.next_sprite.toNat < 245) :
    absCore (win_inc p nx) = PpuRender.win_inc (absCore p) (absPState nx) := by
  have e : (absCore p).cgb = p.cgb := rfl
  unfold Render.win_inc
  simp only [PpuRender.win_inc]
  rw [e, win_en_link]
  cases (!PpuRender.win_en (absCore p) && p.cgb)
  · exact next_call_one p nx b.c
  · exact load_inc_link p nx b hx hs

/-! ## The window check in front of a state -/

/-- A state that starts with `check_win`. -/
theorem after_check_win (p : Core) (f : Core → Core) (F : PpuState.PpuCore → PpuState.PpuCore)
    (h : (check_win p).1 = (check_win p).1 → (check_win p).2 = false →
      absCore (f (check_win p).1) = F (absCore (check_win p).1)) :
    absCore (if (check_win p).2 then (check_win p).1 else f (check_win p).1) =
      (match PpuRender.check_win_result (absCore p) with
        | true => PpuRender.check_win (absCore p)
        | false => F (PpuRender.check_win (absCore p))) := by
  have l := check_win_link p
  rw [← l.1, ← l.2]
  cases e : (check_win p).2
  · exact h rfl e
  · rfl

/-- What `check_win` keeps. -/
theorem cw_keep (p : Core) (b : Base p) :
    Base (check_win p).1 ∧ (check_win p).1.xpos = p.xpos ∧
      (check_win p).1.next_sprite = p.next_sprite ∧ (check_win p).1.endx = p.endx := by
  have g := check_win_glob p
  have b' := b.of_glob g.1
  have g1 := g.1
  simp only [glob, Prod.mk.injEq] at g1
  exact ⟨b', g.2, g1.2.2.2.2.2.2.1, g1.2.2.2.2.2.2.2.2.1⟩

/-! ## Tile states -/

theorem tile_simple_link (p : Core) (nx : PState) (b : Base p) (hx : p.xpos.toNat < 255)
    (hs : p.next_sprite.toNat < 245) :
    absCore (tile_simple p nx) = PpuRender.tile_simple (absCore p) (absPState nx) := by
  have k := cw_keep p b
  exact after_check_win p (fun c => tile_inc c nx)
    (fun c => PpuRender.tile_inc c (absPState nx))
    (fun _ _ => tile_inc_link _ nx k.1 (by rw [k.2.1]; exact hx) (by rw [k.2.2.1]; exact hs))

theorem tile_f2_link (p : Core) (b : Base p) (hx : p.xpos.toNat < 255)
    (hs : p.next_sprite.toNat < 245) :
    absCore (tile_f2 p) = PpuRender.tile_f2 (absCore p) := by
  have k := cw_keep p b
  refine after_check_win p (fun c => tile_inc { c with reg0 := tile_byte c false } PState.Tile3)
    (fun c => PpuRender.tile_inc { c with reg0 := PpuRender.tile_byte c false } .PsTile3) ?_
  intro _ _
  generalize (check_win p).1 = c at k ⊢
  dsimp only
  have r : absCore { c with reg0 := tile_byte c false }
      = { absCore c with reg0 := PpuRender.tile_byte (absCore c) false } := by
    rw [← tile_byte_link]; rfl
  rw [← r]
  exact tile_inc_link { c with reg0 := tile_byte c false } _ (k.1.of_glob rfl)
    (show c.xpos.toNat < 255 by rw [k.2.1]; exact hx)
    (show c.next_sprite.toNat < 245 by rw [k.2.2.1]; exact hs)

theorem tile_f4_link (p : Core) (b : Base p) (hx : p.xpos.toNat < 255)
    (hs : p.next_sprite.toNat < 245) :
    absCore (tile_f4 p) = PpuRender.tile_f4 (absCore p) := by
  have k := cw_keep p b
  refine after_check_win p
    (fun c => tile_inc { c with ntileword := tile_word c.reg0 (tile_byte c true) c.nattrib } PState.Tile5)
    (fun c => PpuRender.tile_inc { c with ntileword :=
      (PpuRender.tile_word c.reg0 (PpuRender.tile_byte c true) c.nattrib) } .PsTile5) ?_
  intro _ _
  generalize (check_win p).1 = c at k ⊢
  dsimp only
  have r : absCore { c with ntileword := tile_word c.reg0 (tile_byte c true) c.nattrib }
      = { absCore c with ntileword := (PpuRender.tile_word (absCore c).reg0
          (PpuRender.tile_byte (absCore c) true) (absCore c).nattrib) } := by
    rw [← tile_byte_link]
    show _ = { absCore c with ntileword :=
      (PpuRender.tile_word c.reg0.toNat (tile_byte c true).toNat c.nattrib.toNat) }
    rw [← tile_word_link]; rfl
  rw [← r]
  exact tile_inc_link { c with ntileword := tile_word c.reg0 (tile_byte c true) c.nattrib } _
    (k.1.of_glob rfl) (show c.xpos.toNat < 255 by rw [k.2.1]; exact hx)
    (show c.next_sprite.toNat < 245 by rw [k.2.2.1]; exact hs)

/-! ## `LoadSprites` -/

theorem load_f0_link (p : Core) (b : Base p) :
    absCore (load_f0 p) = PpuRender.load_f0 (absCore p) := by
  have so : PpuPalette.at (absCore p).sp_oampos (cur p) = (p.sp_oampos.get! (cur p)).toNat :=
    at_bytes _ _
  unfold Render.load_f0 PpuRender.load_f0
  dsimp only
  rw [← cur_link, so, ← oam_at_link]
  exact next_call_one { p with reg1 := oam_at p ((p.sp_oampos.get! (cur p)).toNat + 2) } _ b.c

theorem load_f1_link (p : Core) (b : Base p) (hx : p.xpos.toNat < 255)
    (hs : p.next_sprite.toNat < 245) :
    absCore (load_f1 p) = PpuRender.load_f1 (absCore p) := by
  have k := cw_keep p b
  refine after_check_win p
    (fun c => load_inc { c with sp_attrib := (c.sp_attrib.set! (cur c)
      (oam_at c ((c.sp_oampos.get! (cur c)).toNat + 3))) } PState.Load2)
    (fun c => PpuRender.load_inc { c with sp_attrib := (List.set c.sp_attrib (PpuRender.cur c)
      (PpuRender.oam_at c (PpuPalette.at c.sp_oampos (PpuRender.cur c) + 3))) } .PsLoad2) ?_
  intro _ _
  generalize (check_win p).1 = c at k ⊢
  dsimp only
  have so : PpuPalette.at (absCore c).sp_oampos (cur c) = (c.sp_oampos.get! (cur c)).toNat :=
    at_bytes _ _
  have r : absCore { c with sp_attrib := (c.sp_attrib.set! (cur c)
        (oam_at c ((c.sp_oampos.get! (cur c)).toNat + 3))) }
      = { absCore c with sp_attrib := (List.set (absCore c).sp_attrib (PpuRender.cur (absCore c))
          (PpuRender.oam_at (absCore c)
            (PpuPalette.at (absCore c).sp_oampos (PpuRender.cur (absCore c)) + 3))) } := by
    rw [← cur_link, so, ← oam_at_link]
    have a : ∀ x : ByteArray, absCore { c with sp_attrib := x }
        = { absCore c with sp_attrib := PortLink.bytes x } := fun _ => rfl
    rw [a, bytes_set!]; rfl
  rw [← r]
  exact load_inc_link { c with sp_attrib := (c.sp_attrib.set! (cur c)
      (oam_at c ((c.sp_oampos.get! (cur c)).toNat + 3))) } _ (k.1.of_glob rfl)
    (show c.xpos.toNat < 255 by rw [k.2.1]; exact hx)
    (show c.next_sprite.toNat < 245 by rw [k.2.2.1]; exact hs)

theorem load_byte_link (p : Core) (high : Bool) (b : Base p) (hx : p.xpos.toNat < 255)
    (hs : p.next_sprite.toNat < 245) :
    absCore (load_byte p high) = PpuRender.load_byte (absCore p) high := by
  have k := cw_keep p b
  refine after_check_win p
    (fun c => if high then load_inc { c with reg1 := vram_at c (sprite_row_addr c + 1) } PState.Load5
      else load_inc { c with reg0 := vram_at c (sprite_row_addr c) } PState.Load3)
    (fun c => match high with
      | true => PpuRender.load_inc { c with reg1 :=
          (PpuRender.vram_at c (PpuRender.sprite_row_addr c + 1)) } .PsLoad5
      | false => PpuRender.load_inc { c with reg0 :=
          (PpuRender.vram_at c (PpuRender.sprite_row_addr c)) } .PsLoad3) ?_
  intro _ _
  generalize (check_win p).1 = c at k ⊢
  have hx' : c.xpos.toNat < 255 := by rw [k.2.1]; exact hx
  have hs' : c.next_sprite.toNat < 245 := by rw [k.2.2.1]; exact hs
  cases high
  · have r : absCore { c with reg0 := vram_at c (sprite_row_addr c) }
        = { absCore c with reg0 :=
            (PpuRender.vram_at (absCore c) (PpuRender.sprite_row_addr (absCore c))) } := by
      rw [← sprite_row_addr_link, ← LinkRender.vram_at_link]; rfl
    dsimp only
    rw [← r]
    exact load_inc_link { c with reg0 := vram_at c (sprite_row_addr c) } _ (k.1.of_glob rfl) hx' hs'
  · have r : absCore { c with reg1 := vram_at c (sprite_row_addr c + 1) }
        = { absCore c with reg1 :=
            (PpuRender.vram_at (absCore c) (PpuRender.sprite_row_addr (absCore c) + 1)) } := by
      rw [← sprite_row_addr_link, ← LinkRender.vram_at_link]; rfl
    dsimp only
    rw [← r]
    exact load_inc_link { c with reg1 := vram_at c (sprite_row_addr c + 1) } _ (k.1.of_glob rfl) hx' hs'

theorem load_f3_link (p : Core) (b : Base p) (hx : p.xpos.toNat < 255)
    (hs : p.next_sprite.toNat < 245) :
    absCore (load_f3 p) = PpuRender.load_f3 (absCore p) := by
  have k := cw_keep p b
  exact after_check_win p (fun c => load_inc c .Load4)
    (fun c => PpuRender.load_inc c .PsLoad4)
    (fun _ _ => load_inc_link _ .Load4 k.1 (by rw [k.2.1]; exact hx) (by rw [k.2.2.1]; exact hs))

/-- The specification's. -/
def spec_join (q : PpuState.PpuCore) : PpuState.PpuCore :=
  let k := PpuRender.cur q
  let same := Nat.beq k q.next_sprite
  let entry := (match same with | true => k | false => (q.next_sprite - 1))
  let r := (match same with
    | true => { q with next_sprite := ((q.next_sprite + 1) % 256) }
    | false => { q with sp_x := List.set q.sp_x entry (PpuPalette.at q.sp_x k),
                        sp_oampos := List.set q.sp_oampos entry (PpuPalette.at q.sp_oampos k),
                        sp_line := List.set q.sp_line entry (PpuPalette.at q.sp_line k),
                        sp_attrib := List.set q.sp_attrib entry (PpuPalette.at q.sp_attrib k) })
  let s := { r with sp_word := (List.set r.sp_word entry
                (PpuRender.tile_word r.reg0 r.reg1 (PpuPalette.at r.sp_attrib entry))) }
  { s with sp_x := List.set s.sp_x entry s.xpos }

/- The last two writes of `join`, over any state. -/
def put (r : Core) (entry : Nat) : Core :=
  let s := { r with sp_word := (r.sp_word.set! entry
                (tile_word r.reg0 r.reg1 (r.sp_attrib.get! entry))) }
  { s with sp_x := s.sp_x.set! entry s.xpos }

theorem join_tail (r : Core) (entry : Nat) :
    absCore (put r entry)
      = (let q := absCore r
         let s := { q with sp_word := (List.set q.sp_word entry
                      (PpuRender.tile_word q.reg0 q.reg1 (PpuPalette.at q.sp_attrib entry))) }
         { s with sp_x := List.set s.sp_x entry s.xpos }) := by
  unfold put
  have a : PpuPalette.at (absCore r).sp_attrib entry = (r.sp_attrib.get! entry).toNat := at_bytes _ _
  have e0 : (absCore r).reg0 = r.reg0.toNat := rfl
  have e1 : (absCore r).reg1 = r.reg1.toNat := rfl
  dsimp only
  rw [a, e0, e1, ← tile_word_link]
  have w : (r.sp_word.set! entry (tile_word r.reg0 r.reg1 (r.sp_attrib.get! entry))).toList.map
        UInt32.toNat
      = (r.sp_word.toList.map UInt32.toNat).set entry
          (tile_word r.reg0 r.reg1 (r.sp_attrib.get! entry)).toNat :=
    Ratboy.Ppu.LinkPalette.map_set! UInt32.toNat _ _ _
  show { absCore r with
        sp_word := (r.sp_word.set! entry (tile_word r.reg0 r.reg1 (r.sp_attrib.get! entry))).toList.map
          UInt32.toNat,
        sp_x := PortLink.bytes (r.sp_x.set! entry r.xpos) } = _
  rw [w, bytes_set!]
  rfl

def jentry (p : Core) : Nat := if cur p == p.next_sprite.toNat then cur p else p.next_sprite.toNat - 1

def jmove (p : Core) : Core :=
  if cur p == p.next_sprite.toNat then { p with next_sprite := p.next_sprite + 1 }
  else
    { p with sp_x := p.sp_x.set! (jentry p) (p.sp_x.get! (cur p)),
             sp_oampos := p.sp_oampos.set! (jentry p) (p.sp_oampos.get! (cur p)),
             sp_line := p.sp_line.set! (jentry p) (p.sp_line.get! (cur p)),
             sp_attrib := p.sp_attrib.set! (jentry p) (p.sp_attrib.get! (cur p)) }

/-- The model's `load_f5` after the plot: the sprite moves to `jentry`. -/
def join (p : Core) : Core := put (jmove p) (jentry p)

theorem join_link (p : Core) (hs : p.next_sprite.toNat < 255) :
    absCore (join p) = spec_join (absCore p) := by
  have ec : (absCore p).next_sprite = p.next_sprite.toNat := rfl
  have nb : (cur p == p.next_sprite.toNat) = Nat.beq (cur p) p.next_sprite.toNat := by
    rw [nbeq]; rfl
  unfold join
  rw [join_tail]
  unfold spec_join jmove jentry
  dsimp only
  rw [← cur_link, ec, ← nb]
  cases e : (cur p == p.next_sprite.toNat)
  · simp only [Bool.false_eq_true, if_false]
    have h1 : PpuPalette.at (absCore p).sp_x (cur p) = (p.sp_x.get! (cur p)).toNat := at_bytes _ _
    have h2 : PpuPalette.at (absCore p).sp_oampos (cur p) = (p.sp_oampos.get! (cur p)).toNat :=
      at_bytes _ _
    have h3 : PpuPalette.at (absCore p).sp_line (cur p) = (p.sp_line.get! (cur p)).toNat :=
      at_bytes _ _
    have h4 : PpuPalette.at (absCore p).sp_attrib (cur p) = (p.sp_attrib.get! (cur p)).toNat :=
      at_bytes _ _
    rw [h1, h2, h3, h4]
    have a : ∀ x y z w : ByteArray,
        absCore { p with sp_x := x, sp_oampos := y, sp_line := z, sp_attrib := w }
          = { absCore p with sp_x := PortLink.bytes x, sp_oampos := PortLink.bytes y,
                             sp_line := PortLink.bytes z, sp_attrib := PortLink.bytes w } :=
      fun _ _ _ _ => rfl
    rw [a, bytes_set!, bytes_set!, bytes_set!, bytes_set!]
    rfl
  · simp only [if_true]
    have r : absCore { p with next_sprite := p.next_sprite + 1 }
        = { absCore p with next_sprite := ((p.next_sprite.toNat + 1) % 256) } := by
      have a : (p.next_sprite + 1).toNat = (p.next_sprite.toNat + 1) % 256 := UInt8.toNat_add _ _
      rw [← a]; rfl
    rw [r]

theorem load_f5_link (p : Core) (b : Base p) (hx : p.xpos.toNat < 255)
    (hs : p.next_sprite.toNat < 243) :
    absCore (load_f5 p) = PpuRender.load_f5 (absCore p) := by
  have k := cw_keep p b
  refine after_check_win p
    (fun c => let t := join (plot_pixel_if_no_sprite c)
      if t.xpos == t.endx then end_of_tile t else next_call t 1 PState.Tile5)
    (fun c => let t := spec_join (PpuRender.plot_pixel_if_no_sprite c)
      match Nat.beq t.xpos t.endx with
      | true => PpuRender.end_of_tile t
      | false => PpuRender.next_call t (Int.ofNat 1) .PsTile5) ?_
  intro _ _
  generalize (check_win p).1 = c at k ⊢
  have hx' : c.xpos.toNat < 255 := by rw [k.2.1]; exact hx
  have hs' : c.next_sprite.toNat < 243 := by rw [k.2.2.1]; exact hs
  have kp := ifns_kept c
  have ns := kp.ns
  have l := plot_pixel_if_no_sprite_link c (by omega) hx'
  have bq := kp.base k.1
  dsimp only
  rw [← l]
  have nsq : (plot_pixel_if_no_sprite c).next_sprite.toNat < 255 := by omega
  generalize plot_pixel_if_no_sprite c = q at bq nsq ⊢
  have jl := join_link q nsq
  have jg : Base (join q) := by
    refine bq.of_glob_except ?_
    unfold join put jmove
    dsimp only
    split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [← jl, loops_u8_beq]
  have ex : ∀ q : Core, (absCore q).xpos = q.xpos.toNat := fun _ => rfl
  have ee : ∀ q : Core, (absCore q).endx = q.endx.toNat := fun _ => rfl
  rw [ex, ee]
  generalize join q = t at jg ⊢
  cases Nat.beq t.xpos.toNat t.endx.toNat
  · exact next_call_one t _ jg.c
  · exact end_of_tile_base t jg

end Ratboy.Ppu.LinkRenderStates
