/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.Predict
/-! Frame lemmas: the renderer (`Render.update` and the functions below it), the x-position
prediction and the OAM reader never write the LCD-level fields of `Core` (`Core.lcdView`).

Method: `Core.kept` bundles the view with `wy2`, `next_m0_time` and, when `r717_pixels` is off, the
pixel queue. Every function under `Render.update` satisfies `(f p).kept = p.kept`. -/

namespace Ratboy.Ppu

/-- The `Core` fields the renderer only reads. -/
structure LcdView where
  chip : Chip
  cgb : Bool
  cgb_dmg : Bool
  cpu_halted : Bool
  oam_dma : Bool
  r717_pixels : Bool
  accessed_oam_row : UInt8
  cc : UInt64
  vram : ByteArray
  oam : ByteArray
  extra_oam : ByteArray
  bg_pal : ByteArray
  obj_pal : ByteArray
  dmg_colors : Array UInt16
  bg_palette : Array UInt16
  sp_palette : Array UInt16
  io_lcdc : UInt8
  io_stat : UInt8
  io_scy : UInt8
  io_scx : UInt8
  io_lyc : UInt8
  io_dma : UInt8
  io_bgp : UInt8
  io_obp0 : UInt8
  io_obp1 : UInt8
  io_wy : UInt8
  io_wx : UInt8
  io_vbk : UInt8
  io_bcps : UInt8
  io_ocps : UInt8
  io_opri : UInt8
  vram_bank : UInt8
  stat_reg : UInt8
  ev : Array UInt64
  ev_ly : UInt64
  ev_next : UInt64
  ms_lyc : UInt8
  ms_stat : UInt8
  lyc_time : UInt64
  lyc_src : UInt8
  lyc_stat_src : UInt8
  lyc_cur : UInt8
  lyc_stat_cur : UInt8
  ly : UInt8
  ly_time : UInt64
  ds : Bool
  lcdc : UInt8
  scy : UInt8
  scx : UInt8
  wy : UInt8
  wx : UInt8
  irq : UInt8
  irq_time : UInt64
  hdma_request : Bool
  hblank_edge : Bool
  vblank_edge : Bool
  off_cycles : UInt64

def Core.lcdView (p : Core) : LcdView where
  chip := p.chip
  cgb := p.cgb
  cgb_dmg := p.cgb_dmg
  cpu_halted := p.cpu_halted
  oam_dma := p.oam_dma
  r717_pixels := p.r717_pixels
  accessed_oam_row := p.accessed_oam_row
  cc := p.cc
  vram := p.vram
  oam := p.oam
  extra_oam := p.extra_oam
  bg_pal := p.bg_pal
  obj_pal := p.obj_pal
  dmg_colors := p.dmg_colors
  bg_palette := p.bg_palette
  sp_palette := p.sp_palette
  io_lcdc := p.io_lcdc
  io_stat := p.io_stat
  io_scy := p.io_scy
  io_scx := p.io_scx
  io_lyc := p.io_lyc
  io_dma := p.io_dma
  io_bgp := p.io_bgp
  io_obp0 := p.io_obp0
  io_obp1 := p.io_obp1
  io_wy := p.io_wy
  io_wx := p.io_wx
  io_vbk := p.io_vbk
  io_bcps := p.io_bcps
  io_ocps := p.io_ocps
  io_opri := p.io_opri
  vram_bank := p.vram_bank
  stat_reg := p.stat_reg
  ev := p.ev
  ev_ly := p.ev_ly
  ev_next := p.ev_next
  ms_lyc := p.ms_lyc
  ms_stat := p.ms_stat
  lyc_time := p.lyc_time
  lyc_src := p.lyc_src
  lyc_stat_src := p.lyc_stat_src
  lyc_cur := p.lyc_cur
  lyc_stat_cur := p.lyc_stat_cur
  ly := p.ly
  ly_time := p.ly_time
  ds := p.ds
  lcdc := p.lcdc
  scy := p.scy
  scx := p.scx
  wy := p.wy
  wx := p.wx
  irq := p.irq
  irq_time := p.irq_time
  hdma_request := p.hdma_request
  hblank_edge := p.hblank_edge
  vblank_edge := p.vblank_edge
  off_cycles := p.off_cycles

/-- What `Render.update` keeps. `pend` is `none` when the timing core queues pixels itself. -/
structure Kept where
  view : LcdView
  wy2 : UInt8
  next_m0_time : UInt64
  pend : Option (UInt8 × Array UInt64)

def Core.kept (p : Core) : Kept :=
  { view := p.lcdView, wy2 := p.wy2, next_m0_time := p.next_m0_time,
    pend := if p.r717_pixels then none else some (p.pend_n, p.pend_px) }

theorem kept_ite {c : Prop} [Decidable c] {a b : Core} {k : Kept}
    (ha : a.kept = k) (hb : b.kept = k) : (if c then a else b).kept = k := by
  split <;> assumption

theorem kept_ite_fst {α : Type} {c : Prop} [Decidable c] {a b : Core × α} {k : Kept}
    (ha : a.1.kept = k) (hb : b.1.kept = k) : (if c then a else b).1.kept = k := by
  split <;> assumption

/-! ## The OAM reader and sprite lists -/

namespace Sprites

theorem copy_scanned_loop_kept (n : Nat) (pos : UInt32) (p : Core) :
    (copy_scanned_loop n pos p).kept = p.kept := by
  induction n generalizing pos p with
  | zero => rfl
  | succ n ih =>
    simp only [copy_scanned_loop]
    split
    · refine (ih _ _).trans ?_
      split <;> split <;> rfl
    · exact (ih _ _).trans rfl

attribute [local irreducible] copy_scanned_loop

theorem copy_scanned_kept (p : Core) (s d : UInt32) : (copy_scanned p s d).kept = p.kept :=
  copy_scanned_loop_kept _ _ _

attribute [local irreducible] copy_scanned

theorem reader_update_kept (p : Core) (cc : UInt64) : (reader_update p cc).kept = p.kept := by
  unfold reader_update
  split
  · rfl
  · show Core.kept (ite _ _ p) = p.kept
    refine kept_ite ?_ rfl
    refine (copy_scanned_kept _ _ _).trans ?_
    exact kept_ite rfl rfl

attribute [local irreducible] reader_update

theorem change_kept (p : Core) (cc : UInt64) : (change p cc).kept = p.kept := by
  unfold change
  extract_lets q lu
  have h : q.kept = p.kept := reader_update_kept p cc
  clear_value q
  simp only [Core.kept, Core.lcdView] at h ⊢
  exact h

attribute [local irreducible] change

theorem map_lines_lcdView (n i ly e : Nat) (p : Core) :
    (map_lines n i ly e p).lcdView = p.lcdView := by
  induction n generalizing ly p with
  | zero => simp only [map_lines]
  | succ n ih =>
    unfold map_lines
    extract_lets n1 p1 q ly'
    have h : q.lcdView = p.lcdView := by
      simp only [q]
      split <;> rfl
    clear_value q
    split
    · exact h
    · exact (ih _ _).trans h

attribute [local irreducible] map_lines

theorem map_entries_lcdView (n i : Nat) (p : Core) : (map_entries n i p).lcdView = p.lcdView := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold map_entries
    split
    · extract_lets height bottom top ly e q
      have h : q.lcdView = p.lcdView := by
        simp only [q]
        split
        · exact map_lines_lcdView _ _ _ _ _
        · rfl
      clear_value q
      exact (ih _ _).trans h
    · rfl

attribute [local irreducible] map_entries

@[simp] theorem map_sprites_lcdView (p : Core) : (map_sprites p).lcdView = p.lcdView := by
  unfold map_sprites
  extract_lets p1 p2
  have h : p2.lcdView = p.lcdView := (map_entries_lcdView 40 0 p1 : _)
  clear_value p2
  exact h

attribute [local irreducible] map_sprites

theorem sort_shift_kept (ly : Nat) (ex : UInt8) (n b : Nat) (p : Core) :
    (sort_shift ly ex n b p).1.kept = p.kept := by
  induction n generalizing b p with
  | zero => rfl
  | succ n ih =>
    simp only [sort_shift]
    split
    · exact (ih _ _).trans rfl
    · rfl

attribute [local irreducible] sort_shift

theorem sort_loop_kept (ly n fuel a : Nat) (p : Core) :
    (sort_loop ly n fuel a p).kept = p.kept := by
  induction fuel generalizing a p with
  | zero => rfl
  | succ f ih =>
    simp only [sort_loop]
    split
    · exact (ih _ _).trans (sort_shift_kept _ _ _ _ p)
    · rfl

attribute [local irreducible] sort_loop

theorem ensure_sorted_kept (p : Core) (ly : Nat) : (ensure_sorted p ly).kept = p.kept := by
  unfold ensure_sorted
  split
  · rfl
  · exact (sort_loop_kept _ _ _ _ _).trans rfl

attribute [local irreducible] ensure_sorted

@[simp] theorem ensure_sorted_lcdView (p : Core) (ly : Nat) :
    (ensure_sorted p ly).lcdView = p.lcdView :=
  congrArg Kept.view (ensure_sorted_kept p ly)

@[simp] theorem reader_update_lcdView (p : Core) (cc : UInt64) :
    (reader_update p cc).lcdView = p.lcdView :=
  congrArg Kept.view (reader_update_kept p cc)

@[simp] theorem change_lcdView (p : Core) (cc : UInt64) : (change p cc).lcdView = p.lcdView :=
  congrArg Kept.view (change_kept p cc)

@[simp] theorem do_event_lcdView (p : Core) (time : UInt64) :
    (do_event p time).1.lcdView = p.lcdView :=
  (map_sprites_lcdView _).trans (reader_update_lcdView p time)

attribute [local irreducible] do_event

end Sprites

/-! ## The PPU proper -/

namespace Render

theorem next_call_kept (p : Core) (c : Int64) (s : PState) : (next_call p c s).kept = p.kept := rfl

theorem push_pixel_kept (p : Core) (x y : UInt32) (c : UInt16) (h : p.r717_pixels = true) :
    (p.push_pixel x y c).kept = p.kept := by
  unfold Core.push_pixel
  split
  · simp [Core.kept, Core.lcdView, h]
  · rfl

theorem fetch_map_kept (p : Core) (a : Nat) : (fetch_map p a).kept = p.kept := rfl

theorem xpos_end_kept (p : Core) : (xpos_end p).kept = p.kept := rfl

theorem m2_ly0_kept (p : Core) : (m2_ly0 p).kept = p.kept := rfl

attribute [local irreducible] m2_ly0

theorem m2_lynon0_f0_kept (p : Core) : (m2_lynon0_f0 p).kept = p.kept := by
  unfold m2_lynon0_f0
  dsimp only
  split <;> rfl

attribute [local irreducible] m2_lynon0_f0

theorem m2_lynon0_f1_kept (p : Core) : (m2_lynon0_f1 p).kept = p.kept := by
  unfold m2_lynon0_f1
  dsimp only
  split <;> rfl

attribute [local irreducible] m2_lynon0_f1

theorem m3_start_f0_kept (p : Core) : (m3_start_f0 p).kept = p.kept := by
  unfold m3_start_f0
  dsimp only
  split <;> rfl

attribute [local irreducible] m3_start_f0

theorem m3_start_f1_loop_kept (n : Nat) (p : Core) : (m3_start_f1_loop n p).1.kept = p.kept := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [m3_start_f1_loop]
    split
    · split
      · rfl
      · refine kept_ite_fst ?_ ((ih _).trans ?_) <;>
          (repeat' split) <;> rfl
    · rfl

attribute [local irreducible] m3_start_f1_loop

theorem load_sprite_list_loop_kept (ly n fuel i : Nat) (p : Core) :
    (load_sprite_list_loop ly n fuel i p).kept = p.kept := by
  induction fuel generalizing i p with
  | zero => rfl
  | succ f ih =>
    simp only [load_sprite_list_loop]
    split
    · exact (ih _ _).trans rfl
    · rfl

attribute [local irreducible] load_sprite_list_loop

theorem load_sprite_list_kept (p : Core) : (load_sprite_list p).kept = p.kept :=
  ((load_sprite_list_loop_kept _ _ _ _ _).trans (Sprites.ensure_sorted_kept p p.ly.toNat) : _)

attribute [local irreducible] load_sprite_list

theorem m3_start_f1_kept (p : Core) : (m3_start_f1 p).kept = p.kept := by
  unfold m3_start_f1
  extract_lets r p1 p2 p3 nx c first
  have h1 : p1.kept = p.kept := m3_start_f1_loop_kept 80 p
  clear_value p1
  have h2 : p2.kept = p.kept := (load_sprite_list_kept p1).trans h1
  clear_value p2
  have h3 : p3.kept = p.kept := (h2 : _)
  clear_value p3
  split
  · exact h1
  · exact h3

attribute [local irreducible] m3_start_f1

theorem mix_loop_kept (x : Int32) (n : Nat) (i : Int32) (p : Core) (s : UInt32) (a : UInt8)
    (m : UInt32) : (mix_loop x n i p s a m).1.kept = p.kept := by
  induction n generalizing i p s a m with
  | zero => rfl
  | succ n ih =>
    simp only [mix_loop]
    split
    · exact (ih _ _ _ _ _).trans rfl
    · rfl

attribute [local irreducible] mix_loop

theorem mix_sprites_kept (p : Core) (first x : Int32) (tw : UInt32) (bg : UInt16) :
    (mix_sprites p first x tw bg).1.kept = p.kept := by
  have h := mix_loop_kept x (first.toInt.toNat + 1) first p 0 0 0xFF
  unfold mix_sprites
  dsimp only
  repeat' split
  all_goals exact h

attribute [local irreducible] mix_sprites

theorem shift_loop_kept (x : Int32) (n : Nat) (i : Int32) (p : Core) :
    (shift_loop x n i p).kept = p.kept := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    simp only [shift_loop]
    split
    · exact (ih _ _).trans rfl
    · rfl

attribute [local irreducible] shift_loop

theorem shift_sprites_kept (p : Core) (first x : Int32) : (shift_sprites p first x).kept = p.kept :=
  shift_loop_kept _ _ _ _

attribute [local irreducible] shift_sprites

/-- The second half of `plot_pixel`: shift the sprites, or mix them and queue the pixel. -/
private theorem plot_tail_kept (q : Core) (i x : Int32) (tw : UInt32) :
    (if (!q.r717_pixels) = true then shift_sprites q i x
     else
       let pixel := q.bg_palette[tw.toNat + (q.attrib &&& 7).toNat * 4]!
       let r : Core × UInt16 :=
         if i ≥ 0 && (q.sp_x.get! i.toInt.toNat).toNat.toInt32 > x - 8 then
           mix_sprites q i x tw pixel
         else (q, pixel)
       if x ≥ 8 then r.1.push_pixel (x - 8).toUInt32 r.1.fb_line.toUInt32 r.2 else r.1).kept
      = q.kept := by
  split
  · exact shift_sprites_kept _ _ _
  · rename_i h
    have hq : q.r717_pixels = true := by simpa using h
    dsimp only
    have hr : ∀ (c : Bool) (px : UInt16),
        (if c = true then mix_sprites q i x tw px else (q, px)).1.kept = q.kept := by
      intro c px
      split
      · exact mix_sprites_kept _ _ _ _ _
      · rfl
    refine kept_ite ?_ (hr _ _)
    refine (push_pixel_kept _ _ _ _ ?_).trans (hr _ _)
    exact (congrArg (fun k => k.view.r717_pixels) (hr _ _)).trans hq

theorem plot_pixel_kept (p : Core) : (plot_pixel p).kept = p.kept := by
  unfold plot_pixel
  extract_lets xpos tileword wyhit p1 mask twdata i pixel r q px p2
  have h1 : p1.kept = p.kept := by
    simp only [p1]
    repeat' split
    all_goals rfl
  have h2 : p2.kept = p1.kept := plot_tail_kept p1 i xpos twdata
  exact (h2.trans h1 : _)

attribute [local irreducible] plot_pixel

theorem skip_loop_kept (x0 : Int32) (n : UInt32) (fuel : Nat) (i m : Int32) (p : Core) :
    (skip_loop x0 n fuel i m p).kept = p.kept := by
  induction fuel generalizing i m p with
  | zero => rfl
  | succ f ih =>
    simp only [skip_loop]
    split
    · refine kept_ite ?_ ((ih _ _ _).trans ?_) <;> rfl
    · rfl

attribute [local irreducible] skip_loop

theorem skip_pixels_kept (p : Core) (n : UInt32) : (skip_pixels p n).kept = p.kept :=
  (skip_loop_kept _ _ _ _ _ p : _)

attribute [local irreducible] skip_pixels

theorem skip_sprites_at_x_kept (n : Nat) (p : Core) : (skip_sprites_at_x n p).kept = p.kept := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [skip_sprites_at_x]
    split
    · exact (ih _).trans rfl
    · rfl

attribute [local irreducible] skip_sprites_at_x

theorem plot_pixel_if_no_sprite_kept (p : Core) : (plot_pixel_if_no_sprite p).kept = p.kept := by
  unfold plot_pixel_if_no_sprite
  split
  · split
    · exact (plot_pixel_kept _).trans (skip_sprites_at_x_kept _ _)
    · rfl
  · exact plot_pixel_kept _

attribute [local irreducible] plot_pixel_if_no_sprite

theorem check_win_kept (p : Core) : (check_win p).1.kept = p.kept := by
  unfold check_win
  split
  · rfl
  · dsimp only
    split <;> rfl

attribute [local irreducible] check_win

theorem end_of_tile_kept (p : Core) : (end_of_tile p).kept = p.kept := by
  unfold end_of_tile
  split <;> rfl

attribute [local irreducible] end_of_tile

theorem tile_inc_kept (p : Core) (nx : PState) : (tile_inc p nx).kept = p.kept := by
  unfold tile_inc
  dsimp only
  split <;> exact plot_pixel_if_no_sprite_kept p

attribute [local irreducible] tile_inc

theorem plot_n_kept (n : Nat) (p : Core) : (plot_n n p).kept = p.kept := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => exact (ih _).trans (plot_pixel_kept p)

attribute [local irreducible] plot_n

theorem whole_tile_kept (p : Core) : (whole_tile p).1.kept = p.kept := by
  unfold whole_tile
  extract_lets x wx wyhit p1 col lag col' p2 p3 r1 nw p4
  have h2 : p2.kept = p.kept := by
    simp only [p2]
    split <;> rfl
  have h3 : p3.kept = p.kept := (h2 : _)
  have h4 : p4.kept = p.kept := by
    simp only [p4]
    split
    · exact (plot_n_kept _ _).trans h3
    · exact (skip_pixels_kept _ _).trans h3
  clear_value p4
  repeat' split
  all_goals first | rfl | exact (h4 : _)

attribute [local irreducible] whole_tile

end Render

namespace Fast

open Render

theorem whole_tiles_kept (p : Core) : (whole_tiles p).1.kept = p.kept := by
  unfold whole_tiles
  dsimp only
  split
  · rfl
  · exact (skip_pixels_kept _ _).trans rfl

attribute [local irreducible] whole_tiles

theorem sprite_load_kept (p : Core) : (sprite_load p).1.kept = p.kept := by
  unfold sprite_load
  dsimp only
  repeat' split
  all_goals rfl

attribute [local irreducible] sprite_load

theorem tile_steps_kept (p : Core) (s : UInt32) : (tile_steps p s).1.kept = p.kept := by
  unfold tile_steps
  extract_lets x e pixels room n wx wyhit last p1 a p2 p3 p4 r1 p5 p6 k st
  have h3 : p3.kept = p.kept := by
    simp only [p3]
    split <;> rfl
  clear_value p3
  have h4 : p4.kept = p.kept := by
    simp only [p4]
    split <;> exact (h3 : _)
  clear_value p4
  have h5 : p5.kept = p.kept := by
    simp only [p5]
    split <;> exact (h4 : _)
  clear_value p5
  have h6 : p6.kept = p.kept := (skip_pixels_kept p5 n).trans h5
  clear_value p6
  repeat' split
  all_goals first | rfl | exact (h6 : _) | exact (xpos_end_kept _).trans (h6 : _)

attribute [local irreducible] tile_steps

theorem tile_state_kept (p : Core) : (tile_state p).1.kept = p.kept := by
  unfold tile_state
  extract_lets s?
  clear_value s?
  cases s? with
  | none =>
    dsimp only
    split
    · exact sprite_load_kept p
    · rfl
  | some s =>
    dsimp only
    have hsl : (if (s == 5) = true then sprite_load p else (p, false)).1.kept = p.kept := by
      split
      · exact sprite_load_kept p
      · rfl
    have hwt : (if (s == 0 && p.win_draw_state &&& WIN_DRAW_START == 0) = true then whole_tiles p
        else (p, false)).1.kept = p.kept := by
      split
      · exact whole_tiles_kept p
      · rfl
    generalize (if (s == 5) = true then sprite_load p else (p, false)) = sl at hsl ⊢
    generalize (if (s == 0 && p.win_draw_state &&& WIN_DRAW_START == 0) = true then whole_tiles p
        else (p, false)) = wt at hwt ⊢
    split
    · exact hsl
    · split
      · exact hwt
      · exact tile_steps_kept p _

attribute [local irreducible] tile_state

end Fast

namespace Render

theorem tile_f0_kept (p : Core) : (tile_f0 p).kept = p.kept := by
  unfold tile_f0
  extract_lets cw p1 fastr p2 endx p3 col lag col' p4
  have hc : cw.1.kept = p.kept := check_win_kept p
  have h1 : p1.kept = p.kept := hc
  have hf : fastr.1.kept = p.kept := by
    simp only [fastr]
    split
    · exact (whole_tile_kept p1).trans h1
    · exact h1
  clear_value fastr
  have h2 : p2.kept = p.kept := hf
  clear_value p2
  have h3 : p3.kept = p.kept := (h2 : _)
  clear_value p3
  have h4 : p4.kept = p.kept := by
    simp only [p4]
    split <;> exact (h3 : _)
  clear_value p4
  split
  · exact hc
  · split
    · exact hf
    · exact (tile_inc_kept _ _).trans h4

attribute [local irreducible] tile_f0

theorem tile_simple_kept (p : Core) (nx : PState) : (tile_simple p nx).kept = p.kept := by
  unfold tile_simple
  dsimp only
  split
  · exact check_win_kept p
  · exact (tile_inc_kept _ _).trans (check_win_kept p)

attribute [local irreducible] tile_simple

theorem tile_f2_kept (p : Core) : (tile_f2 p).kept = p.kept := by
  unfold tile_f2
  dsimp only
  split
  · exact check_win_kept p
  · exact (tile_inc_kept _ _).trans (check_win_kept p)

attribute [local irreducible] tile_f2

theorem tile_f4_kept (p : Core) : (tile_f4 p).kept = p.kept := by
  unfold tile_f4
  extract_lets cw p1 r1 p2 p3
  have hc : cw.1.kept = p.kept := check_win_kept p
  have h1 : p1.kept = p.kept := hc
  clear_value p1
  have h2 : p2.kept = p.kept := (h1 : _)
  clear_value p2
  have h3 : p3.kept = p.kept := (plot_pixel_if_no_sprite_kept p2).trans h2
  clear_value p3
  split
  · exact hc
  · split <;> exact (h3 : _)

attribute [local irreducible] tile_f4

theorem tile_f5_loop_kept (e : UInt8) (n : Nat) (p : Core) : (tile_f5_loop e n p).kept = p.kept := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [tile_f5_loop]
    have hc := check_win_kept p
    generalize check_win p = cw at hc ⊢
    split
    · exact hc
    · split
      · exact hc
      · have hs : (if (cw.1.sp_x.get! cw.1.next_sprite.toNat == cw.1.xpos) = true then
              skip_sprites_at_x 11 cw.1 else cw.1).kept = p.kept := by
          split
          · exact (skip_sprites_at_x_kept _ _).trans hc
          · exact hc
        generalize (if (cw.1.sp_x.get! cw.1.next_sprite.toNat == cw.1.xpos) = true then
              skip_sprites_at_x 11 cw.1 else cw.1) = q at hs ⊢
        have hp := (plot_pixel_kept q).trans hs
        generalize plot_pixel q = q' at hp ⊢
        split
        · split <;> exact hp
        · split
          · exact hp
          · exact (ih _).trans hp

attribute [local irreducible] tile_f5_loop

theorem tile_f5_kept (p : Core) : (tile_f5 p).kept = p.kept :=
  (tile_f5_loop_kept _ _ _ : _)

attribute [local irreducible] tile_f5

theorem load_inc_kept (p : Core) (nx : PState) : (load_inc p nx).kept = p.kept := by
  unfold load_inc
  dsimp only
  split
  · exact (end_of_tile_kept _).trans (plot_pixel_if_no_sprite_kept p)
  · exact plot_pixel_if_no_sprite_kept p

attribute [local irreducible] load_inc

theorem load_f0_kept (p : Core) : (load_f0 p).kept = p.kept := rfl

attribute [local irreducible] load_f0

theorem load_f1_kept (p : Core) : (load_f1 p).kept = p.kept := by
  unfold load_f1
  dsimp only
  split
  · exact check_win_kept p
  · exact (load_inc_kept _ _).trans (check_win_kept p)

attribute [local irreducible] load_f1

theorem load_byte_kept (p : Core) (high : Bool) : (load_byte p high).kept = p.kept := by
  unfold load_byte
  dsimp only
  split
  · exact check_win_kept p
  · split <;> exact (load_inc_kept _ _).trans (check_win_kept p)

attribute [local irreducible] load_byte

theorem load_f3_kept (p : Core) : (load_f3 p).kept = p.kept := by
  unfold load_f3
  dsimp only
  split
  · exact check_win_kept p
  · exact (load_inc_kept _ _).trans (check_win_kept p)

attribute [local irreducible] load_f3

theorem load_f5_kept (p : Core) : (load_f5 p).kept = p.kept := by
  unfold load_f5
  extract_lets cw p1 c same entry p2 a p3 p4
  have hc : cw.1.kept = p.kept := check_win_kept p
  have h1 : p1.kept = p.kept := (plot_pixel_if_no_sprite_kept _).trans hc
  clear_value p1
  have h2 : p2.kept = p.kept := by
    simp only [p2]
    split <;> exact (h1 : _)
  clear_value p2
  have h3 : p3.kept = p.kept := (h2 : _)
  clear_value p3
  have h4 : p4.kept = p.kept := (h3 : _)
  clear_value p4
  split
  · exact hc
  · split
    · exact (end_of_tile_kept _).trans h4
    · exact (h4 : _)

attribute [local irreducible] load_f5

theorem win_inc_kept (p : Core) (nx : PState) : (win_inc p nx).kept = p.kept := by
  unfold win_inc
  split
  · dsimp only
    split
    · exact (end_of_tile_kept _).trans (plot_pixel_if_no_sprite_kept p)
    · exact plot_pixel_if_no_sprite_kept p
  · rfl

attribute [local irreducible] win_inc

theorem win_f0_kept (p : Core) : (win_f0 p).kept = p.kept := by
  unfold win_f0
  extract_lets endx p1 p2 p3
  have h1 : p1.kept = p.kept := by
    simp only [p1]
    split <;> rfl
  clear_value p1
  have h2 : p2.kept = p.kept := (h1 : _)
  clear_value p2
  have h3 : p3.kept = p.kept := by
    simp only [p3]
    split <;> exact (h2 : _)
  clear_value p3
  split
  · exact (h3 : _)
  · exact (win_inc_kept _ _).trans h3

attribute [local irreducible] win_f0

theorem win_f2_kept (p : Core) : (win_f2 p).kept = p.kept :=
  (win_inc_kept _ _).trans rfl

attribute [local irreducible] win_f2

theorem win_f4_kept (p : Core) : (win_f4 p).kept = p.kept :=
  (win_inc_kept _ _).trans rfl

attribute [local irreducible] win_f4

theorem dispatch_state_kept (p : Core) : (dispatch_state p).kept = p.kept := by
  unfold dispatch_state
  split
  · exact m2_ly0_kept _
  · exact m2_lynon0_f0_kept _
  · exact m2_lynon0_f1_kept _
  · exact m3_start_f0_kept _
  · exact m3_start_f1_kept _
  · exact tile_f0_kept _
  · exact tile_simple_kept _ _
  · exact tile_f2_kept _
  · exact tile_simple_kept _ _
  · exact tile_f4_kept _
  · exact tile_f5_kept _
  · exact load_f0_kept _
  · exact load_f1_kept _
  · exact load_byte_kept _ _
  · exact load_f3_kept _
  · exact load_byte_kept _ _
  · exact load_f5_kept _
  · exact win_f0_kept _
  · exact win_inc_kept _ _
  · exact win_f2_kept _
  · exact win_inc_kept _ _
  · exact win_f4_kept _
  · exact win_inc_kept _ _

attribute [local irreducible] dispatch

attribute [local irreducible] dispatch_state

theorem dispatch_kept (p : Core) : (dispatch p).kept = p.kept := by
  unfold dispatch
  extract_lets f
  have hf : f.1.kept = p.kept := by
    simp only [f]
    split
    · exact Fast.tile_state_kept p
    · rfl
  clear_value f
  split
  · exact hf
  · exact dispatch_state_kept p

theorem run_loop_kept (n : Nat) (p : Core) : (run_loop n p).kept = p.kept := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [run_loop]
    split
    · exact (ih _).trans (dispatch_kept p)
    · rfl

attribute [local irreducible] run_loop

theorem run_kept (p : Core) : (run p).kept = p.kept := run_loop_kept _ _

attribute [local irreducible] run

theorem update_kept (p : Core) (cc : UInt64) : (update p cc).kept = p.kept := by
  unfold update
  extract_lets diff cycles p1 p2
  have h2 : p2.kept = p.kept := rfl
  refine kept_ite ?_ h2
  exact (run_kept _).trans (h2 : _)

@[simp] theorem update_lcdView (p : Core) (cc : UInt64) : (update p cc).lcdView = p.lcdView :=
  congrArg Kept.view (update_kept p cc)

@[simp] theorem update_wy2 (p : Core) (cc : UInt64) : (update p cc).wy2 = p.wy2 :=
  congrArg Kept.wy2 (update_kept p cc)

@[simp] theorem update_next_m0_time (p : Core) (cc : UInt64) :
    (update p cc).next_m0_time = p.next_m0_time :=
  congrArg Kept.next_m0_time (update_kept p cc)

theorem update_pend (p : Core) (cc : UInt64) (h : p.r717_pixels = false) :
    (update p cc).pend_n = p.pend_n ∧ (update p cc).pend_px = p.pend_px := by
  have hr : (update p cc).r717_pixels = false :=
    (congrArg LcdView.r717_pixels (update_lcdView p cc)).trans h
  have hp := congrArg Kept.pend (update_kept p cc)
  simp only [Core.kept, hr, h, Bool.false_eq_true, if_false, Option.some.injEq, Prod.mk.injEq] at hp
  exact hp

end Render

/-! ## The x-position prediction -/

namespace Predict

open Render

theorem tile_sprites_kept (p : Core) (pos : Pos) (nwx tx : Int32) (c : UInt32) :
    (tile_sprites p pos nwx tx c).1.kept = p.kept := by
  have h := Sprites.ensure_sorted_kept p pos.ly.toNat
  unfold tile_sprites
  dsimp only
  repeat' split
  all_goals exact h

attribute [local irreducible] tile_sprites

/-- All the mutually recursive predictors at once, by induction on their fuel. -/
theorem rec_kept (n : Nat) :
    (∀ p pos tx c, (tile n p pos tx c).1.kept = p.kept) ∧
    (∀ p pos tx c, (win n p pos tx c).1.kept = p.kept) ∧
    (∀ p wds tx, (next_line n p wds tx).1.kept = p.kept) ∧
    (∀ p x ly wm wds tx c, (m3_start_f1 n p x ly wm wds tx c).1.kept = p.kept) ∧
    (∀ p ly wm wds tx c, (m3_start_f0 n p ly wm wds tx c).1.kept = p.kept) ∧
    (∀ p wds tx c, (m2_ly0 n p wds tx c).1.kept = p.kept) ∧
    (∀ p wm wds tx c, (m2_lynon0_f1 n p wm wds tx c).1.kept = p.kept) ∧
    (∀ p wds tx c, (m2_lynon0_f0 n p wds tx c).1.kept = p.kept) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
      simp only [tile, win, next_line, m3_start_f1, m3_start_f0, m2_ly0, m2_lynon0_f1, m2_lynon0_f0]
  | succ n ih =>
    obtain ⟨htile, hwin, hnext, hf1, hf0, hly0, hn1, hn0⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p pos tx c
      simp only [tile]
      refine kept_ite_fst (hwin _ _ _ _) (kept_ite_fst (hnext _ _ _)
        (kept_ite_fst (tile_sprites_kept _ _ _ _ _) rfl))
    · intro p pos tx c
      simp only [win]
      exact kept_ite_fst (hnext _ _ _) (kept_ite_fst (htile _ _ _ _) rfl)
    · intro p wds tx
      simp only [next_line]
      exact kept_ite_fst (hly0 _ _ _ _) (hn0 _ _ _ _)
    · intro p x ly wm wds tx c
      simp only [m3_start_f1]
      exact (htile _ _ _ _).trans (Sprites.ensure_sorted_kept _ _)
    · intro p ly wm wds tx c
      simp only [m3_start_f0]
      exact hf1 _ _ _ _ _ _ _
    · intro p wds tx c
      simp only [m2_ly0]
      exact hf0 _ _ _ _ _ _
    · intro p wm wds tx c
      simp only [m2_lynon0_f1]
      exact hf0 _ _ _ _ _ _
    · intro p wds tx c
      simp only [m2_lynon0_f0]
      exact hn1 _ _ _ _ _

theorem tile_cur_kept (p : Core) (endx fno tx : Int32) (c : UInt32) :
    (tile_cur p endx fno tx c).1.kept = p.kept :=
  (rec_kept FUEL).1 _ _ _ _

attribute [local irreducible] tile_cur

theorem win_cur_kept (p : Core) (endx fno tx : Int32) (c : UInt32) :
    (win_cur p endx fno tx c).1.kept = p.kept :=
  (rec_kept FUEL).2.1 _ _ _ _

attribute [local irreducible] win_cur

theorem load_kept (p : Core) (fno tx : Int32) (c : UInt32) : (load p fno tx c).1.kept = p.kept :=
  (rec_kept FUEL).1 _ _ _ _

attribute [local irreducible] load

theorem from_state_kept (p : Core) (tx : Int32) (c : UInt32) :
    (from_state p tx c).1.kept = p.kept := by
  obtain ⟨_, _, _, hf1, hf0, hly0, hn1, hn0⟩ := rec_kept FUEL
  unfold from_state
  dsimp only
  split
  · exact hly0 _ _ _ _
  · exact hn0 _ _ _ _
  · exact hn1 _ _ _ _ _
  · exact hf0 _ _ _ _ _ _
  · exact hf1 _ _ _ _ _ _ _
  all_goals first
    | exact tile_cur_kept _ _ _ _ _
    | exact load_kept _ _ _ _
    | exact win_cur_kept _ _ _ _ _

attribute [local irreducible] from_state

theorem predicted_next_xpos_time_kept (p : Core) (x : UInt32) :
    (predicted_next_xpos_time p x).1.kept = p.kept :=
  (from_state_kept _ _ _ : _)

@[simp] theorem predicted_next_xpos_time_lcdView (p : Core) (x : UInt32) :
    (predicted_next_xpos_time p x).1.lcdView = p.lcdView :=
  congrArg Kept.view (predicted_next_xpos_time_kept p x)

end Predict

end Ratboy.Ppu
