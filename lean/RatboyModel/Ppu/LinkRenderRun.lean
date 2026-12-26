/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.LinkLemmas
import RatboyModel.Ppu.LinkRenderStates
import RatboyModel.Ppu.LinkSprites
import RatboyModel.Spec.PpuRenderRun
/-! The formal link of `whole_tile`, `Tile::f0`/`f5`, `M3Start`, `StartWindowDraw` and the state
dispatch of `crates/ppu/src/render.rt` (`specs/PpuRender.antt`, `specs/PpuRenderRun.antt`). -/

namespace Ratboy.Ppu.LinkRenderRun

open Ratboy.Ppu Ratboy.Ppu.PortLink Ratboy.Ppu.Render
open RatboyModel.Spec
open RatboyModel.Prelude
open Ratboy.Ppu.LinkRender
open Ratboy.Ppu.LinkRenderLoops
open Ratboy.Ppu.LinkRenderStates


open Ratboy.Ppu.LinkPalette (at_bytes bytes_set!)

/-! ## Mode 3 start -/

theorem sort_shift_keep (ly : Nat) (e : UInt8) : ∀ (fuel b : Nat) (p : Core),
    ∃ m, (Sprites.sort_shift ly e fuel b p).1 = { p with sprite_map := m }
  | 0, _, p => ⟨p.sprite_map, rfl⟩
  | f + 1, b, p => by
    rw [Sprites.sort_shift]
    dsimp only
    split
    · obtain ⟨m, h⟩ := sort_shift_keep ly e f (b - 1)
        { p with sprite_map := p.sprite_map.set! (ly * 10 + b) (p.sprite_map.get! (ly * 10 + b - 1)) }
      exact ⟨m, h⟩
    · exact ⟨p.sprite_map, rfl⟩

theorem sort_loop_keep (ly n : Nat) : ∀ (fuel a : Nat) (p : Core),
    ∃ m, Sprites.sort_loop ly n fuel a p = { p with sprite_map := m }
  | 0, _, p => ⟨p.sprite_map, rfl⟩
  | f + 1, a, p => by
    rw [Sprites.sort_loop]
    split
    · dsimp only
      generalize p.sprite_map.get! (ly * 10 + a) = e
      generalize p.oam_buf.get! (e.toNat + 1) = ex
      obtain ⟨m, h⟩ := sort_shift_keep ly ex (a + 1) a p
      rw [h]
      generalize (Sprites.sort_shift ly ex (a + 1) a p).2 = b
      obtain ⟨m', h'⟩ := sort_loop_keep ly n f (a + 1)
        { { p with sprite_map := m } with sprite_map := m.set! (ly * 10 + b) e }
      exact ⟨m', h'⟩
    · exact ⟨p.sprite_map, rfl⟩

theorem ensure_sorted_keep (p : Core) (ly : Nat) :
    ∃ m n, Sprites.ensure_sorted p ly = { p with sprite_map := m, sprite_num := n } := by
  unfold Sprites.ensure_sorted
  dsimp only
  split
  · exact ⟨p.sprite_map, p.sprite_num, rfl⟩
  · generalize (p.sprite_num.set! ly (p.sprite_num.get! ly &&& 0x7F)) = n
    generalize (({ p with sprite_num := n } : Core).sprite_num.get! ly).toNat = k
    obtain ⟨m, h⟩ := sort_loop_keep ly k k 1 { p with sprite_num := n }
    exact ⟨m, n, h⟩

def entry (ly i : Nat) (p : Core) : Core :=
  let pos := (p.sprite_map.get! (ly * 10 + i)).toNat
  let spy := p.oam_buf.get! pos
  let spx := p.oam_buf.get! (pos + 1)
  { p with sp_x := p.sp_x.set! i spx,
           sp_line := p.sp_line.set! i (p.ly + 16 - spy),
           sp_oampos := p.sp_oampos.set! i (pos * 2).toUInt8,
           sp_word := p.sp_word.set! i 0 }

theorem loop_step (ly n fuel i : Nat) (p : Core) (h : i < n) :
    load_sprite_list_loop ly n (fuel + 1) i p =
      load_sprite_list_loop ly n fuel (i + 1) (entry ly i p) := by
  rw [load_sprite_list_loop, if_pos h]
  rfl

theorem entry_link (ly i : Nat) (p : Core) :
    absCore (entry ly i p) = PpuRenderRun.load_sprite_entry (absCore p) ly i := by
  have h1 : PpuPalette.at (absCore p).sprite_map (ly * 10 + i)
      = (p.sprite_map.get! (ly * 10 + i)).toNat := at_bytes _ _
  have h2 : ∀ k, PpuPalette.at (absCore p).oam_buf k = (p.oam_buf.get! k).toNat :=
    fun _ => at_bytes _ _
  unfold PpuRenderRun.load_sprite_entry entry
  dsimp only
  rw [h1, h2, h2]
  generalize (p.sprite_map.get! (ly * 10 + i)).toNat = pos
  have a : ∀ (x y z : ByteArray) (w : Array UInt32),
      absCore { p with sp_x := x, sp_line := y, sp_oampos := z, sp_word := w }
        = { absCore p with sp_x := PortLink.bytes x, sp_line := PortLink.bytes y,
                           sp_oampos := PortLink.bytes z, sp_word := w.toList.map UInt32.toNat } :=
    fun _ _ _ _ => rfl
  have w : (p.sp_word.set! i 0).toList.map UInt32.toNat
      = (p.sp_word.toList.map UInt32.toNat).set i 0 :=
    Ratboy.Ppu.LinkPalette.map_set! UInt32.toNat _ _ _
  have l : (p.ly + 16 - p.oam_buf.get! pos).toNat
      = ((p.ly.toNat + 16) % 256 + 256 - (p.oam_buf.get! pos).toNat) % 256 := by
    have := p.ly.toNat_lt
    have := (p.oam_buf.get! pos).toNat_lt
    rw [UInt8.toNat_sub, UInt8.toNat_add, show (16 : UInt8).toNat = 16 from rfl]
    omega
  have o : ((pos * 2).toUInt8).toNat = (pos * 2) % 256 := by
    simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']
  rw [a, w, bytes_set!, bytes_set!, bytes_set!, l, o]
  rfl

theorem upto_step (ly : Nat) : ∀ (m i : Nat) (q : PpuState.PpuCore),
    PpuRenderRun.load_sprites_upto i q ly = q → True := fun _ _ _ _ => trivial

/-- `entry` for `i`, `i + 1`, …, `i + m - 1`, in the specification. -/
def from_ (ly : Nat) : Nat → Nat → PpuState.PpuCore → PpuState.PpuCore
  | 0, _, q => q
  | m + 1, i, q => from_ ly m (i + 1) (PpuRenderRun.load_sprite_entry q ly i)

theorem from_snoc (ly : Nat) : ∀ (m i : Nat) (q : PpuState.PpuCore),
    from_ ly (m + 1) i q = PpuRenderRun.load_sprite_entry (from_ ly m i q) ly (i + m)
  | 0, _, _ => rfl
  | m + 1, i, q => by
    rw [from_, from_snoc ly m (i + 1), from_]
    congr 1
    omega

theorem from_upto (ly : Nat) (q : PpuState.PpuCore) :
    ∀ m, from_ ly m 0 q = PpuRenderRun.load_sprites_upto m q ly
  | 0 => rfl
  | m + 1 => by
    rw [from_snoc, from_upto ly q m, Nat.zero_add]
    rfl

theorem sprites_loop_link (ly n : Nat) : ∀ (fuel m i : Nat) (p : Core), i + m = n → m ≤ fuel →
    absCore (load_sprite_list_loop ly n fuel i p) = from_ ly m i (absCore p) := by
  intro fuel
  induction fuel with
  | zero =>
    intro m i p _ h
    have : m = 0 := by omega
    subst this
    rw [load_sprite_list_loop, from_]
  | succ fuel ih =>
    intro m i p e h
    cases m with
    | zero => rw [load_sprite_list_loop, if_neg (by omega), from_]
    | succ m =>
      rw [loop_step _ _ _ _ _ (by omega), from_, ← entry_link]
      exact ih m (i + 1) _ (by omega) (by omega)

theorem sprites_loop_keep (ly n : Nat) : ∀ (fuel i : Nat) (p : Core),
    (load_sprite_list_loop ly n fuel i p).cycles = p.cycles
  | 0, _, _ => rfl
  | f + 1, i, p => by
    rw [load_sprite_list_loop]
    split
    · exact sprites_loop_keep ly n f _ _
    · rfl

theorem load_sprite_list_link (p : Core) :
    absCore (Render.load_sprite_list p) = PpuRenderRun.load_sprite_list (absCore p) := by
  have el : (absCore p).ly = p.ly.toNat := rfl
  unfold Render.load_sprite_list PpuRenderRun.load_sprite_list
  dsimp only
  rw [el, ← Ratboy.Ppu.LinkSprites.ensure_sorted_link, ← Ratboy.Ppu.LinkSprites.num_sprites_link]
  generalize Sprites.ensure_sorted p p.ly.toNat = q
  generalize Sprites.num_sprites q p.ly.toNat = n
  rw [← from_upto, ← sprites_loop_link p.ly.toNat n n n 0 q (Nat.zero_add _) (Nat.le_refl _)]
  generalize load_sprite_list_loop p.ly.toNat n n 0 q = r
  have a : ∀ (x : ByteArray) (y : UInt8), absCore { r with sp_x := x, next_sprite := y }
      = { absCore r with sp_x := PortLink.bytes x, next_sprite := y.toNat } := fun _ _ => rfl
  rw [a, bytes_set!]
  rfl

theorem load_sprite_list_cycles (p : Core) : (Render.load_sprite_list p).cycles = p.cycles := by
  unfold Render.load_sprite_list
  dsimp only
  obtain ⟨m, n, h⟩ := ensure_sorted_keep p p.ly.toNat
  show (load_sprite_list_loop _ _ _ _ _).cycles = _
  rw [sprites_loop_keep, h]

def nxs : Nat → PState
  | 0 => PState.Tile0
  | 1 => PState.Tile1
  | 2 => PState.Tile2
  | 3 => PState.Tile3
  | 4 => PState.Tile4
  | _ => PState.Tile5

/-- The model's `m3_start_f1` after its loop. -/
def finish (p : Core) : Core :=
  let p := load_sprite_list p
  let p := { p with xpos := 0, endx := 8 - (p.scx &&& 7) }
  let nx := nxs (p.scx &&& 7).toNat
  let c : Int64 := if p.cgb then 0 else 1
  let first := (p.sp_x.get! 0).toUInt32
  next_call p (c + (x0_sprite_wait p first).toUInt64.toInt64) nx

theorem tile_state_of : ∀ n, absPState (nxs n) = PpuRender.tile_state_for n
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | _ + 5 => rfl

theorem wait_le (p : Core) (f : UInt32) : (x0_sprite_wait p f).toNat ≤ 5 := by
  unfold x0_sprite_wait
  split
  · decide
  · dsimp only
    split
    · rename_i h
      have := UInt32.lt_iff_toNat_lt.mp h
      exact Nat.le_of_lt this
    · decide

theorem finish_link (p : Core) (hc : 0 ≤ p.cycles.toInt) :
    absCore (finish p) = PpuRenderRun.m3_start_finish (absCore p) := by
  have l := load_sprite_list_link p
  have c' : 0 ≤ (load_sprite_list p).cycles.toInt := by rw [load_sprite_list_cycles]; exact hc
  unfold finish PpuRenderRun.m3_start_finish
  dsimp only
  rw [← l]
  generalize load_sprite_list p = q at c' ⊢
  have s7 : (q.scx &&& 7).toNat = Nat.land q.scx.toNat 7 := by rw [UInt8.toNat_and]; rfl
  have lt8 : Nat.land q.scx.toNat 7 < 8 :=
    Nat.lt_succ_of_le (Nat.and_le_right (n := q.scx.toNat) (m := 7))
  have e : (8 - (q.scx &&& 7)).toNat = 8 - Nat.land q.scx.toNat 7 := by
    rw [UInt8.toNat_sub, show (8 : UInt8).toNat = 8 from rfl, s7]
    omega
  have r : absCore { q with xpos := 0, endx := 8 - (q.scx &&& 7) }
      = { absCore q with xpos := 0, endx := 8 - Nat.land (absCore q).scx 7 } := by
    show _ = { absCore q with xpos := 0, endx := 8 - Nat.land q.scx.toNat 7 }
    rw [← e]; rfl
  rw [← r, s7]
  have rs : (absCore q).scx = q.scx.toNat := rfl
  have rc : (absCore q).cgb = q.cgb := rfl
  have rx : PpuPalette.at (absCore q).sp_x 0 = (q.sp_x.get! 0).toNat := at_bytes _ _
  rw [rs, rc, rx, ← tile_state_of]
  generalize hq : ({ q with xpos := 0, endx := 8 - (q.scx &&& 7) } : Core) = t
  have tc : 0 ≤ t.cycles.toInt := by rw [← hq]; exact c'
  have w := wait_le t (q.sp_x.get! 0).toUInt32
  have wl := x0_sprite_wait_link t (q.sp_x.get! 0).toUInt32
  rw [UInt8.toNat_toUInt32] at wl
  rw [← wl]
  generalize x0_sprite_wait t (q.sp_x.get! 0).toUInt32 = v at w ⊢
  have vi : (v.toUInt64.toInt64).toInt = (v.toNat : Int) := by
    have k : ∀ n : Fin 6, ((UInt32.ofNat n.val).toUInt64.toInt64).toInt = (n.val : Int) := by decide
    have := k ⟨v.toNat, by omega⟩
    rwa [UInt32.ofNat_toNat] at this
  have sum : ((if q.cgb then (0 : Int64) else 1) + v.toUInt64.toInt64).toInt
      = (if q.cgb then 0 else 1) + (v.toNat : Int) := by
    have z : (0 : Int64).toInt = 0 := by decide
    have o : (1 : Int64).toInt = 1 := by decide
    have a : (if q.cgb then (0 : Int64) else 1).toInt = (if q.cgb then 0 else 1) := by
      cases q.cgb <;> simp only [Bool.false_eq_true, if_false, if_true, z, o]
    have b : (if q.cgb then (0 : Int) else 1) = 0 ∨ (if q.cgb then (0 : Int) else 1) = 1 := by
      cases q.cgb
      · exact Or.inr rfl
      · exact Or.inl rfl
    rw [Int64.toInt_add, a, vi]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have b01 : (if q.cgb then (0 : Int) else 1) = 0 ∨ (if q.cgb then (0 : Int) else 1) = 1 := by
    cases q.cgb
    · exact Or.inr rfl
    · exact Or.inl rfl
  rw [next_call_small t _ _ tc (by rw [sum]; omega) (by rw [sum]; omega), sum, intAdd_eq]
  cases q.cgb <;> rfl

theorem m3_loop_cycles : ∀ (fuel : Nat) (p : Core), 0 ≤ p.cycles.toInt →
    (m3_start_f1_loop fuel p).2 = false → 0 ≤ (m3_start_f1_loop fuel p).1.cycles.toInt
  | 0, _, h, _ => h
  | f + 1, p, h, e => by
    rw [loops_m3_unfold] at e ⊢
    split at e
    · rename_i a
      rw [if_pos a]
      split at e
      · rename_i b
        rw [if_pos b]; exact h
      · rename_i b
        rw [if_neg b]
        dsimp only at e ⊢
        generalize loops_m3_fetch p = q at e ⊢
        split at e
        · exact Bool.noConfusion e
        · rename_i c
          rw [if_neg c]
          refine m3_loop_cycles f _ ?_ e
          exact Int.not_lt.mp (fun d => c (Int64.lt_iff_toInt_lt.mpr d))
    · rename_i a
      rw [if_neg a]; exact h

theorem m3_start_f1_link (p : Core) (hc : 0 ≤ p.cycles.toInt) :
    absCore (Render.m3_start_f1 p) = PpuRenderRun.m3_start_f1 (absCore p) := by
  have l := m3_start_f1_loop_link p (by omega)
  have e : Render.m3_start_f1 p =
      if (m3_start_f1_loop 80 p).2 then (m3_start_f1_loop 80 p).1
      else finish (m3_start_f1_loop 80 p).1 := by
    unfold Render.m3_start_f1 finish nxs
    rfl
  unfold PpuRenderRun.m3_start_f1
  dsimp only
  rw [e, ← l]
  have k := m3_loop_cycles 80 p hc
  generalize m3_start_f1_loop 80 p = r at k ⊢
  obtain ⟨q, b⟩ := r
  cases b
  · exact finish_link q (k rfl)
  · rfl

theorem m3_start_f0_link (p : Core) :
    absCore (Render.m3_start_f0 p) = PpuRender.m3_start_f0 (absCore p) :=
  LinkRender.m3_start_f0_link p

/-! ## `whole_tile` -/

/-- The model's test in `whole_tile`. -/
def wok (p : Core) : Bool :=
  let x := p.xpos.toUInt32
  if p.cycles < 7 || x + 8 ≥ XPOS_END then false
  else if (p.sp_x.get! p.next_sprite.toNat).toUInt32 < x + 8 then false
  else
    let wx := p.wx.toUInt32
    let wy_hit := p.we_master || (p.wy2 == p.ly && win_en p)
    if wy_hit && wx ≥ x && wx < x + 8 && wx < 167 then false else true

/-- The model's fetch in `whole_tile`. -/
def wpre (p : Core) : Core :=
  let x := p.xpos.toUInt32
  let p := { p with tileword := p.ntileword, attrib := p.nattrib, endx := (x + 8).toUInt8 }
  let p :=
    if p.win_draw_state &&& WIN_DRAW_STARTED != 0 then
      let col := ((x.toNat + p.wscx.toNat) / 8) % 32
      fetch_map p (win_map_row p + col)
    else
      let lag : Nat := if p.cgb then 1 else 0
      let col := ((p.scx.toNat + x.toNat + 1 - lag) / 8) &&& 0x1F
      fetch_map p (bg_map_row p + col)
  { p with reg0 := tile_byte p false }

def wset (p : Core) : Core :=
  { p with tileword := p.ntileword, attrib := p.nattrib, endx := (p.xpos.toUInt32 + 8).toUInt8 }

def withLow (q : Core) : Core := { q with reg0 := tile_byte q false }

def wbody (p : Core) : Core :=
  let q := wpre p
  let next_word := tile_word q.reg0 (tile_byte q true) q.nattrib
  let r := if q.r717_pixels then plot_n 8 q else skip_pixels q 8
  { r with ntileword := next_word, cycles := r.cycles - 8, state := PState.Tile0 }

theorem whole_tile_shape (p : Core) :
    Render.whole_tile p =
      if p.cycles < 7 || p.xpos.toUInt32 + 8 ≥ XPOS_END then (p, false)
      else if (p.sp_x.get! p.next_sprite.toNat).toUInt32 < p.xpos.toUInt32 + 8 then (p, false)
      else if (p.we_master || (p.wy2 == p.ly && win_en p)) && p.wx.toUInt32 ≥ p.xpos.toUInt32
          && p.wx.toUInt32 < p.xpos.toUInt32 + 8 && p.wx.toUInt32 < 167 then (p, false)
      else (wbody p, true) := by
  cases p; rfl

theorem whole_tile_eq (p : Core) :
    Render.whole_tile p = if wok p then (wbody p, true) else (p, false) := by
  rw [whole_tile_shape]
  unfold wok
  dsimp only
  generalize wbody p = w
  generalize (decide (p.cycles < 7) || decide (p.xpos.toUInt32 + 8 ≥ XPOS_END)) = a
  cases a
  · simp only [Bool.false_eq_true, if_false]
    by_cases b : (p.sp_x.get! p.next_sprite.toNat).toUInt32 < p.xpos.toUInt32 + 8
    · rw [if_pos b, if_pos b]
      rfl
    · rw [if_neg b, if_neg b]
      generalize ((p.we_master || (p.wy2 == p.ly && win_en p)) && decide (p.wx.toUInt32 ≥ p.xpos.toUInt32)
          && decide (p.wx.toUInt32 < p.xpos.toUInt32 + 8) && decide (p.wx.toUInt32 < 167)) = c
      cases c <;> rfl
  · rfl

theorem wok_link (p : Core) : wok p = PpuRender.whole_tile_ok (absCore p) := by
  have l := p.xpos.toNat_lt
  have s : (p.xpos.toUInt32 + 8).toNat = p.xpos.toNat + 8 := by
    rw [UInt32.toNat_add, UInt8.toNat_toUInt32, show (8 : UInt32).toNat = 8 from rfl]; omega
  have c1 : (p.cycles < 7) = (p.cycles.toInt < 7) := by
    have : (7 : Int64).toInt = 7 := by decide
    exact propext (by rw [Int64.lt_iff_toInt_lt, this])
  have c2 : (p.xpos.toUInt32 + 8 ≥ XPOS_END) = (168 ≤ p.xpos.toNat + 8) := by
    show (XPOS_END ≤ p.xpos.toUInt32 + 8) = _
    rw [UInt32.le_iff_toNat_le, s]; rfl
  have c3 : ((p.sp_x.get! p.next_sprite.toNat).toUInt32 < p.xpos.toUInt32 + 8)
      = ((p.sp_x.get! p.next_sprite.toNat).toNat < p.xpos.toNat + 8) := by
    rw [UInt32.lt_iff_toNat_lt, s, UInt8.toNat_toUInt32]
  have c4 : (p.wx.toUInt32 ≥ p.xpos.toUInt32) = (p.xpos.toNat ≤ p.wx.toNat) := by
    show (p.xpos.toUInt32 ≤ p.wx.toUInt32) = _
    rw [UInt32.le_iff_toNat_le, UInt8.toNat_toUInt32, UInt8.toNat_toUInt32]
  have c5 : (p.wx.toUInt32 < p.xpos.toUInt32 + 8) = (p.wx.toNat < p.xpos.toNat + 8) := by
    rw [UInt32.lt_iff_toNat_lt, s, UInt8.toNat_toUInt32]
  have c6 : (p.wx.toUInt32 < 167) = (p.wx.toNat < 167) := by
    rw [UInt32.lt_iff_toNat_lt, UInt8.toNat_toUInt32]; rfl
  have hat : PpuPalette.at (absCore p).sp_x (absCore p).next_sprite
      = (p.sp_x.get! p.next_sprite.toNat).toNat := at_bytes p.sp_x _
  have e : PpuRender.whole_tile_ok (absCore p) =
      (!(intLtb p.cycles.toInt (Int.ofNat 7) || Nat.ble 168 (p.xpos.toNat + 8))
        && !(Nat.blt (PpuPalette.at (absCore p).sp_x (absCore p).next_sprite) (p.xpos.toNat + 8))
        && !((p.we_master || (Nat.beq p.wy2.toNat p.ly.toNat && PpuRender.win_en (absCore p)))
              && Nat.ble p.xpos.toNat p.wx.toNat && Nat.blt p.wx.toNat (p.xpos.toNat + 8)
              && Nat.blt p.wx.toNat 167)) := rfl
  have w : (p.wy2 == p.ly) = Nat.beq p.wy2.toNat p.ly.toNat := Ratboy.beq8 _ _
  rw [e, hat, Ratboy.intLtb_eq, Ratboy.ble_dec, Ratboy.ble_dec, Ratboy.blt_dec, Ratboy.blt_dec, Ratboy.blt_dec]
  unfold wok
  dsimp only
  rw [w, Ratboy.Ppu.LinkRender.win_en_link]
  simp only [c1, c2, c3, c4, c5, c6]
  generalize (p.we_master || (Nat.beq p.wy2.toNat p.ly.toNat && PpuRender.win_en (absCore p))) = W
  have o : (Int.ofNat 7) = 7 := rfl
  rw [o]
  by_cases a : p.cycles.toInt < 7
  · simp only [a, decide_true, Bool.true_or, Bool.not_true, Bool.false_and, if_true]
  by_cases b : 168 ≤ p.xpos.toNat + 8
  · simp only [b, decide_true, Bool.or_true, Bool.not_true, Bool.false_and, if_true]
  simp only [a, b, decide_false, Bool.or_false, Bool.false_eq_true, if_false, Bool.not_false,
    Bool.true_and]
  by_cases d : (p.sp_x.get! p.next_sprite.toNat).toNat < p.xpos.toNat + 8
  · simp only [d, decide_true, Bool.not_true, Bool.false_and, if_true]
  simp only [d, decide_false, if_false, Bool.not_false, Bool.true_and]
  generalize (W && decide (p.xpos.toNat ≤ p.wx.toNat) && decide (p.wx.toNat < p.xpos.toNat + 8)
    && decide (p.wx.toNat < 167)) = V
  cases V <;> rfl

theorem wpre_glob (p : Core) :
    (wpre p).xpos = p.xpos ∧ (wpre p).ly = p.ly ∧ (wpre p).ly_time = p.ly_time ∧
      (wpre p).ds = p.ds ∧ (wpre p).cgb = p.cgb ∧ (wpre p).now = p.now ∧
      (wpre p).cycles = p.cycles ∧ (wpre p).next_sprite = p.next_sprite ∧
      (wpre p).r717_pixels = p.r717_pixels := by
  unfold wpre
  dsimp only
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem wok_bounds (p : Core) (h : wok p = true) :
    7 ≤ p.cycles.toInt ∧ p.xpos.toNat + 8 < 168 := by
  rw [wok_link] at h
  have e : PpuRender.whole_tile_ok (absCore p) = true →
      (!(intLtb p.cycles.toInt (Int.ofNat 7) || Nat.ble 168 (p.xpos.toNat + 8))) = true := by
    intro k
    have : ∀ a b c : Bool, (a && b && c) = true → a = true := by decide
    exact this _ _ _ k
  have k := e h
  rw [Ratboy.intLtb_eq, Ratboy.ble_dec] at k
  have o : (Int.ofNat 7) = 7 := rfl
  rw [o] at k
  by_cases a : p.cycles.toInt < 7
  · rw [decide_eq_true a] at k; exact Bool.noConfusion k
  by_cases b : 168 ≤ p.xpos.toNat + 8
  · rw [decide_eq_true b, Bool.or_true] at k; exact Bool.noConfusion k
  exact ⟨by omega, by omega⟩

theorem wpre_link (p : Core) (h : p.xpos.toNat + 8 < 256) :
    absCore (wpre p) = PpuRender.whole_tile_pre (absCore p) := by
  have s : (p.xpos.toUInt32 + 8).toUInt8.toNat = (p.xpos.toNat + 8) % 256 := by
    rw [UInt32.toNat_toUInt8, UInt32.toNat_add, UInt8.toNat_toUInt32,
      show (8 : UInt32).toNat = 8 from rfl]
    omega
  have ex : (absCore p).xpos = p.xpos.toNat := rfl
  unfold PpuRender.whole_tile_pre
  dsimp only
  have r : absCore { p with tileword := p.ntileword, attrib := p.nattrib,
                            endx := (p.xpos.toUInt32 + 8).toUInt8 }
      = { absCore p with tileword := (absCore p).ntileword, attrib := (absCore p).nattrib,
                         endx := ((absCore p).xpos + 8) % 256 } := by
    rw [ex, ← s]; rfl
  rw [← r]
  have w : wpre p = withLow (fetch_map (wset p) (Fast.map_addr (wset p) p.xpos.toUInt32)) := by
    unfold wpre withLow wset Fast.map_addr
    dsimp only
    split <;> rfl
  have m := tile_map_addr_link (wset p) p.xpos.toUInt32
  rw [UInt8.toNat_toUInt32] at m
  have es : absCore ({ p with tileword := p.ntileword, attrib := p.nattrib, endx := (p.xpos.toUInt32 + 8).toUInt8 } : Core) = absCore (wset p) := rfl
  rw [es, ex, ← m, ← LinkRender.fetch_map_link, w]
  generalize fetch_map (wset p) (Fast.map_addr (wset p) p.xpos.toUInt32) = q
  unfold withLow
  rw [← tile_byte_link]
  rfl

theorem whole_tile_link (p : Core) :
    absCore (Render.whole_tile p).1 = PpuRender.whole_tile (absCore p) ∧
      (Render.whole_tile p).2 = PpuRender.whole_tile_result (absCore p) := by
  have o := wok_link p
  rw [whole_tile_eq]
  unfold PpuRender.whole_tile PpuRender.whole_tile_result
  cases h : wok p
  · rw [h] at o
    simp only [Bool.false_eq_true, if_false, ← o, and_self]
  rw [h] at o
  simp only [if_true, ← o, and_true]
  have bd := wok_bounds p h
  have l := wpre_link p (by omega)
  have g := wpre_glob p
  have ww : PpuRender.whole_tile_word (absCore p)
      = (tile_word (wpre p).reg0 (tile_byte (wpre p) true) (wpre p).nattrib).toNat := by
    unfold PpuRender.whole_tile_word
    dsimp only
    rw [← l, tile_word_link, tile_byte_link]
    rfl
  unfold wbody
  dsimp only
  rw [ww, ← l]
  generalize (tile_word (wpre p).reg0 (tile_byte (wpre p) true) (wpre p).nattrib) = nw
  generalize wpre p = q at g ⊢
  obtain ⟨gx, _, _, _, _, _, gc, _, _⟩ := g
  have er : (absCore q).r717_pixels = q.r717_pixels := rfl
  rw [er]
  have fin : ∀ r : Core, r.cycles = p.cycles →
      absCore { r with ntileword := nw, cycles := r.cycles - 8, state := PState.Tile0 }
        = { absCore r with ntileword := nw.toNat, cycles := intSub (absCore r).cycles (Int.ofNat 8),
                           state := .PsTile0 } := by
    intro r hr
    have i : (r.cycles - 8).toInt = intSub (absCore r).cycles (Int.ofNat 8) := by
      have e8 : (8 : Int64).toInt = 8 := by decide
      have up := (i64_range r.cycles).2
      have : 7 ≤ r.cycles.toInt := by rw [hr]; exact bd.1
      rw [i64_sub _ _ (by omega) (by omega), intSub_eq, e8]
      rfl
    rw [← i]; rfl
  cases hr : q.r717_pixels
  · simp only [Bool.false_eq_true, if_false]
    have sk := skip_pixels_link q 8 (by decide) (by
      rw [gx, show (8 : UInt32).toNat = 8 from rfl]; omega)
    have kc : (skip_pixels q 8).cycles = p.cycles := by
      have k := congrArg PpuState.PpuCore.cycles sk
      have s : ∀ (n : Nat) (s : PpuState.PpuCore), (PpuRender.skip_pixels s n).cycles = s.cycles := by
        intro n s
        have d : ∀ (k : Nat) (s : PpuState.PpuCore) (x : Int) (m : Nat) (y : Int),
            (PpuRender.skip_down k s x m y).cycles = s.cycles := by
          intro k
          induction k with
          | zero => intros; rfl
          | succ k ih =>
            intro s x m y
            rw [PpuRender.skip_down]
            dsimp only
            split
            · rfl
            · rw [ih]
        exact d _ _ _ _ _
      rw [s] at k
      exact (Int64.toInt_inj.mp k).trans gc
    rw [fin _ kc, sk]
    rfl
  · simp only [if_true]
    have pn := plot_n_link 8 q (by rw [gx]; omega)
    have kc : (plot_n 8 q).cycles = p.cycles := by
      have k := plot_n_glob 8 q
      simp only [glob, Prod.mk.injEq] at k
      exact k.2.2.2.2.2.1.trans gc
    rw [fin _ kc, pn]

/-! ## `Tile::f0` -/

theorem tile_f0_fetch_link (p : Core) (b : Base p) (hx : p.xpos.toNat < 255)
    (hs : p.next_sprite.toNat < 245) :
    let endx := if XPOS_END ≤ p.xpos.toUInt32 + 8 then XPOS_END else p.xpos.toUInt32 + 8
    let q := { p with tileword := p.ntileword, attrib := p.nattrib, endx := endx.toUInt8 }
    absCore (tile_inc (fetch_map q (Fast.map_addr q q.xpos.toUInt32)) PState.Tile1)
      = PpuRender.tile_f0_fetch (absCore p) := by
  intro endx q
  have ex : (absCore p).xpos = p.xpos.toNat := rfl
  have r : absCore q = { absCore p with tileword := (absCore p).ntileword, attrib := (absCore p).nattrib,
                                        endx := PpuRender.end_of_tile_x (absCore p).xpos } := by
    rw [ex, ← end_of_tile_x_link]; rfl
  unfold PpuRender.tile_f0_fetch
  dsimp only
  rw [← r]
  have m := tile_map_addr_link q q.xpos.toUInt32
  rw [UInt8.toNat_toUInt32] at m
  have eq : (absCore p).xpos = q.xpos.toNat := rfl
  rw [eq, ← m, ← LinkRender.fetch_map_link]
  exact tile_inc_link (fetch_map q (Fast.map_addr q q.xpos.toUInt32)) PState.Tile1
    (b.of_glob_except ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) hx hs

theorem tile_f0_link (p : Core) (b : Base p) (hx : p.xpos.toNat < 255)
    (hs : p.next_sprite.toNat < 245) :
    absCore (Render.tile_f0 p) = PpuRender.tile_f0 (absCore p) := by
  have k := cw_keep p b
  have body : ∀ c : Core, Base c → c.xpos.toNat < 255 → c.next_sprite.toNat < 245 →
      absCore (let fastr : Core × Bool := if c.r717_pixels then whole_tile c else (c, false)
        if fastr.2 then fastr.1
        else
          let p := fastr.1
          let endx := if XPOS_END ≤ p.xpos.toUInt32 + 8 then XPOS_END else p.xpos.toUInt32 + 8
          let p := { p with tileword := p.ntileword, attrib := p.nattrib, endx := endx.toUInt8 }
          let p :=
            if p.win_draw_state &&& WIN_DRAW_STARTED != 0 then
              let col := ((p.xpos.toNat + p.wscx.toNat) / 8) % 32
              fetch_map p (win_map_row p + col)
            else
              let lag : Nat := if p.cgb then 1 else 0
              let col := ((p.scx.toNat + p.xpos.toNat + 1 - lag) / 8) &&& 0x1F
              fetch_map p (bg_map_row p + col)
          tile_inc p PState.Tile1)
      = (match (absCore c).r717_pixels with
          | true => (match PpuRender.whole_tile_result (absCore c) with
            | true => PpuRender.whole_tile (absCore c)
            | false => PpuRender.tile_f0_fetch (absCore c))
          | false => PpuRender.tile_f0_fetch (absCore c)) := by
    intro c bc xc sc
    have f := tile_f0_fetch_link c bc xc sc
    have w := whole_tile_link c
    have er : (absCore c).r717_pixels = c.r717_pixels := rfl
    have nof : (whole_tile c).2 = false → (whole_tile c).1 = c := by
      rw [whole_tile_eq]
      cases wok c
      · intro _; rfl
      · intro h; exact Bool.noConfusion h
    have g : absCore (let p := c
          let endx := if XPOS_END ≤ p.xpos.toUInt32 + 8 then XPOS_END else p.xpos.toUInt32 + 8
          let p := { p with tileword := p.ntileword, attrib := p.nattrib, endx := endx.toUInt8 }
          let p :=
            if p.win_draw_state &&& WIN_DRAW_STARTED != 0 then
              let col := ((p.xpos.toNat + p.wscx.toNat) / 8) % 32
              fetch_map p (win_map_row p + col)
            else
              let lag : Nat := if p.cgb then 1 else 0
              let col := ((p.scx.toNat + p.xpos.toNat + 1 - lag) / 8) &&& 0x1F
              fetch_map p (bg_map_row p + col)
          tile_inc p PState.Tile1) = PpuRender.tile_f0_fetch (absCore c) :=
      (congrArg (fun z => absCore (tile_inc z PState.Tile1)) (tile_f0_fetch_eq _)).trans f
    rw [er]
    cases hr : c.r717_pixels
    · exact g
    · simp only [if_true]
      rw [← w.1, ← w.2]
      cases h : (whole_tile c).2
      · simp only [Bool.false_eq_true, if_false]
        rw [nof h]
        exact g
      · rfl
  exact after_check_win p
    (fun c => let fastr : Core × Bool := if c.r717_pixels then whole_tile c else (c, false)
      if fastr.2 then fastr.1
      else
        let p := fastr.1
        let endx := if XPOS_END ≤ p.xpos.toUInt32 + 8 then XPOS_END else p.xpos.toUInt32 + 8
        let p := { p with tileword := p.ntileword, attrib := p.nattrib, endx := endx.toUInt8 }
        let p :=
          if p.win_draw_state &&& WIN_DRAW_STARTED != 0 then
            let col := ((p.xpos.toNat + p.wscx.toNat) / 8) % 32
            fetch_map p (win_map_row p + col)
          else
            let lag : Nat := if p.cgb then 1 else 0
            let col := ((p.scx.toNat + p.xpos.toNat + 1 - lag) / 8) &&& 0x1F
            fetch_map p (bg_map_row p + col)
        tile_inc p PState.Tile1)
    (fun c => match c.r717_pixels with
      | true => (match PpuRender.whole_tile_result c with
        | true => PpuRender.whole_tile c
        | false => PpuRender.tile_f0_fetch c)
      | false => PpuRender.tile_f0_fetch c)
    (fun _ _ => body _ k.1 (by rw [k.2.1]; exact hx) (by rw [k.2.2.1]; exact hs))

/-! ## `Tile::f5` -/

/-- The bounds of the pixel loop of `Tile::f5`. -/
structure Run5 (e : UInt8) (p : Core) : Prop where
  base : Base p
  lt : p.xpos.toNat < e.toNat
  le : e.toNat ≤ 168
  ns : p.next_sprite.toNat + 11 * (e.toNat - p.xpos.toNat) < 245

/-- What follows the decrement of the budget in the specification's pixel loop. -/
def nx5 : Nat → PpuState.PpuCore → Nat → PpuState.PpuCore
  | 0, t, _ => t
  | k + 1, t, e => (match intLtb t.cycles (Int.ofNat 0) with
    | true => t
    | false => PpuRender.tile_f5_turn k t e)

theorem tail_eq (k : Nat) (q : PpuState.PpuCore) (e : Nat) : PpuRender.tile_f5_tail k q e =
    (let r := PpuRender.plot_pixel q
     match Nat.beq r.xpos e with
     | true => (match Nat.blt e 168 with
       | true => PpuRender.next_call r (Int.ofNat 1) .PsTile0
       | false => PpuRender.xpos_end r)
     | false => nx5 k { r with cycles := intSub r.cycles (Int.ofNat 1) } e) := by
  cases k <;> rfl

theorem f5_loop_link (e : UInt8) : ∀ (k : Nat) (p : Core), Run5 e p →
    absCore (tile_f5_loop e (k + 1) p) = PpuRender.tile_f5_turn k (absCore p) e.toNat := by
  intro k
  induction k with
  | zero => ?_
  | succ k ih => ?_
  all_goals
    intro p h
    have cw := cw_keep p h.base
    have l := check_win_link p
    rw [tile_f5_loop, PpuRender.tile_f5_turn]
    dsimp only
    rw [← l.1, ← l.2]
    cases hw : (check_win p).2
    case true => rfl
    simp only [Bool.false_eq_true, if_false]
    have cx : (check_win p).1.xpos.toNat < e.toNat := by rw [cw.2.1]; exact h.lt
    have cn : (check_win p).1.next_sprite.toNat + 11 * (e.toNat - (check_win p).1.xpos.toNat)
        < 245 := by rw [cw.2.1, cw.2.2.1]; exact h.ns
    have le := h.le
    have cb := cw.1
    clear l cw h
    generalize (check_win p).1 = c at cx cn cb ⊢
    have hat : PpuPalette.at (absCore c).sp_x (absCore c).next_sprite
        = (c.sp_x.get! c.next_sprite.toNat).toNat := at_bytes c.sp_x _
    have ex : (absCore c).xpos = c.xpos.toNat := rfl
    have eg : (absCore c).cgb = c.cgb := rfl
    rw [hat, ex, eg, ← Ratboy.beq8, ← Ratboy.Ppu.LinkRender.obj_en_link]
    cases ha : (c.sp_x.get! c.next_sprite.toNat == c.xpos && (obj_en c || c.cgb))
    case true => rfl
    simp only [Bool.false_eq_true, if_false]
    -- the sprites skipped
    obtain ⟨d, hm, dx, dn, db⟩ : ∃ d : Core,
        (if (c.sp_x.get! c.next_sprite.toNat == c.xpos) = true then skip_sprites_at_x 11 c else c) = d ∧
          d.xpos = c.xpos ∧ d.next_sprite.toNat ≤ c.next_sprite.toNat + 11 ∧ Base d := by
      refine ⟨_, rfl, ?_⟩
      cases (c.sp_x.get! c.next_sprite.toNat == c.xpos)
      · simp only [Bool.false_eq_true, if_false]
        exact ⟨trivial, by omega, cb⟩
      · simp only [if_true]
        have g := skip_at_glob 11 c
        obtain ⟨_, _, _, s4, s5, s6, s7, s8, s9, s10⟩ := g
        exact ⟨loops_skip_at_xpos 11 c, s10, cb.of_glob_except ⟨s4, s5, s6, s7, s8, s9⟩⟩
    rw [hm]
    cases ha2 : (c.sp_x.get! c.next_sprite.toNat == c.xpos)
    all_goals
      rw [ha2] at hm
      simp only [Bool.false_eq_true, if_false, if_true] at hm ⊢
    all_goals try rw [show absCore c = absCore d from congrArg absCore hm]
    all_goals try rw [show PpuRender.skip_at_x 11 (absCore c) = absCore d from
      (skip_sprites_at_x_link 11 c (by omega)).symm.trans (congrArg absCore hm)]
    all_goals
      clear hm ha2 ha
      have dlt : d.xpos.toNat < 255 := by rw [dx]; omega
      have pl := plot_pixel_link d dlt
      have px : (plot_pixel d).xpos.toNat = c.xpos.toNat + 1 := by
        rw [loops_plot_pixel_xpos, loops_u8_succ _ dlt, dx]
      have pg := plot_glob d
      have pb := db.of_glob pg
      have pn : (plot_pixel d).next_sprite = d.next_sprite := by
        simp only [glob, Prod.mk.injEq] at pg
        exact pg.2.2.2.2.2.2.1
      rw [tail_eq]
      dsimp only
      rw [← pl]
      generalize plot_pixel d = r at px pb pn ⊢
      have rx : (absCore r).xpos = r.xpos.toNat := rfl
      rw [rx, Ratboy.beq8]
      cases hx : Nat.beq r.xpos.toNat e.toNat
      case true =>
        simp only [if_true]
        have lt : (e.toUInt32 < XPOS_END) = (e.toNat < 168) := by
          rw [UInt32.lt_iff_toNat_lt, UInt8.toNat_toUInt32]; rfl
        rw [Ratboy.blt_dec]
        simp only [lt]
        by_cases c2 : e.toNat < 168
        · rw [if_pos c2, decide_eq_true c2]
          exact next_call_one r _ pb.c
        · rw [if_neg c2, decide_eq_false c2]
          exact xpos_end_base r pb
      simp only [Bool.false_eq_true, if_false]
      have up := (i64_range r.cycles).2
      have o : (1 : Int64).toInt = 1 := by decide
      have pc := pb.c
      have cyc : (r.cycles - 1).toInt = r.cycles.toInt - 1 := by
        rw [i64_sub _ _ (by omega) (by omega), o]
      have tq : absCore { r with cycles := r.cycles - 1 }
          = { absCore r with cycles := intSub (absCore r).cycles (Int.ofNat 1) } := by
        have : (absCore r).cycles = r.cycles.toInt := rfl
        rw [this, intSub_eq]
        show _ = { absCore r with cycles := r.cycles.toInt - 1 }
        rw [← cyc]; rfl
      have negp : r.cycles - 1 < 0 → r.cycles.toInt - 1 < 0 := fun h => by
        have := Int64.lt_iff_toInt_lt.mp h
        rw [cyc] at this; exact this
      have negn : r.cycles.toInt - 1 < 0 → r.cycles - 1 < 0 := fun h =>
        Int64.lt_iff_toInt_lt.mpr (by rw [cyc]; exact h)
      first
      | (refine Eq.trans (?_ : _ = nx5 0 (absCore { r with cycles := r.cycles - 1 }) e.toNat)
           (congrArg (fun t => nx5 0 t e.toNat) tq)
         show absCore (if r.cycles - 1 < 0 then { r with cycles := r.cycles - 1 }
             else tile_f5_loop e 0 { r with cycles := r.cycles - 1 })
             = absCore { r with cycles := r.cycles - 1 }
         split <;> rfl)
      | (refine Eq.trans (?_ : _ = nx5 (k + 1) (absCore { r with cycles := r.cycles - 1 }) e.toNat)
           (congrArg (fun t => nx5 (k + 1) t e.toNat) tq)
         have tc : (absCore { r with cycles := r.cycles - 1 }).cycles = r.cycles.toInt - 1 := cyc
         rw [nx5, tc, Ratboy.intLtb_eq]
         by_cases n : r.cycles - 1 < 0
         · have n' : r.cycles.toInt - 1 < Int.ofNat 0 := negp n
           rw [if_pos n, decide_eq_true n']
         · have n' : ¬ r.cycles.toInt - 1 < Int.ofNat 0 := fun x => n (negn x)
           rw [if_neg n, decide_eq_false n']
           clear negp negn
           have ne : r.xpos.toNat ≠ e.toNat := Nat.ne_of_beq_eq_false hx
           have tb : Base { r with cycles := r.cycles - 1 } :=
             ⟨by show 0 ≤ (r.cycles - 1).toInt
                 rw [cyc]
                 have : ¬ r.cycles.toInt - 1 < 0 := n'
                 omega, pb.ly, pb.m2⟩
           have h' : Run5 e { r with cycles := r.cycles - 1 } :=
             ⟨tb, show r.xpos.toNat < e.toNat by omega, le,
               show r.next_sprite.toNat + 11 * (e.toNat - r.xpos.toNat) < 245 by rw [pn]; omega⟩
           exact ih _ h')

theorem tile_f5_link (p : Core) (b : Base p) (hx : p.xpos.toNat < p.endx.toNat)
    (he : p.endx.toNat ≤ 168) (hs : p.next_sprite.toNat + 11 * (p.endx.toNat - p.xpos.toNat) < 245) :
    absCore (Render.tile_f5 p) = PpuRender.tile_f5 (absCore p) := by
  have h : Run5 p.endx { p with state := PState.Tile5 } :=
    ⟨b.of_glob_except ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hx, he, hs⟩
  have l := f5_loop_link p.endx 511 _ h
  have e : PpuRender.tile_f5 (absCore p)
      = PpuRender.tile_f5_turn 511 { absCore p with state := .PsTile5 } p.endx.toNat := by
    unfold PpuRender.tile_f5
    rw [show (512 : Nat) = 511 + 1 from rfl, PpuRender.tile_f5_top]
    rfl
  rw [e]
  exact l

/-! ## `StartWindowDraw` -/

theorem win_f2_link (p : Core) (b : Base p) (hx : p.xpos.toNat < 255)
    (hs : p.next_sprite.toNat < 245) :
    absCore (win_f2 p) = PpuRender.win_f2 (absCore p) := by
  have r : absCore { p with reg0 := tile_byte p false }
      = { absCore p with reg0 := PpuRender.tile_byte (absCore p) false } := by
    rw [← tile_byte_link]; rfl
  exact (win_inc_link { p with reg0 := tile_byte p false } PState.Win3
    (b.of_glob_except ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) hx hs).trans
    (congrArg (fun z => PpuRender.win_inc z .PsWin3) r)

theorem win_f4_link (p : Core) (b : Base p) (hx : p.xpos.toNat < 255)
    (hs : p.next_sprite.toNat < 245) :
    absCore (win_f4 p) = PpuRender.win_f4 (absCore p) := by
  have r : absCore { p with ntileword := tile_word p.reg0 (tile_byte p true) p.nattrib }
      = { absCore p with ntileword := (PpuRender.tile_word (absCore p).reg0
          (PpuRender.tile_byte (absCore p) true) (absCore p).nattrib) } := by
    rw [← tile_byte_link]
    show _ = { absCore p with ntileword :=
      (PpuRender.tile_word p.reg0.toNat (tile_byte p true).toNat p.nattrib.toNat) }
    rw [← tile_word_link]; rfl
  exact (win_inc_link { p with ntileword := tile_word p.reg0 (tile_byte p true) p.nattrib } PState.Win5
    (b.of_glob_except ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) hx hs).trans
    (congrArg (fun z => PpuRender.win_inc z .PsWin5) r)

/- The specification's `win_f0` in three parts. -/
def wC (s : PpuState.PpuCore) : PpuState.PpuCore :=
  match !(Nat.beq (PpuRender.wx0_extra s (Int.ofNat s.xpos) s.win_draw_state) 0) with
  | true => PpuRender.next_call s (Int.ofNat 2) .PsWin1
  | false => PpuRender.win_inc s .PsWin1

def wB (r : PpuState.PpuCore) : PpuState.PpuCore :=
  wC (match !(Nat.beq (Nat.land r.win_draw_state 2) 0) with
    | true => PpuRender.fetch_map r (PpuRender.win_map_row r)
    | false => PpuRender.fetch_map r (PpuRender.bg_map_row r))

def wA (q : PpuState.PpuCore) : PpuState.PpuCore :=
  wB { q with wscx := (8 + 256 - q.xpos) % 256 }

theorem win_f0_link (p : Core) (b : Base p) (hx : p.xpos.toNat < 255)
    (hs : p.next_sprite.toNat < 245) :
    absCore (win_f0 p) = PpuRender.win_f0 (absCore p) := by
  let endx := if XPOS_END ≤ p.xpos.toUInt32 + 8 then XPOS_END else p.xpos.toUInt32 + 8
  let q : Core := if p.xpos == p.endx
    then { p with tileword := p.ntileword, attrib := p.nattrib, endx := endx.toUInt8 } else p
  let r : Core := { q with wscx := 8 - q.xpos }
  let s : Core := if r.win_draw_state &&& WIN_DRAW_STARTED != 0 then fetch_map r (win_map_row r)
    else fetch_map r (bg_map_row r)
  have m : Render.win_f0 p =
      if wx0_extra s s.xpos.toNat.toInt32 s.win_draw_state != 0 then next_call s 2 PState.Win1
      else win_inc s PState.Win1 := rfl
  have qx : q.xpos = p.xpos := by
    show (ite _ _ _ : Core).xpos = _
    split <;> rfl
  have ql : absCore q = (match Nat.beq (absCore p).xpos (absCore p).endx with
      | true => { absCore p with tileword := (absCore p).ntileword, attrib := (absCore p).nattrib,
                                 endx := PpuRender.end_of_tile_x (absCore p).xpos }
      | false => absCore p) := by
    have ex : (absCore p).xpos = p.xpos.toNat := rfl
    have ee : (absCore p).endx = p.endx.toNat := rfl
    show absCore (ite _ _ _) = _
    rw [ex, ee, ← Ratboy.beq8, ← end_of_tile_x_link]
    cases (p.xpos == p.endx)
    · rfl
    · rfl
  have qb : Base q := by
    refine b.of_glob_except ?_
    show (ite _ _ _ : Core).ly = _ ∧ _
    dsimp only [q]
    split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have qn : q.next_sprite = p.next_sprite := by
    show (ite _ _ _ : Core).next_sprite = _
    split <;> rfl
  have rl : absCore r = { absCore q with wscx := (8 + 256 - (absCore q).xpos) % 256 } := by
    have w : (8 - q.xpos).toNat = (8 + 256 - q.xpos.toNat) % 256 := by
      have := q.xpos.toNat_lt
      rw [UInt8.toNat_sub, show (8 : UInt8).toNat = 8 from rfl]; omega
    show _ = { absCore q with wscx := (8 + 256 - q.xpos.toNat) % 256 }
    rw [← w]; rfl
  have sl : absCore s = (match !(Nat.beq (Nat.land (absCore r).win_draw_state 2) 0) with
      | true => PpuRender.fetch_map (absCore r) (PpuRender.win_map_row (absCore r))
      | false => PpuRender.fetch_map (absCore r) (PpuRender.bg_map_row (absCore r))) := by
    have a : (r.win_draw_state &&& WIN_DRAW_STARTED != 0)
        = !(Nat.beq (Nat.land (absCore r).win_draw_state 2) 0) := Ratboy.some8 _ _
    show absCore (ite _ _ _) = _
    rw [a, ← win_map_row_link, ← bg_map_row_link, ← LinkRender.fetch_map_link,
      ← LinkRender.fetch_map_link]
    cases !(Nat.beq (Nat.land (absCore r).win_draw_state 2) 0)
    · rfl
    · rfl
  have sg : s.xpos = p.xpos ∧ s.next_sprite = p.next_sprite ∧ Base s := by
    have g : s.xpos = q.xpos ∧ s.next_sprite = q.next_sprite ∧ s.ly = q.ly ∧ s.ly_time = q.ly_time ∧
        s.ds = q.ds ∧ s.cgb = q.cgb ∧ s.now = q.now ∧ s.cycles = q.cycles := by
      dsimp only [s]
      split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨g.1.trans qx, g.2.1.trans qn, qb.of_glob_except g.2.2⟩
  have e0 : PpuRender.win_f0 (absCore p) = wA (match Nat.beq (absCore p).xpos (absCore p).endx with
      | true => { absCore p with tileword := (absCore p).ntileword, attrib := (absCore p).nattrib,
                                 endx := PpuRender.end_of_tile_x (absCore p).xpos }
      | false => absCore p) := rfl
  have e : PpuRender.win_f0 (absCore p) = wC (absCore s) :=
    e0.trans ((congrArg wA ql.symm).trans ((congrArg wB rl.symm).trans (congrArg wC sl.symm)))
  rw [m, e]
  unfold wC
  clear e e0 sl rl ql
  generalize s = t at sg ⊢
  obtain ⟨tx, tn, tb⟩ := sg
  have w := wx0_extra_link t t.xpos.toNat.toInt32 t.win_draw_state
  rw [loops_i32_byte] at w
  have ex : (absCore t).xpos = t.xpos.toNat := rfl
  have ed : (absCore t).win_draw_state = t.win_draw_state.toNat := rfl
  have nz : (wx0_extra t t.xpos.toNat.toInt32 t.win_draw_state != 0)
      = !(Nat.beq (wx0_extra t t.xpos.toNat.toInt32 t.win_draw_state).toNat 0) := by
    generalize wx0_extra t t.xpos.toNat.toInt32 t.win_draw_state = v
    have c : (v = 0) = (v.toNat = 0) := by
      rw [← UInt32.toNat_inj]; rfl
    rw [Ratboy.beq_dec]
    by_cases h : v.toNat = 0
    · have : v = 0 := c ▸ h
      subst this; rfl
    · rw [decide_eq_false h]
      have : v ≠ 0 := fun q => h (c ▸ q)
      exact bne_iff_ne.mpr this
  rw [ex, ed, show Int.ofNat t.xpos.toNat = (t.xpos.toNat : Int) from rfl, ← w, nz]
  cases !(Nat.beq (wx0_extra t t.xpos.toNat.toInt32 t.win_draw_state).toNat 0)
  · exact win_inc_link t PState.Win1 tb (by rw [tx]; exact hx) (by rw [tn]; exact hs)
  · exact next_call_two t PState.Win1 tb.c

/-! ## `dispatch_state` -/

/-- The bounds a state runs under: a budget that is not negative, the line's times in range, and the
pixel and sprite counters far from wrapping. -/
structure Ok (p : Core) : Prop where
  base : Base p
  x : p.xpos.toNat < 255
  ns : p.next_sprite.toNat < 243
  five : p.state = PState.Tile5 → p.xpos.toNat < p.endx.toNat ∧ p.endx.toNat ≤ 168 ∧
    p.next_sprite.toNat + 11 * (p.endx.toNat - p.xpos.toNat) < 245

theorem dispatch_state_link (p : Core) (h : Ok p) :
    absCore (Render.dispatch_state p) = PpuRenderRun.dispatch_on (absCore p).state (absCore p) := by
  have b := h.base
  have c := b.c
  have x := h.x
  have n : p.next_sprite.toNat < 245 := by have := h.ns; omega
  have e : (absCore p).state = absPState p.state := rfl
  rw [e]
  unfold Render.dispatch_state
  cases s : p.state
  case M2Ly0 => exact m2_ly0_link p (by omega)
  case M2LyNon0F0 => exact m2_lynon0_f0_link p (by omega)
  case M2LyNon0F1 => exact m2_lynon0_f1_link p (by omega)
  case M3StartF0 => exact LinkRender.m3_start_f0_link p
  case M3StartF1 => exact m3_start_f1_link p c
  case Tile0 => exact tile_f0_link p b x n
  case Tile1 => exact tile_simple_link p PState.Tile2 b x n
  case Tile2 => exact tile_f2_link p b x n
  case Tile3 => exact tile_simple_link p PState.Tile4 b x n
  case Tile4 => exact tile_f4_link p b x n
  case Tile5 => exact tile_f5_link p b (h.five s).1 (h.five s).2.1 (h.five s).2.2
  case Load0 => exact load_f0_link p b
  case Load1 => exact load_f1_link p b x n
  case Load2 => exact load_byte_link p false b x n
  case Load3 => exact load_f3_link p b x n
  case Load4 => exact load_byte_link p true b x n
  case Load5 => exact load_f5_link p b x h.ns
  case Win0 => exact win_f0_link p b x n
  case Win1 => exact win_inc_link p PState.Win2 b x n
  case Win2 => exact win_f2_link p b x n
  case Win3 => exact win_inc_link p PState.Win4 b x n
  case Win4 => exact win_f4_link p b x n
  case Win5 => exact win_inc_link p PState.Tile0 b x n

end Ratboy.Ppu.LinkRenderRun
