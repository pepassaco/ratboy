/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.CatchUpA
namespace Ratboy.Ppu.CatchUp
open Ratboy.Ppu Ratboy.Ppu.Ppu Ratboy.Ppu.Render Ratboy.Ppu.Sprites

/-! ### The two loops that stop when the budget runs out -/

/-- The fetch a step of `m3_start_f1_loop` does. -/
def m3g (p : Core) : Core :=
  let phase := p.xpos &&& 7
  if phase == 0 then
    if p.win_draw_state &&& WIN_DRAW_STARTED != 0 then
      fetch_map p (win_map_row p + (p.wscx.toNat / 8) % 32)
    else
      fetch_map p (bg_map_row p + p.scx.toNat / 8)
  else if phase == 2 then { p with reg0 := tile_byte p false }
  else if phase == 4 then
    let r1 := tile_byte p true
    { p with ntileword := tile_word p.reg0 r1 p.nattrib }
  else p

/-- A whole step. -/
def m3step (p : Core) : Core :=
  { m3g p with xpos := (m3g p).xpos + 1, cycles := (m3g p).cycles - 1 }

theorem m3_loop_succ (n : Nat) (p : Core) : m3_start_f1_loop (n + 1) p =
    if p.xpos.toUInt32 < MAX_M3START_CYCLES then
      if (p.xpos &&& 7) == (p.scx &&& 7) then (p, false)
      else if (m3step p).cycles < 0 then (m3step p, true) else m3_start_f1_loop n (m3step p)
    else (p, false) := rfl

theorem m3g_keep (p : Core) : (m3g p).xpos = p.xpos ∧ (m3g p).cycles = p.cycles ∧
    (m3g p).now = p.now ∧ (m3g p).state = p.state ∧ (m3g p).kept = p.kept := by
  unfold m3g
  simp only []
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem m3g_A (x y d) (p : Core) : m3g (A x y d p) = A x y d (m3g p) := by
  unfold m3g
  show (if p.xpos &&& 7 == 0 then (if p.win_draw_state &&& WIN_DRAW_STARTED != 0 then _ else _)
    else if p.xpos &&& 7 == 2 then _ else if p.xpos &&& 7 == 4 then _ else _)
    = A x y d (if p.xpos &&& 7 == 0 then (if p.win_draw_state &&& WIN_DRAW_STARTED != 0 then _ else _)
    else if p.xpos &&& 7 == 2 then _ else if p.xpos &&& 7 == 4 then _ else _)
  repeat' split
  all_goals rfl

def m3x (q : Core) : Core := { q with xpos := q.xpos + 1 }

theorem m3step_eq (p : Core) : m3step p = next_call (m3x (m3g p)) 1 (m3g p).state := rfl

theorem m3step_A (x y d) (p : Core) : m3step (A x y d p) = A x y d (m3step p) := by
  have e : ∀ q, m3x (A x y d q) = A x y d (m3x q) := fun _ => rfl
  have st : ∀ q, (A x y d q).state = q.state := fun _ => rfl
  rw [m3step_eq, m3step_eq, m3g_A, e, st]
  exact next_call_A x y d _ _ _

theorem m3step_keep (p : Core) : (m3step p).xpos = p.xpos + 1 ∧ (m3step p).cycles = p.cycles - 1 ∧
    (m3step p).now = p.now ∧ (m3step p).state = p.state ∧ (m3step p).kept = p.kept := by
  have h := m3g_keep p
  refine ⟨?_, ?_, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  · show (m3g p).xpos + 1 = _; rw [h.1]
  · show (m3g p).cycles - 1 = _; rw [h.2.1]

theorem lt0 (c : Int64) : c < 0 ↔ c.toInt < 0 := Int64.lt_iff_toInt_lt
theorem ge0 (c : Int64) : c ≥ 0 ↔ 0 ≤ c.toInt := Int64.le_iff_toInt_le

theorem sub1_toInt (c : Int64) (h : 0 ≤ c.toInt) : (c - 1).toInt = c.toInt - 1 := by
  have : c.toInt < 2 ^ 63 := by
    have h1 : c.toInt = c.toBitVec.toInt := rfl
    have h2 := c.toBitVec.isLt
    rw [h1, BitVec.toInt_eq_toNat_cond]
    split <;> omega
  have e : (1 : Int64).toInt = 1 := rfl
  rw [Int64.toInt_sub, e, Int.bmod_eq_of_le] <;> omega

theorem xpos_succ (p : Core) (h : p.xpos.toUInt32 < MAX_M3START_CYCLES) :
    p.xpos.toNat < 80 ∧ (p.xpos + 1).toNat = p.xpos.toNat + 1 := by
  have h' : p.xpos.toNat < 80 := by
    have := UInt32.lt_iff_toNat_lt.mp h
    simpa [MAX_M3START_CYCLES, UInt8.toNat_toUInt32] using this
  refine ⟨h', ?_⟩
  have e : (1 : UInt8).toNat = 1 := rfl
  rw [UInt8.toNat_add, e, Nat.mod_eq_of_lt (by omega)]

theorem m3_loop_fuel : ∀ (n m : Nat) (p : Core), 80 - p.xpos.toNat ≤ n → 80 - p.xpos.toNat ≤ m →
    m3_start_f1_loop n p = m3_start_f1_loop m p := by
  have stop : ∀ (m : Nat) (p : Core), 80 - p.xpos.toNat = 0 → m3_start_f1_loop m p = (p, false) := by
    intro m p h
    cases m with
    | zero => rfl
    | succ m =>
      rw [m3_loop_succ, if_neg]
      intro hc; have := (xpos_succ p hc).1; omega
  intro n
  induction n with
  | zero => intro m p h _; rw [stop 0 p (by omega), stop m p (by omega)]
  | succ n ih =>
    intro m p h1 h2
    cases m with
    | zero => rw [stop 0 p (by omega), stop (n + 1) p (by omega)]
    | succ m =>
      rw [m3_loop_succ, m3_loop_succ]
      split
      · rename_i hx
        have hx' := xpos_succ p hx
        have e : (m3step p).xpos.toNat = p.xpos.toNat + 1 := by rw [(m3step_keep p).1, hx'.2]
        rw [ih m (m3step p) (by omega) (by omega)]
      · rfl

theorem A_cycles_toInt (x y) (d : Nat) (p : Core) (hd : d < 2 ^ 32) (h0 : -(2 ^ 62) ≤ p.cycles.toInt)
    (h1 : p.cycles.toInt < 2 ^ 62) : (A x y d p).cycles.toInt = p.cycles.toInt + d := by
  have td := toInt_nat d (by omega)
  show (p.cycles + d.toUInt64.toInt64).toInt = _
  rw [toInt_add_small _ _ (by omega) (by omega), td]

/-- The loop under more budget: either it ends the same way, or it ran out, the bigger budget did
not, and it goes on from where the smaller one stopped. -/
theorem m3_loop_A (x y) (d : Nat) (hd : d < 2 ^ 32) : ∀ (n : Nat) (p : Core), 0 ≤ p.cycles.toInt →
    p.cycles.toInt < 2 ^ 62 →
    let r := m3_start_f1_loop n p
    r.1.kept = p.kept ∧ r.1.now = p.now ∧ r.1.state = p.state ∧
    (m3_start_f1_loop n (A x y d p) = (A x y d r.1, r.2) ∨
      (r.2 = true ∧ r.1.cycles < 0 ∧ -1 ≤ r.1.cycles.toInt ∧ 0 ≤ (A x y d r.1).cycles.toInt ∧
        ∃ m, r.1.xpos.toNat + m = p.xpos.toNat + n ∧
          m3_start_f1_loop n (A x y d p) = m3_start_f1_loop m (A x y d r.1))) := by
  intro n
  induction n with
  | zero => intro p _ _; exact ⟨rfl, rfl, rfl, Or.inl rfl⟩
  | succ n ih =>
    intro p h0 h1
    have hk := m3step_keep p
    rw [m3_loop_succ n p, m3_loop_succ n (A x y d p)]
    simp only [show (A x y d p).xpos = p.xpos from rfl, show (A x y d p).scx = p.scx from rfl]
    by_cases hx : p.xpos.toUInt32 < MAX_M3START_CYCLES
    case neg => simp only [if_neg hx]; exact ⟨trivial, trivial, trivial, Or.inl trivial⟩
    by_cases he : ((p.xpos &&& 7) == (p.scx &&& 7)) = true
    case pos => simp only [if_pos hx, if_pos he]; exact ⟨trivial, trivial, trivial, Or.inl trivial⟩
    simp only [if_pos hx, if_neg he, m3step_A]
    have hc : (m3step p).cycles.toInt = p.cycles.toInt - 1 := by rw [hk.2.1, sub1_toInt _ h0]
    have hA : (A x y d (m3step p)).cycles.toInt = p.cycles.toInt - 1 + d := by
      rw [A_cycles_toInt x y d _ hd (by omega) (by omega), hc]
    by_cases hz : (m3step p).cycles < 0
    case pos =>
      have hz' := (lt0 _).mp hz
      simp only [if_pos hz]
      refine ⟨hk.2.2.2.2, hk.2.2.1, hk.2.2.2.1, ?_⟩
      by_cases hz2 : (A x y d (m3step p)).cycles < 0
      · exact Or.inl (by simp only [if_pos hz2])
      · have hz2' : 0 ≤ (A x y d (m3step p)).cycles.toInt := by
          have := mt (lt0 _).mpr hz2; omega
        refine Or.inr ⟨trivial, hz, by omega, hz2', n, ?_, by simp only [if_neg hz2]⟩
        show (m3step p).xpos.toNat + n = p.xpos.toNat + (n + 1)
        rw [hk.1, (xpos_succ p hx).2]; omega
    case neg =>
      have hz' : 0 ≤ (m3step p).cycles.toInt := by have := mt (lt0 _).mpr hz; omega
      have hz2 : ¬ (A x y d (m3step p)).cycles < 0 := by
        intro h; have := (lt0 _).mp h; omega
      simp only [if_neg hz, if_neg hz2]
      have I := ih (m3step p) hz' (by omega)
      refine ⟨I.1.trans hk.2.2.2.2, I.2.1.trans hk.2.2.1, I.2.2.1.trans hk.2.2.2.1, ?_⟩
      rcases I.2.2.2 with I3 | ⟨a, b, c', c, m, e, f⟩
      · exact Or.inl I3
      · refine Or.inr ⟨a, b, c', c, m, ?_, f⟩
        rw [hk.1, (xpos_succ p hx).2] at e; omega

/-- `m3_start_f1` after its loop. -/
def m3_tail (p : Core) : Core :=
  let p := load_sprite_list p
  let p := { p with xpos := 0, endx := 8 - (p.scx &&& 7) }
  let nx := match (p.scx &&& 7).toNat with
    | 0 => PState.Tile0
    | 1 => PState.Tile1
    | 2 => PState.Tile2
    | 3 => PState.Tile3
    | 4 => PState.Tile4
    | _ => PState.Tile5
  let c : Int64 := if p.cgb then 0 else 1
  let first := (p.sp_x.get! 0).toUInt32
  next_call p (c + (x0_sprite_wait p first).toUInt64.toInt64) nx

theorem m3_f1_eq (p : Core) : m3_start_f1 p =
    if (m3_start_f1_loop 80 p).2 then (m3_start_f1_loop 80 p).1
    else m3_tail (m3_start_f1_loop 80 p).1 := rfl

theorem sort_shift_W (x y n k) (ly : Nat) (ex : UInt8) (m b : Nat) (p : Core) :
    sort_shift ly ex m b (W x y n k p) = (W x y n k (sort_shift ly ex m b p).1, (sort_shift ly ex m b p).2) := by
  induction m generalizing b p with
  | zero => rfl
  | succ m ih =>
    simp only [sort_shift]
    show (if _ then sort_shift ly ex m (b - 1) (W x y n k { p with sprite_map := _ }) else _) = _
    split
    · rename_i h
      rw [ih]
      simp only [W] at h ⊢
      rw [if_pos h]
      rfl
    · rename_i h
      simp only [W] at h ⊢
      rw [if_neg h]

theorem sort_loop_W (ly m : Nat) (fuel a : Nat) : Comm (sort_loop ly m fuel a) := by
  intro x y n k p hr
  induction fuel generalizing a p with
  | zero => rfl
  | succ fuel ih =>
    simp only [sort_loop]
    by_cases h : a < m
    · simp only [if_pos h]
      show sort_loop ly m fuel (a + 1) _ = _
      simp only [show (W x y n k p).sprite_map = p.sprite_map from rfl,
        show (W x y n k p).oam_buf = p.oam_buf from rfl, sort_shift_W]
      refine ih (a + 1) { (sort_shift ly _ (a + 1) a p).1 with sprite_map := _ } ?_
      exact r717_of_kept (sort_shift_kept ..) hr
    · simp only [if_neg h]

theorem ensure_sorted_W (ly : Nat) : Comm (fun p => ensure_sorted p ly) := by
  intro x y n k p hr
  show ensure_sorted (W x y n k p) ly = W x y n k (ensure_sorted p ly)
  unfold ensure_sorted
  show (if ly ≥ 144 || p.sprite_num.get! ly &&& 0x80 == 0 then _ else _) = _
  split
  · rfl
  · exact sort_loop_W _ _ _ _ x y n k { p with sprite_num := _ } hr

theorem lsl_loop_W (ly m fuel i : Nat) : Comm (load_sprite_list_loop ly m fuel i) := by
  intro x y n k p hr
  induction fuel generalizing i p with
  | zero => rfl
  | succ fuel ih =>
    simp only [load_sprite_list_loop]
    split
    · exact ih (i + 1) { p with sp_x := _, sp_line := _, sp_oampos := _, sp_word := _ } hr
    · rfl

theorem load_sprite_list_W : Comm load_sprite_list := by
  intro x y n k p hr
  unfold load_sprite_list
  simp only [show (W x y n k p).ly = p.ly from rfl]
  have e := ensure_sorted_W p.ly.toNat x y n k p hr
  simp only at e
  rw [e]
  have hr' : (ensure_sorted p p.ly.toNat).r717_pixels = false :=
    r717_of_kept (ensure_sorted_kept p _) hr
  rw [show num_sprites (W x y n k (ensure_sorted p p.ly.toNat)) p.ly.toNat
    = num_sprites (ensure_sorted p p.ly.toNat) p.ly.toNat from rfl,
    lsl_loop_W _ _ _ _ x y n k _ hr']
  rfl

theorem m3_tail_A (x y d) (p : Core) (hr : p.r717_pixels = false) :
    m3_tail (A x y d p) = A x y d (m3_tail p) := by
  unfold m3_tail
  rw [load_sprite_list_W.A x y d p hr (ds_of_kept (load_sprite_list_kept p))]
  exact next_call_A x y d
    { load_sprite_list p with xpos := 0, endx := 8 - ((load_sprite_list p).scx &&& 7) } _ _

/-- One state under `d` more cycles: it commutes, or it ran out of budget and goes on. -/
def Step (x : UInt64) (y : UInt8) (d : Nat) (f : Core → Core) (p : Core) : Prop :=
  f (A x y d p) = A x y d (f p) ∨
    ((f p).cycles < 0 ∧ -1 ≤ (f p).cycles.toInt ∧ 0 ≤ (A x y d (f p)).cycles.toInt ∧
      (f p).state = p.state ∧ (f p).now = p.now ∧ (f p).kept = p.kept ∧
      f (A x y d p) = f (A x y d (f p)))

theorem m3_f1_step (x y) (d : Nat) (hd : d < 2 ^ 32) (p : Core) (hr : p.r717_pixels = false)
    (h0 : 0 ≤ p.cycles.toInt) (h1 : p.cycles.toInt < 2 ^ 62) : Step x y d m3_start_f1 p := by
  have L := m3_loop_A x y d hd 80 p h0 h1
  simp only at L
  obtain ⟨hk, hnow, hst, L⟩ := L
  unfold Step
  rcases L with L | ⟨hran, hneg, hm1, hpos, m, hm, L⟩
  · left
    rw [m3_f1_eq, m3_f1_eq, L]
    simp only []
    split
    · rfl
    · exact m3_tail_A x y d _ (r717_of_kept hk hr)
  · right
    have e : m3_start_f1 p = (m3_start_f1_loop 80 p).1 := by rw [m3_f1_eq, hran]; rfl
    rw [e]
    refine ⟨hneg, hm1, hpos, hst, hnow, hk, ?_⟩
    have hfu : m3_start_f1_loop m (A x y d (m3_start_f1_loop 80 p).1)
        = m3_start_f1_loop 80 (A x y d (m3_start_f1_loop 80 p).1) := by
      apply m3_loop_fuel
      · show 80 - (m3_start_f1_loop 80 p).1.xpos.toNat ≤ m; omega
      · show 80 - (m3_start_f1_loop 80 p).1.xpos.toNat ≤ 80; omega
    rw [m3_f1_eq, m3_f1_eq, L, hfu]

/-! ### `tile_f5`'s loop -/

theorem cw_now' (p : Core) : (check_win p).1.now = p.now :=
  congrArg (fun r => r.1.now) (check_win_W p.cc p.fb_line p.now p.cycles p)

/-- What a pass of `tile_f5` does to draw its pixel. -/
def f5p (q : Core) : Core :=
  plot_pixel (if q.sp_x.get! q.next_sprite.toNat == q.xpos then skip_sprites_at_x 11 q else q)

theorem f5_loop_succ (e : UInt8) (n : Nat) (p : Core) : tile_f5_loop e (n + 1) p =
    if (check_win p).2 then (check_win p).1 else
    let q := (check_win p).1
    if q.sp_x.get! q.next_sprite.toNat == q.xpos && (obj_en q || q.cgb) then
      { q with current_sprite := q.next_sprite, state := PState.Load0 }
    else if (f5p q).xpos == e then
      if e.toUInt32 < XPOS_END then next_call (f5p q) 1 PState.Tile0 else xpos_end (f5p q)
    else if (next_call (f5p q) 1 (f5p q).state).cycles < 0 then next_call (f5p q) 1 (f5p q).state
    else tile_f5_loop e n (next_call (f5p q) 1 (f5p q).state) := rfl

theorem skip_sprites_eq (m : Nat) (p : Core) : ∃ k, skip_sprites_at_x m p = { p with next_sprite := k } := by
  induction m generalizing p with
  | zero => exact ⟨p.next_sprite, rfl⟩
  | succ m ih =>
    simp only [skip_sprites_at_x]
    split
    · obtain ⟨k, hk⟩ := ih { p with next_sprite := p.next_sprite + 1 }
      exact ⟨k, hk⟩
    · exact ⟨p.next_sprite, rfl⟩

theorem check_win_eq (p : Core) : ∃ a s, (check_win p).1 = { p with win_draw_state := a, state := s }
    ∧ ((check_win p).2 = false → s = p.state) := by
  unfold check_win
  simp only []
  repeat' split
  · exact ⟨p.win_draw_state, p.state, rfl, fun _ => rfl⟩
  · exact ⟨_, PState.Win0, rfl, fun h => by simp at h⟩
  · exact ⟨_, p.state, rfl, fun _ => rfl⟩

theorem plot_keep (p : Core) (hr : p.r717_pixels = false) :
    (plot_pixel p).xpos = p.xpos + 1 ∧ (plot_pixel p).endx = p.endx ∧ (plot_pixel p).state = p.state ∧
    (plot_pixel p).now = p.now ∧ (plot_pixel p).cycles = p.cycles := by
  rw [plot_pixel_eq p hr]
  obtain ⟨a, b, h⟩ := pp_win_eq p
  unfold shift_sprites
  rw [h]
  obtain ⟨w, hw⟩ := shift_loop_eq p.xpos.toNat.toInt32 ((p.next_sprite.toNat.toInt32 - 1).toInt.toNat + 1)
    (p.next_sprite.toNat.toInt32 - 1) { p with win_draw_state := a, win_ypos := b }
  rw [hw]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem f5p_keep (q : Core) (hr : q.r717_pixels = false) :
    (f5p q).xpos = q.xpos + 1 ∧ (f5p q).endx = q.endx ∧ (f5p q).state = q.state ∧
    (f5p q).now = q.now ∧ (f5p q).cycles = q.cycles ∧ (f5p q).kept = q.kept := by
  unfold f5p
  split
  · obtain ⟨k, hk⟩ := skip_sprites_eq 11 q
    rw [hk]
    have h := plot_keep { q with next_sprite := k } hr
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2,
      (plot_pixel_kept _).trans (show ({ q with next_sprite := k } : Core).kept = q.kept from rfl)⟩
  · have h := plot_keep q hr
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, plot_pixel_kept _⟩

theorem f5p_A (x y d) (q : Core) (hr : q.r717_pixels = false) : f5p (A x y d q) = A x y d (f5p q) := by
  have key : ∀ q : Core, q.r717_pixels = false → plot_pixel (A x y d q) = A x y d (plot_pixel q) :=
    fun q hr => plot_pixel_W.A x y d q hr (ds_of_kept (plot_pixel_kept q))
  unfold f5p
  show plot_pixel (if q.sp_x.get! q.next_sprite.toNat == q.xpos then _ else _) = _
  split
  · rw [(skip_sprites_W 11).A x y d q hr (ds_of_kept (skip_sprites_at_x_kept 11 q))]
    exact key _ (r717_of_kept (skip_sprites_at_x_kept 11 q) hr)
  · exact key q hr

attribute [local irreducible] f5p

/-- How many passes `tile_f5`'s loop can still make. -/
def meas (e x : UInt8) : Nat := (e - x - 1).toNat + 1

theorem meas_le (e x : UInt8) : meas e x ≤ 256 := by
  have := (e - x - 1).toNat_lt; unfold meas; omega

theorem meas_succ (e x : UInt8) (h : x + 1 ≠ e) : meas e (x + 1) + 1 = meas e x := by
  have h' : (x + 1).toNat ≠ e.toNat := fun c => h (UInt8.toNat_inj.mp c)
  have one : (1 : UInt8).toNat = 1 := rfl
  have := x.toNat_lt
  have := e.toNat_lt
  unfold meas
  simp only [UInt8.toNat_sub, UInt8.toNat_add, one] at h' ⊢
  omega

theorem f5_fuel (e : UInt8) : ∀ (n m : Nat) (p : Core), p.r717_pixels = false →
    meas e p.xpos ≤ n → meas e p.xpos ≤ m → tile_f5_loop e n p = tile_f5_loop e m p := by
  intro n
  induction n with
  | zero => intro m p _ h _; unfold meas at h; exact False.elim (by omega)
  | succ n ih =>
    intro m p hr h1 h2
    cases m with
    | zero => unfold meas at h2; exact False.elim (by omega)
    | succ m =>
      rw [f5_loop_succ, f5_loop_succ]
      split
      · rfl
      · rename_i hcw
        obtain ⟨a, s, hq, _⟩ := check_win_eq p
        have hrq := r_cw hr
        have hx : (check_win p).1.xpos = p.xpos := by rw [hq]
        simp only []
        split
        · rfl
        · split
          · rfl
          · rename_i hne
            split
            · rfl
            · have hk := f5p_keep _ hrq
              have hne' : p.xpos + 1 ≠ e := by
                intro c; apply hne; rw [hk.1, hx, c]; exact u8_beq_refl e
              have hm := meas_succ e p.xpos hne'
              have hxx : (next_call (f5p (check_win p).1) 1 (f5p (check_win p).1).state).xpos = p.xpos + 1 :=
                by show (f5p (check_win p).1).xpos = _; rw [hk.1, hx]
              refine ih m (next_call (f5p (check_win p).1) 1 (f5p (check_win p).1).state) ?_ (by rw [hxx]; omega) (by rw [hxx]; omega)
              show (f5p (check_win p).1).r717_pixels = false
              exact r717_of_kept hk.2.2.2.2.2 hrq

theorem f5_loop_A (x y) (d : Nat) (hd : d < 2 ^ 32) (e : UInt8) : ∀ (n : Nat) (p : Core),
    p.r717_pixels = false → XOk d p → 0 ≤ p.cycles.toInt → p.cycles.toInt < 2 ^ 62 →
    p.state = PState.Tile5 → p.endx = e →
    let r := tile_f5_loop e n p
    tile_f5_loop e n (A x y d p) = A x y d r ∨
      (r.cycles < 0 ∧ -1 ≤ r.cycles.toInt ∧ 0 ≤ (A x y d r).cycles.toInt ∧ r.state = PState.Tile5 ∧
        r.endx = e ∧ r.now = p.now ∧ r.r717_pixels = false ∧
        ∃ m, n + meas e r.xpos ≤ m + meas e p.xpos ∧
          tile_f5_loop e n (A x y d p) = tile_f5_loop e m (A x y d r)) := by
  intro n
  induction n with
  | zero => intro p _ _ _ _ _ _; exact Or.inl rfl
  | succ n ih =>
    intro p hr hX h0 h1 hst hend
    simp only []
    rw [f5_loop_succ e n p, f5_loop_succ e n (A x y d p)]
    rw [check_win_A]
    show (if (check_win p).2 then _ else _) = A x y d (if (check_win p).2 then _ else _) ∨ _
    by_cases hcw : (check_win p).2 = true
    · simp only [if_pos hcw]; exact Or.inl trivial
    simp only [if_neg hcw]
    obtain ⟨a, s, hq, hs⟩ := check_win_eq p
    have hs' := hs (by simpa using hcw)
    have hrq := r_cw hr
    have hXq := XOk_cw hX
    have e1 : (check_win p).1.xpos = p.xpos := by rw [hq]
    have e2 : (check_win p).1.endx = e := by rw [hq]; exact hend
    have e3 : (check_win p).1.state = PState.Tile5 := by rw [hq]; show s = _; rw [hs', hst]
    have e4 : (check_win p).1.now = p.now := by rw [hq]
    have e5 : (check_win p).1.cycles = p.cycles := by rw [hq]
    revert hrq hXq e1 e2 e3 e4 e5
    generalize (check_win p).1 = q
    intro hrq hXq e1 e2 e3 e4 e5
    try simp only []
    have hk := f5p_keep q hrq
    have hXr : XOk d (f5p q) := XOk_keep hXq hk.2.2.2.1 hk.2.2.2.2.2
    rw [f5p_A x y d q hrq]
    simp only [show (A x y d q).sp_x = q.sp_x from rfl, show (A x y d q).next_sprite = q.next_sprite from rfl,
      show (A x y d q).xpos = q.xpos from rfl, show obj_en (A x y d q) = obj_en q from rfl,
      show (A x y d q).cgb = q.cgb from rfl, show (A x y d (f5p q)).xpos = (f5p q).xpos from rfl,
      show (A x y d (f5p q)).state = (f5p q).state from rfl]
    by_cases hsp : (q.sp_x.get! q.next_sprite.toNat == q.xpos && (obj_en q || q.cgb)) = true
    · simp only [if_pos hsp]; exact Or.inl rfl
    simp only [if_neg hsp]
    by_cases hxe : ((f5p q).xpos == e) = true
    · simp only [if_pos hxe]
      left
      split
      · exact next_call_A ..
      · exact xpos_end_A x y d _ hXr
    simp only [if_neg hxe, next_call_A]
    have hc : (next_call (f5p q) 1 (f5p q).state).cycles.toInt = p.cycles.toInt - 1 := by
      show ((f5p q).cycles - 1).toInt = _
      rw [hk.2.2.2.2.1, e5, sub1_toInt _ h0]
    have hA : (A x y d (next_call (f5p q) 1 (f5p q).state)).cycles.toInt = p.cycles.toInt - 1 + d := by
      rw [A_cycles_toInt x y d _ hd (by omega) (by omega), hc]
    have hr2 : (next_call (f5p q) 1 (f5p q).state).r717_pixels = false :=
      r717_of_kept hk.2.2.2.2.2 hrq
    have hst2 : (next_call (f5p q) 1 (f5p q).state).state = PState.Tile5 := by
      show (f5p q).state = _; rw [hk.2.2.1, e3]
    have hend2 : (next_call (f5p q) 1 (f5p q).state).endx = e := by
      show (f5p q).endx = _; rw [hk.2.1, e2]
    have hnow2 : (next_call (f5p q) 1 (f5p q).state).now = p.now := by
      show (f5p q).now = _; rw [hk.2.2.2.1, e4]
    have hne : p.xpos + 1 ≠ e := by
      intro c; apply hxe; rw [hk.1, e1, c]; exact u8_beq_refl e
    have hm := meas_succ e p.xpos hne
    have hx2 : (next_call (f5p q) 1 (f5p q).state).xpos = p.xpos + 1 := by
      show (f5p q).xpos = _; rw [hk.1, e1]
    have hX2 : XOk d (next_call (f5p q) 1 (f5p q).state) := XOk_keep hXr rfl rfl
    revert hc hA hr2 hst2 hend2 hnow2 hx2 hX2
    generalize next_call (f5p q) 1 (f5p q).state = z
    intro hc hA hr2 hst2 hend2 hnow2 hx2 hX2
    by_cases hz : z.cycles < 0
    · have hz' := (lt0 _).mp hz
      simp only [if_pos hz]
      by_cases hz2 : (A x y d z).cycles < 0
      · exact Or.inl (by simp only [if_pos hz2])
      · have hz2' : 0 ≤ (A x y d z).cycles.toInt := by
          have := mt (lt0 _).mpr hz2; omega
        refine Or.inr ⟨hz, by omega, hz2', hst2, hend2, hnow2, hr2, n, ?_, by simp only [if_neg hz2]⟩
        rw [hx2]; omega
    · have hz' : 0 ≤ z.cycles.toInt := by have := mt (lt0 _).mpr hz; omega
      have hz2 : ¬ (A x y d z).cycles < 0 := by
        intro h; have := (lt0 _).mp h; omega
      simp only [if_neg hz, if_neg hz2]
      rcases ih z hr2 hX2 hz' (by omega) hst2 hend2 with I | ⟨a1, a2, a3, a4, a5, a6, a7, m, a8, a9⟩
      · exact Or.inl I
      · refine Or.inr ⟨a1, a2, a3, a4, a5, a6.trans hnow2, a7, m, ?_, a9⟩
        rw [hx2] at a8; omega

theorem f5_step (x y) (d : Nat) (hd : d < 2 ^ 32) (p : Core) (hr : p.r717_pixels = false)
    (hX : XOk d p) (h0 : 0 ≤ p.cycles.toInt) (h1 : p.cycles.toInt < 2 ^ 62) (hst : p.state = PState.Tile5) :
    Step x y d tile_f5 p := by
  unfold Step
  have e : tile_f5 (A x y d p) = tile_f5_loop p.endx 512 (A x y d { p with state := PState.Tile5 }) := rfl
  have e' : tile_f5 p = tile_f5_loop p.endx 512 { p with state := PState.Tile5 } := rfl
  have h := f5_loop_A x y d hd p.endx 512 { p with state := PState.Tile5 } hr (XOk_keep hX rfl rfl)
    h0 h1 rfl rfl
  simp only at h
  rw [e, e']
  revert h
  generalize hrr : tile_f5_loop p.endx 512 { p with state := PState.Tile5 } = r
  rintro (h | ⟨a1, a2, a3, a4, a5, a6, a7, m, a8, a9⟩)
  · exact Or.inl h
  · have hkept : r.kept = p.kept := by rw [← hrr]; exact tile_f5_loop_kept ..
    refine Or.inr ⟨a1, a2, a3, a4.trans hst.symm, a6, hkept, ?_⟩
    have e3 : tile_f5 (A x y d r) = tile_f5_loop p.endx 512 (A x y d r) := by
      have : ({ A x y d r with state := PState.Tile5 } : Core) = A x y d r := by
        show A x y d { r with state := PState.Tile5 } = A x y d r
        rw [show ({ r with state := PState.Tile5 } : Core) = r by rw [← a4]]
      show tile_f5_loop (A x y d r).endx 512 _ = _
      rw [this, show (A x y d r).endx = p.endx from a5]
    rw [a9, e3]
    have := meas_le p.endx ({ p with state := PState.Tile5 } : Core).xpos
    have := meas_le p.endx r.xpos
    have := meas_le p.endx p.xpos
    exact f5_fuel p.endx m 512 _ a7 (show meas p.endx r.xpos ≤ m by omega)
      (show meas p.endx r.xpos ≤ 512 by omega)

/-! ## The per-state machine under more budget -/

theorem f5_loop_now (e : UInt8) : ∀ (n : Nat) (p : Core), p.r717_pixels = false →
    (tile_f5_loop e n p).now = p.now := by
  intro n
  induction n with
  | zero => intro p _; rfl
  | succ n ih =>
    intro p hr
    rw [f5_loop_succ]
    split
    · exact cw_now' p
    · have hrq := r_cw hr
      have en := cw_now' p
      revert hrq en
      generalize (check_win p).1 = q
      intro hrq en
      simp only []
      have hk := f5p_keep q hrq
      have h2 : (f5p q).now = p.now := hk.2.2.2.1.trans en
      split
      · exact en
      · split
        · split
          · exact h2
          · exact h2
        · split
          · exact h2
          · exact (ih (next_call (f5p q) 1 (f5p q).state) (r717_of_kept hk.2.2.2.2.2 hrq)).trans h2

theorem dstate_eq (p : Core) (f : Core → Core) (st : PState) (hs : p.state = st)
    (h : ∀ q : Core, q.state = st → dispatch_state q = f q) (x y d) :
    dispatch_state p = f p ∧ dispatch_state (A x y d p) = f (A x y d p) :=
  ⟨h p hs, h _ hs⟩

theorem step_commute {x y d} {p : Core} {f : Core → Core} {st : PState} (hs : p.state = st)
    (h : ∀ q : Core, q.state = st → dispatch_state q = f q) (c : f (A x y d p) = A x y d (f p)) :
    Step x y d dispatch_state p := by
  refine Or.inl ?_
  rw [h p hs, h _ (show (A x y d p).state = st from hs)]
  exact c

theorem step_loop {x y d} {p : Core} {f : Core → Core} {st : PState} (hs : p.state = st)
    (h : ∀ q : Core, q.state = st → dispatch_state q = f q) (c : Step x y d f p) :
    Step x y d dispatch_state p := by
  have e1 := h p hs
  have e2 := h _ (show (A x y d p).state = st from hs)
  unfold Step at c ⊢
  rw [e1, e2]
  rcases c with c | ⟨a, b, c, hst, hn, hk, g⟩
  · exact Or.inl c
  · refine Or.inr ⟨a, b, c, hst, hn, hk, ?_⟩
    rw [h (A x y d (f p)) (show (f p).state = st from hst.trans hs)]
    exact g

theorem dstate_step (x y) (d : Nat) (hd : d < 2 ^ 32) (p : Core) (hr : p.r717_pixels = false)
    (hX : XOk d p) (h0 : 0 ≤ p.cycles.toInt) (h1 : p.cycles.toInt < 2 ^ 62) :
    Step x y d dispatch_state p := by
  have eqs : ∀ q : Core, dispatch_state q = dispatch_state q := fun _ => rfl
  cases hs : p.state
  case M2Ly0 => exact step_commute (f := m2_ly0) hs (fun q hq => by unfold dispatch_state; rw [hq]) (m2_ly0_A x y d p)
  case M2LyNon0F0 => exact step_commute (f := m2_lynon0_f0) hs (fun q hq => by unfold dispatch_state; rw [hq]) (m2_f0_A x y d p)
  case M2LyNon0F1 => exact step_commute (f := m2_lynon0_f1) hs (fun q hq => by unfold dispatch_state; rw [hq]) (m2_f1_A x y d p)
  case M3StartF0 => exact step_commute (f := m3_start_f0) hs (fun q hq => by unfold dispatch_state; rw [hq]) (m3_f0_A x y d p)
  case M3StartF1 => exact step_loop (f := m3_start_f1) hs (fun q hq => by unfold dispatch_state; rw [hq]) (m3_f1_step x y d hd p hr h0 h1)
  case Tile0 => exact step_commute (f := tile_f0) hs (fun q hq => by unfold dispatch_state; rw [hq]) (tile_f0_A x y d p hr hX)
  case Tile1 => exact step_commute (f := (fun q => tile_simple q .Tile2)) hs (fun q hq => by unfold dispatch_state; rw [hq]) (tile_simple_A x y d p _ hr hX)
  case Tile2 => exact step_commute (f := tile_f2) hs (fun q hq => by unfold dispatch_state; rw [hq]) (tile_f2_A x y d p hr hX)
  case Tile3 => exact step_commute (f := (fun q => tile_simple q .Tile4)) hs (fun q hq => by unfold dispatch_state; rw [hq]) (tile_simple_A x y d p _ hr hX)
  case Tile4 => exact step_commute (f := tile_f4) hs (fun q hq => by unfold dispatch_state; rw [hq]) (tile_f4_A x y d p hr hX)
  case Tile5 => exact step_loop (f := tile_f5) hs (fun q hq => by unfold dispatch_state; rw [hq]) (f5_step x y d hd p hr hX h0 h1 hs)
  case Load0 => exact step_commute (f := load_f0) hs (fun q hq => by unfold dispatch_state; rw [hq]) (load_f0_A x y d p)
  case Load1 => exact step_commute (f := load_f1) hs (fun q hq => by unfold dispatch_state; rw [hq]) (load_f1_A x y d p hr hX)
  case Load2 => exact step_commute (f := (fun q => load_byte q false)) hs (fun q hq => by unfold dispatch_state; rw [hq]) (load_byte_A x y d p _ hr hX)
  case Load3 => exact step_commute (f := load_f3) hs (fun q hq => by unfold dispatch_state; rw [hq]) (load_f3_A x y d p hr hX)
  case Load4 => exact step_commute (f := (fun q => load_byte q true)) hs (fun q hq => by unfold dispatch_state; rw [hq]) (load_byte_A x y d p _ hr hX)
  case Load5 => exact step_commute (f := load_f5) hs (fun q hq => by unfold dispatch_state; rw [hq]) (load_f5_A x y d p hr hX)
  case Win0 => exact step_commute (f := win_f0) hs (fun q hq => by unfold dispatch_state; rw [hq]) (win_f0_A x y d p hr hX)
  case Win1 => exact step_commute (f := (fun q => win_inc q .Win2)) hs (fun q hq => by unfold dispatch_state; rw [hq]) (win_inc_A x y d p _ hr hX)
  case Win2 => exact step_commute (f := win_f2) hs (fun q hq => by unfold dispatch_state; rw [hq]) (win_f2_A x y d p hr hX)
  case Win3 => exact step_commute (f := (fun q => win_inc q .Win4)) hs (fun q hq => by unfold dispatch_state; rw [hq]) (win_inc_A x y d p _ hr hX)
  case Win4 => exact step_commute (f := win_f4) hs (fun q hq => by unfold dispatch_state; rw [hq]) (win_f4_A x y d p hr hX)
  case Win5 => exact step_commute (f := (fun q => win_inc q .Tile0)) hs (fun q hq => by unfold dispatch_state; rw [hq]) (win_inc_A x y d p _ hr hX)

/-! ## `now` is kept by every state -/

theorem ifns_now (p : Core) (hr : p.r717_pixels = false) : (plot_pixel_if_no_sprite p).now = p.now :=
  (plot_ifns_W.keeps p hr).1

theorem next_call_now (p : Core) (c s) : (next_call p c s).now = p.now := rfl
theorem xpos_end_now (p : Core) : (xpos_end p).now = p.now := rfl

theorem end_of_tile_now (p : Core) : (end_of_tile p).now = p.now := by
  unfold end_of_tile; split <;> rfl

theorem endq_now (s) (p : Core) : (endq s p).now = p.now := by
  unfold endq
  split
  · exact end_of_tile_now p
  · rfl

theorem f4_tail_now (p : Core) : (f4_tail p).now = p.now := by
  unfold f4_tail; split <;> rfl

theorem tile_inc_eq (p : Core) (nx) : tile_inc p nx =
    (if (plot_pixel_if_no_sprite p).xpos.toUInt32 == XPOS_END then xpos_end (plot_pixel_if_no_sprite p)
      else next_call (plot_pixel_if_no_sprite p) 1 nx) := rfl

theorem tile_inc_now (p : Core) (nx) (hr : p.r717_pixels = false) : (tile_inc p nx).now = p.now := by
  rw [tile_inc_eq]
  split
  · exact (xpos_end_now _).trans (ifns_now p hr)
  · exact (next_call_now _ _ _).trans (ifns_now p hr)

theorem load_inc_now (p : Core) (nx) (hr : p.r717_pixels = false) : (load_inc p nx).now = p.now := by
  rw [load_inc_eq]
  exact (endq_now _ _).trans (ifns_now p hr)

theorem win_inc_now (p : Core) (nx) (hr : p.r717_pixels = false) : (win_inc p nx).now = p.now := by
  rw [win_inc_eq]
  split
  · exact load_inc_now p nx hr
  · rfl

theorem cw_now (p : Core) : (check_win p).1.now = p.now := cw_now' p

theorem cwq_now (g : Core → Core) (p : Core) (h : (g (check_win p).1).now = (check_win p).1.now) :
    (cwq g p).now = p.now := by
  unfold cwq
  split
  · exact cw_now p
  · exact h.trans (cw_now p)

theorem l1_now (q : Core) : (l1_pre q).now = q.now := rfl
theorem lb_now (b) (q : Core) : (lb_pre b q).now = q.now := by cases b <;> rfl
theorem l1_r (q : Core) : (l1_pre q).r717_pixels = q.r717_pixels := rfl
theorem lb_r (b) (q : Core) : (lb_pre b q).r717_pixels = q.r717_pixels := by cases b <;> rfl

theorem w0_end_now (q : Core) (hr : q.r717_pixels = false) : (w0_end q).now = q.now := by
  unfold w0_end
  split
  · exact next_call_now _ _ _
  · exact win_inc_now q _ hr

theorem dstate_now (p : Core) (hr : p.r717_pixels = false) (h0 : 0 ≤ p.cycles.toInt)
    (h1 : p.cycles.toInt < 2 ^ 62) : (dispatch_state p).now = p.now := by
  have hrc := r_cw hr
  unfold dispatch_state
  cases hs : p.state <;> simp only []
  case M2Ly0 => show (next_call (m2_pre p) _ _).now = p.now; rfl
  case M2LyNon0F0 =>
    show (next_call (m2a_pre p) _ _).now = p.now
    show (m2a_pre p).now = p.now
    unfold m2a_pre; split <;> rfl
  case M2LyNon0F1 =>
    rw [m2_f1_eq]
    show (m2b_pre p).now = p.now
    unfold m2b_pre; split <;> rfl
  case M3StartF0 =>
    unfold m3_start_f0; simp only []; split <;> rfl
  case M3StartF1 =>
    have L := m3_loop_A 0 0 0 (by omega) 80 p h0 h1
    rw [m3_f1_eq]
    split
    · exact L.2.1
    · have hr' : (m3_start_f1_loop 80 p).1.r717_pixels = false := r717_of_kept L.1 hr
      have : (m3_tail (m3_start_f1_loop 80 p).1).now = (m3_start_f1_loop 80 p).1.now :=
        (load_sprite_list_W.keeps _ hr').1
      exact this.trans L.2.1
  case Tile0 =>
    rw [tile_f0_eq p hr]
    refine cwq_now _ p ?_
    have k := f0_pre_keep (check_win p).1
    exact (tile_inc_now _ _ (r717_of_kept k.2 hrc)).trans k.1
  case Tile1 =>
    show (cwq (fun q => tile_inc q PState.Tile2) p).now = p.now
    exact cwq_now _ p (tile_inc_now _ _ hrc)
  case Tile2 =>
    show (cwq (fun q => tile_inc (f2_pre q) PState.Tile3) p).now = p.now
    exact cwq_now _ p (tile_inc_now (f2_pre (check_win p).1) _ hrc)
  case Tile3 =>
    show (cwq (fun q => tile_inc q PState.Tile4) p).now = p.now
    exact cwq_now _ p (tile_inc_now _ _ hrc)
  case Tile4 =>
    show (cwq (fun q => f4_tail (plot_pixel_if_no_sprite (f4_pre q))) p).now = p.now
    exact cwq_now _ p ((f4_tail_now _).trans (ifns_now (f4_pre (check_win p).1) hrc))
  case Tile5 =>
    show (tile_f5_loop p.endx 512 { p with state := PState.Tile5 }).now = p.now
    exact f5_loop_now _ _ _ hr
  case Load0 => show (next_call (l0_pre p) _ _).now = p.now; rfl
  case Load1 =>
    show (cwq (fun q => load_inc (l1_pre q) PState.Load2) p).now = p.now
    exact cwq_now _ p ((load_inc_now _ _ ((l1_r _).trans hrc)).trans (l1_now _))
  case Load2 =>
    rw [load_byte_eq]
    exact cwq_now _ p ((load_inc_now _ _ ((lb_r _ _).trans hrc)).trans (lb_now _ _))
  case Load3 =>
    show (cwq (fun q => load_inc q PState.Load4) p).now = p.now
    exact cwq_now _ p (load_inc_now _ _ hrc)
  case Load4 =>
    rw [load_byte_eq]
    exact cwq_now _ p ((load_inc_now _ _ ((lb_r _ _).trans hrc)).trans (lb_now _ _))
  case Load5 =>
    show (cwq (fun q => f5_tail (plot_pixel_if_no_sprite q)) p).now = p.now
    have k := f5u_keep (plot_pixel_if_no_sprite (check_win p).1)
    exact cwq_now (fun q => f5_tail (plot_pixel_if_no_sprite q)) p
      ((endq_now PState.Tile5 (f5u (plot_pixel_if_no_sprite (check_win p).1))).trans (k.1.trans (ifns_now _ hrc)))
  case Win0 =>
    show (w0_end (w0_fetch (w0_swap p))).now = p.now
    have k := w0_keep p
    exact (w0_end_now _ (r717_of_kept k.2 hr)).trans k.1
  case Win1 => exact win_inc_now _ _ hr
  case Win2 =>
    show (win_inc (f2_pre p) PState.Win3).now = p.now
    exact win_inc_now (f2_pre p) _ hr
  case Win3 => exact win_inc_now _ _ hr
  case Win4 =>
    show (win_inc (f4_pre p) PState.Win5).now = p.now
    exact win_inc_now (f4_pre p) _ hr
  case Win5 => exact win_inc_now _ _ hr

end Ratboy.Ppu.CatchUp
