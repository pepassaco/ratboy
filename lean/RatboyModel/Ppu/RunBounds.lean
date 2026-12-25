/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.LinkRenderTop
import RatboyModel.Ppu.Frame
import RatboyModel.Ppu.FastOk
/-! The pixel and sprite counter bounds of the renderer (`Bnd`) and their preservation by
`dispatch`. They discharge the `Ok` and `RunOk` hypotheses of the render links. -/

namespace Ratboy.Ppu.RunBounds

open Ratboy.Ppu Ratboy.Ppu.PortLink Ratboy.Ppu.Render
open Ratboy.Ppu.LinkRenderLoops
open Ratboy.Ppu.LinkRenderStates
open Ratboy.Ppu.LinkRenderRun
open Ratboy.Ppu.LinkRenderTop
open RatboyModel.Prelude

/- `omega` on a conjunction or disjunction goal uses `Classical.choice`: split it first. -/
local macro "om" : tactic => `(tactic| ((repeat' apply And.intro) <;>
  first | omega | exact if h : _ = (168 : Nat) then Or.inl h else Or.inr (by omega)))

/-! ## The invariant -/

/-- A drawing state's sprite list: it ends at entry `n` with the sentinel, and the next sprite is
not past it. -/
structure F (n : Nat) (p : Core) : Prop where
  num : ∀ i, (p.sprite_num.get! i &&& 0x7F).toNat ≤ 10
  sz : 10 < p.sp_x.size
  le : n ≤ 10
  sent : p.sp_x.get! n = 0xFF
  ns : p.next_sprite.toNat ≤ n

def Sent (p : Core) : Prop := ∃ n, F n p

/-- In the middle of a tile. -/
def Mid (p : Core) : Prop :=
  p.xpos.toNat < p.endx.toNat ∧ p.endx.toNat ≤ 168 ∧ p.endx.toNat ≤ p.xpos.toNat + 8

/-- Before a tile's `endx` is set. -/
def Pre (p : Core) : Prop :=
  p.xpos.toNat < 168 ∧ p.xpos.toNat ≤ p.endx.toNat ∧ p.endx.toNat ≤ 168 ∧
    p.endx.toNat ≤ p.xpos.toNat + 8

def Tl (k : Nat) (p : Core) : Prop :=
  Mid p ∧ (p.endx.toNat = 168 ∨ p.xpos.toNat + (6 - k) ≤ p.endx.toNat) ∧ Sent p

def Ld (p : Core) : Prop := Mid p ∧ ∃ n, F n p ∧ p.current_sprite.toNat < n

def Shape (p : Core) : PState → Prop
  | .M2Ly0 | .M2LyNon0F0 | .M2LyNon0F1 | .M3StartF0 | .M3StartF1 => True
  | .Tile0 | .Win0 => Pre p ∧ Sent p
  | .Tile1 => Tl 1 p
  | .Tile2 => Tl 2 p
  | .Tile3 => Tl 3 p
  | .Tile4 => Tl 4 p
  | .Tile5 | .Win1 | .Win2 | .Win3 | .Win4 | .Win5 => Mid p ∧ Sent p
  | .Load0 | .Load1 | .Load2 | .Load3 | .Load4 | .Load5 => Ld p

structure Bnd (p : Core) : Prop where
  num : ∀ i, (p.sprite_num.get! i &&& 0x7F).toNat ≤ 10
  sz : 10 < p.sp_x.size
  x : p.xpos.toNat ≤ 168
  ns : p.next_sprite.toNat ≤ 10
  shape : Shape p p.state

theorem Bnd.ok {p : Core} (b : Base p) (h : Bnd p) : Ok p := by
  have hx := h.x
  have hn := h.ns
  refine ⟨b, by omega, by omega, fun s => ?_⟩
  have k := h.shape
  rw [s] at k
  obtain ⟨⟨a, c, d⟩, _⟩ := k
  exact ⟨a, c, by omega⟩

/-- `Bnd` from a sprite list, in a state reached from a drawing state. -/
theorem F.bnd {n : Nat} {p q : Core} (h : F n p) (x : q.xpos.toNat ≤ 168) (s : Shape q q.state)
    (a : q.sprite_num = p.sprite_num := by rfl) (b : q.sp_x = p.sp_x := by rfl)
    (c : q.next_sprite = p.next_sprite := by rfl) : Bnd q :=
  ⟨a ▸ h.num, b ▸ h.sz, x, c ▸ Nat.le_trans h.ns h.le, s⟩

theorem F.of {n : Nat} {p q : Core} (h : F n p) (a : q.sprite_num = p.sprite_num)
    (b : q.sp_x = p.sp_x) (c : q.next_sprite = p.next_sprite) : F n q :=
  ⟨a ▸ h.num, b ▸ h.sz, h.le, b ▸ h.sent, c ▸ h.ns⟩

/-! ## What the pixel steps keep -/

def kp (p : Core) : ByteArray × ByteArray × UInt8 × UInt8 × UInt8 × PState × UInt64 :=
  (p.sprite_num, p.sp_x, p.next_sprite, p.current_sprite, p.endx, p.state, p.now)

theorem shift_kp (x : Int32) : ∀ (fuel : Nat) (i : Int32) (p : Core),
    kp (shift_loop x fuel i p) = kp p
  | 0, _, _ => rfl
  | f + 1, i, p => by
    rw [shift_loop]
    split
    · exact shift_kp x f _ _
    · rfl

theorem mix_kp (x : Int32) : ∀ (fuel : Nat) (i : Int32) (p : Core) (a : UInt32) (b : UInt8)
    (c : UInt32), kp (mix_loop x fuel i p a b c).1 = kp p
  | 0, _, _, _, _, _ => rfl
  | f + 1, i, p, a, b, c => by
    rw [mix_loop]
    split
    · exact mix_kp x f _ _ _ _ _
    · rfl

theorem rest_kp (q : Core) (x : Int32) (tw : UInt32) : kp (loops_plot_rest q x tw) = kp q := by
  unfold loops_plot_rest
  dsimp only
  generalize (tw &&& if (q.lcdc &&& 1 != 0 || q.cgb) = true then 3 else 0) = d
  generalize q.bg_palette[d.toNat + (q.attrib &&& 7).toNat * 4]! = px
  split
  · exact shift_kp _ _ _ _
  · have m : ∀ (c : Prop) [Decidable c],
        kp (if c then mix_sprites q (q.next_sprite.toNat.toInt32 - 1) x d px else (q, px)).1
          = kp q := by
      intro c _
      split
      · have k := mix_kp x ((q.next_sprite.toNat.toInt32 - 1).toInt.toNat + 1)
          (q.next_sprite.toNat.toInt32 - 1) q 0 0 0xFF
        unfold mix_sprites
        dsimp only
        repeat' split
        all_goals exact k
      · rfl
    split
    · have pk : ∀ (p : Core) (a b : UInt32) (c : UInt16), kp (p.push_pixel a b c) = kp p := by
        intro p a b c
        unfold Core.push_pixel
        split <;> rfl
      rw [pk]; exact m _
    · exact m _

theorem plot_kp (p : Core) : kp (plot_pixel p) = kp p := by
  rw [loops_plot_pixel_eq]
  show kp (loops_plot_rest (loops_plot_window p) _ _) = _
  rw [rest_kp]
  unfold loops_plot_window
  dsimp only
  repeat' split
  all_goals rfl

theorem plot_n_kp : ∀ (n : Nat) (p : Core), kp (plot_n n p) = kp p
  | 0, _ => rfl
  | n + 1, p => by rw [plot_n, plot_n_kp n, plot_kp]

/-- What a step of at most one pixel keeps. -/
structure Step (n : Nat) (p q : Core) : Prop where
  f : F n q
  cur : q.current_sprite = p.current_sprite
  endx : q.endx = p.endx
  state : q.state = p.state
  now : q.now = p.now
  lo : p.xpos.toNat ≤ q.xpos.toNat
  hi : q.xpos.toNat ≤ p.xpos.toNat + 1

theorem plot_step {n : Nat} {p : Core} (h : F n p) (x : p.xpos.toNat < 255) :
    Step n p (plot_pixel p) ∧ (plot_pixel p).xpos.toNat = p.xpos.toNat + 1 := by
  have k := plot_kp p
  simp only [kp, Prod.mk.injEq] at k
  obtain ⟨a, b, c, d, e, f, g⟩ := k
  have px : (plot_pixel p).xpos.toNat = p.xpos.toNat + 1 := by
    rw [loops_plot_pixel_xpos, loops_u8_succ _ x]
  exact ⟨⟨h.of a b c, d, e, f, g, by omega, by omega⟩, px⟩

theorem skip_shape {n : Nat} : ∀ (k : Nat) (p : Core), F n p → p.xpos.toNat ≤ 168 →
    ∃ m : UInt8, skip_sprites_at_x k p = { p with next_sprite := m } ∧ m.toNat ≤ n
  | 0, p, h, _ => ⟨p.next_sprite, rfl, h.ns⟩
  | k + 1, p, h, x => by
    rw [skip_sprites_at_x]
    split
    · rename_i c
      have lt : p.next_sprite.toNat < n := by
        refine Nat.lt_of_le_of_ne h.ns (fun e => ?_)
        rw [e, h.sent, beq_iff_eq] at c
        rw [← c] at x
        exact absurd x (by decide)
      have le := h.le
      have s : (p.next_sprite + 1).toNat = p.next_sprite.toNat + 1 := loops_u8_succ _ (by omega)
      have h' : F n { p with next_sprite := p.next_sprite + 1 } :=
        ⟨h.num, h.sz, h.le, h.sent, show (p.next_sprite + 1).toNat ≤ n by omega⟩
      obtain ⟨m, e, l⟩ := skip_shape k _ h' x
      exact ⟨m, e, l⟩
    · exact ⟨p.next_sprite, rfl, h.ns⟩

theorem ifns_step {n : Nat} {p : Core} (h : F n p) (x : p.xpos.toNat ≤ 168) :
    Step n p (plot_pixel_if_no_sprite p) := by
  unfold plot_pixel_if_no_sprite
  split
  · split
    · obtain ⟨m, e, l⟩ := skip_shape 11 p h x
      rw [e]
      have h' : F n { p with next_sprite := m } := ⟨h.num, h.sz, h.le, h.sent, l⟩
      have s := (plot_step h' (show p.xpos.toNat < 255 by omega)).1
      exact ⟨s.f, s.cur, s.endx, s.state, s.now, s.lo, s.hi⟩
    · exact ⟨h, rfl, rfl, rfl, rfl, Nat.le_refl _, Nat.le_succ _⟩
  · exact (plot_step h (by omega)).1

/-! ## Ends of a tile and of a line -/

/-- `q` keeps the invariant and the time. -/
def Good (p q : Core) : Prop := Bnd q ∧ q.now = p.now

theorem xpos_end_good {n : Nat} {p q : Core} (h : F n q) (x : q.xpos.toNat ≤ 168)
    (t : q.now = p.now) : Good p (xpos_end q) := by
  refine ⟨⟨h.num, h.sz, x, Nat.le_trans h.ns h.le, ?_⟩, t⟩
  have s : (xpos_end q).state
      = (if q.ly.toUInt64 == VRES - 1 then PState.M2Ly0 else PState.M2LyNon0F0) := rfl
  rw [s]
  split <;> exact trivial

theorem end_of_tile_good {n : Nat} {p q : Core} (h : F n q) (x : q.xpos = q.endx)
    (e : q.endx.toNat ≤ 168) (t : q.now = p.now) : Good p (end_of_tile q) := by
  unfold end_of_tile
  split
  · rename_i c
    have c' : q.xpos.toNat < 168 := by
      have := UInt32.lt_iff_toNat_lt.mp c
      rwa [UInt8.toNat_toUInt32] at this
    refine ⟨h.bnd (q := next_call q 1 PState.Tile0) (by show q.xpos.toNat ≤ 168; omega) ?_, t⟩
    show Pre _ ∧ Sent _
    refine ⟨?_, n, h.of rfl rfl rfl⟩
    show q.xpos.toNat < 168 ∧ q.xpos.toNat ≤ q.endx.toNat ∧ q.endx.toNat ≤ 168 ∧
      q.endx.toNat ≤ q.xpos.toNat + 8
    rw [x] at c' ⊢
    om
  · exact xpos_end_good h (by rw [x]; exact e) t

/-! ## The window check -/

theorem cw_frame (p : Core) : ∃ w s, (check_win p).1 = { p with win_draw_state := w, state := s } ∧
    (s = p.state ∨ (s = PState.Win0 ∧ (check_win p).2 = true)) ∧
    ((check_win p).2 = true → s = PState.Win0) := by
  unfold check_win
  split
  · exact ⟨p.win_draw_state, p.state, rfl, Or.inl rfl, fun h => Bool.noConfusion h⟩
  · dsimp only
    split
    · exact ⟨_, _, rfl, Or.inr ⟨rfl, rfl⟩, fun _ => rfl⟩
    · exact ⟨_, p.state, rfl, Or.inl rfl, fun h => Bool.noConfusion h⟩

/-- A state that starts with `check_win`: the switch to `Win0` keeps the invariant. -/
theorem cw_good {n : Nat} (p : Core) (h : F n p) (pre : Pre p) (f : Core → Core)
    (k : ∀ c : Core, F n c → c.xpos = p.xpos → c.endx = p.endx → c.current_sprite = p.current_sprite →
      c.state = p.state → c.now = p.now → Good p (f c)) :
    Good p (if (check_win p).2 then (check_win p).1 else f (check_win p).1) := by
  obtain ⟨w, s, e, a, b⟩ := cw_frame p
  cases hw : (check_win p).2
  · simp only [Bool.false_eq_true, if_false]
    have sp : s = p.state := by
      rcases a with a | a
      · exact a
      · rw [hw] at a; exact Bool.noConfusion a.2
    rw [e, sp]
    exact k _ (h.of rfl rfl rfl) rfl rfl rfl rfl rfl
  · simp only [if_true]
    rw [e, b hw]
    refine ⟨h.bnd (q := { p with win_draw_state := w, state := PState.Win0 })
      (by show p.xpos.toNat ≤ 168; have := pre.1; omega) ?_, rfl⟩
    exact ⟨pre, n, h.of rfl rfl rfl⟩

theorem Mid.pre {p : Core} (h : Mid p) : Pre p := by
  obtain ⟨a, b, c⟩ := h
  exact ⟨by omega, by omega, b, c⟩

/-! ## The states -/

/-- `tile_inc` to the next tile state. -/
theorem tile_inc_good {n : Nat} {p c : Core} (h : F n c) (k : Nat) (hk : k ≤ 4) (m : Mid c)
    (cl : c.endx.toNat = 168 ∨ c.xpos.toNat + (6 - k) ≤ c.endx.toNat) (t : c.now = p.now)
    (nx : PState) (sh : ∀ q : Core, Tl (k + 1) q → Shape q nx) : Good p (tile_inc c nx) := by
  obtain ⟨m1, m2, m3⟩ := m
  have s := ifns_step h (by omega)
  unfold tile_inc
  dsimp only
  generalize plot_pixel_if_no_sprite c = q at s ⊢
  have lo := s.lo
  have hi := s.hi
  split
  · exact xpos_end_good s.f (by omega) (s.now.trans t)
  · rename_i ne
    have ne' : q.xpos.toNat ≠ 168 := by
      intro e
      apply ne
      rw [x168, e]
      rfl
    refine ⟨s.f.bnd (q := next_call q 1 nx) (by show q.xpos.toNat ≤ 168; omega) ?_, s.now.trans t⟩
    refine sh _ ⟨?_, ?_, n, s.f.of rfl rfl rfl⟩
    · show q.xpos.toNat < q.endx.toNat ∧ q.endx.toNat ≤ 168 ∧ q.endx.toNat ≤ q.xpos.toNat + 8
      rw [s.endx]; om
    · show q.endx.toNat = 168 ∨ q.xpos.toNat + (6 - (k + 1)) ≤ q.endx.toNat
      rw [s.endx]; om

/-- `load_inc` to the next load state. -/
theorem load_inc_good {n : Nat} {p c : Core} (h : F n c) (m : Mid c)
    (cur : c.current_sprite.toNat < n) (t : c.now = p.now) (nx : PState)
    (sh : ∀ q : Core, Ld q → Shape q nx) : Good p (load_inc c nx) := by
  obtain ⟨m1, m2, m3⟩ := m
  have s := ifns_step h (by omega)
  unfold load_inc
  dsimp only
  generalize plot_pixel_if_no_sprite c = q at s ⊢
  have lo := s.lo
  have hi := s.hi
  split
  · rename_i e
    have e' : q.xpos = q.endx := beq_iff_eq.mp e
    exact end_of_tile_good s.f e' (by rw [s.endx]; exact m2) (s.now.trans t)
  · rename_i ne
    have ne' : q.xpos.toNat ≠ q.endx.toNat := fun e => ne (beq_iff_eq.mpr (UInt8.toNat_inj.mp e))
    have ee : q.endx.toNat = c.endx.toNat := by rw [s.endx]
    refine ⟨s.f.bnd (q := next_call q 1 nx) (by show q.xpos.toNat ≤ 168; omega) ?_, s.now.trans t⟩
    refine sh _ ⟨?_, n, s.f.of rfl rfl rfl, ?_⟩
    · show q.xpos.toNat < q.endx.toNat ∧ q.endx.toNat ≤ 168 ∧ q.endx.toNat ≤ q.xpos.toNat + 8
      om
    · show q.current_sprite.toNat < n
      rw [s.cur]; exact cur

/-- `win_inc` to the next window state (or `Tile0`). -/
theorem win_inc_good {n : Nat} {p c : Core} (h : F n c) (m : Mid c) (t : c.now = p.now) (nx : PState)
    (sh : ∀ q : Core, Mid q → Sent q → Shape q nx) : Good p (win_inc c nx) := by
  obtain ⟨m1, m2, m3⟩ := m
  unfold win_inc
  split
  · have s := ifns_step h (by omega)
    dsimp only
    generalize plot_pixel_if_no_sprite c = q at s ⊢
    have lo := s.lo
    have hi := s.hi
    have ee : q.endx.toNat = c.endx.toNat := by rw [s.endx]
    split
    · rename_i e
      exact end_of_tile_good s.f (beq_iff_eq.mp e) (by omega) (s.now.trans t)
    · rename_i ne
      have ne' : q.xpos.toNat ≠ q.endx.toNat := fun e => ne (beq_iff_eq.mpr (UInt8.toNat_inj.mp e))
      refine ⟨s.f.bnd (q := next_call q 1 nx) (by show q.xpos.toNat ≤ 168; omega) ?_, s.now.trans t⟩
      refine sh _ ?_ ⟨n, s.f.of rfl rfl rfl⟩
      show q.xpos.toNat < q.endx.toNat ∧ q.endx.toNat ≤ 168 ∧ q.endx.toNat ≤ q.xpos.toNat + 8
      om
  · refine ⟨h.bnd (q := next_call c 1 nx) (by show c.xpos.toNat ≤ 168; omega) ?_, t⟩
    exact sh _ ⟨m1, m2, m3⟩ ⟨n, h.of rfl rfl rfl⟩

theorem sh_win1 : ∀ q : Core, Mid q → Sent q → Shape q PState.Win1 := fun _ a b => ⟨a, b⟩
theorem sh_win2 : ∀ q : Core, Mid q → Sent q → Shape q PState.Win2 := fun _ a b => ⟨a, b⟩
theorem sh_win3 : ∀ q : Core, Mid q → Sent q → Shape q PState.Win3 := fun _ a b => ⟨a, b⟩
theorem sh_win4 : ∀ q : Core, Mid q → Sent q → Shape q PState.Win4 := fun _ a b => ⟨a, b⟩
theorem sh_win5 : ∀ q : Core, Mid q → Sent q → Shape q PState.Win5 := fun _ a b => ⟨a, b⟩
theorem sh_tile0 : ∀ q : Core, Mid q → Sent q → Shape q PState.Tile0 := fun _ a b => ⟨a.pre, b⟩

/-- The fetch of `tile_f0` (and `win_f0`): the fields the invariant reads. -/
theorem endx_of (x : UInt8) (h : x.toNat < 168) :
    let e := (if XPOS_END ≤ x.toUInt32 + 8 then XPOS_END else x.toUInt32 + 8).toUInt8
    x.toNat < e.toNat ∧ e.toNat ≤ 168 ∧ e.toNat ≤ x.toNat + 8 ∧
      (e.toNat = 168 ∨ e.toNat = x.toNat + 8) := by
  intro e
  have k : e.toNat = RatboyModel.Spec.PpuRender.end_of_tile_x x.toNat :=
    Ratboy.Ppu.LinkRender.end_of_tile_x_link x
  unfold RatboyModel.Spec.PpuRender.end_of_tile_x at k
  dsimp only at k
  cases c : Nat.ble 168 (x.toNat + 8)
  · have : ¬ 168 ≤ x.toNat + 8 := fun d => by
      rw [Nat.ble_eq.mpr d] at c; exact Bool.noConfusion c
    rw [c] at k
    change e.toNat = x.toNat + 8 at k
    om
  · have := Nat.le_of_ble_eq_true c
    rw [c] at k
    change e.toNat = 168 at k
    om

/-- The fetch of `tile_f0` without whole tiles, with `endx = e`. -/
def f0fetch (c : Core) (e : UInt32) : Core :=
  let q := { c with tileword := c.ntileword, attrib := c.nattrib, endx := e.toUInt8 }
  tile_inc (fetch_map q (Fast.map_addr q q.xpos.toUInt32)) PState.Tile1

def f0end (x : UInt8) : UInt32 := if XPOS_END ≤ x.toUInt32 + 8 then XPOS_END else x.toUInt32 + 8

/-- The model's fetch, as `tile_f0` writes it. -/
def f0L (p : Core) (endx : UInt32) : Core :=
  let p := { p with tileword := p.ntileword, attrib := p.nattrib, endx := endx.toUInt8 }
  let p :=
    if p.win_draw_state &&& WIN_DRAW_STARTED != 0 then
      let col := ((p.xpos.toNat + p.wscx.toNat) / 8) % 32
      fetch_map p (win_map_row p + col)
    else
      let lag : Nat := if p.cgb then 1 else 0
      let col := ((p.scx.toNat + p.xpos.toNat + 1 - lag) / 8) &&& 0x1F
      fetch_map p (bg_map_row p + col)
  tile_inc p PState.Tile1

def f0T (g : UInt8 → UInt32) (fr : Core × Bool) : Core :=
  if fr.2 then fr.1 else f0L fr.1 (g fr.1.xpos)

def f0M (g : UInt8 → UInt32) (p : Core) : Core :=
  f0T g (if p.r717_pixels then whole_tile p else (p, false))

/-- The model's `tile_f0` as a function of `check_win`'s answer and of `f0end`. -/
def f0H (g : UInt8 → UInt32) (cw : Core × Bool) : Core :=
  if cw.2 then cw.1 else f0M g cw.1

theorem f0L_eq (c : Core) (e : UInt32) : f0L c e = f0fetch c e := by
  unfold f0L f0fetch
  exact congrArg (fun z => tile_inc z PState.Tile1) (Ratboy.Ppu.LinkRender.tile_f0_fetch_eq _)

theorem tile_f0_shape (p : Core) : tile_f0 p = f0H f0end (check_win p) := rfl

theorem tile_f0_good {n : Nat} (p : Core) (h : F n p) (pre : Pre p) (st : p.state = PState.Tile0) :
    Good p (tile_f0 p) := by
  rw [tile_f0_shape]
  have shp : ∀ cw : Core × Bool, f0H f0end cw = if cw.2 then cw.1 else f0M f0end cw.1 :=
    fun _ => rfl
  rw [shp]
  refine cw_good p h pre (f0M f0end) ?_
  intro c fc cx ce _ cs ct
  have body : ∀ c : Core, F n c → c.xpos = p.xpos → c.now = p.now →
      Good p (f0fetch c (f0end c.xpos)) := by
    intro c fc cx ct
    have lt : c.xpos.toNat < 168 := by rw [cx]; exact pre.1
    have e := endx_of c.xpos lt
    unfold f0fetch f0end
    dsimp only
    refine tile_inc_good (n := n) (p := p) ?_ 0 (by omega) ?_ ?_ ?_ _ (fun _ t => t)
    · exact fc.of rfl rfl rfl
    · exact ⟨e.1, e.2.1, e.2.2.1⟩
    · show _ = 168 ∨ c.xpos.toNat + (6 - 0) ≤ _
      rcases e.2.2.2 with a | a
      · exact Or.inl a
      · refine Or.inr ?_
        show c.xpos.toNat + 6 ≤ (if XPOS_END ≤ c.xpos.toUInt32 + 8 then XPOS_END
          else c.xpos.toUInt32 + 8).toUInt8.toNat
        om
    · exact ct
  have ft : ∀ d : Core, f0T f0end (d, false) = f0L d (f0end d.xpos) := fun _ => rfl
  have tt : ∀ d : Core, f0T f0end (d, true) = d := fun _ => rfl
  have body' : ∀ c : Core, F n c → c.xpos = p.xpos → c.now = p.now →
      Good p (f0T f0end (c, false)) := fun c a b d => by
    rw [ft, f0L_eq]; exact body c a b d
  unfold f0M
  cases c.r717_pixels
  · rw [if_neg Bool.false_ne_true]
    exact body' c fc cx ct
  · rw [if_pos rfl, whole_tile_eq]
    cases hw : wok c
    · rw [if_neg Bool.false_ne_true]
      exact body' c fc cx ct
    · rw [if_pos rfl, tt]
      have bd := (wok_bounds c hw).2
      have g := wpre_glob c
      have k : kp (wpre c) = (c.sprite_num, c.sp_x, c.next_sprite, c.current_sprite,
          (c.xpos.toUInt32 + 8).toUInt8, c.state, c.now) := by
        unfold wpre
        dsimp only
        split <;> rfl
      unfold wbody
      dsimp only
      generalize tile_word (wpre c).reg0 (tile_byte (wpre c) true) (wpre c).nattrib = nw
      generalize wpre c = q at g k ⊢
      have qx := g.1
      simp only [kp, Prod.mk.injEq] at k
      obtain ⟨k1, k2, k3, _, k5, _, k7⟩ := k
      have e5 : q.endx.toNat = c.xpos.toNat + 8 := by
        rw [k5, UInt32.toNat_toUInt8, UInt32.toNat_add, UInt8.toNat_toUInt32,
          show (8 : UInt32).toNat = 8 from rfl]
        om
      have r : ∀ r : Core, r.sprite_num = q.sprite_num → r.sp_x = q.sp_x →
          r.next_sprite = q.next_sprite → r.endx = q.endx → r.now = q.now →
          r.xpos.toNat = c.xpos.toNat + 8 →
          Good p { r with ntileword := nw, cycles := r.cycles - 8, state := PState.Tile0 } := by
        intro r a b d e t x
        have fr : F n r := fc.of (a.trans k1) (b.trans k2) (d.trans k3)
        refine ⟨fr.bnd (q := { r with ntileword := nw, cycles := r.cycles - 8, state := PState.Tile0 })
          (by show r.xpos.toNat ≤ 168; omega) ?_, t.trans (k7.trans ct)⟩
        refine ⟨?_, n, fr.of rfl rfl rfl⟩
        show r.xpos.toNat < 168 ∧ r.xpos.toNat ≤ r.endx.toNat ∧ r.endx.toNat ≤ 168 ∧
          r.endx.toNat ≤ r.xpos.toNat + 8
        rw [e, e5, x]
        om
      have qx' : q.xpos.toNat = c.xpos.toNat := by rw [qx]
      split
      · have pk := plot_n_kp 8 q
        simp only [kp, Prod.mk.injEq] at pk
        obtain ⟨a, b, d, _, e, _, t⟩ := pk
        have x := loops_plot_n_xpos 8 q (by omega)
        exact r _ a b d e t (by omega)
      · obtain ⟨w, x, t, sh⟩ := Ratboy.Ppu.LinkFast.skip_shape q 8
        have xv : (skip_pixels q 8).xpos.toNat = c.xpos.toNat + 8 := by
          have a : (skip_pixels q 8).xpos = q.xpos + (8 : UInt32).toUInt8 := by
            unfold Render.skip_pixels
            dsimp only
            rw [(loops_skip_loop_xpos _ _ _ _ _ _).1]
          rw [a, UInt8.toNat_add, show (8 : UInt32).toUInt8.toNat = 8 from rfl]
          om
        rw [sh] at xv ⊢
        exact r _ rfl rfl rfl rfl rfl xv

theorem f5_good {n : Nat} {p : Core} (e : UInt8) : ∀ (fuel : Nat) (c : Core), c.endx = e → F n c →
    Mid c → c.state = PState.Tile5 → c.now = p.now → Good p (tile_f5_loop e fuel c) := by
  intro fuel
  induction fuel with
  | zero =>
    intro c _ h m st t
    show Good p c
    refine ⟨h.bnd (by have := m.1; have := m.2.1; omega) ?_, t⟩
    rw [st]
    exact ⟨m, n, h⟩
  | succ fuel ih =>
    intro c ce h m st t
    subst ce
    rw [tile_f5_loop]
    refine ?_
    have gg := cw_good c h m.pre (fun d =>
      let atSprite := d.sp_x.get! d.next_sprite.toNat == d.xpos
      if atSprite && (obj_en d || d.cgb) then
        { d with current_sprite := d.next_sprite, state := PState.Load0 }
      else
        let p := if atSprite then skip_sprites_at_x 11 d else d
        let p := plot_pixel p
        if p.xpos == c.endx then
          if c.endx.toUInt32 < XPOS_END then next_call p 1 PState.Tile0 else xpos_end p
        else
          let p := { p with cycles := p.cycles - 1 }
          if p.cycles < 0 then p else tile_f5_loop c.endx fuel p) ?_
    · exact ⟨gg.1, gg.2.trans t⟩
    intro d fd dx de _ ds dt
    obtain ⟨m1, m2, m3⟩ := m
    have dx' : d.xpos.toNat = c.xpos.toNat := by rw [dx]
    dsimp only
    split
    · rename_i a
      rw [Bool.and_eq_true] at a
      have lt : d.next_sprite.toNat < n := by
        refine Nat.lt_of_le_of_ne fd.ns (fun e => ?_)
        have s := a.1
        rw [e, fd.sent, beq_iff_eq] at s
        have : (255 : Nat) = d.xpos.toNat := congrArg UInt8.toNat s
        om
      refine ⟨fd.bnd (q := { d with current_sprite := d.next_sprite, state := PState.Load0 })
        (by show d.xpos.toNat ≤ 168; omega) ?_, dt⟩
      refine ⟨?_, n, fd.of rfl rfl rfl, lt⟩
      show d.xpos.toNat < d.endx.toNat ∧ d.endx.toNat ≤ 168 ∧ d.endx.toNat ≤ d.xpos.toNat + 8
      rw [de, dx']; exact ⟨m1, m2, m3⟩
    · have sk : ∀ s : Core, s = (if (d.sp_x.get! d.next_sprite.toNat == d.xpos) = true
            then skip_sprites_at_x 11 d else d) →
          F n s ∧ s.xpos = d.xpos ∧ s.endx = d.endx ∧ s.state = d.state ∧ s.now = d.now := by
        intro s hs
        subst hs
        split
        · obtain ⟨mm, e, l⟩ := skip_shape 11 d fd (by omega)
          rw [e]
          exact ⟨⟨fd.num, fd.sz, fd.le, fd.sent, l⟩, rfl, rfl, rfl, rfl⟩
        · exact ⟨fd, rfl, rfl, rfl, rfl⟩
      have s := sk _ rfl
      clear sk
      generalize (if (d.sp_x.get! d.next_sprite.toNat == d.xpos) = true
            then skip_sprites_at_x 11 d else d) = s0 at s ⊢
      obtain ⟨fs, sx, se, ss, st'⟩ := s
      have sx' : s0.xpos.toNat = c.xpos.toNat := by rw [sx]; exact dx'
      have pl := plot_step fs (show s0.xpos.toNat < 255 by omega)
      obtain ⟨sp, px⟩ := pl
      generalize plot_pixel s0 = r at sp px ⊢
      have rx : r.xpos.toNat = c.xpos.toNat + 1 := by omega
      have re : r.endx = c.endx := sp.endx.trans (se.trans de)
      have rt : r.now = p.now := sp.now.trans (st'.trans (dt.trans t))
      have rs : r.state = PState.Tile5 := sp.state.trans (ss.trans (ds.trans st))
      have rtc : r.now = c.now := sp.now.trans (st'.trans dt)
      split
      · rename_i e
        have e' : r.xpos = c.endx := beq_iff_eq.mp e
        split
        · rename_i lt
          have lt' : c.endx.toNat < 168 := by
            have := UInt32.lt_iff_toNat_lt.mp lt
            rwa [UInt8.toNat_toUInt32] at this
          have ev : r.xpos.toNat = c.endx.toNat := by rw [e']
          refine ⟨sp.f.bnd (q := next_call r 1 PState.Tile0) (by show r.xpos.toNat ≤ 168; omega) ?_, rtc⟩
          refine ⟨?_, n, sp.f.of rfl rfl rfl⟩
          show r.xpos.toNat < 168 ∧ r.xpos.toNat ≤ r.endx.toNat ∧ r.endx.toNat ≤ 168 ∧
            r.endx.toNat ≤ r.xpos.toNat + 8
          rw [re]
          om
        · have g := xpos_end_good (p := c) sp.f (show r.xpos.toNat ≤ 168 by omega) rtc
          exact g
      · rename_i ne
        have ne' : r.xpos.toNat ≠ c.endx.toNat := fun e => ne (beq_iff_eq.mpr (UInt8.toNat_inj.mp e))
        have mr : Mid { r with cycles := r.cycles - 1 } := by
          show r.xpos.toNat < r.endx.toNat ∧ r.endx.toNat ≤ 168 ∧ r.endx.toNat ≤ r.xpos.toNat + 8
          rw [re]; om
        have fr : F n { r with cycles := r.cycles - 1 } := sp.f.of rfl rfl rfl
        split
        · refine ⟨fr.bnd (by show r.xpos.toNat ≤ 168; omega) ?_, rtc⟩
          show Shape _ r.state
          rw [rs]
          exact ⟨mr, n, fr.of rfl rfl rfl⟩
        · have i := ih { r with cycles := r.cycles - 1 } re fr mr rs rt
          exact ⟨i.1, i.2.trans t.symm⟩

theorem join_frame (r : Core) : (join r).sprite_num = r.sprite_num ∧ (join r).xpos = r.xpos ∧
    (join r).endx = r.endx ∧ (join r).now = r.now ∧
    (join r).sp_x = (jmove r).sp_x.set! (jentry r) r.xpos ∧
    (join r).next_sprite = (jmove r).next_sprite := by
  unfold join put jmove
  dsimp only
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem size_set (b : ByteArray) (i : Nat) (v : UInt8) : (b.set! i v).size = b.size := by
  cases b with
  | mk d => simp only [ByteArray.set!, ByteArray.size, Array.set!_eq_setIfInBounds,
              Array.size_setIfInBounds]

theorem get_set_ne (b : ByteArray) (i j : Nat) (v : UInt8) (h : i ≠ j) :
    (b.set! i v).get! j = b.get! j := by
  cases b with
  | mk d =>
    show (d.set! i v)[j]! = d[j]!
    simp only [Array.set!_eq_setIfInBounds, getElem!_def, Array.getElem?_setIfInBounds_ne h]

theorem get_set_eq (b : ByteArray) (i : Nat) (v : UInt8) (h : i < b.size) :
    (b.set! i v).get! i = v := by
  cases b with
  | mk d =>
    have h' : i < d.size := h
    show (d.set! i v)[i]! = v
    simp only [Array.set!_eq_setIfInBounds, getElem!_def, Array.getElem?_setIfInBounds_self_of_lt h']

theorem load_f5_good {n : Nat} (p : Core) (h : F n p) (m : Mid p) (cur : p.current_sprite.toNat < n) :
    Good p (load_f5 p) := by
  refine cw_good p h m.pre (fun c =>
    let t := join (plot_pixel_if_no_sprite c)
    if t.xpos == t.endx then end_of_tile t else next_call t 1 PState.Tile5) ?_
  intro c fc cx ce cc _ ct
  obtain ⟨m1, m2, m3⟩ := m
  have cx' : c.xpos.toNat = p.xpos.toNat := by rw [cx]
  have s := ifns_step fc (by omega)
  dsimp only
  generalize plot_pixel_if_no_sprite c = q at s ⊢
  have lo := s.lo
  have hi := s.hi
  have j := join_frame q
  have le := s.f.le
  have qc : Render.cur q < n := by
    show q.current_sprite.toNat < n
    rw [s.cur, cc]; exact cur
  have ft : F n (join q) := by
    have ns := s.f.ns
    have entry : jentry q < n := by
      unfold jentry
      split
      · exact qc
      · om
    have mv : (jmove q).sp_x.size = q.sp_x.size ∧ (jmove q).sp_x.get! n = q.sp_x.get! n ∧
        (jmove q).next_sprite.toNat ≤ n := by
      unfold jmove
      split
      · rename_i e
        have e' : Render.cur q = q.next_sprite.toNat := beq_iff_eq.mp e
        have : (q.next_sprite + 1).toNat = q.next_sprite.toNat + 1 := loops_u8_succ _ (by omega)
        have c' : q.current_sprite.toNat < n := qc
        have e'' : q.current_sprite.toNat = q.next_sprite.toNat := e'
        exact ⟨rfl, rfl, show (q.next_sprite + 1).toNat ≤ n by omega⟩
      · exact ⟨size_set _ _ _, get_set_ne _ _ _ _ (by omega), ns⟩
    refine ⟨j.1 ▸ s.f.num, ?_, le, ?_, ?_⟩
    · rw [j.2.2.2.2.1, size_set, mv.1]; exact s.f.sz
    · rw [j.2.2.2.2.1, get_set_ne _ _ _ _ (by omega), mv.2.1]; exact s.f.sent
    · rw [j.2.2.2.2.2]; exact mv.2.2
  have tx : (join q).xpos.toNat = q.xpos.toNat := by rw [j.2.1]
  have te : (join q).endx.toNat = p.endx.toNat := by rw [j.2.2.1, s.endx, ce]
  have tt : (join q).now = p.now := j.2.2.2.1.trans (s.now.trans ct)
  generalize join q = t at ft tx te tt ⊢
  split
  · rename_i e
    exact end_of_tile_good ft (beq_iff_eq.mp e) (by omega) tt
  · rename_i ne
    have ne' : t.xpos.toNat ≠ t.endx.toNat := fun e => ne (beq_iff_eq.mpr (UInt8.toNat_inj.mp e))
    have ee : q.endx.toNat = p.endx.toNat := by rw [s.endx, ce]
    refine ⟨ft.bnd (q := next_call t 1 PState.Tile5) (by show t.xpos.toNat ≤ 168; omega) ?_, tt⟩
    refine ⟨?_, n, ft.of rfl rfl rfl⟩
    show t.xpos.toNat < t.endx.toNat ∧ t.endx.toNat ≤ 168 ∧ t.endx.toNat ≤ t.xpos.toNat + 8
    om

theorem win_f0_good {n : Nat} (p : Core) (h : F n p) (pre : Pre p) : Good p (win_f0 p) := by
  obtain ⟨a, b, c, d⟩ := pre
  let endx := (if XPOS_END ≤ p.xpos.toUInt32 + 8 then XPOS_END else p.xpos.toUInt32 + 8).toUInt8
  let q : Core := if p.xpos == p.endx
    then { p with tileword := p.ntileword, attrib := p.nattrib, endx := endx } else p
  let r : Core := { q with wscx := 8 - q.xpos }
  let s : Core := if r.win_draw_state &&& WIN_DRAW_STARTED != 0 then fetch_map r (win_map_row r)
    else fetch_map r (bg_map_row r)
  have e : Render.win_f0 p =
      if wx0_extra s s.xpos.toNat.toInt32 s.win_draw_state != 0 then next_call s 2 PState.Win1
      else win_inc s PState.Win1 := rfl
  have qk : q.xpos = p.xpos ∧ q.sprite_num = p.sprite_num ∧ q.sp_x = p.sp_x ∧
      q.next_sprite = p.next_sprite ∧ q.now = p.now ∧ Mid q := by
    cases hx : p.xpos == p.endx
    · have qe : q = p := by
        show (ite _ _ _ : Core) = p
        rw [hx]; rfl
      rw [qe]
      have : p.xpos.toNat ≠ p.endx.toNat := fun h => by
        rw [UInt8.toNat_inj.mp h, beq_self_eq_true'] at hx
        exact Bool.noConfusion hx
      exact ⟨rfl, rfl, rfl, rfl, rfl, by omega, c, d⟩
    · have qe : q = { p with tileword := p.ntileword, attrib := p.nattrib, endx := endx } := by
        show (ite _ _ _ : Core) = _
        rw [hx]; rfl
      rw [qe]
      have k := endx_of p.xpos a
      exact ⟨rfl, rfl, rfl, rfl, rfl, k.1, k.2.1, k.2.2.1⟩
  have sk : s.xpos = q.xpos ∧ s.sprite_num = q.sprite_num ∧ s.sp_x = q.sp_x ∧
      s.next_sprite = q.next_sprite ∧ s.now = q.now ∧ s.endx = q.endx := by
    dsimp only [s]
    split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have fs : F n s := h.of (sk.2.1.trans qk.2.1) (sk.2.2.1.trans qk.2.2.1) (sk.2.2.2.1.trans qk.2.2.2.1)
  have ms : Mid s := by
    have m := qk.2.2.2.2.2
    unfold Mid at m ⊢
    rw [sk.1, sk.2.2.2.2.2]; exact m
  have ts : s.now = p.now := sk.2.2.2.2.1.trans qk.2.2.2.2.1
  rw [e]
  clear e
  generalize s = t at fs ms ts ⊢
  split
  · refine ⟨fs.bnd (q := next_call t 2 PState.Win1)
      (by show t.xpos.toNat ≤ 168; have := ms.1; have := ms.2.1; omega) ?_, ts⟩
    exact ⟨ms, n, fs.of rfl rfl rfl⟩
  · exact win_inc_good fs ms ts _ sh_win1

/-! ## `M3Start` -/

theorem m3_loop_kp : ∀ (fuel : Nat) (p : Core), p.xpos.toNat ≤ 168 →
    kp (m3_start_f1_loop fuel p).1 = kp p ∧ (m3_start_f1_loop fuel p).1.xpos.toNat ≤ 168
  | 0, p, x => ⟨rfl, x⟩
  | fuel + 1, p, x => by
    rw [loops_m3_unfold]
    split
    · rename_i c
      have c' : p.xpos.toNat < 80 := by
        have := UInt32.lt_iff_toNat_lt.mp c
        rwa [UInt8.toNat_toUInt32] at this
      split
      · exact ⟨rfl, x⟩
      · have fk : kp (loops_m3_fetch p) = kp p ∧ (loops_m3_fetch p).xpos = p.xpos := by
          unfold loops_m3_fetch
          dsimp only
          repeat' split
          all_goals exact ⟨rfl, rfl⟩
        dsimp only
        generalize loops_m3_fetch p = q at fk ⊢
        have q1 : (q.xpos + 1).toNat ≤ 168 := by
          rw [fk.2, loops_u8_succ _ (by omega)]; om
        split
        · exact ⟨fk.1, q1⟩
        · have i := m3_loop_kp fuel { q with xpos := q.xpos + 1, cycles := q.cycles - 1 } q1
          exact ⟨i.1.trans fk.1, i.2⟩
    · exact ⟨rfl, x⟩

theorem loop_spx (ly n : Nat) : ∀ (fuel i : Nat) (p : Core),
    (load_sprite_list_loop ly n fuel i p).sp_x.size = p.sp_x.size ∧
    (load_sprite_list_loop ly n fuel i p).sprite_num = p.sprite_num ∧
    (load_sprite_list_loop ly n fuel i p).now = p.now
  | 0, _, _ => ⟨rfl, rfl, rfl⟩
  | f + 1, i, p => by
    by_cases h : i < n
    · rw [loop_step _ _ _ _ _ h]
      have k := loop_spx ly n f (i + 1) (entry ly i p)
      exact ⟨k.1.trans (size_set _ _ _), k.2.1, k.2.2⟩
    · rw [load_sprite_list_loop, if_neg h]
      exact ⟨rfl, rfl, rfl⟩

theorem sorted_num (p : Core) (ly : Nat) (h : ∀ i, (p.sprite_num.get! i &&& 0x7F).toNat ≤ 10) :
    (∀ i, ((Sprites.ensure_sorted p ly).sprite_num.get! i &&& 0x7F).toNat ≤ 10) ∧
      (Sprites.ensure_sorted p ly).sp_x = p.sp_x ∧ (Sprites.ensure_sorted p ly).now = p.now := by
  have w : ∀ i, (((p.sprite_num.set! ly (p.sprite_num.get! ly &&& 0x7F)).get! i) &&& 0x7F).toNat
      ≤ 10 := by
    intro i
    by_cases e : ly = i
    · subst e
      by_cases l : ly < p.sprite_num.size
      · rw [get_set_eq _ _ _ l, UInt8.and_assoc, UInt8.and_self]
        exact h ly
      · have : p.sprite_num.set! ly (p.sprite_num.get! ly &&& 0x7F) = p.sprite_num := by
          cases hb : p.sprite_num with
          | mk d =>
            have l' : ¬ ly < d.size := by rw [hb] at l; exact l
            simp only [ByteArray.set!, Array.set!_eq_setIfInBounds, Array.setIfInBounds, l',
              dif_neg, not_false_eq_true]
        rw [this]; exact h ly
    · rw [get_set_ne _ _ _ _ e]; exact h i
  unfold Sprites.ensure_sorted
  dsimp only
  split
  · exact ⟨h, rfl, rfl⟩
  · have k := sort_loop_keep ly
      (({ p with sprite_num := p.sprite_num.set! ly (p.sprite_num.get! ly &&& 0x7F) } : Core).sprite_num.get! ly).toNat
      (({ p with sprite_num := p.sprite_num.set! ly (p.sprite_num.get! ly &&& 0x7F) } : Core).sprite_num.get! ly).toNat
      1 { p with sprite_num := p.sprite_num.set! ly (p.sprite_num.get! ly &&& 0x7F) }
    obtain ⟨m, e⟩ := k
    rw [e]
    exact ⟨w, rfl, rfl⟩

theorem finish_good (p : Core) (num : ∀ i, (p.sprite_num.get! i &&& 0x7F).toNat ≤ 10)
    (sz : 10 < p.sp_x.size) : Good p (finish p) := by
  have l : ∃ n, F n (load_sprite_list p) ∧ (load_sprite_list p).now = p.now := by
    have so := sorted_num p p.ly.toNat num
    have nn : Sprites.num_sprites (Sprites.ensure_sorted p p.ly.toNat) p.ly.toNat ≤ 10 := by
      unfold Sprites.num_sprites
      split
      · om
      · exact so.1 _
    unfold load_sprite_list
    dsimp only
    generalize Sprites.num_sprites (Sprites.ensure_sorted p p.ly.toNat) p.ly.toNat = n at nn ⊢
    have k := loop_spx p.ly.toNat n n 0 (Sprites.ensure_sorted p p.ly.toNat)
    generalize load_sprite_list_loop p.ly.toNat n n 0 (Sprites.ensure_sorted p p.ly.toNat) = r at k ⊢
    have rs : r.sp_x.size = p.sp_x.size := k.1.trans (congrArg ByteArray.size so.2.1)
    refine ⟨n, ⟨?_, ?_, nn, ?_, Nat.zero_le _⟩, k.2.2.trans so.2.2⟩
    · show ∀ i, (r.sprite_num.get! i &&& 0x7F).toNat ≤ 10
      rw [k.2.1]; exact so.1
    · show 10 < (r.sp_x.set! n 0xFF).size
      rw [size_set, rs]; exact sz
    · show (r.sp_x.set! n 0xFF).get! n = 0xFF
      exact get_set_eq _ _ _ (by omega)
  obtain ⟨n, f, t⟩ := l
  unfold finish
  dsimp only
  generalize load_sprite_list p = q at f t ⊢
  have s7 : (q.scx &&& 7).toNat < 8 := by
    rw [UInt8.toNat_and]
    exact Nat.lt_succ_of_le (Nat.and_le_right (n := q.scx.toNat) (m := 7))
  have ev : (8 - (q.scx &&& 7)).toNat = 8 - (q.scx &&& 7).toNat := by
    rw [UInt8.toNat_sub, show (8 : UInt8).toNat = 8 from rfl]; om
  generalize (q.scx &&& 7) = s at s7 ev ⊢
  have sh : ∀ r : Core, r.sprite_num = q.sprite_num → r.sp_x = q.sp_x →
      r.next_sprite = q.next_sprite → r.xpos = 0 → r.endx = 8 - s → r.state = nxs s.toNat →
      r.now = q.now → Good p r := by
    intro r a b c x e st tt
    have fr : F n r := f.of a b c
    have x0 : r.xpos.toNat = 0 := by rw [x]; rfl
    have en : r.endx.toNat = 8 - s.toNat := by rw [e]; exact ev
    refine ⟨fr.bnd (by omega) ?_, tt.trans t⟩
    rw [st]
    have mid : Mid r := by unfold Mid; om
    have cl : ∀ k, k ≤ 4 → s.toNat = k → Tl k r := fun k _ e' =>
      ⟨mid, Or.inr (by omega), n, fr⟩
    have : ∀ v, v = s.toNat → Shape r (nxs v) := by
      intro v hv
      match v, hv with
      | 0, hv => exact ⟨by unfold Pre; om, n, fr⟩
      | 1, hv => exact cl 1 (by omega) hv.symm
      | 2, hv => exact cl 2 (by omega) hv.symm
      | 3, hv => exact cl 3 (by omega) hv.symm
      | 4, hv => exact cl 4 (by omega) hv.symm
      | _ + 5, _ => exact ⟨mid, n, fr⟩
    exact this _ rfl
  exact sh _ rfl rfl rfl rfl rfl rfl rfl

/-! ## `dispatch` -/

/-- A step that only changes what the invariant does not read, into a state with no tile. -/
theorem idle_good {p q : Core} (h : Bnd p) (a : q.sprite_num = p.sprite_num) (b : q.sp_x = p.sp_x)
    (c : q.next_sprite = p.next_sprite) (x : q.xpos.toNat ≤ 168) (s : Shape q q.state)
    (t : q.now = p.now) : Good p q :=
  ⟨⟨a ▸ h.num, b ▸ h.sz, x, c ▸ h.ns, s⟩, t⟩

theorem dispatch_state_good (p : Core) (h : Bnd p) : Good p (dispatch_state p) := by
  have sh := h.shape
  have m3eq : m3_start_f1 p = if (m3_start_f1_loop 80 p).2 then (m3_start_f1_loop 80 p).1
      else finish (m3_start_f1_loop 80 p).1 := by
    unfold Render.m3_start_f1 finish nxs
    rfl
  unfold Render.dispatch_state
  cases s : p.state <;> rw [s] at sh <;> dsimp only
  case M2Ly0 => exact idle_good h rfl rfl rfl h.x trivial rfl
  case M2LyNon0F0 =>
    unfold m2_lynon0_f0
    dsimp only
    split <;> exact idle_good h rfl rfl rfl h.x trivial rfl
  case M2LyNon0F1 =>
    unfold m2_lynon0_f1
    dsimp only
    split <;> exact idle_good h rfl rfl rfl h.x trivial rfl
  case M3StartF0 =>
    unfold m3_start_f0
    dsimp only
    split <;> exact idle_good h rfl rfl rfl (Nat.zero_le _) trivial rfl
  case M3StartF1 =>
    have l := m3_loop_kp 80 p h.x
    rw [m3eq]
    generalize m3_start_f1_loop 80 p = r at l ⊢
    obtain ⟨q, b⟩ := r
    simp only [kp, Prod.mk.injEq] at l
    obtain ⟨⟨a, bb, c, _, _, st, t⟩, x⟩ := l
    cases b
    · simp only [Bool.false_eq_true, if_false]
      have g := finish_good q (a ▸ h.num) (bb ▸ h.sz)
      exact ⟨g.1, g.2.trans t⟩
    · simp only [if_true]
      refine idle_good h a bb c x ?_ t
      have : q.state = PState.M3StartF1 := st.trans s
      rw [this]; trivial
  case Tile0 =>
    obtain ⟨pre, n, f⟩ := sh
    exact tile_f0_good p f pre s
  case Tile1 =>
    obtain ⟨m, cl, n, f⟩ := sh
    refine cw_good p f m.pre (fun c => tile_inc c PState.Tile2) ?_
    intro c fc cx ce _ _ ct
    exact tile_inc_good fc 1 (by omega) (by unfold Mid at m ⊢; rw [cx, ce]; exact m)
      (by rw [cx, ce]; exact cl) ct _ (fun _ t => t)
  case Tile2 =>
    obtain ⟨m, cl, n, f⟩ := sh
    refine cw_good p f m.pre (fun c => tile_inc { c with reg0 := tile_byte c false } PState.Tile3) ?_
    intro c fc cx ce _ _ ct
    refine tile_inc_good (n := n) (c := { c with reg0 := tile_byte c false }) (fc.of rfl rfl rfl) 2
      (by omega) ?_ ?_ ct _ (fun _ t => t)
    · show Mid c; unfold Mid at m ⊢; rw [cx, ce]; exact m
    · show c.endx.toNat = 168 ∨ c.xpos.toNat + (6 - 2) ≤ c.endx.toNat
      rw [cx, ce]; exact cl
  case Tile3 =>
    obtain ⟨m, cl, n, f⟩ := sh
    refine cw_good p f m.pre (fun c => tile_inc c PState.Tile4) ?_
    intro c fc cx ce _ _ ct
    exact tile_inc_good fc 3 (by omega) (by unfold Mid at m ⊢; rw [cx, ce]; exact m)
      (by rw [cx, ce]; exact cl) ct _ (fun _ t => t)
  case Tile4 =>
    obtain ⟨m, cl, n, f⟩ := sh
    refine cw_good p f m.pre (fun c => tile_inc { c with ntileword := tile_word c.reg0 (tile_byte c true) c.nattrib } PState.Tile5) ?_
    intro c fc cx ce _ _ ct
    refine tile_inc_good (n := n)
      (c := { c with ntileword := tile_word c.reg0 (tile_byte c true) c.nattrib }) (fc.of rfl rfl rfl) 4
      (by omega) ?_ ?_ ct _ (fun _ t => ⟨t.1, t.2.2⟩)
    · show Mid c; unfold Mid at m ⊢; rw [cx, ce]; exact m
    · show c.endx.toNat = 168 ∨ c.xpos.toNat + (6 - 4) ≤ c.endx.toNat
      rw [cx, ce]; exact cl
  case Tile5 =>
    obtain ⟨m, n, f⟩ := sh
    exact f5_good (p := p) p.endx 512 { p with state := PState.Tile5 } rfl (f.of rfl rfl rfl) m rfl rfl
  case Load0 =>
    obtain ⟨m, n, f, cur⟩ := sh
    refine ⟨f.bnd (q := load_f0 p) (by show p.xpos.toNat ≤ 168; have := m.1; have := m.2.1; omega) ?_, rfl⟩
    exact ⟨m, n, f.of rfl rfl rfl, cur⟩
  case Load1 =>
    obtain ⟨m, n, f, cur⟩ := sh
    refine cw_good p f m.pre (fun c => load_inc { c with sp_attrib := (c.sp_attrib.set! (Render.cur c)
      (oam_at c ((c.sp_oampos.get! (Render.cur c)).toNat + 3))) } PState.Load2) ?_
    intro c fc cx ce cc _ ct
    refine load_inc_good (n := n) (c := { c with sp_attrib := (c.sp_attrib.set! (Render.cur c)
      (oam_at c ((c.sp_oampos.get! (Render.cur c)).toNat + 3))) }) (fc.of rfl rfl rfl) ?_ ?_ ct _ (fun _ t => t)
    · show Mid c; unfold Mid at m ⊢; rw [cx, ce]; exact m
    · show c.current_sprite.toNat < n; rw [cc]; exact cur
  case Load2 =>
    obtain ⟨m, n, f, cur⟩ := sh
    refine cw_good p f m.pre (fun c => load_inc { c with reg0 := vram_at c (sprite_row_addr c) } PState.Load3) ?_
    intro c fc cx ce cc _ ct
    refine load_inc_good (n := n) (c := { c with reg0 := vram_at c (sprite_row_addr c) })
      (fc.of rfl rfl rfl) ?_ ?_ ct _ (fun _ t => t)
    · show Mid c; unfold Mid at m ⊢; rw [cx, ce]; exact m
    · show c.current_sprite.toNat < n; rw [cc]; exact cur
  case Load3 =>
    obtain ⟨m, n, f, cur⟩ := sh
    refine cw_good p f m.pre (fun c => load_inc c PState.Load4) ?_
    intro c fc cx ce cc _ ct
    exact load_inc_good fc (by unfold Mid at m ⊢; rw [cx, ce]; exact m) (by rw [cc]; exact cur) ct _
      (fun _ t => t)
  case Load4 =>
    obtain ⟨m, n, f, cur⟩ := sh
    refine cw_good p f m.pre (fun c => load_inc { c with reg1 := vram_at c (sprite_row_addr c + 1) } PState.Load5) ?_
    intro c fc cx ce cc _ ct
    refine load_inc_good (n := n) (c := { c with reg1 := vram_at c (sprite_row_addr c + 1) })
      (fc.of rfl rfl rfl) ?_ ?_ ct _ (fun _ t => t)
    · show Mid c; unfold Mid at m ⊢; rw [cx, ce]; exact m
    · show c.current_sprite.toNat < n; rw [cc]; exact cur
  case Load5 =>
    obtain ⟨m, n, f, cur⟩ := sh
    exact load_f5_good p f m cur
  case Win0 =>
    obtain ⟨pre, n, f⟩ := sh
    exact win_f0_good p f pre
  case Win1 =>
    obtain ⟨m, n, f⟩ := sh
    exact win_inc_good f m rfl _ sh_win2
  case Win2 =>
    obtain ⟨m, n, f⟩ := sh
    exact win_inc_good (p := p) (c := { p with reg0 := tile_byte p false }) (f.of rfl rfl rfl) m rfl _ sh_win3
  case Win3 =>
    obtain ⟨m, n, f⟩ := sh
    exact win_inc_good f m rfl _ sh_win4
  case Win4 =>
    obtain ⟨m, n, f⟩ := sh
    exact win_inc_good (p := p)
      (c := { p with ntileword := tile_word p.reg0 (tile_byte p true) p.nattrib }) (f.of rfl rfl rfl) m rfl _ sh_win5
  case Win5 =>
    obtain ⟨m, n, f⟩ := sh
    exact win_inc_good f m rfl _ sh_tile0

theorem sloop_good : ∀ (k : Nat) (p : Core), Bnd p → Good p (CatchUp.sloop k p)
  | 0, p, h => ⟨h, rfl⟩
  | k + 1, p, h => by
    rw [CatchUp.sloop]
    split
    · have a := dispatch_state_good p h
      have b := sloop_good k _ a.1
      exact ⟨b.1, b.2.trans a.2⟩
    · exact ⟨h, rfl⟩

theorem Bnd.tileInv {p : Core} (h : Bnd p) (e : p.endx.toNat ≤ 168) : CatchUp.TileInv p := by
  refine ⟨e, fun k h1 h4 s => ?_⟩
  have sh := h.shape
  rw [s] at sh
  have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases this with a | a | a | a <;> subst a <;> exact sh.2.1

/-- The fast path is the per-state machine (`FastOk`), for every state with `Bnd`. -/
theorem fastOk {p : Core} (h : Bnd p) (hr : p.r717_pixels = false) : CatchUp.FastOk p := by
  have sh := h.shape
  have drawing : p.endx.toNat ≤ 168 → (∀ k, 1 ≤ k → k ≤ 4 → p.state = CatchUp.st k →
      p.endx.toNat = 168 ∨ p.xpos.toNat + (6 - k) ≤ p.endx.toNat) → CatchUp.FastOk p :=
    fun e t => CatchUp.fastOk_of_inv p { endx := e, tile := t } hr
  have idle : (Fast.tile_state p) = (p, false) → CatchUp.FastOk p := fun e t ht => by
    rw [e] at ht
    exact absurd (Prod.mk.inj ht).2 Bool.false_ne_true
  cases s : p.state <;> rw [s] at sh
  case Tile0 => exact drawing sh.1.2.2.1 (fun k a b c => (h.tileInv sh.1.2.2.1).tile k a b c)
  case Tile1 => exact drawing sh.1.2.1 (fun k a b c => (h.tileInv sh.1.2.1).tile k a b c)
  case Tile2 => exact drawing sh.1.2.1 (fun k a b c => (h.tileInv sh.1.2.1).tile k a b c)
  case Tile3 => exact drawing sh.1.2.1 (fun k a b c => (h.tileInv sh.1.2.1).tile k a b c)
  case Tile4 => exact drawing sh.1.2.1 (fun k a b c => (h.tileInv sh.1.2.1).tile k a b c)
  case Tile5 => exact drawing sh.1.2.1 (fun k a b c => (h.tileInv sh.1.2.1).tile k a b c)
  case Load0 => exact drawing sh.1.2.1 (fun k a b c => (h.tileInv sh.1.2.1).tile k a b c)
  all_goals
    apply idle
    unfold Fast.tile_state
    rw [s]
    rfl

theorem dispatch_good (p : Core) (h : Bnd p) : Good p (Render.dispatch p) := by
  unfold Render.dispatch
  dsimp only
  cases hr : p.r717_pixels
  · simp only [Bool.not_false, if_true]
    split
    · rename_i t
      obtain ⟨k, _, e⟩ := fastOk h hr (Fast.tile_state p).1 (by rw [← t])
      rw [e]
      exact sloop_good k p h
    · exact dispatch_state_good p h
  · simp only [Bool.not_true, Bool.false_eq_true, if_false]
    exact dispatch_state_good p h

/-! ## The line's times -/

/-- The bounds on the line's times that `xpos_end` needs. -/
structure Time (p : Core) : Prop where
  ly : p.ly.toNat ≤ 154
  m2 : (next_m2_time p).toNat < p.now.toNat + 9223372036854775808

theorem Time.of_kept {p q : Core} (h : Time p) (k : q.kept = p.kept) (t : q.now = p.now) : Time q := by
  have hv := congrArg Kept.view k
  have h1 : q.ds = p.ds := congrArg LcdView.ds hv
  have h2 : q.ly = p.ly := congrArg LcdView.ly hv
  have h3 : q.ly_time = p.ly_time := congrArg LcdView.ly_time hv
  have h4 : q.cgb = p.cgb := congrArg LcdView.cgb hv
  have n : next_m2_time q = next_m2_time p := by
    simp only [next_m2_time, Lycnt.line_time, shl_ds, we_master_check_ly0, h1, h2, h3, h4]
  exact ⟨h2 ▸ h.ly, by rw [n, t]; exact h.m2⟩

theorem sloop_kept : ∀ (k : Nat) (p : Core), (CatchUp.sloop k p).kept = p.kept
  | 0, _ => rfl
  | k + 1, p => by
    rw [CatchUp.sloop]
    split
    · exact (sloop_kept k _).trans (dispatch_state_kept p)
    · rfl

theorem dispatch_kept' (p : Core) (h : Bnd p) : (Render.dispatch p).kept = p.kept := by
  unfold Render.dispatch
  dsimp only
  cases hr : p.r717_pixels
  · simp only [Bool.not_false, if_true]
    split
    · rename_i t
      obtain ⟨k, _, e⟩ := fastOk h hr (Fast.tile_state p).1 (by rw [← t])
      rw [e]
      exact sloop_kept k p
    · exact dispatch_state_kept p
  · simp only [Bool.not_true, Bool.false_eq_true, if_false]
    exact dispatch_state_kept p

/-! ## The run loop -/

theorem runOk : ∀ (n : Nat) (p : Core), Bnd p → Time p → RunOk n p
  | 0, _, _, _ => trivial
  | n + 1, p, h, t => by
    intro c
    have g := dispatch_good p h
    exact ⟨h.ok ⟨c, t.ly, t.m2⟩, runOk n _ g.1 (t.of_kept (dispatch_kept' p h) g.2)⟩

theorem run_loop_good : ∀ (n : Nat) (p : Core), Bnd p → Good p (run_loop n p)
  | 0, _, h => ⟨h, rfl⟩
  | n + 1, p, h => by
    rw [run_loop]
    split
    · have a := dispatch_good p h
      have b := run_loop_good n _ a.1
      exact ⟨b.1, b.2.trans a.2⟩
    · exact ⟨h, rfl⟩

/-- A write to fields the invariant does not read. -/
theorem Bnd.congr {p q : Core} (h : Bnd p) (a : q.sprite_num = p.sprite_num) (b : q.sp_x = p.sp_x)
    (c : q.next_sprite = p.next_sprite) (d : q.xpos = p.xpos) (e : q.endx = p.endx)
    (f : q.current_sprite = p.current_sprite) (g : q.state = p.state) : Bnd q := by
  refine ⟨a ▸ h.num, b ▸ h.sz, d ▸ h.x, c ▸ h.ns, ?_⟩
  have s : Shape q p.state = Shape p p.state := by
    have fe : ∀ n, F n q = F n p := fun n => propext
      ⟨fun k => k.of a.symm b.symm c.symm, fun k => k.of a b c⟩
    cases p.state <;> simp only [Shape, Tl, Ld, Mid, Pre, Sent, fe, d, e, f]
  rw [g, s]
  exact h.shape

theorem update_bnd (p : Core) (cc : UInt64) (h : Bnd p) : Bnd (Render.update p cc) := by
  have k : ∀ (c : Prop) [Decidable c] (a b : Core), Bnd a → Bnd b →
      Bnd (if c then Render.run a else b) := by
    intro c _ a b ha hb
    split
    · exact (run_loop_good 100000 a ha).1
    · exact hb
  unfold Render.update
  exact k _ _ _ (h.congr rfl rfl rfl rfl rfl rfl rfl) (h.congr rfl rfl rfl rfl rfl rfl rfl)

theorem copy_loop_kp : ∀ (left : Nat) (pos : UInt32) (p : Core),
    kp (Sprites.copy_scanned_loop left pos p) = kp p ∧
      (Sprites.copy_scanned_loop left pos p).xpos = p.xpos
  | 0, _, _ => ⟨rfl, rfl⟩
  | left + 1, pos, p => by
    rw [Sprites.copy_scanned_loop]
    split
    · dsimp only
      refine ⟨(copy_loop_kp left _ _).1.trans ?_, (copy_loop_kp left _ _).2.trans ?_⟩
      · split <;> rfl
      · split <;> rfl
    · exact ⟨(copy_loop_kp left _ _).1, (copy_loop_kp left _ _).2⟩

theorem change_kp (p : Core) (cc : UInt64) :
    kp (Sprites.change p cc) = kp p ∧ (Sprites.change p cc).xpos = p.xpos := by
  have r : kp (Sprites.reader_update p cc) = kp p ∧ (Sprites.reader_update p cc).xpos = p.xpos := by
    unfold Sprites.reader_update
    split
    · exact ⟨rfl, rfl⟩
    · dsimp only
      have u : ∀ (c : Prop) [Decidable c],
          kp (if c then { p with oam_last_change := 0xFF } else p) = kp p ∧
          (if c then { p with oam_last_change := 0xFF } else p).xpos = p.xpos := by
        intro c _
        split <;> exact ⟨rfl, rfl⟩
      split
      · unfold Sprites.copy_scanned
        exact ⟨(copy_loop_kp _ _ _).1.trans (u _).1, (copy_loop_kp _ _ _).2.trans (u _).2⟩
      · exact ⟨rfl, rfl⟩
  have w : ∀ (q : Core) (v : UInt8), kp { q with oam_last_change := v } = kp q ∧
      ({ q with oam_last_change := v } : Core).xpos = q.xpos := fun _ _ => ⟨rfl, rfl⟩
  unfold Sprites.change
  dsimp only
  generalize Sprites.reader_update p cc = q at r ⊢
  exact ⟨(w _ _).1.trans r.1, (w _ _).2.trans r.2⟩

theorem change_bnd (p : Core) (cc : UInt64) (h : Bnd p) : Bnd (Sprites.change p cc) := by
  have k := change_kp p cc
  simp only [kp, Prod.mk.injEq] at k
  obtain ⟨⟨a, b, c, d, e, f, _⟩, x⟩ := k
  exact h.congr a b c x e d f

theorem set_lcdc_bnd (p : Core) (lcdc : UInt8) (cc : UInt64) (h : Bnd p) :
    Bnd (Render.set_lcdc p lcdc cc) := by
  let rising : Core := mr (mc lcdc
    (Sprites.enable_display (Lycnt.reset { p with now := cc, last_m0_time := 0 } 0 cc) cc))
  let other : Core :=
    if (p.lcdc ^^^ lcdc) &&& 0x20 != 0 then
      if lcdc &&& 0x20 == 0 then
        if p.win_draw_state == WIN_DRAW_STARTED || p.xpos.toUInt32 == XPOS_END then
          { p with win_draw_state := p.win_draw_state &&& ~~~WIN_DRAW_STARTED }
        else p
      else if p.win_draw_state == WIN_DRAW_START then
        { p with win_draw_state := p.win_draw_state ||| WIN_DRAW_STARTED, win_ypos := p.win_ypos + 1 }
      else p
    else p
  let q : Core := if (p.lcdc ^^^ lcdc) &&& lcdc &&& 0x80 != 0 then rising else other
  let last : Core → Core := fun q =>
    if (q.lcdc ^^^ lcdc) &&& 0x04 != 0 then
      let s := if q.lcdc &&& lcdc &&& 0x80 != 0 then Sprites.change q cc else q
      { s with large_sprites_src := lcdc &&& 0x04 != 0 }
    else q
  have m : Render.set_lcdc p lcdc cc = { last q with lcdc := lcdc } := rfl
  have hr : Bnd rising := by
    have g : ∀ b : Core, b.sprite_num = p.sprite_num → b.sp_x = p.sp_x →
        b.next_sprite = p.next_sprite → b.xpos = p.xpos → Bnd (mr (mc lcdc b)) :=
      fun b a1 a2 a3 a4 => ⟨a1 ▸ h.num, a2 ▸ h.sz, a4 ▸ h.x, a3 ▸ h.ns, trivial⟩
    refine g _ ?_ ?_ ?_ ?_ <;> unfold Sprites.enable_display Lycnt.reset <;> rfl
  have ho : Bnd other := by
    dsimp only [other]
    repeat' split
    all_goals exact h.congr rfl rfl rfl rfl rfl rfl rfl
  have hq : Bnd q := by
    dsimp only [q]
    split
    · exact hr
    · exact ho
  have hl : ∀ q : Core, Bnd q → Bnd (last q) := by
    intro q hq
    dsimp only [last]
    split
    · have c : Bnd (if (q.lcdc &&& lcdc &&& 0x80 != 0) = true then Sprites.change q cc else q) := by
        split
        · exact change_bnd q cc hq
        · exact hq
      exact c.congr rfl rfl rfl rfl rfl rfl rfl
    · exact hq
  rw [m]
  exact (hl q hq).congr rfl rfl rfl rfl rfl rfl rfl

/-! ## The links without the loop's hypothesis -/

theorem dispatch_link_bnd (p : Core) (h : Bnd p) (t : Time p) (c : 0 ≤ p.cycles.toInt) :
    absCore (Render.dispatch p) = RatboyModel.Spec.PpuRenderRun.dispatch (absCore p) :=
  dispatch_link p (h.ok ⟨c, t.ly, t.m2⟩)

theorem run_link_bnd (p : Core) (h : Bnd p) (t : Time p) :
    absCore (Render.run p) = RatboyModel.Spec.PpuRenderRun.run (absCore p) :=
  run_link p (runOk _ p h t)

/-- `update`, `cc` not behind the unit's clock, both it and the budget far from the `i64` range.
`ly ≤ 154` and the next mode 2 within `2^63` of the advanced clock are the caller's. -/
theorem update_link_bnd (p : Core) (cc : UInt64) (h : Bnd p) (ly : p.ly.toNat ≤ 154)
    (c1 : p.now.toNat ≤ cc.toNat) (c2 : cc.toNat - p.now.toNat < 4611686018427387904)
    (c3 : -4611686018427387904 ≤ p.cycles.toInt) (c4 : p.cycles.toInt < 4611686018427387904)
    (m2 : (next_m2_time p).toNat < (p.now + shl_ds p
        (if p.ds then (cc - p.now).toInt64 >>> 1 else (cc - p.now).toInt64).toUInt64).toNat
        + 9223372036854775808) :
    absCore (Render.update p cc) = RatboyModel.Spec.PpuRenderRun.update (absCore p) cc.toNat := by
  have d : ((cc - p.now).toInt64).toInt = ((cc.toNat - p.now.toNat : Nat) : Int) := by
    have s : (cc - p.now).toNat = cc.toNat - p.now.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr c1)
    rw [Ratboy.Ppu.LinkRender.u64_i64, s]
    unfold RatboyModel.Spec.PpuRender.signed64
    dsimp only
    have b : Nat.blt (cc.toNat - p.now.toNat) 9223372036854775808 = true := by
      rw [Nat.blt_eq]; om
    rw [b]
    rfl
  have r : 0 ≤ (if p.ds then (cc - p.now).toInt64 >>> 1 else (cc - p.now).toInt64).toInt ∧
      (if p.ds then (cc - p.now).toInt64 >>> 1 else (cc - p.now).toInt64).toInt
        < 4611686018427387904 := by
    split
    · rw [half_link, d]
      have e : intFloorDiv ((cc.toNat - p.now.toNat : Nat) : Int) 2
          = (((cc.toNat - p.now.toNat) / 2 : Nat) : Int) := rfl
      rw [e]
      om
    · rw [d]; om
  refine update_link p cc (by omega) (by omega) (fun q e => ?_)
  subst e
  dsimp only
  refine runOk _ _ (h.congr rfl rfl rfl rfl rfl rfl rfl) ⟨ly, ?_⟩
  exact m2

end Ratboy.Ppu.RunBounds
