/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.RenderTheorems
import RatboyModel.Ppu.Frame
/-! # `catch_up n` is `n` dots

`Ppu::catch_up(n)` (lib.rt) is the quick engine's bulk path: it moves the clock by `n - 1` dots at
once and runs one `dot`. It must leave the machine-visible state (`Ppu.toCore`) as `n` calls of
`dot` would. The proof is in three files.

- `CatchUpA.lean`: the reduction to the timing core; **LCD off** (`catch_up_off`); the states that
  cost a fixed number of cycles commute with a larger budget (`A x y d p`: `d` more cycles).
- `CatchUpB.lean`: the two states that loop on the budget (`m3_start_f1`, `tile_f5`) resume where
  they stopped (`Step`, `dstate_step`); every state keeps `now` (`dstate_now`).
- `CatchUp.lean`: a run of the per-state machine splits (`runs_split`); **LCD on, no event inside
  the `n` dots** (`cc + step * n < ev_next`), renderer running (`catch_up_idle`). Assumed there:
  the fast paths agree with the per-state machine (`FastRun`, `FastOk`), and the per-state run of
  the whole budget stops within `run`'s fuel (`Runs`).

Not covered: an event due inside the dots or on the last one (`Lcd.update`), including `ev_ly`. -/

namespace Ratboy.Ppu.CatchUp

open Ratboy.Ppu Ratboy.Ppu.Ppu

/-! ## Reduction to the timing core -/

/-- `n` calls of `Ppu::dot`. -/
def dots : Nat → Ppu → Video → Ppu × Video
  | 0, p, v => (p, v)
  | n + 1, p, v => let r := Ppu.dot p v; dots n r.1 r.2

/-- `n` dots of the timing core. -/
def cdots : Nat → Core → Core
  | 0, c => c
  | n + 1, c => cdots n (dot_core c Video.new).1

theorem dots_toCore (n : Nat) (p : Ppu) (v : Video) : (dots n p v).1.toCore = cdots n p.toCore := by
  induction n generalizing p v with
  | zero => rfl
  | succ n ih =>
    simp only [dots, cdots]
    rw [ih, dot_toCore, dot_core_fst _ v Video.new]

/-- The clock step of a dot. -/
def stepN (c : Core) : Nat := if c.ds then 2 else 1

/-- How far the renderer clock `now` may run ahead of the dot clock `cc` (`Lcd.speed_change` leaves it
up to 8 ahead). -/
def RLAG : Nat := 8

/-- `x == x` on `UInt8` without the `Ord` instances (which bring `Classical.choice`). -/
theorem u8_beq_refl (x : UInt8) : (x == x) = true := decide_eq_true rfl

theorem stepN_le (c : Core) : stepN c ≤ 2 := by unfold stepN; split <;> omega
theorem stepN_pos (c : Core) : 0 < stepN c := by unfold stepN; split <;> omega

theorem step_eq (c : Core) : (if c.ds then (2 : UInt64) else 1) = (stepN c).toUInt64 := by
  unfold stepN; cases c.ds <;> rfl

/-- The core `catch_up` hands to its one `dot`. -/
def skipped (c : Core) (n : Nat) : Core :=
  let skip : UInt64 := (if c.ds then 2 else 1) * (n.toUInt64 - 1)
  let c' := { c with cc := c.cc + skip }
  if c'.lcdc &&& 0x80 == 0 then { c' with off_cycles := c'.off_cycles + skip } else c'

theorem catch_up_core (p : Ppu) (n : Nat) (v : Video) (hn : 0 < n) (hn' : n < 2 ^ 64) :
    (catch_up p n.toUInt64 v).1.toCore = (dot_core (skipped p.toCore n) Video.new).1 := by
  have h0 : (n.toUInt64 == 0) = false := by
    cases h : n.toUInt64 == 0
    · rfl
    · have h2 := congrArg UInt64.toNat (beq_iff_eq.mp h)
      simp [Nat.mod_eq_of_lt hn'] at h2
      omega
  simp only [catch_up, h0, Bool.false_eq_true, if_false]
  rw [dot_toCore, dot_core_fst _ v Video.new]
  rfl

theorem skip_eq (c : Core) (k : Nat) :
    (if c.ds then (2 : UInt64) else 1) * ((k + 1).toUInt64 - 1) = (k * stepN c).toUInt64 := by
  unfold stepN
  cases c.ds <;> apply UInt64.toNat_inj.mp <;>
    simp only [Bool.false_eq_true, if_false, if_true, UInt64.toNat_mul, UInt64.toNat_sub,
      Nat.toUInt64_eq, UInt64.toNat_ofNat']
  · have one : (1 : UInt64).toNat = 1 := rfl
    rw [one]; omega
  · have one : (1 : UInt64).toNat = 1 := rfl
    have two : (2 : UInt64).toNat = 2 := rfl
    rw [one, two]; omega

/-! ## LCD off -/

/-- The core after `k ≥ 1` dots with the LCD off, inside the frame. -/
def offAfter (c : Core) (k : Nat) : Core :=
  { c with hblank_edge := false, vblank_edge := false,
           cc := c.cc + (k * stepN c).toUInt64, off_cycles := c.off_cycles + (k * stepN c).toUInt64 }

def frameN (c : Core) : Nat := if c.ds then 2 * 70224 else 70224

theorem stepN_cases (c : Core) : stepN c = 1 ∨ stepN c = 2 := by
  unfold stepN; split <;> simp

theorem frameN_eq (c : Core) : frameN c = 70224 * stepN c := by
  unfold frameN stepN; split <;> rfl

theorem dot_core_off (c : Core) (hl : c.lcdc &&& 0x80 = 0)
    (hf : c.off_cycles.toNat + stepN c < frameN c) : (dot_core c Video.new).1 = offAfter c 1 := by
  have hlt : ¬ (c.off_cycles + (stepN c).toUInt64 ≥
      (if c.ds then FRAME_CYCLES * 2 else FRAME_CYCLES)) := by
    simp only [ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_add, Nat.toUInt64_eq,
      UInt64.toNat_ofNat']
    unfold stepN frameN at hf
    unfold stepN
    cases hd : c.ds <;> simp [hd, FRAME_CYCLES] at hf ⊢ <;> omega
  simp only [dot_core, hl, u8_beq_refl (0 : UInt8), if_true, step_eq, hlt, if_false, offAfter, Nat.one_mul]

theorem offAfter_offAfter (c : Core) (j k : Nat) :
    offAfter (offAfter c j) k = offAfter c (j + k) := by
  simp only [offAfter, stepN, Nat.add_mul, Nat.toUInt64_eq]
  simp [UInt64.add_assoc]

theorem off_toNat (c : Core) (m : Nat) (h : c.off_cycles.toNat + m < 2 ^ 64) :
    (c.off_cycles + m.toUInt64).toNat = c.off_cycles.toNat + m := by
  simp only [UInt64.toNat_add, Nat.toUInt64_eq, UInt64.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (by omega : m < 2 ^ 64), Nat.mod_eq_of_lt h]

theorem cdots_off (k : Nat) : ∀ c : Core, c.lcdc &&& 0x80 = 0 →
    c.off_cycles.toNat + (k + 1) * stepN c < frameN c → cdots (k + 1) c = offAfter c (k + 1) := by
  induction k with
  | zero =>
    intro c hl hf
    simp only [cdots]
    exact dot_core_off c hl (by omega)
  | succ k ih =>
    intro c hl hf
    rw [frameN_eq] at hf
    rcases stepN_cases c with hs | hs <;> rw [hs] at hf
    all_goals
      have h1 := dot_core_off c hl (by rw [frameN_eq, hs]; omega)
      show cdots (k + 1) (dot_core c Video.new).1 = _
      rw [h1]
      have hoff : (offAfter c 1).off_cycles.toNat = c.off_cycles.toNat + stepN c :=
        by simp only [offAfter, Nat.one_mul]; rw [off_toNat c _ (by rw [hs]; omega)]
      have hst : stepN (offAfter c 1) = stepN c := rfl
      rw [ih (offAfter c 1) hl (by rw [hoff, frameN_eq, hst, hs]; omega)]
      rw [offAfter_offAfter, Nat.add_comm 1]

/-- With the LCD off, `catch_up n` is `n` dots, while the dots stay inside the frame counted by
`off_cycles`. -/
theorem catch_up_off (p : Ppu) (n : Nat) (v : Video) (hn : 0 < n)
    (hl : p.lcdc &&& 0x80 = 0) (hf : p.off_cycles.toNat + n * stepN p.toCore < frameN p.toCore) :
    (catch_up p n.toUInt64 v).1.toCore = (dots n p v).1.toCore := by
  have hn' : n < 2 ^ 64 := by
    rw [frameN_eq] at hf; have := stepN_pos p.toCore
    have : n ≤ n * stepN p.toCore := Nat.le_mul_of_pos_right n this
    have := stepN_le p.toCore
    omega
  rw [catch_up_core p n v hn hn', dots_toCore]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [cdots_off k p.toCore hl hf]
  have hsk : skipped p.toCore (k + 1) =
      { p.toCore with cc := p.cc + (k * stepN p.toCore).toUInt64,
                      off_cycles := p.off_cycles + (k * stepN p.toCore).toUInt64 } := by
    simp only [skipped, skip_eq, hl, u8_beq_refl (0 : UInt8), if_true]
  rw [frameN_eq] at hf
  rcases stepN_cases p.toCore with hs | hs <;> rw [hs] at hf
  all_goals
    have hoffk : (skipped p.toCore (k + 1)).off_cycles.toNat
        = p.off_cycles.toNat + k * stepN p.toCore := by
      rw [hsk]; exact off_toNat p.toCore _ (by rw [hs]; omega)
    rw [dot_core_off _ (by rw [hsk]; exact hl)
      (by
        have e : stepN (skipped p.toCore (k + 1)) = stepN p.toCore := by rw [hsk]; rfl
        rw [hoffk, frameN_eq, e, hs]; omega)]
    rw [hsk]
    simp only [offAfter, stepN, Nat.add_mul, Nat.toUInt64_eq]
    simp [UInt64.add_assoc]

/-! ## The state machine without the fast paths -/

open Ratboy.Ppu.Render Ratboy.Ppu.Sprites

/-- `run_loop` of the per-state machine (`dispatch_state`: no fast paths). -/
def sloop : Nat → Core → Core
  | 0, p => p
  | fuel + 1, p => if p.cycles ≥ 0 then sloop fuel (dispatch_state p) else p

/-! ## Adding budget -/

/-- Overwrite the fields an update's caller changes. -/
def W (x : UInt64) (y : UInt8) (n : UInt64) (k : Int64) (p : Core) : Core :=
  { p with cc := x, fb_line := y, now := n, cycles := k }

/-- `d` more cycles of budget (and `cc`, `fb_line` overwritten: the states never read them). -/
def A (x : UInt64) (y : UInt8) (d : Nat) (p : Core) : Core :=
  W x y (p.now + shl_ds p d.toUInt64) (p.cycles + d.toUInt64.toInt64) p

/-- A helper that neither reads nor writes `cc`, `fb_line`, `now`, `cycles`. -/
def Comm (f : Core → Core) : Prop :=
  ∀ x y n k p, p.r717_pixels = false → f (W x y n k p) = W x y n k (f p)

theorem Comm.keeps {f : Core → Core} (h : Comm f) (p : Core) (hr : p.r717_pixels = false) :
    (f p).now = p.now ∧ (f p).cycles = p.cycles := by
  have h' : f p = W p.cc p.fb_line p.now p.cycles (f p) := h p.cc p.fb_line p.now p.cycles p hr
  have a := congrArg Core.now h'
  have b := congrArg Core.cycles h'
  exact ⟨a, b⟩

theorem Comm.A {f : Core → Core} (h : Comm f) (x y d) (p : Core) (hr : p.r717_pixels = false)
    (hds : (f p).ds = p.ds) : f (A x y d p) = A x y d (f p) := by
  have hk := h.keeps p hr
  unfold CatchUp.A
  rw [h _ _ _ _ p hr, hk.1, hk.2]
  unfold shl_ds
  rw [hds]

/-! ### Helpers commute -/

theorem check_win_W (x y n k) (p : Core) :
    check_win (W x y n k p) = (W x y n k (check_win p).1, (check_win p).2) := by
  unfold check_win win_start_req win_en
  simp only [W]
  repeat' split
  all_goals first | rfl | simp_all

theorem skip_sprites_W (m : Nat) : Comm (skip_sprites_at_x m) := by
  intro x y n k p hr
  induction m generalizing p with
  | zero => rfl
  | succ m ih =>
    simp only [skip_sprites_at_x]
    show (if p.sp_x.get! p.next_sprite.toNat == p.xpos then _ else _) = _
    split
    · exact ih { p with next_sprite := p.next_sprite + 1 } hr
    · rfl

theorem shift_loop_W (xp : Int32) (m : Nat) (i : Int32) : Comm (shift_loop xp m i) := by
  intro x y n k p hr
  induction m generalizing p i with
  | zero => rfl
  | succ m ih =>
    simp only [shift_loop]
    show (if i ≥ 0 && (p.sp_x.get! i.toInt.toNat).toNat.toInt32 > xp - 8 then _ else _) = _
    split
    · exact ih (i - 1) { p with sp_word := _ } hr
    · rfl

/-- The window start check `plot_pixel` does. -/
def pp_win (p : Core) : Core :=
  let xpos := p.xpos.toNat.toInt32
  let wy_hit := p.we_master || (p.wy2 == p.ly && win_en p)
  if p.wx.toNat.toInt32 == xpos && wy_hit && xpos < 167 then
    if p.win_draw_state == 0 && win_en p then
      { p with win_draw_state := WIN_DRAW_START ||| WIN_DRAW_STARTED, win_ypos := p.win_ypos + 1 }
    else if !p.cgb && (p.win_draw_state == 0 || xpos == 166) then
      { p with win_draw_state := p.win_draw_state ||| WIN_DRAW_START }
    else p
  else p

theorem pp_win_W : Comm pp_win := by
  intro x y n k p _
  unfold pp_win win_en
  simp only [W]
  repeat' split
  all_goals rfl

theorem pp_win_r717 (p : Core) : (pp_win p).r717_pixels = p.r717_pixels := by
  unfold pp_win
  simp only []
  repeat' split
  all_goals rfl

theorem pp_win_eq (p : Core) : ∃ a b, pp_win p = { p with win_draw_state := a, win_ypos := b } := by
  unfold pp_win
  simp only []
  repeat' split
  all_goals exact ⟨_, _, rfl⟩

theorem shift_loop_eq (xp : Int32) (m : Nat) (i : Int32) (p : Core) :
    ∃ w, shift_loop xp m i p = { p with sp_word := w } := by
  induction m generalizing p i with
  | zero => exact ⟨p.sp_word, rfl⟩
  | succ m ih =>
    simp only [shift_loop]
    split
    · obtain ⟨w, hw⟩ := ih (i - 1) { p with sp_word := p.sp_word.set! i.toInt.toNat (p.sp_word[i.toInt.toNat]! >>> 2) }
      exact ⟨w, hw⟩
    · exact ⟨p.sp_word, rfl⟩

theorem plot_pixel_eq (p : Core) (hr : p.r717_pixels = false) : plot_pixel p =
    { shift_sprites (pp_win p) (p.next_sprite.toNat.toInt32 - 1) p.xpos.toNat.toInt32 with
      xpos := p.xpos + 1, tileword := p.tileword >>> 2 } := by
  obtain ⟨a, b, h⟩ := pp_win_eq p
  rw [h]
  unfold pp_win at h
  simp only [] at h
  unfold plot_pixel
  simp only []
  rw [h]
  simp only [hr, Bool.not_false, if_true]
  unfold shift_sprites
  obtain ⟨w, hw⟩ := shift_loop_eq p.xpos.toNat.toInt32 ((p.next_sprite.toNat.toInt32 - 1).toInt.toNat + 1)
    (p.next_sprite.toNat.toInt32 - 1) { p with r717_pixels := false, win_draw_state := a, win_ypos := b }
  rw [hw]

theorem shift_sprites_W (first xp : Int32) : Comm (fun p => shift_sprites p first xp) :=
  fun x y n k p hr => shift_loop_W _ _ _ x y n k p hr

theorem plot_pixel_W : Comm plot_pixel := by
  intro x y n k p hr
  have hr' : (W x y n k p).r717_pixels = false := hr
  rw [plot_pixel_eq _ hr', plot_pixel_eq _ hr, pp_win_W x y n k p hr]
  have e := shift_sprites_W (p.next_sprite.toNat.toInt32 - 1) p.xpos.toNat.toInt32 x y n k (pp_win p)
    ((pp_win_r717 p).trans hr)
  simp only at e
  show ({ shift_sprites (W x y n k (pp_win p)) (p.next_sprite.toNat.toInt32 - 1) p.xpos.toNat.toInt32 with
    xpos := p.xpos + 1, tileword := p.tileword >>> 2 } : Core) = _
  rw [e]
  rfl

theorem plot_ifns_W : Comm plot_pixel_if_no_sprite := by
  intro x y n k p hr
  unfold plot_pixel_if_no_sprite
  show (if p.sp_x.get! p.next_sprite.toNat == p.xpos then _ else _) = _
  split
  · show (if !(obj_en p || p.cgb) then _ else _) = _
    split
    · rw [skip_sprites_W 11 x y n k p hr]
      refine plot_pixel_W x y n k _ ?_
      exact (congrArg LcdView.r717_pixels (congrArg Kept.view (skip_sprites_at_x_kept 11 p))).trans hr
    · rfl
  · exact plot_pixel_W x y n k p hr

theorem r717_of_kept {p q : Core} (h : q.kept = p.kept) (hr : p.r717_pixels = false) :
    q.r717_pixels = false :=
  (congrArg LcdView.r717_pixels (congrArg Kept.view h)).trans hr

theorem ds_of_kept {p q : Core} (h : q.kept = p.kept) : q.ds = p.ds :=
  congrArg LcdView.ds (congrArg Kept.view h)

/-! ### Line end -/

/-- What `xpos_end` needs to be split-invariant after `d` more cycles. -/
def XOk (d : Nat) (p : Core) : Prop :=
  d = 0 ∨ (p.now.toNat + 2 * d < 2 ^ 62 ∧ (next_m2_time p).toNat < 2 ^ 62 ∧
    (p.ds = true → p.now.toNat % 2 = (next_m2_time p).toNat % 2) ∧ d < 2 ^ 32)

theorem XOk_keep {d : Nat} {p q : Core} (h : XOk d p) (hn : q.now = p.now) (hk : q.kept = p.kept) :
    XOk d q := by
  have hv := congrArg Kept.view hk
  have h1 : q.ds = p.ds := congrArg LcdView.ds hv
  have h2 : q.ly = p.ly := congrArg LcdView.ly hv
  have h3 : q.ly_time = p.ly_time := congrArg LcdView.ly_time hv
  have h4 : q.cgb = p.cgb := congrArg LcdView.cgb hv
  have h5 : next_m2_time q = next_m2_time p := by
    simp only [next_m2_time, Lycnt.line_time, shl_ds, we_master_check_ly0, h1, h2, h3, h4]
  unfold XOk
  rw [hn, h5, h1]
  exact h

theorem next_call_A (x y d) (p : Core) (c : Int64) (s : PState) :
    next_call (A x y d p) c s = A x y d (next_call p c s) := by
  simp only [next_call, A, W, shl_ds]
  congr 1
  rw [Int64.sub_eq_add_neg, Int64.sub_eq_add_neg, Int64.add_assoc, Int64.add_assoc,
    Int64.add_comm d.toUInt64.toInt64]

/-- The budget `xpos_end` sets. -/
def endBudget (ds : Bool) (now m : UInt64) : Int64 :=
  if now ≥ m then
    UInt64.toInt64 (if ds then (now - m) >>> 1 else now - m)
  else Int64.neg (UInt64.toInt64 (if ds then (m - now) >>> 1 else m - now))

theorem toInt_small (a : UInt64) (h : a.toNat < 2 ^ 62) : a.toInt64.toInt = a.toNat := by
  show a.toBitVec.toInt = _
  rw [BitVec.toInt_eq_toNat_of_lt]
  · rfl
  · show 2 * a.toNat < 2 ^ 64; omega

theorem toInt_neg_small (a : Int64) (h : -(2 ^ 62) < a.toInt) (h' : a.toInt < 2 ^ 62) :
    (Int64.neg a).toInt = -a.toInt := by
  show (-a).toInt = _
  rw [Int64.toInt_neg, Int.bmod_eq_of_le] <;> omega

theorem toInt_add_small (a b : Int64) (h : -(2 ^ 63) ≤ a.toInt + b.toInt)
    (h' : a.toInt + b.toInt < 2 ^ 63) : (a + b).toInt = a.toInt + b.toInt := by
  rw [Int64.toInt_add, Int.bmod_eq_of_le] <;> omega

theorem toInt_nat (d : Nat) (h : d < 2 ^ 62) : (d.toUInt64.toInt64).toInt = d := by
  have e : d.toUInt64.toNat = d := by
    simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  rw [toInt_small _ (by omega), e]

theorem endBudget_toInt (ds : Bool) (now m : UInt64) (h : now.toNat < 2 ^ 62) (hm : m.toNat < 2 ^ 62)
    (hp : ds = true → now.toNat % 2 = m.toNat % 2) :
    (endBudget ds now m).toInt = ((now.toNat : Int) - m.toNat) / (if ds then 2 else 1) := by
  unfold endBudget
  have half : ∀ a : UInt64, (a >>> 1).toNat = a.toNat / 2 := by
    intro a
    rw [UInt64.toNat_shiftRight]
    show a.toNat >>> (1 % 64) = _
    rw [Nat.shiftRight_eq_div_pow]
  split
  · rename_i hge
    have hge' : m.toNat ≤ now.toNat := UInt64.le_iff_toNat_le.mp hge
    have hs : (now - m).toNat = now.toNat - m.toNat := UInt64.toNat_sub_of_le _ _ hge
    cases ds
    · simp only [Bool.false_eq_true, if_false]
      rw [toInt_small _ (by omega), hs]; omega
    · simp only [if_true]
      rw [toInt_small _ (by rw [half]; omega), half, hs]; omega
  · rename_i hlt
    have hlt' : now.toNat < m.toNat := by
      have := mt UInt64.le_iff_toNat_le.mpr hlt; omega
    have hs : (m - now).toNat = m.toNat - now.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
    cases ds
    · simp only [Bool.false_eq_true, if_false]
      have t := toInt_small (m - now) (by omega)
      rw [toInt_neg_small _ (by omega) (by omega), t, hs]; omega
    · have hp' := hp rfl
      simp only [if_true]
      have t := toInt_small ((m - now) >>> 1) (by rw [half]; omega)
      rw [half, hs] at t
      rw [toInt_neg_small _ (by omega) (by omega), t]; omega

theorem shl_toNat (ds : Bool) (now : UInt64) (d : Nat) (h : now.toNat + 2 * d < 2 ^ 62) :
    (now + if ds then d.toUInt64 + d.toUInt64 else d.toUInt64).toNat
      = now.toNat + (if ds then 2 else 1) * d := by
  have e : d.toUInt64.toNat = d := by
    simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  cases ds <;> simp only [Bool.false_eq_true, if_false, if_true, UInt64.toNat_add, e] <;> omega

theorem xpos_end_eq (p : Core) : xpos_end p =
    next_call { p with last_m0_time := p.now - shl_ds p p.cycles.toUInt64,
                       cycles := endBudget p.ds p.now (next_m2_time p) } 0
      (if p.ly.toUInt64 == VRES - 1 then PState.M2Ly0 else PState.M2LyNon0F0) := rfl

theorem sub_shl (ds : Bool) (n c e : UInt64) :
    (n + if ds then e + e else e) - (if ds then c + e + (c + e) else c + e)
      = n - (if ds then c + c else c) := by
  have hn := n.toNat_lt
  have hc := c.toNat_lt
  have he := e.toNat_lt
  cases ds <;> simp only [Bool.false_eq_true, if_false, if_true] <;> apply UInt64.toNat_inj.mp <;>
    simp only [UInt64.toNat_sub, UInt64.toNat_add] <;> omega

theorem cyc_add (c : Int64) (e : UInt64) : (c + e.toInt64).toUInt64 = c.toUInt64 + e := rfl

theorem budget_shift (ds : Bool) (now m : UInt64) (d : Nat) (h1 : now.toNat + 2 * d < 2 ^ 62)
    (h2 : m.toNat < 2 ^ 62) (h3 : ds = true → now.toNat % 2 = m.toNat % 2) (h4 : d < 2 ^ 32) :
    endBudget ds (now + if ds then d.toUInt64 + d.toUInt64 else d.toUInt64) m
      = endBudget ds now m + d.toUInt64.toInt64 := by
  have hn := shl_toNat ds now d h1
  apply Int64.toInt.inj
  have b1 := endBudget_toInt ds now m (by omega) h2 h3
  have b2 := endBudget_toInt ds (now + if ds then d.toUInt64 + d.toUInt64 else d.toUInt64) m
    (by rw [hn]; split <;> omega) h2
    (by intro hd; rw [hn]; have := h3 hd; simp only [hd, if_true]; omega)
  have td := toInt_nat d (by omega)
  rw [toInt_add_small _ _ (by rw [b1, td]; split <;> omega) (by rw [b1, td]; split <;> omega),
    b1, b2, td, hn]
  cases ds <;> simp only [Bool.false_eq_true, if_false, if_true] <;> omega

theorem budget_zero (ds : Bool) (now m : UInt64) :
    endBudget ds (now + if ds then (0 : Nat).toUInt64 + (0 : Nat).toUInt64 else (0 : Nat).toUInt64) m
      = endBudget ds now m + (0 : Nat).toUInt64.toInt64 := by
  have e : (if ds then (0 : Nat).toUInt64 + (0 : Nat).toUInt64 else (0 : Nat).toUInt64) = 0 := by
    cases ds <;> rfl
  have z : endBudget ds now m + (0 : Nat).toUInt64.toInt64 = endBudget ds now m := Int64.add_zero _
  rw [e, z, UInt64.add_zero]

theorem xpos_end_A (x y d) (p : Core) (h : XOk d p) :
    xpos_end (A x y d p) = A x y d (xpos_end p) := by
  have hn : (A x y d p).now = p.now + (if p.ds then d.toUInt64 + d.toUInt64 else d.toUInt64) := rfl
  have hl : (A x y d p).now - shl_ds (A x y d p) (A x y d p).cycles.toUInt64
      = p.now - shl_ds p p.cycles.toUInt64 := by
    have h1 : (A x y d p).cycles.toUInt64 = p.cycles.toUInt64 + d.toUInt64 := cyc_add _ _
    have h2 : ∀ v : UInt64, shl_ds (A x y d p) v = if p.ds then v + v else v := fun _ => rfl
    have h3 : ∀ v : UInt64, shl_ds p v = if p.ds then v + v else v := fun _ => rfl
    rw [hn, h1, h2, h3]
    exact sub_shl _ _ _ _
  have hb : endBudget p.ds (A x y d p).now (next_m2_time p)
      = endBudget p.ds p.now (next_m2_time p) + d.toUInt64.toInt64 := by
    rw [hn]
    rcases h with h | ⟨h1, h2, h3, h4⟩
    · subst h; exact budget_zero _ _ _
    · exact budget_shift _ _ _ _ h1 h2 h3 h4
  have key : ∀ (v : UInt64) (k : Int64),
      ({ A x y d p with last_m0_time := v, cycles := k + d.toUInt64.toInt64 } : Core)
        = A x y d { p with last_m0_time := v, cycles := k } := fun _ _ => rfl
  rw [xpos_end_eq (A x y d p), xpos_end_eq p,
    show next_m2_time (A x y d p) = next_m2_time p from rfl, hl,
    show (A x y d p).ds = p.ds from rfl, show (A x y d p).ly = p.ly from rfl, hb]
  exact (congrArg (fun q => next_call q 0 (if p.ly.toUInt64 == VRES - 1 then PState.M2Ly0 else PState.M2LyNon0F0))
    (key (p.now - shl_ds p p.cycles.toUInt64) (endBudget p.ds p.now (next_m2_time p)))).trans
    (next_call_A x y d _ 0 _)

theorem ifns_A (x y d) (p : Core) (hr : p.r717_pixels = false) :
    plot_pixel_if_no_sprite (A x y d p) = A x y d (plot_pixel_if_no_sprite p) :=
  plot_ifns_W.A x y d p hr (ds_of_kept (plot_pixel_if_no_sprite_kept p))

theorem XOk_ifns {d} {p : Core} (hr : p.r717_pixels = false) (h : XOk d p) :
    XOk d (plot_pixel_if_no_sprite p) :=
  XOk_keep h (plot_ifns_W.keeps p hr).1 (plot_pixel_if_no_sprite_kept p)

theorem tile_inc_A (x y d) (p : Core) (nx) (hr : p.r717_pixels = false) (h : XOk d p) :
    tile_inc (A x y d p) nx = A x y d (tile_inc p nx) := by
  unfold tile_inc
  simp only [ifns_A x y d p hr]
  show (if (plot_pixel_if_no_sprite p).xpos.toUInt32 == XPOS_END then _ else _) = _
  split
  · exact xpos_end_A x y d _ (XOk_ifns hr h)
  · exact next_call_A ..

theorem end_of_tile_A (x y d) (p : Core) (h : XOk d p) :
    end_of_tile (A x y d p) = A x y d (end_of_tile p) := by
  unfold end_of_tile
  show (if p.xpos.toUInt32 < XPOS_END then _ else _) = _
  split
  · exact next_call_A ..
  · exact xpos_end_A x y d _ h

/-! ### The states that cost a fixed number of cycles

Each state is some field updates (which commute with `A` by evaluation) followed by one of the
few shared endings. -/

/-- `if xpos == endx then end_of_tile else next_call 1 s`. -/
def endq (s : PState) (p : Core) : Core := if p.xpos == p.endx then end_of_tile p else next_call p 1 s

theorem endq_A (x y d) (p : Core) (s) (h : XOk d p) : endq s (A x y d p) = A x y d (endq s p) := by
  have e : endq s (A x y d p)
      = if p.xpos == p.endx then end_of_tile (A x y d p) else next_call (A x y d p) 1 s := rfl
  rw [e, end_of_tile_A x y d p h, next_call_A x y d p 1 s]
  unfold endq
  split <;> rfl

theorem load_inc_eq (p : Core) (nx) : load_inc p nx = endq nx (plot_pixel_if_no_sprite p) := rfl

theorem load_inc_A (x y d) (p : Core) (nx) (hr : p.r717_pixels = false) (h : XOk d p) :
    load_inc (A x y d p) nx = A x y d (load_inc p nx) := by
  rw [load_inc_eq, load_inc_eq, ifns_A x y d p hr]
  exact endq_A x y d _ nx (XOk_ifns hr h)

theorem win_inc_eq (p : Core) (nx) :
    win_inc p nx = if !win_en p && p.cgb then load_inc p nx else next_call p 1 nx := rfl

theorem win_inc_A (x y d) (p : Core) (nx) (hr : p.r717_pixels = false) (h : XOk d p) :
    win_inc (A x y d p) nx = A x y d (win_inc p nx) := by
  rw [win_inc_eq, win_inc_eq, load_inc_A x y d p nx hr h, next_call_A x y d p 1 nx,
    show win_en (A x y d p) = win_en p from rfl, show (A x y d p).cgb = p.cgb from rfl]
  split <;> rfl

/-- `check_win` commutes, and so does a state that starts with it. -/
theorem check_win_A (x y d) (p : Core) :
    check_win (A x y d p) = (A x y d (check_win p).1, (check_win p).2) := by
  have h : ∀ x y n k, _ := fun x y n k => check_win_W x y n k p
  have hk := h p.cc p.fb_line p.now p.cycles
  have hn : (check_win p).1.now = p.now := congrArg (fun r => r.1.now) hk
  have hc : (check_win p).1.cycles = p.cycles := congrArg (fun r => r.1.cycles) hk
  have hds : ∀ v, shl_ds (check_win p).1 v = shl_ds p v := by
    intro v; unfold shl_ds; rw [ds_of_kept (check_win_kept p)]
  unfold A
  rw [h, hn, hc, hds]

theorem XOk_cw {d} {p : Core} (h : XOk d p) : XOk d (check_win p).1 :=
  XOk_keep h (congrArg (fun r => r.1.now) (check_win_W p.cc p.fb_line p.now p.cycles p))
    (check_win_kept p)

theorem r_cw {p : Core} (hr : p.r717_pixels = false) : (check_win p).1.r717_pixels = false :=
  r717_of_kept (check_win_kept p) hr

/-- A state that starts with `check_win`, then does `g`. -/
def cwq (g : Core → Core) (p : Core) : Core :=
  if (check_win p).2 then (check_win p).1 else g (check_win p).1

theorem cwq_A (x y d) (g : Core → Core) (p : Core)
    (hg : g (A x y d (check_win p).1) = A x y d (g (check_win p).1)) :
    cwq g (A x y d p) = A x y d (cwq g p) := by
  unfold cwq
  rw [check_win_A]
  show (if (check_win p).2 then A x y d (check_win p).1 else g (A x y d (check_win p).1)) = _
  rw [hg]
  split <;> rfl

/-- `tile_f0`'s updates after `check_win`. -/
def f0_pre (p : Core) : Core :=
  let endx := if XPOS_END ≤ p.xpos.toUInt32 + 8 then XPOS_END else p.xpos.toUInt32 + 8
  let p := { p with tileword := p.ntileword, attrib := p.nattrib, endx := endx.toUInt8 }
  if p.win_draw_state &&& WIN_DRAW_STARTED != 0 then
    let col := ((p.xpos.toNat + p.wscx.toNat) / 8) % 32
    fetch_map p (win_map_row p + col)
  else
    let lag : Nat := if p.cgb then 1 else 0
    let col := ((p.scx.toNat + p.xpos.toNat + 1 - lag) / 8) &&& 0x1F
    fetch_map p (bg_map_row p + col)

def f0_tail (p : Core) : Core := tile_inc (f0_pre p) PState.Tile1

theorem pre_keep_ite {c : Prop} [Decidable c] {α} (f : Core → α) {a b : Core} {v : α}
    (ha : f a = v) (hb : f b = v) : f (if c then a else b) = v := by split <;> assumption

theorem f0_pre_keep (p : Core) : (f0_pre p).now = p.now ∧ (f0_pre p).kept = p.kept := by
  unfold f0_pre
  simp only []
  split <;> exact ⟨rfl, rfl⟩

theorem f0_pre_A (x y d) (p : Core) : f0_pre (A x y d p) = A x y d (f0_pre p) := by
  unfold f0_pre A W
  simp only []
  split <;> rfl

theorem tile_f0_eq (p : Core) (hr : p.r717_pixels = false) : tile_f0 p = cwq f0_tail p := by
  have h := r_cw hr
  unfold tile_f0 cwq f0_tail f0_pre
  simp only [h, Bool.false_eq_true, if_false]

theorem tile_f0_A (x y d) (p : Core) (hr : p.r717_pixels = false) (h : XOk d p) :
    tile_f0 (A x y d p) = A x y d (tile_f0 p) := by
  rw [tile_f0_eq _ (show (A x y d p).r717_pixels = false from hr), tile_f0_eq p hr]
  refine cwq_A x y d _ p ?_
  have k := f0_pre_keep (check_win p).1
  unfold f0_tail
  rw [f0_pre_A]
  exact tile_inc_A x y d _ _ (r717_of_kept k.2 (r_cw hr)) (XOk_keep (XOk_cw h) k.1 k.2)

theorem tile_simple_A (x y d) (p : Core) (nx) (hr : p.r717_pixels = false) (h : XOk d p) :
    tile_simple (A x y d p) nx = A x y d (tile_simple p nx) :=
  cwq_A x y d (fun q => tile_inc q nx) p (tile_inc_A x y d _ nx (r_cw hr) (XOk_cw h))

def f2_pre (q : Core) : Core := { q with reg0 := tile_byte q false }

theorem tile_f2_A (x y d) (p : Core) (hr : p.r717_pixels = false) (h : XOk d p) :
    tile_f2 (A x y d p) = A x y d (tile_f2 p) := by
  refine cwq_A x y d (fun q => tile_inc (f2_pre q) PState.Tile3) p ?_
  have e : ∀ q, f2_pre (A x y d q) = A x y d (f2_pre q) := fun _ => rfl
  show tile_inc (f2_pre (A x y d _)) _ = _
  rw [e]
  exact tile_inc_A x y d _ _ (show (f2_pre (check_win p).1).r717_pixels = false from r_cw hr)
    (XOk_keep (XOk_cw h) rfl rfl)

def f4_pre (q : Core) : Core := { q with ntileword := tile_word q.reg0 (tile_byte q true) q.nattrib }

def f4_tail (p : Core) : Core :=
  if p.xpos.toUInt32 == XPOS_END then xpos_end p else next_call p 1 PState.Tile5

theorem f4_tail_A (x y d) (p : Core) (h : XOk d p) : f4_tail (A x y d p) = A x y d (f4_tail p) := by
  have e : f4_tail (A x y d p) = if p.xpos.toUInt32 == XPOS_END then xpos_end (A x y d p)
      else next_call (A x y d p) 1 PState.Tile5 := rfl
  rw [e, xpos_end_A x y d p h, next_call_A x y d p 1 PState.Tile5]
  unfold f4_tail
  split <;> rfl

theorem tile_f4_A (x y d) (p : Core) (hr : p.r717_pixels = false) (h : XOk d p) :
    tile_f4 (A x y d p) = A x y d (tile_f4 p) := by
  refine cwq_A x y d (fun q => f4_tail (plot_pixel_if_no_sprite (f4_pre q))) p ?_
  have e : ∀ q, f4_pre (A x y d q) = A x y d (f4_pre q) := fun _ => rfl
  have r : (f4_pre (check_win p).1).r717_pixels = false := r_cw hr
  show f4_tail (plot_pixel_if_no_sprite (f4_pre (A x y d _))) = _
  rw [e, ifns_A x y d _ r]
  exact f4_tail_A x y d _ (XOk_ifns r (XOk_keep (XOk_cw h) rfl rfl))

def l0_pre (q : Core) : Core := { q with reg1 := oam_at q ((q.sp_oampos.get! (cur q)).toNat + 2) }

theorem load_f0_A (x y d) (p : Core) : load_f0 (A x y d p) = A x y d (load_f0 p) := by
  have e : l0_pre (A x y d p) = A x y d (l0_pre p) := rfl
  show next_call (l0_pre (A x y d p)) 1 PState.Load1 = A x y d (next_call (l0_pre p) 1 PState.Load1)
  rw [e]
  exact next_call_A x y d _ 1 _

def l1_pre (q : Core) : Core :=
  { q with sp_attrib := q.sp_attrib.set! (cur q) (oam_at q ((q.sp_oampos.get! (cur q)).toNat + 3)) }

theorem load_f1_A (x y d) (p : Core) (hr : p.r717_pixels = false) (h : XOk d p) :
    load_f1 (A x y d p) = A x y d (load_f1 p) := by
  refine cwq_A x y d (fun q => load_inc (l1_pre q) PState.Load2) p ?_
  have e : ∀ q, l1_pre (A x y d q) = A x y d (l1_pre q) := fun _ => rfl
  show load_inc (l1_pre (A x y d _)) _ = _
  rw [e]
  exact load_inc_A x y d _ _ (show (l1_pre (check_win p).1).r717_pixels = false from r_cw hr)
    (XOk_keep (XOk_cw h) rfl rfl)

def lb_pre (high : Bool) (q : Core) : Core :=
  if high then { q with reg1 := vram_at q (sprite_row_addr q + 1) }
  else { q with reg0 := vram_at q (sprite_row_addr q) }

def lb_next (high : Bool) : PState := if high then .Load5 else .Load3

theorem load_byte_eq (p : Core) (high) :
    load_byte p high = cwq (fun q => load_inc (lb_pre high q) (lb_next high)) p := by
  unfold load_byte cwq lb_pre lb_next
  cases high <;> simp only [Bool.false_eq_true, if_false, if_true]

theorem load_byte_A (x y d) (p : Core) (high) (hr : p.r717_pixels = false) (h : XOk d p) :
    load_byte (A x y d p) high = A x y d (load_byte p high) := by
  rw [load_byte_eq, load_byte_eq]
  refine cwq_A x y d _ p ?_
  have e : ∀ q, lb_pre high (A x y d q) = A x y d (lb_pre high q) := by
    intro q; cases high <;> rfl
  have k : ∀ q, (lb_pre high q).now = q.now ∧ (lb_pre high q).kept = q.kept := by
    intro q; cases high <;> exact ⟨rfl, rfl⟩
  show load_inc (lb_pre high (A x y d _)) _ = _
  rw [e]
  exact load_inc_A x y d _ _ (r717_of_kept (k _).2 (r_cw hr)) (XOk_keep (XOk_cw h) (k _).1 (k _).2)

theorem load_f3_A (x y d) (p : Core) (hr : p.r717_pixels = false) (h : XOk d p) :
    load_f3 (A x y d p) = A x y d (load_f3 p) :=
  cwq_A x y d (fun q => load_inc q PState.Load4) p (load_inc_A x y d _ _ (r_cw hr) (XOk_cw h))

/-- The list updates of `load_f5`. -/
def f5u (p : Core) : Core :=
  let c := cur p
  let same := c == p.next_sprite.toNat
  let entry := if same then c else p.next_sprite.toNat - 1
  let p :=
    if same then { p with next_sprite := p.next_sprite + 1 }
    else
      { p with sp_x := p.sp_x.set! entry (p.sp_x.get! c),
               sp_oampos := p.sp_oampos.set! entry (p.sp_oampos.get! c),
               sp_line := p.sp_line.set! entry (p.sp_line.get! c),
               sp_attrib := p.sp_attrib.set! entry (p.sp_attrib.get! c) }
  let a := p.sp_attrib.get! entry
  let p := { p with sp_word := p.sp_word.set! entry (tile_word p.reg0 p.reg1 a) }
  { p with sp_x := p.sp_x.set! entry p.xpos }

def f5_tail (p : Core) : Core := endq PState.Tile5 (f5u p)

theorem f5u_keep (p : Core) : (f5u p).now = p.now ∧ (f5u p).kept = p.kept := by
  unfold f5u
  simp only []
  split <;> exact ⟨rfl, rfl⟩

theorem f5u_A (x y d) (p : Core) : f5u (A x y d p) = A x y d (f5u p) := by
  unfold f5u A W cur
  simp only []
  split <;> rfl

theorem load_f5_A (x y d) (p : Core) (hr : p.r717_pixels = false) (h : XOk d p) :
    load_f5 (A x y d p) = A x y d (load_f5 p) := by
  refine cwq_A x y d (fun q => f5_tail (plot_pixel_if_no_sprite q)) p ?_
  have r := r_cw hr
  have k := f5u_keep (plot_pixel_if_no_sprite (check_win p).1)
  show endq _ (f5u (plot_pixel_if_no_sprite (A x y d _))) = _
  rw [ifns_A x y d _ r, f5u_A]
  exact endq_A x y d _ _ (XOk_keep (XOk_ifns r (XOk_cw h)) k.1 k.2)

def w0_swap (p : Core) : Core :=
  if p.xpos == p.endx then
    let endx := if XPOS_END ≤ p.xpos.toUInt32 + 8 then XPOS_END else p.xpos.toUInt32 + 8
    { p with tileword := p.ntileword, attrib := p.nattrib, endx := endx.toUInt8 }
  else p

def w0_fetch (p : Core) : Core :=
  let p := { p with wscx := 8 - p.xpos }
  if p.win_draw_state &&& WIN_DRAW_STARTED != 0 then fetch_map p (win_map_row p)
  else fetch_map p (bg_map_row p)

def w0_end (p : Core) : Core :=
  if wx0_extra p p.xpos.toNat.toInt32 p.win_draw_state != 0 then next_call p 2 PState.Win1
  else win_inc p PState.Win1

theorem w0_keep (p : Core) : (w0_fetch (w0_swap p)).now = p.now ∧ (w0_fetch (w0_swap p)).kept = p.kept := by
  unfold w0_fetch w0_swap
  simp only []
  repeat' split
  all_goals exact ⟨rfl, rfl⟩

theorem w0_swap_A (x y d) (p : Core) : w0_swap (A x y d p) = A x y d (w0_swap p) := by
  unfold w0_swap A W
  simp only []
  split <;> rfl

theorem w0_fetch_A (x y d) (p : Core) : w0_fetch (A x y d p) = A x y d (w0_fetch p) := by
  unfold w0_fetch A W
  simp only []
  split <;> rfl

theorem w0_end_A (x y d) (p : Core) (hr : p.r717_pixels = false) (h : XOk d p) :
    w0_end (A x y d p) = A x y d (w0_end p) := by
  have e : w0_end (A x y d p) = if wx0_extra p p.xpos.toNat.toInt32 p.win_draw_state != 0
      then next_call (A x y d p) 2 PState.Win1 else win_inc (A x y d p) PState.Win1 := rfl
  rw [e, next_call_A x y d p 2 PState.Win1, win_inc_A x y d p _ hr h]
  unfold w0_end
  split <;> rfl

theorem win_f0_A (x y d) (p : Core) (hr : p.r717_pixels = false) (h : XOk d p) :
    win_f0 (A x y d p) = A x y d (win_f0 p) := by
  have k := w0_keep p
  show w0_end (w0_fetch (w0_swap (A x y d p))) = A x y d (w0_end (w0_fetch (w0_swap p)))
  rw [w0_swap_A, w0_fetch_A]
  exact w0_end_A x y d _ (r717_of_kept k.2 hr) (XOk_keep h k.1 k.2)

theorem win_f2_A (x y d) (p : Core) (hr : p.r717_pixels = false) (h : XOk d p) :
    win_f2 (A x y d p) = A x y d (win_f2 p) := by
  have e : f2_pre (A x y d p) = A x y d (f2_pre p) := rfl
  show win_inc (f2_pre (A x y d p)) PState.Win3 = A x y d (win_inc (f2_pre p) PState.Win3)
  rw [e]
  exact win_inc_A x y d _ _ (show (f2_pre p).r717_pixels = false from hr) (XOk_keep h rfl rfl)

theorem win_f4_A (x y d) (p : Core) (hr : p.r717_pixels = false) (h : XOk d p) :
    win_f4 (A x y d p) = A x y d (win_f4 p) := by
  have e : f4_pre (A x y d p) = A x y d (f4_pre p) := rfl
  show win_inc (f4_pre (A x y d p)) PState.Win5 = A x y d (win_inc (f4_pre p) PState.Win5)
  rw [e]
  exact win_inc_A x y d _ _ (show (f4_pre p).r717_pixels = false from hr) (XOk_keep h rfl rfl)

def m2_pre (p : Core) : Core := { p with we_master := win_en p && p.wy == 0, win_ypos := 0xFF }

theorem m2_ly0_A (x y d) (p : Core) : m2_ly0 (A x y d p) = A x y d (m2_ly0 p) := by
  have e : m2_pre (A x y d p) = A x y d (m2_pre p) := rfl
  show next_call (m2_pre (A x y d p)) (m3_start_line_cycle p - we_master_check_ly0 p) PState.M3StartF0
    = A x y d (next_call (m2_pre p) (m3_start_line_cycle p - we_master_check_ly0 p) PState.M3StartF0)
  rw [e]
  exact next_call_A x y d _ _ _

def m2a_pre (p : Core) : Core := if win_en p && p.ly == p.wy then { p with we_master := true } else p
def m2b_pre (p : Core) : Core :=
  if win_en p && p.ly.toUInt32 + 1 == p.wy.toUInt32 then { p with we_master := true } else p

theorem m2_f0_A (x y d) (p : Core) : m2_lynon0_f0 (A x y d p) = A x y d (m2_lynon0_f0 p) := by
  have e : m2a_pre (A x y d p) = A x y d (m2a_pre p) := by
    unfold m2a_pre win_en A W; simp only []; split <;> rfl
  show next_call (m2a_pre (A x y d p)) (WE_MASTER_AFTER - WE_MASTER_PRIOR) PState.M2LyNon0F1
    = A x y d (next_call (m2a_pre p) (WE_MASTER_AFTER - WE_MASTER_PRIOR) PState.M2LyNon0F1)
  rw [e]
  exact next_call_A x y d _ _ _

theorem m2_f1_eq (p : Core) : m2_lynon0_f1 p
    = next_call (m2b_pre p) (456 - WE_MASTER_AFTER + m3_start_line_cycle (m2b_pre p)) PState.M3StartF0 := rfl

theorem m2_f1_A (x y d) (p : Core) : m2_lynon0_f1 (A x y d p) = A x y d (m2_lynon0_f1 p) := by
  have e : m2b_pre (A x y d p) = A x y d (m2b_pre p) := by
    unfold m2b_pre win_en A W; simp only []; split <;> rfl
  have w : ∀ q, m3_start_line_cycle (A x y d q) = m3_start_line_cycle q := fun _ => rfl
  rw [m2_f1_eq, m2_f1_eq, e, w]
  exact next_call_A x y d _ _ _

theorem m3_f0_A (x y d) (p : Core) : m3_start_f0 (A x y d p) = A x y d (m3_start_f0 p) := by
  unfold m3_start_f0 win_en A W
  simp only []
  split <;> rfl

end Ratboy.Ppu.CatchUp
