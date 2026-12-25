/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.Palette
import RatboyModel.Ppu.LinkCore
import RatboyModel.Spec.PpuPalette
/-! The formal link of `crates/ppu/src/palette.rt` (see LinkCore.lean): `set_dmg`, `ram_color`,
`refresh_palettes`, `dmg_palette_change`, `cgb_color_change`, `cgb_sp_color`, `power_on_palettes`,
`copy_cgb_palettes_to_dmg` of the model are the
specifications of `specs/PpuPalette.antt`. No size hypotheses: an index out of range reads 0 and
writes nothing on both sides. -/

namespace Ratboy.Ppu.LinkPalette

open Ratboy.Ppu Ratboy.Ppu.PortLink Ratboy.Ppu.LinkCore
open RatboyModel.Spec

/-! ## The specifications' equations (their argument `match`es removed) -/

theorem at_eq (l : List Nat) (i : Nat) :
    PpuPalette.at l i = PpuPalette.byte (RatboyModel.Prelude.listGetElem? l i) := rfl

theorem ram_color_eq (ram : List Nat) (i : Nat) :
    PpuPalette.ram_color ram i =
      Nat.land (Nat.lor (PpuPalette.at ram (2 * i))
        (PpuPalette.at ram (2 * i + 1) * 256 % 65536)) 32767 := rfl

theorem refresh_palettes_eq (p : PpuState.PpuCore) :
    PpuPalette.refresh_palettes p =
      match p.cgb && !p.cgb_dmg with
      | true => PpuPalette.refresh_cgb_upto 32 p
      | false =>
        PpuPalette.set_dmg (PpuPalette.set_dmg (PpuPalette.set_dmg p 0 (PpuPalette.at p.bg_pal 0))
          1 (PpuPalette.at p.obj_pal 0)) 2 (PpuPalette.at p.obj_pal 1) := rfl

/-! ## Arrays as lists -/

theorem listGetElem?_eq : ∀ (l : List Nat) (i : Nat), RatboyModel.Prelude.listGetElem? l i = l[i]?
  | [], i => by cases i <;> rfl
  | _ :: _, 0 => rfl
  | a :: l, i + 1 => by rw [List.getElem?_cons_succ]; exact listGetElem?_eq l i

theorem at_map {α : Type} [Inhabited α] (f : α → Nat) (hf : f default = 0) (a : Array α) (i : Nat) :
    PpuPalette.at (a.toList.map f) i = f a[i]! := by
  rw [at_eq]
  rw [listGetElem?_eq, List.getElem?_map, Array.getElem?_toList, getElem!_def]
  cases a[i]?
  · exact hf.symm
  · rfl

theorem at_u16 (a : Array UInt16) (i : Nat) :
    PpuPalette.at (a.toList.map UInt16.toNat) i = a[i]!.toNat :=
  at_map UInt16.toNat rfl a i

theorem at_bytes (b : ByteArray) (i : Nat) : PpuPalette.at (PortLink.bytes b) i = (b.get! i).toNat :=
  at_map UInt8.toNat rfl b.data i

theorem map_set! {α : Type} (f : α → Nat) (a : Array α) (i : Nat) (v : α) :
    (a.set! i v).toList.map f = (a.toList.map f).set i (f v) := by
  rw [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, List.map_set]

theorem bytes_set! (b : ByteArray) (i : Nat) (v : UInt8) :
    PortLink.bytes (b.set! i v) = (PortLink.bytes b).set i v.toNat :=
  map_set! UInt8.toNat b.data i v

/-! ## `ram_color` -/

theorem ram_color_link (ram : ByteArray) (i : Nat) :
    (Palette.ram_color ram i).toNat = PpuPalette.ram_color (PortLink.bytes ram) i := by
  rw [ram_color_eq]
  unfold Palette.ram_color
  rw [at_bytes, at_bytes, UInt16.toNat_and, UInt16.toNat_or, UInt16.toNat_shiftLeft,
    UInt8.toNat_toUInt16, UInt8.toNat_toUInt16, Nat.shiftLeft_eq]
  rfl

/-! ## `set_dmg` -/

/-- One entry of the model's `set_dmg`. -/
def dmg_step (p : Core) (which data : UInt8) (i : Nat) : Core :=
  let shade := ((data >>> (2 * i).toUInt8) &&& 3).toNat
  match which with
  | 0 => { p with bg_palette := p.bg_palette.set! i (p.dmg_colors[shade]!) }
  | 1 => { p with sp_palette := p.sp_palette.set! i (p.dmg_colors[4 + shade]!) }
  | _ => { p with sp_palette := p.sp_palette.set! (4 + i) (p.dmg_colors[8 + shade]!) }

theorem go_succ (which data : UInt8) (n i : Nat) (p : Core) (h : i < 4) :
    Palette.set_dmg.go which data (n + 1) i p =
      Palette.set_dmg.go which data n (i + 1) (dmg_step p which data i) := by
  rw [Palette.set_dmg.go]
  exact if_pos h

theorem set_dmg_eq (p : Core) (which data : UInt8) :
    Palette.set_dmg p which data =
      dmg_step (dmg_step (dmg_step (dmg_step p which data 0) which data 1) which data 2)
        which data 3 := by
  unfold Palette.set_dmg
  rw [go_succ _ _ 3 0 _ (by omega), go_succ _ _ 2 _ _ (by omega), go_succ _ _ 1 _ _ (by omega),
    go_succ _ _ 0 _ _ (by omega), Palette.set_dmg.go]

theorem shade_link (data : UInt8) (i : Nat) (hi : i < 4) :
    ((data >>> (2 * i).toUInt8) &&& 3).toNat =
      Nat.land (data.toNat / 2 ^ (2 * i)) 3 := by
  have e : (2 * i).toUInt8.toNat % 8 = 2 * i := by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with h | h | h | h <;> subst h <;> rfl
  rw [UInt8.toNat_and, UInt8.toNat_shiftRight, e, Nat.shiftRight_eq_div_pow]
  rfl

theorem dmg_step_link (p : Core) (which data : UInt8) (i : Nat) (hi : i < 4) :
    absCore (dmg_step p which data i) =
      PpuPalette.set_dmg_entry (absCore p) which.toNat data.toNat i := by
  have hc : (absCore p).dmg_colors = p.dmg_colors.toList.map UInt16.toNat := rfl
  have hb : (absCore p).bg_palette = p.bg_palette.toList.map UInt16.toNat := rfl
  have hs : (absCore p).sp_palette = p.sp_palette.toList.map UInt16.toNat := rfl
  unfold PpuPalette.set_dmg_entry
  dsimp only
  rw [hc, hb, hs, ← shade_link data i hi]
  unfold dmg_step
  dsimp only
  generalize ((data >>> (2 * i).toUInt8) &&& 3).toNat = shade
  rw [at_u16, at_u16, at_u16, ← map_set!, ← map_set!, ← map_set!]
  split
  · rfl
  · rfl
  · rename_i h0 h1
    have n0 : Nat.beq which.toNat 0 = false := by
      cases h : Nat.beq which.toNat 0
      · rfl
      · exact absurd (UInt8.toNat_inj.mp (show which.toNat = (0 : UInt8).toNat from
          Nat.eq_of_beq_eq_true h)) h0
    have n1 : Nat.beq which.toNat 1 = false := by
      cases h : Nat.beq which.toNat 1
      · rfl
      · exact absurd (UInt8.toNat_inj.mp (show which.toNat = (1 : UInt8).toNat from
          Nat.eq_of_beq_eq_true h)) h1
    rw [n0, n1]
    rfl

theorem set_dmg_link (p : Core) (which data : UInt8) :
    absCore (Palette.set_dmg p which data) =
      PpuPalette.set_dmg (absCore p) which.toNat data.toNat := by
  have h : ∀ q : PpuState.PpuCore, PpuPalette.set_dmg q which.toNat data.toNat =
      PpuPalette.set_dmg_entry (PpuPalette.set_dmg_entry (PpuPalette.set_dmg_entry
        (PpuPalette.set_dmg_entry q which.toNat data.toNat 0) which.toNat data.toNat 1)
        which.toNat data.toNat 2) which.toNat data.toNat 3 := fun q => rfl
  rw [set_dmg_eq, h, dmg_step_link _ _ _ 3 (by omega), dmg_step_link _ _ _ 2 (by omega),
    dmg_step_link _ _ _ 1 (by omega), dmg_step_link _ _ _ 0 (by omega)]

/-! ## `refresh_palettes` -/

/-- One colour of both CGB palettes. -/
def cgb_step (p : Core) (i : Nat) : Core :=
  let p := { p with bg_palette := p.bg_palette.set! i (Palette.ram_color p.bg_pal i) }
  { p with sp_palette := p.sp_palette.set! i (Palette.ram_color p.obj_pal i) }

theorem refresh_cgb_succ (p : Core) (n i : Nat) (h : i < 32) :
    Palette.refresh_cgb (n + 1) i p = Palette.refresh_cgb n (i + 1) (cgb_step p i) := by
  rw [Palette.refresh_cgb]
  exact if_pos h

theorem refresh_cgb_last : ∀ (n i : Nat) (p : Core), i + n + 1 ≤ 32 →
    Palette.refresh_cgb (n + 1) i p = cgb_step (Palette.refresh_cgb n i p) (i + n)
  | 0, i, p, h => by
    rw [refresh_cgb_succ p 0 i (by omega)]
    simp only [Palette.refresh_cgb, Nat.add_zero]
  | n + 1, i, p, h => by
    rw [refresh_cgb_succ p (n + 1) i (by omega), refresh_cgb_last n (i + 1) (cgb_step p i) (by omega),
      refresh_cgb_succ p n i (by omega), Nat.add_right_comm i 1 n, Nat.add_assoc i n 1]

theorem cgb_step_link (p : Core) (i : Nat) :
    absCore (cgb_step p i) =
      { absCore p with
        bg_palette := (absCore p).bg_palette.set i (PpuPalette.ram_color (absCore p).bg_pal i),
        sp_palette := (absCore p).sp_palette.set i (PpuPalette.ram_color (absCore p).obj_pal i) } := by
  have h1 : (absCore p).bg_pal = PortLink.bytes p.bg_pal := rfl
  have h2 : (absCore p).obj_pal = PortLink.bytes p.obj_pal := rfl
  have hb : (absCore p).bg_palette = p.bg_palette.toList.map UInt16.toNat := rfl
  have hs : (absCore p).sp_palette = p.sp_palette.toList.map UInt16.toNat := rfl
  rw [h1, h2, hb, hs, ← ram_color_link, ← ram_color_link, ← map_set!, ← map_set!]
  rfl

theorem refresh_cgb_link (p : Core) : ∀ n, n ≤ 32 →
    absCore (Palette.refresh_cgb n 0 p) = PpuPalette.refresh_cgb_upto n (absCore p)
  | 0, _ => by simp only [Palette.refresh_cgb, PpuPalette.refresh_cgb_upto]
  | n + 1, h => by
    rw [refresh_cgb_last n 0 p (by omega), Nat.zero_add, cgb_step_link,
      refresh_cgb_link p n (by omega)]
    simp only [PpuPalette.refresh_cgb_upto]

theorem refresh_palettes_link (p : Core) :
    absCore (Palette.refresh_palettes p) = PpuPalette.refresh_palettes (absCore p) := by
  have h1 : (absCore p).cgb = p.cgb := rfl
  have h2 : (absCore p).cgb_dmg = p.cgb_dmg := rfl
  have h3 : (absCore p).bg_pal = PortLink.bytes p.bg_pal := rfl
  have h4 : (absCore p).obj_pal = PortLink.bytes p.obj_pal := rfl
  rw [refresh_palettes_eq]
  unfold Palette.refresh_palettes
  rw [h1, h2, h3, h4, at_bytes, at_bytes, at_bytes]
  cases (p.cgb && !p.cgb_dmg)
  · simp only [Bool.false_eq_true, if_false, set_dmg_link]
    rfl
  · simp only [if_true]
    exact refresh_cgb_link p 32 (Nat.le_refl _)

/-! ## Palette writes -/

theorem dmg_palette_change_link (p : Core) (which data : UInt8) :
    absCore (Palette.dmg_palette_change p which data) =
      PpuPalette.dmg_palette_change (absCore p) which.toNat data.toNat := by
  unfold Palette.dmg_palette_change PpuPalette.dmg_palette_change
  dsimp only
  rw [set_dmg_link]
  congr 1
  have h1 : (absCore p).bg_pal = PortLink.bytes p.bg_pal := rfl
  have h2 : (absCore p).obj_pal = PortLink.bytes p.obj_pal := rfl
  rw [h1, h2, ← bytes_set!, ← bytes_set!, ← bytes_set!]
  split
  · rfl
  · rfl
  · rename_i h0 h1
    have n0 : Nat.beq which.toNat 0 = false := by
      cases h : Nat.beq which.toNat 0
      · rfl
      · exact absurd (UInt8.toNat_inj.mp (show which.toNat = (0 : UInt8).toNat from
          Nat.eq_of_beq_eq_true h)) h0
    have n1 : Nat.beq which.toNat 1 = false := by
      cases h : Nat.beq which.toNat 1
      · rfl
      · exact absurd (UInt8.toNat_inj.mp (show which.toNat = (1 : UInt8).toNat from
          Nat.eq_of_beq_eq_true h)) h1
    rw [n0, n1]
    rfl

theorem cgb_color_change_link (p : Core) (bg : Bool) (index : Nat) (data : UInt8) :
    absCore (Palette.cgb_color_change p bg index data) =
      PpuPalette.cgb_color_change (absCore p) bg index data.toNat := by
  have h1 : (absCore p).bg_pal = PortLink.bytes p.bg_pal := rfl
  have h2 : (absCore p).obj_pal = PortLink.bytes p.obj_pal := rfl
  have hb : (absCore p).bg_palette = p.bg_palette.toList.map UInt16.toNat := rfl
  have hs : (absCore p).sp_palette = p.sp_palette.toList.map UInt16.toNat := rfl
  have hi : Nat.land index 63 = index &&& 63 := rfl
  unfold Palette.cgb_color_change PpuPalette.cgb_color_change
  dsimp only
  rw [h1, h2, hb, hs, hi, ← bytes_set!, ← bytes_set!, ← ram_color_link, ← ram_color_link,
    ← map_set!, ← map_set!]
  cases bg <;> rfl

theorem cgb_sp_color_link (p : Core) (attrib : UInt8) (spdata : UInt32) :
    (Palette.cgb_sp_color p attrib spdata).toNat =
      PpuPalette.cgb_sp_color (absCore p) attrib.toNat spdata.toNat := by
  have h2 : (absCore p).cgb_dmg = p.cgb_dmg := rfl
  have hs : (absCore p).sp_palette = p.sp_palette.toList.map UInt16.toNat := rfl
  have h7 : (attrib &&& 7).toNat = Nat.land attrib.toNat 7 := by rw [UInt8.toNat_and]; rfl
  unfold Palette.cgb_sp_color PpuPalette.cgb_sp_color
  dsimp only
  rw [h2, hs, at_u16, ← h7, bit_ne]
  have h16 : (0x10 : UInt8).toNat = 16 := rfl
  rw [h16]
  cases p.cgb_dmg
  · rfl
  · cases Nat.beq (Nat.land attrib.toNat 16) 0 <;> rfl

/-! ## `power_on_palettes`, `copy_cgb_palettes_to_dmg` -/

/-- A counted loop, peeled at its last step (the specifications recurse that way). -/
theorem loop_last (go : Nat → Nat → Core → Core) (step : Core → Nat → Core) (N : Nat)
    (h0 : ∀ i p, go 0 i p = p)
    (hs : ∀ n i p, i < N → go (n + 1) i p = go n (i + 1) (step p i)) :
    ∀ (n i : Nat) (p : Core), i + n + 1 ≤ N → go (n + 1) i p = step (go n i p) (i + n)
  | 0, i, p, h => by
    rw [hs 0 i p (by omega), h0, h0, Nat.add_zero]
  | n + 1, i, p, h => by
    rw [hs (n + 1) i p (by omega), loop_last go step N h0 hs n (i + 1) (step p i) (by omega),
      hs n i p (by omega), Nat.add_right_comm i 1 n, Nat.add_assoc i n 1]

def bg_step (p : Core) (i : Nat) : Core :=
  { p with bg_pal := p.bg_pal.set! i (if i &&& 1 == 0 then 0xFF else 0x7F) }

def col_step (p : Core) (k : Nat) : Core :=
  { p with dmg_colors := p.dmg_colors.set! k (k &&& 3).toUInt16 }

theorem bg_last (n : Nat) (p : Core) (h : n + 1 ≤ 64) :
    Palette.power_on_bg (n + 1) 0 p = bg_step (Palette.power_on_bg n 0 p) n := by
  have := loop_last Palette.power_on_bg bg_step 64
    (fun i p => by rw [Palette.power_on_bg])
    (fun n i p hi => by rw [Palette.power_on_bg]; exact if_pos hi) n 0 p (by omega)
  rwa [Nat.zero_add] at this

theorem col_last (n : Nat) (p : Core) (h : n + 1 ≤ 12) :
    Palette.power_on_dmg (n + 1) 0 p = col_step (Palette.power_on_dmg n 0 p) n := by
  have := loop_last Palette.power_on_dmg col_step 12
    (fun i p => by rw [Palette.power_on_dmg])
    (fun n i p hi => by rw [Palette.power_on_dmg]; exact if_pos hi) n 0 p (by omega)
  rwa [Nat.zero_add] at this

theorem bg_link (p : Core) : ∀ n, n ≤ 64 →
    absCore (Palette.power_on_bg n 0 p) =
      { absCore p with bg_pal := PpuPalette.power_on_bg_upto n (absCore p).bg_pal }
  | 0, _ => by rw [Palette.power_on_bg]; rfl
  | n + 1, h => by
    have ih := bg_link p n (by omega)
    have hb : PortLink.bytes (Palette.power_on_bg n 0 p).bg_pal =
        PpuPalette.power_on_bg_upto n (absCore p).bg_pal :=
      congrArg PpuState.PpuCore.bg_pal ih
    have hv : (if n &&& 1 == 0 then (0xFF : UInt8) else 0x7F).toNat =
        (match Nat.beq (Nat.land n 1) 0 with | true => 255 | false => 127) := by
      have e : (n &&& 1 == 0) = Nat.beq (Nat.land n 1) 0 := by
        show (Nat.land n 1 == 0) = _
        cases Nat.land n 1 <;> rfl
      rw [e]
      cases Nat.beq (Nat.land n 1) 0 <;> rfl
    have e1 : absCore (bg_step (Palette.power_on_bg n 0 p) n) =
        { absCore (Palette.power_on_bg n 0 p) with
          bg_pal := PortLink.bytes ((Palette.power_on_bg n 0 p).bg_pal.set! n
            (if n &&& 1 == 0 then 0xFF else 0x7F)) } := rfl
    rw [bg_last n p h, e1, bytes_set!, hb, hv, ih]
    simp only [PpuPalette.power_on_bg_upto]
    rfl

theorem col_link (p : Core) : ∀ n, n ≤ 12 →
    absCore (Palette.power_on_dmg n 0 p) =
      { absCore p with dmg_colors := PpuPalette.power_on_dmg_upto n (absCore p).dmg_colors }
  | 0, _ => by rw [Palette.power_on_dmg]; rfl
  | n + 1, h => by
    have ih := col_link p n (by omega)
    have hb : (Palette.power_on_dmg n 0 p).dmg_colors.toList.map UInt16.toNat =
        PpuPalette.power_on_dmg_upto n (absCore p).dmg_colors :=
      congrArg PpuState.PpuCore.dmg_colors ih
    have hv : (n &&& 3).toUInt16.toNat = Nat.land n 3 := by
      have : n &&& 3 ≤ 3 := Nat.and_le_right
      show (n &&& 3) % 65536 = n &&& 3
      omega
    have e1 : absCore (col_step (Palette.power_on_dmg n 0 p) n) =
        { absCore (Palette.power_on_dmg n 0 p) with
          dmg_colors := ((Palette.power_on_dmg n 0 p).dmg_colors.set! n
            (n &&& 3).toUInt16).toList.map UInt16.toNat } := rfl
    rw [col_last n p h, e1, map_set!, hb, hv, ih]
    simp only [PpuPalette.power_on_dmg_upto]

theorem power_on_ram_eq (p : PpuState.PpuCore) :
    PpuPalette.power_on_ram p =
      { p with
        bg_pal := (match !p.cgb with
          | true => (PpuPalette.power_on_bg_upto 64 p.bg_pal).set 0 p.io_bgp
          | false => PpuPalette.power_on_bg_upto 64 p.bg_pal),
        obj_pal := (match !p.cgb with
          | true => (p.obj_pal.set 0 p.io_obp0).set 1 p.io_obp1
          | false => p.obj_pal),
        dmg_colors := PpuPalette.power_on_dmg_upto 12 p.dmg_colors } := rfl

theorem power_on_palettes_eq (p : PpuState.PpuCore) :
    PpuPalette.power_on_palettes p = PpuPalette.refresh_palettes (PpuPalette.power_on_ram p) := rfl

theorem power_on_palettes_link (p : Core) :
    absCore (Palette.power_on_palettes p) = PpuPalette.power_on_palettes (absCore p) := by
  rw [power_on_palettes_eq]
  unfold Palette.power_on_palettes
  dsimp only
  rw [refresh_palettes_link]
  congr 1
  have h := col_link (Palette.power_on_bg 64 0 p) 12 (Nat.le_refl _)
  rw [bg_link p 64 (Nat.le_refl _)] at h
  -- keep the two 64- and 12-step loops opaque
  rw [power_on_ram_eq]
  generalize PpuPalette.power_on_bg_upto 64 (absCore p).bg_pal = L at h ⊢
  have ed : ({ absCore p with bg_pal := L } : PpuState.PpuCore).dmg_colors = (absCore p).dmg_colors :=
    rfl
  rw [ed] at h
  generalize PpuPalette.power_on_dmg_upto 12 (absCore p).dmg_colors = D at h ⊢
  generalize Palette.power_on_dmg 12 0 (Palette.power_on_bg 64 0 p) = q at h ⊢
  have hc : q.cgb = p.cgb := congrArg PpuState.PpuCore.cgb h
  have hbgp : q.io_bgp.toNat = p.io_bgp.toNat := congrArg PpuState.PpuCore.io_bgp h
  have hob0 : q.io_obp0.toNat = p.io_obp0.toNat := congrArg PpuState.PpuCore.io_obp0 h
  have hob1 : q.io_obp1.toNat = p.io_obp1.toNat := congrArg PpuState.PpuCore.io_obp1 h
  have hbg : PortLink.bytes q.bg_pal = L :=
    congrArg PpuState.PpuCore.bg_pal h
  have hobj : PortLink.bytes q.obj_pal = PortLink.bytes p.obj_pal := congrArg PpuState.PpuCore.obj_pal h
  have e1 : (absCore p).cgb = p.cgb := rfl
  have e2 : (absCore p).obj_pal = PortLink.bytes p.obj_pal := rfl
  have e3 : (absCore p).io_bgp = p.io_bgp.toNat := rfl
  have e4 : (absCore p).io_obp0 = p.io_obp0.toNat := rfl
  have e5 : (absCore p).io_obp1 = p.io_obp1.toNat := rfl
  rw [e2, e3, e4, e5]
  cases hg : p.cgb
  · have m : (!(absCore p).cgb) = true := by rw [e1, hg]; rfl
    have e6 : absCore { q with
          bg_pal := q.bg_pal.set! 0 q.io_bgp,
          obj_pal := (q.obj_pal.set! 0 q.io_obp0).set! 1 q.io_obp1 } =
        { absCore q with
          bg_pal := PortLink.bytes (q.bg_pal.set! 0 q.io_bgp),
          obj_pal := PortLink.bytes ((q.obj_pal.set! 0 q.io_obp0).set! 1 q.io_obp1) } := rfl
    rw [if_pos (by rw [hc, hg]; rfl), m, e6, bytes_set!, bytes_set!, bytes_set!, hbg, hobj, hbgp,
      hob0, hob1, h]
    rfl
  · have m : (!(absCore p).cgb) = false := by rw [e1, hg]; rfl
    rw [if_neg (by rw [hc, hg]; decide), m, h]
    rfl

def word (ram : ByteArray) (i : Nat) : UInt16 :=
  (ram.get! (2 * i)).toUInt16 ||| ((ram.get! (2 * i + 1)).toUInt16 <<< 8)

theorem word_link (ram : ByteArray) (i : Nat) :
    (word ram i).toNat = PpuPalette.word_at (PortLink.bytes ram) i := by
  have e : PpuPalette.word_at (PortLink.bytes ram) i =
      Nat.lor (PpuPalette.at (PortLink.bytes ram) (2 * i))
        (PpuPalette.at (PortLink.bytes ram) (2 * i + 1) * 256 % 65536) := rfl
  rw [e, at_bytes, at_bytes]
  unfold word
  rw [UInt16.toNat_or, UInt16.toNat_shiftLeft, UInt8.toNat_toUInt16, UInt8.toNat_toUInt16,
    Nat.shiftLeft_eq]
  rfl

def bg_copy_step (p : Core) (i : Nat) : Core :=
  { p with dmg_colors := p.dmg_colors.set! i (word p.bg_pal i) }

def obj_copy_step (p : Core) (k : Nat) : Core :=
  { p with dmg_colors := p.dmg_colors.set! (k + 4) (word p.obj_pal k) }

theorem copy_bg_last (n : Nat) (p : Core) (h : n + 1 ≤ 4) :
    Palette.copy_bg (n + 1) 0 p = bg_copy_step (Palette.copy_bg n 0 p) n := by
  have := loop_last Palette.copy_bg bg_copy_step 4
    (fun i p => by rw [Palette.copy_bg])
    (fun n i p hi => by rw [Palette.copy_bg]; exact if_pos hi) n 0 p (by omega)
  rwa [Nat.zero_add] at this

theorem copy_obj_last (n : Nat) (p : Core) (h : n + 1 ≤ 8) :
    Palette.copy_obj (n + 1) 0 p = obj_copy_step (Palette.copy_obj n 0 p) n := by
  have := loop_last Palette.copy_obj obj_copy_step 8
    (fun i p => by rw [Palette.copy_obj])
    (fun n i p hi => by rw [Palette.copy_obj]; exact if_pos hi) n 0 p (by omega)
  rwa [Nat.zero_add] at this

theorem bg_copy_step_link (p : Core) (i : Nat) :
    absCore (bg_copy_step p i) =
      { absCore p with
        dmg_colors := (absCore p).dmg_colors.set i (PpuPalette.word_at (absCore p).bg_pal i) } := by
  have h1 : (absCore p).bg_pal = PortLink.bytes p.bg_pal := rfl
  have hc : (absCore p).dmg_colors = p.dmg_colors.toList.map UInt16.toNat := rfl
  rw [h1, hc, ← word_link, ← map_set!]
  rfl

theorem obj_copy_step_link (p : Core) (k : Nat) :
    absCore (obj_copy_step p k) =
      { absCore p with
        dmg_colors := (absCore p).dmg_colors.set (k + 4)
          (PpuPalette.word_at (absCore p).obj_pal k) } := by
  have h1 : (absCore p).obj_pal = PortLink.bytes p.obj_pal := rfl
  have hc : (absCore p).dmg_colors = p.dmg_colors.toList.map UInt16.toNat := rfl
  rw [h1, hc, ← word_link, ← map_set!]
  rfl

theorem copy_bg_link (p : Core) : ∀ n, n ≤ 4 →
    absCore (Palette.copy_bg n 0 p) = PpuPalette.copy_bg_upto n (absCore p)
  | 0, _ => by simp only [Palette.copy_bg, PpuPalette.copy_bg_upto]
  | n + 1, h => by
    rw [copy_bg_last n p h, bg_copy_step_link, copy_bg_link p n (by omega)]
    simp only [PpuPalette.copy_bg_upto]

theorem copy_obj_link (p : Core) : ∀ n, n ≤ 8 →
    absCore (Palette.copy_obj n 0 p) = PpuPalette.copy_obj_upto n (absCore p)
  | 0, _ => by simp only [Palette.copy_obj, PpuPalette.copy_obj_upto]
  | n + 1, h => by
    rw [copy_obj_last n p h, obj_copy_step_link, copy_obj_link p n (by omega)]
    simp only [PpuPalette.copy_obj_upto]

theorem copy_cgb_palettes_to_dmg_link (p : Core) :
    absCore (Palette.copy_cgb_palettes_to_dmg p) =
      PpuPalette.copy_cgb_palettes_to_dmg (absCore p) := by
  have e : ∀ q, PpuPalette.copy_cgb_palettes_to_dmg q =
      PpuPalette.copy_obj_upto 8 (PpuPalette.copy_bg_upto 4 q) := fun q => rfl
  rw [e]
  unfold Palette.copy_cgb_palettes_to_dmg
  rw [copy_obj_link _ 8 (Nat.le_refl _), copy_bg_link p 4 (Nat.le_refl _)]

end Ratboy.Ppu.LinkPalette
