/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.LinkLemmas
import RatboyModel.Ppu.Render
import RatboyModel.Ppu.AbsCore
import RatboyModel.Ppu.LinkCore
import RatboyModel.Ppu.LinkLcd
import RatboyModel.Ppu.LinkPalette
import RatboyModel.Spec.PpuRender
/-! The formal link of the leaves of `crates/ppu/src/render.rt`: the model of `Ppu/RenderBase.lean`,
`Render.lean` and `Fast.lean` is equal to the exported `specs/PpuRender.antt` (docs/lean.md,
"PPU link conventions"). -/

namespace Ratboy.Ppu.LinkRender

open Ratboy.Ppu Ratboy.Ppu.PortLink Ratboy.Ppu.Render
open RatboyModel.Spec
open RatboyModel.Prelude
open Ratboy.Ppu.LinkCore (sub64_link w64_add shl_ds_link)

open Ratboy.Ppu.LinkPalette (at_bytes at_u16)

/-! ## Numbers -/

theorem i64_sub (a b : Int64) (h : -9223372036854775808 ≤ a.toInt - b.toInt)
    (h' : a.toInt - b.toInt < 9223372036854775808) : (a - b).toInt = a.toInt - b.toInt := by
  rw [Int64.toInt_sub]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/- `Int64.toInt_lt` and `Int64.le_toInt` use `Classical.choice`. -/
theorem i64_range (x : Int64) :
    -9223372036854775808 ≤ x.toInt ∧ x.toInt < 9223372036854775808 := by
  have h : x.toInt = x.toBitVec.toInt := rfl
  have l := x.toBitVec.isLt
  rw [h, BitVec.toInt_eq_toNat_cond]
  generalize x.toBitVec.toNat = n at l ⊢
  by_cases c : 2 * n < 2 ^ 64
  · rw [if_pos c]; exact ⟨by omega, by omega⟩
  · rw [if_neg c]; exact ⟨by omega, by omega⟩

/-- `i64 as u64`. -/
theorem i64_u64 (x : Int64) : x.toUInt64.toNat = intModulo x.toInt 18446744073709551616 := by
  have e : x.toUInt64.toNat = x.toBitVec.toNat := rfl
  have h : x.toInt = x.toBitVec.toInt := rfl
  have l := x.toBitVec.isLt
  rw [e, h, BitVec.toInt_eq_toNat_cond]
  generalize x.toBitVec.toNat = n at l ⊢
  by_cases c : 2 * n < 2 ^ 64
  · rw [if_pos c]
    show n = n % 18446744073709551616
    omega
  · rw [if_neg c]
    have q : (n : Int) - ((2 ^ 64 : Nat) : Int) = Int.negSucc (18446744073709551615 - n) := by
      rw [Int.negSucc_eq]; omega
    rw [q]
    show n = 18446744073709551616 - Nat.succ ((18446744073709551615 - n) % 18446744073709551616)
    omega

/-- `u64 as i64`. -/
theorem u64_i64 (x : UInt64) : (UInt64.toInt64 x).toInt = PpuRender.signed64 x.toNat := by
  have h : (UInt64.toInt64 x).toInt = x.toBitVec.toInt := rfl
  have e : x.toBitVec.toNat = x.toNat := rfl
  have l := x.toNat_lt
  rw [h, BitVec.toInt_eq_toNat_cond, e]
  unfold PpuRender.signed64
  dsimp only
  rw [Ratboy.blt_dec]
  generalize x.toNat = n at l ⊢
  by_cases c : n < 9223372036854775808
  · rw [if_pos (by omega), decide_eq_true c]; rfl
  · rw [if_neg (by omega), decide_eq_false c]
    show _ = intDifference n 18446744073709551616
    unfold intDifference
    have : Nat.ble 18446744073709551616 n = false := by
      rw [Ratboy.ble_dec]; exact decide_eq_false (by omega)
    rw [this]
    show _ = Int.negSucc (18446744073709551616 - Nat.succ n)
    rw [Int.negSucc_eq]; omega

theorem half_link (d : Int64) : (d >>> (1 : Int64)).toInt = intFloorDiv d.toInt 2 := by
  have f : ∀ n : Int, intFloorDiv n 2 = n / 2 := by
    intro n
    cases n with
    | ofNat k =>
      show (((k / 2 : Nat)) : Int) = (k : Int) / 2
      omega
    | negSucc k =>
      show Int.negSucc (k / 2) = Int.negSucc k / 2
      rw [Int.negSucc_eq, Int.negSucc_eq]; omega
  have e : (d >>> (1 : Int64)).toInt = (d.toBitVec.sshiftRight 1).toInt := by
    have : (d >>> (1 : Int64)).toBitVec = d.toBitVec.sshiftRight 1 := by
      rw [Int64.toBitVec_shiftRight]
      rfl
    rw [← this]
    rfl
  have g : d.toInt = d.toBitVec.toInt := rfl
  have h : d.toBitVec.sshiftRight 1 = BitVec.ofInt 64 (d.toBitVec.toInt >>> 1) := rfl
  have r := i64_range d
  rw [g] at r
  have s : d.toBitVec.toInt >>> 1 = d.toBitVec.toInt / 2 := by
    rw [Int.shiftRight_eq_div_pow]; rfl
  rw [f, e, h, g, BitVec.toInt_ofInt, s]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-! ## Memory -/

theorem vram_at_link (p : Core) (i : Nat) :
    (Render.vram_at p i).toNat = PpuRender.vram_at (absCore p) i := by
  have e : (absCore p).vram = PortLink.bytes p.vram := rfl
  have len : (PortLink.bytes p.vram).length = p.vram.size := by
    unfold PortLink.bytes
    rw [List.length_map, Array.length_toList]
    rfl
  unfold Render.vram_at PpuRender.vram_at
  dsimp only
  rw [e, len, Ratboy.blt_dec, at_bytes]
  by_cases h : i < p.vram.size
  · rw [if_pos h, decide_eq_true h]
  · rw [if_neg h, decide_eq_false h]; rfl

/-! ## Leaves -/

theorem m3_start_line_cycle_link (p : Core) :
    (Render.m3_start_line_cycle p).toInt = PpuRender.m3_start_line_cycle (absCore p) := by
  have e : (absCore p).cgb = p.cgb := rfl
  unfold Render.m3_start_line_cycle PpuRender.m3_start_line_cycle
  dsimp only
  rw [e]
  cases p.cgb <;> decide

theorem we_master_check_ly0_link (p : Core) :
    (Render.we_master_check_ly0 p).toInt = PpuRender.we_master_check_ly0 (absCore p) := by
  have e : (absCore p).cgb = p.cgb := rfl
  unfold Render.we_master_check_ly0 PpuRender.we_master_check_ly0
  dsimp only
  rw [e]
  cases p.cgb <;> decide

/- Hypotheses: `cycles - c` stays in the `i64` range. -/
theorem next_call_link (p : Core) (c : Int64) (s : PState)
    (h : -9223372036854775808 ≤ p.cycles.toInt - c.toInt)
    (h' : p.cycles.toInt - c.toInt < 9223372036854775808) :
    absCore (Render.next_call p c s) =
      PpuRender.next_call (absCore p) c.toInt (absPState s) := by
  have e : absCore (Render.next_call p c s) =
      { absCore p with cycles := (p.cycles - c).toInt, state := absPState s } := rfl
  have f : (absCore p).cycles = p.cycles.toInt := rfl
  rw [e, i64_sub _ _ h h']
  unfold PpuRender.next_call
  dsimp only
  rw [f, intSub_eq]

theorem win_en_link (p : Core) : Render.win_en p = PpuRender.win_en (absCore p) := by
  show (p.lcdc &&& 32 != 0) = !(Nat.beq (Nat.land (absCore p).lcdc 32) 0)
  rw [Ratboy.some8]; rfl

theorem obj_en_link (p : Core) : Render.obj_en p = PpuRender.obj_en (absCore p) := by
  show (p.lcdc &&& 2 != 0) = !(Nat.beq (Nat.land (absCore p).lcdc 2) 0)
  rw [Ratboy.some8]; rfl

theorem tile_addr_link (p : Core) : Render.tile_addr p = PpuRender.tile_addr (absCore p) := by
  have e1 : (absCore p).win_draw_state = p.win_draw_state.toNat := rfl
  have e2 : (absCore p).win_ypos = p.win_ypos.toNat := rfl
  have e3 : (absCore p).scy = p.scy.toNat := rfl
  have e4 : (absCore p).ly = p.ly.toNat := rfl
  have e5 : (absCore p).nattrib = p.nattrib.toNat := rfl
  have e6 : (absCore p).reg1 = p.reg1.toNat := rfl
  have e7 : (absCore p).lcdc = p.lcdc.toNat := rfl
  have a : (p.win_draw_state &&& WIN_DRAW_STARTED != 0) =
      !(Nat.beq (Nat.land p.win_draw_state.toNat 2) 0) := Ratboy.some8 _ _
  have b : (p.nattrib &&& 64 != 0) = !(Nat.beq (Nat.land p.nattrib.toNat 64) 0) := Ratboy.some8 _ _
  have c : (p.nattrib &&& 8 != 0) = !(Nat.beq (Nat.land p.nattrib.toNat 8) 0) := Ratboy.some8 _ _
  have d : (p.reg1 &&& 128 != 0) = !(Nat.beq (Nat.land p.reg1.toNat 128) 0) := Ratboy.some8 _ _
  have f : (p.lcdc &&& 16 != 0) = !(Nat.beq (Nat.land p.lcdc.toNat 16) 0) := Ratboy.some8 _ _
  have s : (p.scy.toUInt32 + p.ly.toUInt32).toNat = p.scy.toNat + p.ly.toNat := by
    have := p.scy.toNat_lt
    have := p.ly.toNat_lt
    rw [UInt32.toNat_add, UInt8.toNat_toUInt32, UInt8.toNat_toUInt32]
    omega
  unfold Render.tile_addr PpuRender.tile_addr
  simp only [e1, e2, e3, e4, e5, e6, e7, a, b, c, d, f]
  generalize (!(Nat.beq (Nat.land p.win_draw_state.toNat 2) 0)) = A
  generalize (!(Nat.beq (Nat.land p.nattrib.toNat 64) 0)) = B
  generalize (!(Nat.beq (Nat.land p.nattrib.toNat 8) 0)) = C
  generalize (!(Nat.beq (Nat.land p.reg1.toNat 128) 0) ||
    !(Nat.beq (Nat.land p.lcdc.toNat 16) 0)) = D
  have row : ∀ (y flip : UInt32), ((y &&& 7) ^^^ flip).toNat =
      Nat.xor (Nat.land y.toNat 7) flip.toNat := fun y flip => by
    rw [UInt32.toNat_xor, UInt32.toNat_and]; rfl
  have z0 : (0 : UInt32).toNat = 0 := rfl
  have z7 : (7 : UInt32).toNat = 7 := rfl
  cases A <;> cases B <;> cases C <;> cases D <;>
    simp only [Bool.false_eq_true, if_false, if_true, row, s, z0, z7, UInt8.toNat_toUInt32]

theorem tile_byte_link (p : Core) (high : Bool) :
    (Render.tile_byte p high).toNat = PpuRender.tile_byte (absCore p) high := by
  unfold Render.tile_byte PpuRender.tile_byte
  rw [vram_at_link, tile_addr_link]
  cases high <;> rfl

theorem bg_map_row_link (p : Core) : Render.bg_map_row p = PpuRender.bg_map_row (absCore p) := by
  have e : (absCore p).lcdc = p.lcdc.toNat := rfl
  have e1 : (absCore p).scy = p.scy.toNat := rfl
  have e2 : (absCore p).ly = p.ly.toNat := rfl
  have a : (p.lcdc &&& 8 != 0) = !(Nat.beq (Nat.land p.lcdc.toNat 8) 0) := Ratboy.some8 _ _
  unfold Render.bg_map_row PpuRender.bg_map_row
  simp only [e, e1, e2, a]
  generalize (!(Nat.beq (Nat.land p.lcdc.toNat 8) 0)) = A
  cases A <;> rfl

theorem win_map_row_link (p : Core) : Render.win_map_row p = PpuRender.win_map_row (absCore p) := by
  have e : (absCore p).lcdc = p.lcdc.toNat := rfl
  have e1 : (absCore p).win_ypos = p.win_ypos.toNat := rfl
  have a : (p.lcdc &&& 64 != 0) = !(Nat.beq (Nat.land p.lcdc.toNat 64) 0) := Ratboy.some8 _ _
  unfold Render.win_map_row PpuRender.win_map_row
  simp only [e, e1, a]
  generalize (!(Nat.beq (Nat.land p.lcdc.toNat 64) 0)) = A
  cases A <;> rfl

theorem fetch_map_link (p : Core) (a : Nat) :
    absCore (Render.fetch_map p a) = PpuRender.fetch_map (absCore p) a := by
  have e : absCore (Render.fetch_map p a) =
      { absCore p with reg1 := (Render.vram_at p a).toNat,
                       nattrib := (Render.vram_at p (a + 8192)).toNat } := rfl
  rw [e, vram_at_link, vram_at_link]
  rfl

theorem x0_sprite_wait_link (p : Core) (first : UInt32) :
    (Render.x0_sprite_wait p first).toNat =
      PpuRender.x0_sprite_wait (absCore p) first.toNat := by
  have e1 : (absCore p).cgb = p.cgb := rfl
  have e2 : (absCore p).scx = p.scx.toNat := rfl
  have f : (first != 0) = !(Nat.beq first.toNat 0) := by
    have c : (first = 0) = (first.toNat = 0) := by
      rw [← UInt32.toNat_inj]; rfl
    rw [Ratboy.beq_dec]
    by_cases h : first.toNat = 0
    · have : first = 0 := c ▸ h
      subst this; rfl
    · rw [decide_eq_false h]
      have : first ≠ 0 := fun q => h (c ▸ q)
      exact bne_iff_ne.mpr this
  have o : Render.obj_en p = PpuRender.obj_en (absCore p) := obj_en_link p
  have s7 : ((p.scx &&& 7).toUInt32).toNat = Nat.land p.scx.toNat 7 := by
    rw [UInt8.toNat_toUInt32, UInt8.toNat_and]; rfl
  have lt5 : ((p.scx &&& 7).toUInt32 < 5) = (Nat.land p.scx.toNat 7 < 5) := by
    rw [UInt32.lt_iff_toNat_lt, s7]; rfl
  unfold Render.x0_sprite_wait
  show _ = (match (!(Nat.beq first.toNat 0) || !(PpuRender.obj_en (absCore p) || p.cgb)) with
    | true => 0
    | false => match Nat.blt (Nat.land p.scx.toNat 7) 5 with
      | true => Nat.land p.scx.toNat 7
      | false => 5)
  dsimp only
  rw [f, o, Ratboy.blt_dec]
  generalize (!(Nat.beq first.toNat 0)) = A
  generalize PpuRender.obj_en (absCore p) = B
  cases A <;> cases B <;> cases p.cgb <;>
    simp only [Bool.not_true, Bool.not_false, Bool.or_true, Bool.or_false,
      Bool.false_eq_true, if_true, if_false] <;>
    (try rfl) <;>
    (simp only [lt5]
     by_cases h : Nat.land p.scx.toNat 7 < 5
     · rw [if_pos h, decide_eq_true h]; exact s7
     · rw [if_neg h, decide_eq_false h]; rfl)

/- Hypothesis: `ly ≤ 154` (Rattle computes `154 - ly`). -/
theorem next_m2_time_link (p : Core) (hly : p.ly.toNat ≤ 154) :
    (Render.next_m2_time p).toNat = PpuRender.next_m2_time (absCore p) := by
  have lt := Ratboy.Ppu.LinkCore.line_time_link p
  have e : (absCore p).ly = p.ly.toNat := rfl
  have e1 : (absCore p).ly_time = p.ly_time.toNat := rfl
  have e2 : (absCore p).cgb = p.cgb := rfl
  have l : (p.ly.toUInt64 < VRES - 1) = (p.ly.toNat < 143) := by
    rw [UInt64.lt_iff_toNat_lt, UInt8.toNat_toUInt64]; rfl
  have lte : PpuRender.next_m2_time (absCore p) =
      PpuLycnt.w64 (PpuLycnt.sub64 p.ly_time.toNat (PpuLycnt.line_time (absCore p)) +
        PpuLycnt.shl_ds (absCore p)
          (if p.ly.toNat < 143 then 450 else 456 * (154 - p.ly.toNat) + (if p.cgb then 2 else 1))) := by
    unfold PpuRender.next_m2_time
    simp only [e, e1]
    have blt : Nat.blt p.ly.toNat 143 = decide (p.ly.toNat < 143) := Ratboy.blt_dec _ _
    rw [blt]
    by_cases h : p.ly.toNat < 143
    · rw [decide_eq_true h, if_pos h]
    · have m : intModulo (PpuRender.we_master_check_ly0 (absCore p)) 18446744073709551616 =
          (if p.cgb then 2 else 1) := by
        show intModulo (match (absCore p).cgb with | true => Int.ofNat 2 | false => Int.ofNat 1)
          18446744073709551616 = _
        rw [e2]; cases p.cgb <;> rfl
      rw [decide_eq_false h, if_neg h, m]
  rw [lte]
  unfold Render.next_m2_time
  dsimp only
  rw [w64_add, sub64_link, shl_ds_link, lt]
  congr 3
  simp only [l]
  by_cases h : p.ly.toNat < 143
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h]
    have w : (Render.we_master_check_ly0 p).toUInt64.toNat = (if p.cgb then 2 else 1) := by
      unfold Render.we_master_check_ly0; cases p.cgb <;> decide
    have s : (154 - p.ly.toUInt64).toNat = 154 - p.ly.toNat := by
      rw [UInt64.toNat_sub_of_le, UInt8.toNat_toUInt64]
      · rfl
      · rw [UInt64.le_iff_toNat_le, UInt8.toNat_toUInt64]; exact hly
    have q : (if p.cgb = true then 2 else 1) ≤ 2 := by cases p.cgb <;> decide
    rw [UInt64.toNat_add, UInt64.toNat_mul, s, w, show (456 : UInt64).toNat = 456 from rfl]
    omega

theorem u8_ne0 (y : UInt8) : (y != 0) = !(Nat.beq y.toNat 0) := by
  have h : ∀ n : Fin 256, (UInt8.ofNat n.val != 0) = !(Nat.beq n.val 0) := by
    set_option maxRecDepth 8000 in decide
  have := h ⟨y.toNat, y.toNat_lt⟩
  rwa [UInt8.ofNat_toNat] at this

/-- `.2` of the model is the specification's new `wds`, `.1` its result. -/
theorem win_start_req_link (p : Core) (x : UInt32) (wds : UInt8) :
    (Render.win_start_req p x wds).2.toNat =
        PpuRender.win_start_req (absCore p) x.toNat wds.toNat ∧
      (Render.win_start_req p x wds).1 =
        PpuRender.win_start_req_result (absCore p) x.toNat wds.toNat := by
  have e1 : (absCore p).cgb = p.cgb := rfl
  have l : (x < 167) = (x.toNat < 167) := by rw [UInt32.lt_iff_toNat_lt]; rfl
  have a : (wds &&& 2).toNat = Nat.land wds.toNat 2 := UInt8.toNat_and _ _
  have b : ∀ y : UInt8, (y &&& ~~~2).toNat = Nat.land y.toNat 253 := fun y => by
    rw [UInt8.toNat_and]
    have : (~~~(2 : UInt8)).toNat = 253 := by decide
    rw [this]; rfl
  have w : Render.win_en p = PpuRender.win_en (absCore p) := win_en_link p
  have blt : Nat.blt x.toNat 167 = decide (x.toNat < 167) := Ratboy.blt_dec _ _
  unfold PpuRender.win_start_req PpuRender.win_start_req_result Render.win_start_req
  simp only [e1, l, blt, w, WIN_DRAW_STARTED]
  cases hc : p.cgb <;> by_cases h : x.toNat < 167 <;>
    cases k : PpuRender.win_en (absCore p) <;>
    simp [h, a, b, u8_ne0]

theorem wx0_extra_link (p : Core) (x : Int32) (wds : UInt8) :
    (Render.wx0_extra p x wds).toNat =
      PpuRender.wx0_extra (absCore p) x.toInt wds.toNat := by
  have a : (p.wx == 0) = Nat.beq p.wx.toNat 0 := Ratboy.beq8 _ _
  have b : (x == 1) = intEqb x.toInt (Int.ofNat 1) := by
    rw [intEqb_eq]
    have k : (1 : Int32).toInt = Int.ofNat 1 := by decide
    by_cases h : x.toInt = Int.ofNat 1
    · rw [decide_eq_true h]
      exact beq_iff_eq.mpr (Int32.toInt_inj.mp (h.trans k.symm))
    · rw [decide_eq_false h]
      exact beq_eq_false_iff_ne.mpr (fun c => h (by rw [c, k]))
  have c : (p.scx &&& 7 != 0) = !(Nat.beq (Nat.land p.scx.toNat 7) 0) := Ratboy.some8 _ _
  have d : (wds &&& WIN_DRAW_STARTED != 0) = !(Nat.beq (Nat.land wds.toNat 2) 0) := Ratboy.some8 _ _
  have w : Render.win_en p = PpuRender.win_en (absCore p) := win_en_link p
  unfold Render.wx0_extra
  rw [a, b, c, d, w]
  show _ = (match (Nat.beq p.wx.toNat 0 && intEqb x.toInt (Int.ofNat 1) &&
    !(Nat.beq (Nat.land p.scx.toNat 7) 0) && !(Nat.beq (Nat.land wds.toNat 2) 0) &&
    PpuRender.win_en (absCore p)) with | true => 1 | false => 0)
  generalize (Nat.beq p.wx.toNat 0 && intEqb x.toInt (Int.ofNat 1) &&
    !(Nat.beq (Nat.land p.scx.toNat 7) 0) && !(Nat.beq (Nat.land wds.toNat 2) 0) &&
    PpuRender.win_en (absCore p)) = C
  cases C <;> rfl

/-! ## Tile words -/

theorem expand_table_eq : Fast.EXPAND.toList.map UInt16.toNat = PpuRender.expand_table := by
  set_option maxRecDepth 20000 in decide

theorem expand_flip_table_eq :
    Fast.EXPAND_FLIP.toList.map UInt16.toNat = PpuRender.expand_flip_table := by
  set_option maxRecDepth 20000 in decide

theorem tile_word_link (lo hi attrib : UInt8) :
    (Render.tile_word lo hi attrib).toNat =
      PpuRender.tile_word lo.toNat hi.toNat attrib.toNat := by
  have a : (attrib &&& 32 != 0) = !(Nat.beq (Nat.land attrib.toNat 32) 0) := Ratboy.some8 _ _
  have w : ∀ x y : UInt16, (x.toUInt32 + y.toUInt32 * 2).toNat = x.toNat + y.toNat * 2 := by
    intro x y
    have := x.toNat_lt
    have := y.toNat_lt
    rw [UInt32.toNat_add, UInt32.toNat_mul, UInt16.toNat_toUInt32, UInt16.toNat_toUInt32,
      show (2 : UInt32).toNat = 2 from rfl]
    omega
  unfold Render.tile_word Fast.tile_word PpuRender.tile_word
  rw [a, ← expand_table_eq, ← expand_flip_table_eq]
  simp only [at_u16]
  generalize (!(Nat.beq (Nat.land attrib.toNat 32) 0)) = A
  cases A
  · exact w _ _
  · exact w _ _

/-! ## Mode 2 and M3Start -/

/- Hypothesis: `cycles - 82` stays in the `i64` range (the wait is 82 on both consoles). -/
theorem m2_ly0_link (p : Core) (h : -9223372036854775726 ≤ p.cycles.toInt) :
    absCore (Render.m2_ly0 p) = PpuRender.m2_ly0 (absCore p) := by
  have hi := (i64_range p.cycles).2
  have w : Render.win_en p = PpuRender.win_en (absCore p) := win_en_link p
  have y : (p.wy == 0) = Nat.beq p.wy.toNat 0 := Ratboy.beq8 _ _
  let q : Core := { p with we_master := win_en p && p.wy == 0, win_ypos := 0xFF }
  have m : Render.m2_ly0 p = Render.next_call q
      (Render.m3_start_line_cycle q - Render.we_master_check_ly0 q) PState.M3StartF0 := rfl
  have wait : (Render.m3_start_line_cycle q - Render.we_master_check_ly0 q).toInt = 82 := by
    unfold Render.m3_start_line_cycle Render.we_master_check_ly0
    cases q.cgb <;> decide
  have aq : absCore q = { absCore p with
      we_master := PpuRender.win_en (absCore p) && Nat.beq (absCore p).wy 0, win_ypos := 255 } := by
    have e : absCore q = { absCore p with we_master := win_en p && p.wy == 0, win_ypos := 255 } := rfl
    rw [e, w, y]; rfl
  have qc : q.cycles = p.cycles := rfl
  rw [m, next_call_link _ _ _ (by rw [qc, wait]; omega) (by rw [qc, wait]; omega)]
  unfold PpuRender.m2_ly0
  dsimp only
  rw [intSub_eq, ← aq, ← m3_start_line_cycle_link q, ← we_master_check_ly0_link q]
  congr 1
  unfold Render.m3_start_line_cycle Render.we_master_check_ly0
  cases q.cgb <;> decide

/- Hypothesis: `cycles - 4` stays in the `i64` range. -/
theorem m2_lynon0_f0_link (p : Core) (h : -9223372036854775804 ≤ p.cycles.toInt) :
    absCore (Render.m2_lynon0_f0 p) = PpuRender.m2_lynon0_f0 (absCore p) := by
  have hi := (i64_range p.cycles).2
  have w : Render.win_en p = PpuRender.win_en (absCore p) := win_en_link p
  have y : (p.ly == p.wy) = Nat.beq (absCore p).ly (absCore p).wy := Ratboy.beq8 _ _
  have d : (WE_MASTER_AFTER - WE_MASTER_PRIOR).toInt = 4 := by decide
  have d' : intSub (Int.ofNat 454) (Int.ofNat 450) = 4 := by decide
  unfold Render.m2_lynon0_f0 PpuRender.m2_lynon0_f0
  dsimp only
  rw [w, y, d']
  generalize (PpuRender.win_en (absCore p) && Nat.beq (absCore p).ly (absCore p).wy) = A
  cases A
  · simp only [Bool.false_eq_true, if_false]
    rw [next_call_link _ _ _ (by rw [d]; omega) (by rw [d]; omega), d]
    rfl
  · simp only [if_true]
    rw [next_call_link _ _ _ (by show _ ≤ p.cycles.toInt - _; rw [d]; omega)
      (by show p.cycles.toInt - _ < _; rw [d]; omega), d]
    rfl

/- Hypothesis: `cycles - 86` stays in the `i64` range (the wait is 85 or 86). -/
theorem m2_lynon0_f1_link (p : Core) (h : -9223372036854775722 ≤ p.cycles.toInt) :
    absCore (Render.m2_lynon0_f1 p) = PpuRender.m2_lynon0_f1 (absCore p) := by
  have hi := (i64_range p.cycles).2
  have w : Render.win_en p = PpuRender.win_en (absCore p) := win_en_link p
  have y : (p.ly.toUInt32 + 1 == p.wy.toUInt32) =
      Nat.beq ((absCore p).ly + 1) (absCore p).wy := by
    show _ = Nat.beq (p.ly.toNat + 1) p.wy.toNat
    have l := p.ly.toNat_lt
    have s : (p.ly.toUInt32 + 1).toNat = p.ly.toNat + 1 := by
      rw [UInt32.toNat_add, UInt8.toNat_toUInt32, show (1 : UInt32).toNat = 1 from rfl]; omega
    have t : p.wy.toUInt32.toNat = p.wy.toNat := UInt8.toNat_toUInt32 _
    rw [Ratboy.beq_dec]
    by_cases c : p.ly.toNat + 1 = p.wy.toNat
    · rw [decide_eq_true c]
      exact beq_iff_eq.mpr (UInt32.toNat_inj.mp (by rw [s, t]; exact c))
    · rw [decide_eq_false c]
      exact beq_eq_false_iff_ne.mpr (fun k => c (by rw [← s, ← t, k]))
  have d : ∀ q : Core, (456 - WE_MASTER_AFTER + Render.m3_start_line_cycle q).toInt =
        intAdd (intSub (Int.ofNat 456) (Int.ofNat 454))
          (PpuRender.m3_start_line_cycle (absCore q)) ∧
      0 ≤ (456 - WE_MASTER_AFTER + Render.m3_start_line_cycle q).toInt ∧
      (456 - WE_MASTER_AFTER + Render.m3_start_line_cycle q).toInt ≤ 86 := by
    intro q
    have e : (absCore q).cgb = q.cgb := rfl
    unfold Render.m3_start_line_cycle PpuRender.m3_start_line_cycle
    dsimp only
    rw [e]
    cases q.cgb <;> decide
  unfold Render.m2_lynon0_f1 PpuRender.m2_lynon0_f1
  dsimp only
  rw [w, y]
  generalize (PpuRender.win_en (absCore p) && Nat.beq ((absCore p).ly + 1) (absCore p).wy) = A
  cases A
  · simp only [Bool.false_eq_true, if_false]
    obtain ⟨d1, d2, d3⟩ := d p
    rw [next_call_link _ _ _ (by omega) (by omega), d1]
    rfl
  · simp only [if_true]
    obtain ⟨d1, d2, d3⟩ := d { p with we_master := true }
    rw [next_call_link _ _ _ (by show _ ≤ p.cycles.toInt - _; omega)
      (by show p.cycles.toInt - _ < _; omega), d1]
    rfl

theorem m3_start_f0_link (p : Core) :
    absCore (Render.m3_start_f0 p) = PpuRender.m3_start_f0 (absCore p) := by
  have a : (p.win_draw_state &&& WIN_DRAW_START != 0) =
      !(Nat.beq (Nat.land p.win_draw_state.toNat 1) 0) := Ratboy.some8 _ _
  have w : Render.win_en p = PpuRender.win_en (absCore p) := win_en_link p
  have s : (8 + (p.scx &&& 7)).toNat = 8 + Nat.land p.scx.toNat 7 := by
    have h : (p.scx &&& 7).toNat = Nat.land p.scx.toNat 7 := UInt8.toNat_and _ _
    have l : Nat.land p.scx.toNat 7 ≤ 7 := Nat.and_le_right
    rw [UInt8.toNat_add, h, show (8 : UInt8).toNat = 8 from rfl]; omega
  have y : (p.win_ypos + 1).toNat = (p.win_ypos.toNat + 1) % 256 := by
    rw [UInt8.toNat_add]; rfl
  let q : Core := { p with xpos := 0 }
  have m : Render.m3_start_f0 p =
      { (if q.win_draw_state &&& WIN_DRAW_START != 0 && win_en q then
          { q with win_draw_state := WIN_DRAW_STARTED, wscx := 8 + (q.scx &&& 7),
                   win_ypos := q.win_ypos + 1 }
        else { q with win_draw_state := 0 }) with state := PState.M3StartF1 } := rfl
  have c1 : (q.win_draw_state &&& WIN_DRAW_START != 0 && win_en q) =
      (!(Nat.beq (Nat.land p.win_draw_state.toNat 1) 0) && PpuRender.win_en (absCore p)) := by
    show (p.win_draw_state &&& WIN_DRAW_START != 0 && win_en p) = _
    rw [a, w]
  have c2 : (!(Nat.beq (Nat.land { absCore p with xpos := 0 }.win_draw_state 1) 0) &&
        PpuRender.win_en { absCore p with xpos := 0 }) =
      (!(Nat.beq (Nat.land p.win_draw_state.toNat 1) 0) && PpuRender.win_en (absCore p)) := rfl
  rw [m, c1]
  unfold PpuRender.m3_start_f0
  dsimp only
  have c3 : PpuRender.win_en { absCore p with xpos := 0 } = PpuRender.win_en (absCore p) := rfl
  have e1 : (absCore p).win_draw_state = p.win_draw_state.toNat := rfl
  have e2 : (absCore p).scx = p.scx.toNat := rfl
  have e3 : (absCore p).win_ypos = p.win_ypos.toNat := rfl
  rw [c3, e1, e2, e3, ← s, ← y]
  generalize (!(Nat.beq (Nat.land p.win_draw_state.toNat 1) 0) && PpuRender.win_en (absCore p)) = A
  cases A <;> rfl

/-! ## The end of mode 3

`xpos_end` matches on a comparison with `next_m2_time`, which is `w64`/`sub64`: as for
`next_line_cycle` (`LinkCore`), the body is restated with the same terms and the matchers are then
replaced by closed equations, so that the kernel never evaluates the discriminant. -/

/-- A `match` on a `Bool`, as a function. -/
def pickA {α : Type} (b : Bool) (x y : α) : α := cond b x y

theorem match_bool (α : Type) :
    @PpuRender.vram_at.match_1 (fun _ => α) = fun b x y => pickA b (x ()) (y ()) := by
  funext b x y; cases b <;> rfl

theorem xpos_end_body : PpuRender.xpos_end = fun p =>
    have q : PpuState.PpuCore := { p with last_m0_time := (PpuLycnt.sub64 p.now
      (PpuLycnt.shl_ds p (intModulo p.cycles 18446744073709551616))) }
    have nextm2 := PpuRender.next_m2_time q
    have c : Int := PpuRender.vram_at.match_1 (fun _ => Int) (nextm2.ble q.now)
      (fun _ => have d := q.now - nextm2
        PpuRender.signed64 (PpuRender.vram_at.match_1 (fun _ => Nat) q.ds (fun _ => d / 2) fun _ => d))
      (fun _ => have d := nextm2 - q.now
        PpuRender.signed64 (intModulo (intNeg (PpuRender.signed64 (PpuRender.vram_at.match_1 (fun _ => Nat) q.ds (fun _ => d / 2) fun _ => d))) 18446744073709551616))
    PpuRender.next_call { q with cycles := c } (Int.ofNat 0)
      (PpuRender.vram_at.match_1 (fun _ => PpuState.PpuPState) (q.ly.beq 143)
        (fun _ => PpuState.PpuPState.PsM2Ly0) fun _ => PpuState.PpuPState.PsM2LyNon0F0) := rfl

theorem xpos_end_spec : PpuRender.xpos_end = fun p =>
    have q : PpuState.PpuCore := { p with last_m0_time := (PpuLycnt.sub64 p.now
      (PpuLycnt.shl_ds p (intModulo p.cycles 18446744073709551616))) }
    have nextm2 := PpuRender.next_m2_time q
    have c : Int := pickA (nextm2.ble q.now)
      (PpuRender.signed64 (pickA q.ds ((q.now - nextm2) / 2) (q.now - nextm2)))
      (PpuRender.signed64 (intModulo (intNeg (PpuRender.signed64 (pickA q.ds ((nextm2 - q.now) / 2) (nextm2 - q.now)))) 18446744073709551616))
    PpuRender.next_call { q with cycles := c } (Int.ofNat 0)
      (pickA (q.ly.beq 143) PpuState.PpuPState.PsM2Ly0 PpuState.PpuPState.PsM2LyNon0F0) := by
  refine xpos_end_body.trans ?_
  rw [match_bool Int, match_bool Nat, match_bool PpuState.PpuPState]


/- Hypotheses: `ly ≤ 154` (`next_m2_time`); the next M2 time is less than `2^63` ahead of `now`
(Rattle negates the `i64` difference). -/
theorem xpos_end_link (p : Core) (hly : p.ly.toNat ≤ 154)
    (hm : (Render.next_m2_time p).toNat < p.now.toNat + 9223372036854775808) :
    absCore (Render.xpos_end p) = PpuRender.xpos_end (absCore p) := by
  let p1 : Core := { p with last_m0_time := p.now - Render.shl_ds p p.cycles.toUInt64 }
  have a1 : absCore p1 = { absCore p with last_m0_time := (PpuLycnt.sub64 (absCore p).now
      (PpuLycnt.shl_ds (absCore p) (intModulo (absCore p).cycles 18446744073709551616))) } := by
    have e : absCore p1 = { absCore p with
        last_m0_time := (p.now - Render.shl_ds p p.cycles.toUInt64).toNat } := rfl
    rw [e, sub64_link, shl_ds_link, i64_u64]
    rfl
  have n1 : PpuRender.next_m2_time (absCore p1) = (Render.next_m2_time p).toNat :=
    (next_m2_time_link p1 hly).symm
  have m : Render.xpos_end p = Render.next_call
      { p1 with cycles :=
          if p.now ≥ Render.next_m2_time p then
            UInt64.toInt64 (if p.ds then (p.now - Render.next_m2_time p) >>> 1
              else p.now - Render.next_m2_time p)
          else
            Int64.neg (UInt64.toInt64 (if p.ds then (Render.next_m2_time p - p.now) >>> 1
              else Render.next_m2_time p - p.now)) }
      0 (if p.ly.toUInt64 == VRES - 1 then PState.M2Ly0 else PState.M2LyNon0F0) := rfl
  have st : absPState (if p.ly.toUInt64 == VRES - 1 then PState.M2Ly0 else PState.M2LyNon0F0) =
      (match Nat.beq p.ly.toNat 143 with
        | true => PpuState.PpuPState.PsM2Ly0
        | false => PpuState.PpuPState.PsM2LyNon0F0) := by
    have b : (p.ly.toUInt64 == VRES - 1) = Nat.beq p.ly.toNat 143 := by
      rw [Ratboy.Ppu.LinkCore.u64_beq, UInt8.toNat_toUInt64]; rfl
    rw [b]
    cases Nat.beq p.ly.toNat 143 <;> rfl
  have half : ∀ d : UInt64, (if p.ds then d >>> 1 else d).toNat =
      (match p.ds with | true => d.toNat / 2 | false => d.toNat) := by
    intro d
    cases p.ds
    · rfl
    · show (d >>> 1).toNat = d.toNat / 2
      rw [UInt64.toNat_shiftRight, show (1 : UInt64).toNat % 64 = 1 from rfl,
        Nat.shiftRight_eq_div_pow]
  have cyc : (if p.now ≥ Render.next_m2_time p then
          UInt64.toInt64 (if p.ds then (p.now - Render.next_m2_time p) >>> 1
            else p.now - Render.next_m2_time p)
        else
          Int64.neg (UInt64.toInt64 (if p.ds then (Render.next_m2_time p - p.now) >>> 1
            else Render.next_m2_time p - p.now))).toInt =
      (match Nat.ble (Render.next_m2_time p).toNat p.now.toNat with
        | true => PpuRender.signed64 (match p.ds with
            | true => (p.now.toNat - (Render.next_m2_time p).toNat) / 2
            | false => p.now.toNat - (Render.next_m2_time p).toNat)
        | false => intNeg (PpuRender.signed64 (match p.ds with
            | true => ((Render.next_m2_time p).toNat - p.now.toNat) / 2
            | false => (Render.next_m2_time p).toNat - p.now.toNat))) := by
    generalize Render.next_m2_time p = n at hm ⊢
    have ge : (p.now ≥ n) = (n.toNat ≤ p.now.toNat) := by
      show (n ≤ p.now) = _
      rw [UInt64.le_iff_toNat_le]
    rw [Ratboy.ble_dec]
    simp only [ge]
    by_cases c : n.toNat ≤ p.now.toNat
    · rw [if_pos c, decide_eq_true c, u64_i64, half,
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr c)]
    · rw [if_neg c, decide_eq_false c]
      have c' : p.now.toNat ≤ n.toNat := by omega
      have s : (n - p.now).toNat = n.toNat - p.now.toNat :=
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr c')
      have small : (if p.ds then (n - p.now) >>> 1 else n - p.now).toNat < 9223372036854775808 := by
        rw [half, s]
        cases p.ds <;> dsimp only <;> omega
      dsimp only
      rw [intNeg_eq]
      have v : (UInt64.toInt64 (if p.ds then (n - p.now) >>> 1 else n - p.now)).toInt =
          PpuRender.signed64 (match p.ds with
            | true => (n.toNat - p.now.toNat) / 2
            | false => n.toNat - p.now.toNat) := by
        rw [u64_i64, half, s]
      rw [← v]
      have pos : PpuRender.signed64 (if p.ds then (n - p.now) >>> 1 else n - p.now).toNat =
          ((if p.ds then (n - p.now) >>> 1 else n - p.now).toNat : Int) := by
        unfold PpuRender.signed64
        dsimp only
        rw [Ratboy.blt_dec, decide_eq_true small]
        rfl
      rw [← u64_i64] at pos
      show (-(UInt64.toInt64 (if p.ds then (n - p.now) >>> 1 else n - p.now))).toInt = _
      rw [Int64.toInt_neg]
      exact Int.bmod_eq_of_le (by omega) (by omega)
  have z : (0 : Int64).toInt = 0 := by decide
  have range : ∀ x : Int64, -9223372036854775808 ≤ x.toInt - (0 : Int64).toInt ∧
      x.toInt - (0 : Int64).toInt < 9223372036854775808 := by
    intro x
    have := i64_range x
    rw [z]; exact ⟨by omega, by omega⟩
  have f : ∀ c : Int64, absCore { p1 with cycles := c } = { absCore p1 with cycles := c.toInt } :=
    fun _ => rfl
  -- the specification negates in `i64` with wrap-around; no wrap below `2^63`
  have wn : ∀ w : Nat, w < 9223372036854775808 →
      PpuRender.signed64 (intModulo (intNeg (PpuRender.signed64 w)) 18446744073709551616)
        = intNeg (PpuRender.signed64 w) := by
    intro w hw
    have sp : PpuRender.signed64 w = (w : Int) := by
      unfold PpuRender.signed64
      dsimp only
      rw [Ratboy.blt_dec, decide_eq_true hw]
      rfl
    rw [sp, intNeg_eq]
    cases w with
    | zero => rfl
    | succ k =>
      have e : -((k + 1 : Nat) : Int) = Int.negSucc k := by rw [Int.negSucc_eq]; omega
      rw [e]
      have m : intModulo (Int.negSucc k) 18446744073709551616 = 18446744073709551615 - k := by
        show 18446744073709551616 - Nat.succ (k % 18446744073709551616) = _
        omega
      rw [m]
      unfold PpuRender.signed64
      dsimp only
      have b : Nat.blt (18446744073709551615 - k) 9223372036854775808 = false := by
        rw [Ratboy.blt_dec]; exact decide_eq_false (by omega)
      rw [b]
      dsimp only
      unfold intDifference
      have c : Nat.ble 18446744073709551616 (18446744073709551615 - k) = false := by
        rw [Ratboy.ble_dec]; exact decide_eq_false (by omega)
      rw [c]
      show Int.negSucc (18446744073709551616 - Nat.succ (18446744073709551615 - k)) = _
      congr 1
      omega
  -- generic in `q`, so that `sub64` is never evaluated
  have gen : ∀ q : PpuState.PpuCore, q = absCore p1 →
      PpuRender.next_call { absCore p1 with cycles :=
          (match Nat.ble (Render.next_m2_time p).toNat p.now.toNat with
            | true => PpuRender.signed64 (match p.ds with
                | true => (p.now.toNat - (Render.next_m2_time p).toNat) / 2
                | false => p.now.toNat - (Render.next_m2_time p).toNat)
            | false => intNeg (PpuRender.signed64 (match p.ds with
                | true => ((Render.next_m2_time p).toNat - p.now.toNat) / 2
                | false => (Render.next_m2_time p).toNat - p.now.toNat))) }
        (Int.ofNat 0)
        (match Nat.beq p.ly.toNat 143 with
          | true => PpuState.PpuPState.PsM2Ly0
          | false => PpuState.PpuPState.PsM2LyNon0F0) =
      PpuRender.next_call { q with cycles :=
          (pickA ((PpuRender.next_m2_time q).ble q.now)
            (PpuRender.signed64 (pickA q.ds ((q.now - PpuRender.next_m2_time q) / 2)
              (q.now - PpuRender.next_m2_time q)))
            (PpuRender.signed64 (intModulo (intNeg (PpuRender.signed64 (pickA q.ds
              ((PpuRender.next_m2_time q - q.now) / 2) (PpuRender.next_m2_time q - q.now))))
              18446744073709551616))) }
        (Int.ofNat 0)
        (pickA (q.ly.beq 143) PpuState.PpuPState.PsM2Ly0 PpuState.PpuPState.PsM2LyNon0F0) := by
    intro q e
    subst e
    rw [n1]
    have c : (match Nat.ble (Render.next_m2_time p).toNat p.now.toNat with
          | true => PpuRender.signed64 (match p.ds with
              | true => (p.now.toNat - (Render.next_m2_time p).toNat) / 2
              | false => p.now.toNat - (Render.next_m2_time p).toNat)
          | false => intNeg (PpuRender.signed64 (match p.ds with
              | true => ((Render.next_m2_time p).toNat - p.now.toNat) / 2
              | false => (Render.next_m2_time p).toNat - p.now.toNat))) =
        pickA (Nat.ble (Render.next_m2_time p).toNat p.now.toNat)
          (PpuRender.signed64 (pickA p.ds ((p.now.toNat - (Render.next_m2_time p).toNat) / 2)
            (p.now.toNat - (Render.next_m2_time p).toNat)))
          (PpuRender.signed64 (intModulo (intNeg (PpuRender.signed64 (pickA p.ds
            (((Render.next_m2_time p).toNat - p.now.toNat) / 2)
            ((Render.next_m2_time p).toNat - p.now.toNat)))) 18446744073709551616)) := by
      cases hA : Nat.ble (Render.next_m2_time p).toNat p.now.toNat
      · cases hD : p.ds
        · exact (wn ((Render.next_m2_time p).toNat - p.now.toNat) (by omega)).symm
        · exact (wn (((Render.next_m2_time p).toNat - p.now.toNat) / 2) (by omega)).symm
      · cases hD : p.ds <;> rfl
    have s : (match Nat.beq p.ly.toNat 143 with
          | true => PpuState.PpuPState.PsM2Ly0
          | false => PpuState.PpuPState.PsM2LyNon0F0) =
        pickA (Nat.beq p.ly.toNat 143) PpuState.PpuPState.PsM2Ly0 PpuState.PpuPState.PsM2LyNon0F0 := by
      generalize Nat.beq p.ly.toNat 143 = B
      cases B <;> rfl
    exact congr (congrArg (fun c s => PpuRender.next_call { absCore p1 with cycles := c }
      (Int.ofNat 0) s) c) s
  rw [m, next_call_link _ _ _ (range _).1 (range _).2, z, f, cyc, st, xpos_end_spec]
  exact gen _ a1.symm

/-! ## The window check, the end of a tile -/

/-- `check_win`'s state and result. -/
theorem check_win_link (p : Core) :
    absCore (Render.check_win p).1 = PpuRender.check_win (absCore p) ∧
      (Render.check_win p).2 = PpuRender.check_win_result (absCore p) := by
  have a : (p.win_draw_state &&& WIN_DRAW_START == 0) =
      Nat.beq (Nat.land (absCore p).win_draw_state 1) 0 := Ratboy.zero8 _ _
  have x : (absCore p).xpos = p.xpos.toUInt32.toNat := (UInt8.toNat_toUInt32 _).symm
  have w : (absCore p).win_draw_state = p.win_draw_state.toNat := rfl
  have l := win_start_req_link p p.xpos.toUInt32 p.win_draw_state
  rw [← x, ← w] at l
  unfold Render.check_win PpuRender.check_win PpuRender.check_win_result
  dsimp only
  rw [a]
  generalize Nat.beq (Nat.land (absCore p).win_draw_state 1) 0 = A
  cases A
  · simp only [Bool.false_eq_true, if_false]
    rw [← l.1, ← l.2]
    generalize Render.win_start_req p p.xpos.toUInt32 p.win_draw_state = r
    obtain ⟨b, v⟩ := r
    cases b
    · dsimp only
      simp only [Bool.false_eq_true, if_false]
      exact ⟨rfl, trivial⟩
    · dsimp only
      simp only [if_true]
      exact ⟨rfl, trivial⟩
  · exact ⟨rfl, rfl⟩

/- Hypotheses: as `xpos_end_link`, and `cycles - 1` stays in the `i64` range. -/
theorem end_of_tile_link (p : Core) (hc : -9223372036854775807 ≤ p.cycles.toInt)
    (hly : p.ly.toNat ≤ 154)
    (hm : (Render.next_m2_time p).toNat < p.now.toNat + 9223372036854775808) :
    absCore (Render.end_of_tile p) = PpuRender.end_of_tile (absCore p) := by
  have hi := (i64_range p.cycles).2
  have o : (1 : Int64).toInt = 1 := by decide
  have l : (p.xpos.toUInt32 < XPOS_END) = (p.xpos.toNat < 168) := by
    rw [UInt32.lt_iff_toNat_lt, UInt8.toNat_toUInt32]; rfl
  have x : (absCore p).xpos = p.xpos.toNat := rfl
  unfold Render.end_of_tile PpuRender.end_of_tile
  dsimp only
  rw [x, Ratboy.blt_dec]
  simp only [l]
  by_cases c : p.xpos.toNat < 168
  · rw [if_pos c, decide_eq_true c, next_call_link _ _ _ (by rw [o]; omega) (by rw [o]; omega), o]
    rfl
  · rw [if_neg c, decide_eq_false c]
    exact xpos_end_link p hly hm

/-! ## Map and sprite row addresses -/

/- The model writes `end_of_tile_x` inline (`tile_f0`, `win_f0`). -/
theorem end_of_tile_x_link (x : UInt8) :
    (if XPOS_END ≤ x.toUInt32 + 8 then XPOS_END else x.toUInt32 + 8).toUInt8.toNat =
      PpuRender.end_of_tile_x x.toNat := by
  have l := x.toNat_lt
  have s : (x.toUInt32 + 8).toNat = x.toNat + 8 := by
    rw [UInt32.toNat_add, UInt8.toNat_toUInt32, show (8 : UInt32).toNat = 8 from rfl]; omega
  have c : (XPOS_END ≤ x.toUInt32 + 8) = (168 ≤ x.toNat + 8) := by
    rw [UInt32.le_iff_toNat_le, s]; rfl
  unfold PpuRender.end_of_tile_x
  dsimp only
  rw [Ratboy.ble_dec]
  simp only [c]
  by_cases h : 168 ≤ x.toNat + 8
  · rw [if_pos h, decide_eq_true h]; rfl
  · rw [if_neg h, decide_eq_false h]
    dsimp only
    rw [UInt32.toNat_toUInt8, s]
    omega

/-- `Fast.map_addr` is the specification's `tile_map_addr`. -/
theorem tile_map_addr_link (p : Core) (x : UInt32) :
    Fast.map_addr p x = PpuRender.tile_map_addr (absCore p) x.toNat := by
  have a : (p.win_draw_state &&& WIN_DRAW_STARTED != 0) =
      !(Nat.beq (Nat.land (absCore p).win_draw_state 2) 0) := Ratboy.some8 _ _
  have e1 : (absCore p).wscx = p.wscx.toNat := rfl
  have e2 : (absCore p).scx = p.scx.toNat := rfl
  have e3 : (absCore p).cgb = p.cgb := rfl
  unfold Fast.map_addr PpuRender.tile_map_addr
  dsimp only
  rw [a, ← win_map_row_link, ← bg_map_row_link, e1, e2, e3]
  generalize (!(Nat.beq (Nat.land (absCore p).win_draw_state 2) 0)) = A
  cases A
  · cases p.cgb <;> rfl
  · rfl

/-- The fetch written out in `Render.tile_f0` is a `fetch_map` at `Fast.map_addr`. -/
theorem tile_f0_fetch_eq (p : Core) :
    (if p.win_draw_state &&& WIN_DRAW_STARTED != 0 then
        let col := ((p.xpos.toNat + p.wscx.toNat) / 8) % 32
        fetch_map p (win_map_row p + col)
      else
        let lag : Nat := if p.cgb then 1 else 0
        let col := ((p.scx.toNat + p.xpos.toNat + 1 - lag) / 8) &&& 0x1F
        fetch_map p (bg_map_row p + col)) =
      fetch_map p (Fast.map_addr p p.xpos.toUInt32) := by
  unfold Fast.map_addr
  rw [UInt8.toNat_toUInt32]
  cases (p.win_draw_state &&& WIN_DRAW_STARTED != 0) <;> rfl

theorem cur_link (p : Core) : Render.cur p = PpuRender.cur (absCore p) := rfl

/- Disjoint bits add without carries (`BitVec`'s lemmas for this use `Classical.choice`). -/
theorem add_eq_lor (n : Nat) : ∀ a b : Nat, a < 2 ^ n → a &&& b = 0 → a + b = a ||| b := by
  induction n with
  | zero =>
    intro a b ha _
    have : a = 0 := by omega
    subst this
    rw [Nat.zero_add, Nat.zero_or]
  | succ n ih =>
    intro a b ha h
    have h2 : a / 2 &&& b / 2 = 0 := by rw [← Nat.and_div_two, h]
    have l : a / 2 < 2 ^ n := by rw [Nat.pow_succ] at ha; omega
    have r := ih (a / 2) (b / 2) l h2
    have o : (a ||| b) / 2 = a / 2 ||| b / 2 := Nat.or_div_two
    have m : (a ||| b) % 2 = a % 2 + b % 2 := by
      rcases Nat.mod_two_eq_zero_or_one a with x | x <;>
        rcases Nat.mod_two_eq_zero_or_one b with y | y
      · rcases Nat.mod_two_eq_zero_or_one (a ||| b) with z | z
        · rw [x, y, z]
        · rcases Nat.or_mod_two_eq_one.mp z with w | w
          · rw [x] at w; exact absurd w (by decide)
          · rw [y] at w; exact absurd w (by decide)
      · rw [x, y, Nat.or_mod_two_eq_one.mpr (Or.inr y)]
      · rw [x, y, Nat.or_mod_two_eq_one.mpr (Or.inl x)]
      · have k := Nat.and_mod_two_eq_one.mpr ⟨x, y⟩
        rw [h] at k
        exact absurd k (by decide)
    omega

/- `x & !16` on a 64-bit `usize`. -/
theorem clear16_eq (x : Nat) (hx : x < 18446744073709551616) :
    Render.clear16 x = Nat.land x 18446744073709551599 := by
  have top : ∀ i, i < 64 → (18446744073709551615 : Nat).testBit i = true := by decide
  have all : x &&& 18446744073709551615 = x := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases h : i < 64
    · rw [top i h, Bool.and_true]
    · have : x.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx
          (Nat.pow_le_pow_right (n := 2) (i := 64) (by omega) (by omega)))
      rw [this, Bool.false_and]
  have o : (16 ||| 18446744073709551599 : Nat) = 18446744073709551615 := by decide
  have z : (16 &&& 18446744073709551599 : Nat) = 0 := by decide
  have d : (x &&& 16) &&& (x &&& 18446744073709551599) = 0 := by
    rw [Nat.and_assoc, ← Nat.and_assoc 16, Nat.and_comm 16 x, Nat.and_assoc x, z, Nat.and_zero,
      Nat.and_zero]
  have u : x &&& 16 < 2 ^ 5 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have k := add_eq_lor 5 _ _ u d
  rw [← Nat.and_or_distrib_left, o, all] at k
  show x - (x &&& 16) = x &&& 18446744073709551599
  omega

theorem sprite_row_addr_link (p : Core) :
    Render.sprite_row_addr p = PpuRender.sprite_row_addr (absCore p) := by
  have e1 : (absCore p).sp_attrib = PortLink.bytes p.sp_attrib := rfl
  have e2 : (absCore p).sp_line = PortLink.bytes p.sp_line := rfl
  have e3 : (absCore p).cgb = p.cgb := rfl
  have e4 : (absCore p).reg1 = p.reg1.toNat := rfl
  have e5 : (absCore p).lcdc = p.lcdc.toNat := rfl
  have e6 : PpuRender.cur (absCore p) = Render.cur p := rfl
  unfold Render.sprite_row_addr PpuRender.sprite_row_addr
  dsimp only
  rw [e1, e2, e3, e4, e5, e6, at_bytes, at_bytes]
  generalize p.sp_attrib.get! (Render.cur p) = attrib
  have a : (attrib &&& 64 != 0) = !(Nat.beq (Nat.land attrib.toNat 64) 0) := Ratboy.some8 _ _
  have b : (attrib &&& 8 != 0) = !(Nat.beq (Nat.land attrib.toNat 8) 0) := Ratboy.some8 _ _
  have c : (p.lcdc &&& 4 != 0) = !(Nat.beq (Nat.land p.lcdc.toNat 4) 0) := Ratboy.some8 _ _
  rw [a, b, c]
  have l : (p.sp_line.get! (Render.cur p)).toNat < 256 := UInt8.toNat_lt _
  generalize (p.sp_line.get! (Render.cur p)).toNat = line at l ⊢
  have x : line ^^^ 15 < 256 := Nat.xor_lt_two_pow (n := 8) l (by decide)
  have r := p.reg1.toNat_lt
  have t : p.reg1.toNat * 16 < 18446744073709551616 := by omega
  have s1 : (line ^^^ 15) * 2 < 18446744073709551616 := by omega
  have s2 : line * 2 < 18446744073709551616 := by omega
  have bnd : ∀ bk u v : Nat, bk ≤ 8192 → u < 2 ^ 20 → v < 2 ^ 20 →
      bk + (u ||| v) < 18446744073709551616 := by
    intro bk u v h1 h2 h3
    have := Nat.or_lt_two_pow h2 h3
    omega
  have small : ∀ u m : Nat, u < 2 ^ 20 → u &&& m < 2 ^ 20 := fun u m h =>
    Nat.lt_of_le_of_lt Nat.and_le_left h
  have t' : p.reg1.toNat * 16 < 2 ^ 20 := by omega
  have s1' : (line ^^^ 15) * 2 < 2 ^ 20 := by omega
  have s2' : line * 2 < 2 ^ 20 := by omega
  have z : (0 : Nat) ≤ 8192 := by omega
  have w : (8192 : Nat) ≤ 8192 := Nat.le_refl _
  generalize (!(Nat.beq (Nat.land attrib.toNat 64) 0)) = A
  generalize (p.cgb && !(Nat.beq (Nat.land attrib.toNat 8) 0)) = B
  generalize (!(Nat.beq (Nat.land p.lcdc.toNat 4) 0)) = C
  cases A <;> cases B <;> cases C <;>
    simp only [Bool.false_eq_true, if_false, if_true, clear16_eq _ t, clear16_eq _ s1,
      clear16_eq _ s2]
  all_goals
    refine (Nat.mod_eq_of_lt (bnd _ _ _ (by first | exact z | exact w) ?_ ?_)).symm <;>
      first | assumption | exact small _ _ (by assumption)

end Ratboy.Ppu.LinkRender
