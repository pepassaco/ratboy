/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.StateTheorems
import RatboyModel.Ppu.AbsFifo
import RatboyModel.Spec.PpuStateIo
/-! The formal link of the save encoding of `crates/ppu/src/state.rt`: the specification's bytes
(`specs/PpuStateIo.antt`) of the model's PPU are the model's `encPpu`, which `save_state` writes and
`load_state` reads back (`StateTheorems`). -/

namespace Ratboy.Ppu.LinkStateIo

open Ratboy.Ppu Ratboy.Ppu.State Ratboy.Ppu.PortLink
open RatboyModel.Spec
open RatboyModel.Spec.PpuStateIo

/-- The model's PPU as the specification's record. -/
def absPpu (p : Ppu) : PpuState.PpuState :=
  { core := absCore p.toCore, render := p.render, fifo := absFifo p.fifo }

/-! ## One encoder at a time: what it appends -/

/-- The `w` low bytes of `x`. -/
def le (w x : Nat) : List Nat := le_onto [] w x

theorem le_onto_eq (o : List Nat) (n x : Nat) : le_onto o n x = o ++ le n x := by
  unfold le
  induction n with
  | zero => exact (List.append_nil o).symm
  | succ n ih =>
    show le_onto o n x ++ _ = o ++ (le_onto [] n x ++ _)
    rw [ih, List.append_assoc]

theorem push_onto_eq (o : List Nat) (v : Nat) : push_onto o v = o ++ [v] := rfl

theorem b_onto_eq (o : List Nat) (v : Bool) :
    b_onto o v = o ++ (encB v).map UInt8.toNat := by
  cases v <;> rfl

theorem at_lt (l : List Nat) (i : Nat) (h : i < l.length) : PpuPalette.at l i = l[i] := by
  have key : ∀ (l : List Nat) (i : Nat), RatboyModel.Prelude.listGetElem? l i = l[i]? := by
    intro l
    induction l with
    | nil => intro i; cases i <;> rfl
    | cons a l ih =>
      intro i
      cases i with
      | zero => rfl
      | succ i => rw [List.getElem?_cons_succ]; exact ih i
  show PpuPalette.byte (RatboyModel.Prelude.listGetElem? l i) = l[i]
  rw [key, List.getElem?_eq_getElem h]
  rfl

theorem bytes_onto_take (o l : List Nat) (n : Nat) (h : n ≤ l.length) :
    bytes_onto o l n = o ++ l.take n := by
  induction n with
  | zero => exact (List.append_nil o).symm
  | succ n ih =>
    have hn : n < l.length := h
    show bytes_onto o l n ++ [PpuPalette.at l n] = o ++ l.take (n + 1)
    rw [ih (Nat.le_of_lt hn), at_lt l n hn, List.append_assoc, List.take_append_getElem hn]

theorem bytes_onto_eq (o l : List Nat) : bytes_onto o l l.length = o ++ l := by
  rw [bytes_onto_take o l _ (Nat.le_refl _), List.take_length]

theorem words_onto_take (o l : List Nat) (w n : Nat) (h : n ≤ l.length) :
    words_onto o w l n = o ++ (l.take n).flatMap (le w) := by
  induction n with
  | zero => exact (List.append_nil o).symm
  | succ n ih =>
    have hn : n < l.length := h
    show le_onto (words_onto o w l n) w (PpuPalette.at l n) = o ++ (l.take (n + 1)).flatMap (le w)
    rw [le_onto_eq, ih (Nat.le_of_lt hn), at_lt l n hn, List.append_assoc,
      ← List.take_append_getElem hn, List.flatMap_append, List.flatMap_singleton]

theorem words_onto_eq (o l : List Nat) (w n : Nat) (h : l.length = n) :
    words_onto o w l n = o ++ l.flatMap (le w) := by
  subst h
  rw [words_onto_take o l w _ (Nat.le_refl _), List.take_length]

theorem bit_at_lt (l : List Bool) (i : Nat) (h : i < l.length) : bit_at l i = l[i] := by
  induction l generalizing i with
  | nil => exact absurd h (Nat.not_lt_zero i)
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ h)

/-- The bytes of one `bool`. -/
def bit (v : Bool) : List Nat := (encB v).map UInt8.toNat

theorem bools_onto_take (o : List Nat) (l : List Bool) (n : Nat) (h : n ≤ l.length) :
    bools_onto o l n = o ++ (l.take n).flatMap bit := by
  induction n with
  | zero => exact (List.append_nil o).symm
  | succ n ih =>
    have hn : n < l.length := h
    show b_onto (bools_onto o l n) (bit_at l n) = o ++ (l.take (n + 1)).flatMap bit
    rw [b_onto_eq, ih (Nat.le_of_lt hn), bit_at_lt l n hn, List.append_assoc,
      ← List.take_append_getElem hn, List.flatMap_append, List.flatMap_singleton]
    rfl

theorem bools_onto_eq (o : List Nat) (l : List Bool) :
    bools_onto o l l.length = o ++ l.flatMap bit := by
  rw [bools_onto_take o l _ (Nat.le_refl _), List.take_length]

/-! ## Little-endian integers as the model writes them -/

theorem shift_eq (v i : Nat) : shift v i = v / 2 ^ (8 * i) := by
  induction i with
  | zero => exact (Nat.div_one v).symm
  | succ i ih =>
    show shift v i / 256 = v / 2 ^ (8 * (i + 1))
    rw [ih, Nat.div_div_eq_div_mul, show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add, Nat.mul_succ]

theorem byte_of (v : UInt64) (i : Nat) (h : i < 8) :
    (v >>> (8 * i).toUInt64).toUInt8.toNat = shift v.toNat i % 256 := by
  have e : ((8 * i).toUInt64).toNat % 64 = 8 * i := by
    have : ((8 * i).toUInt64).toNat = 8 * i := by
      show (8 * i) % 2 ^ 64 = 8 * i
      omega
    rw [this]
    omega
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, e, Nat.shiftRight_eq_div_pow, shift_eq]

theorem le_go_snoc (v : UInt64) (n i : Nat) :
    le_go v (n + 1) i = le_go v n i ++ [(v >>> (8 * (i + n)).toUInt64).toUInt8] := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    show _ :: le_go v (n + 1) (i + 1) = _
    rw [ih (i + 1), Nat.add_right_comm i 1 n]
    rfl

theorem le_eq (v : UInt64) (n : Nat) (h : n ≤ 8) :
    le n v.toNat = (le_go v n 0).map UInt8.toNat := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show le_onto [] n v.toNat ++ [shift v.toNat n % 256] = _
    have ih' : le_onto [] n v.toNat = (le_go v n 0).map UInt8.toNat := ih (Nat.le_of_succ_le h)
    rw [le_go_snoc, List.map_append, ih', Nat.zero_add, List.map_singleton, byte_of v n h]

theorem le16 (v : UInt16) : le 2 v.toNat = (enc16 v).map UInt8.toNat := by
  unfold enc16
  rw [← le_eq _ _ (by omega), UInt16.toNat_toUInt64]

theorem le32 (v : UInt32) : le 4 v.toNat = (enc32 v).map UInt8.toNat := by
  unfold enc32
  rw [← le_eq _ _ (by omega), UInt32.toNat_toUInt64]

theorem le64 (v : UInt64) : le 8 v.toNat = (enc64 v).map UInt8.toNat :=
  le_eq v 8 (Nat.le_refl _)

theorem i64_onto_eq (o : List Nat) (v : Int64) :
    i64_onto o v.toInt = o ++ (enc_i64 v).map UInt8.toNat := by
  have e : RatboyModel.Prelude.intModulo v.toInt 18446744073709551616 = v.toUInt64.toNat := by
    have m : ∀ z : Int, (RatboyModel.Prelude.intModulo z 18446744073709551616 : Int)
        = z % 18446744073709551616 := by
      intro z
      cases z with
      | ofNat m =>
        show ((m % 18446744073709551616 : Nat) : Int) = (m : Int) % 18446744073709551616
        omega
      | negSucc m =>
        show ((18446744073709551616 - Nat.succ (m % 18446744073709551616) : Nat) : Int)
          = Int.negSucc m % 18446744073709551616
        omega
    have t : v.toInt = v.toUInt64.toNat
        ∨ v.toInt = (v.toUInt64.toNat : Int) - 18446744073709551616 := by
      have h : v.toInt = v.toUInt64.toBitVec.toInt := rfl
      have n : v.toUInt64.toBitVec.toNat = v.toUInt64.toNat := rfl
      rw [h, BitVec.toInt_eq_toNat_cond, n]
      split
      · exact Or.inl rfl
      · exact Or.inr rfl
    have u := v.toUInt64.toNat_lt
    have := m v.toInt
    omega
  show le_onto o 8 (RatboyModel.Prelude.intModulo v.toInt 18446744073709551616) = _
  unfold enc_i64
  rw [e, le_onto_eq, le_eq _ _ (Nat.le_refl _)]

/-! ## Arrays -/

theorem words16 (a : Array UInt16) :
    (a.toList.map UInt16.toNat).flatMap (le 2) = (a.toList.flatMap enc16).map UInt8.toNat := by
  rw [List.flatMap_map, List.map_flatMap]
  exact congrArg (fun f => List.flatMap f a.toList) (funext le16)

theorem words32 (a : Array UInt32) :
    (a.toList.map UInt32.toNat).flatMap (le 4) = (a.toList.flatMap enc32).map UInt8.toNat := by
  rw [List.flatMap_map, List.map_flatMap]
  exact congrArg (fun f => List.flatMap f a.toList) (funext le32)

theorem words64 (a : Array UInt64) :
    (a.toList.map UInt64.toNat).flatMap (le 8) = (a.toList.flatMap enc64).map UInt8.toNat := by
  rw [List.flatMap_map, List.map_flatMap]
  exact congrArg (fun f => List.flatMap f a.toList) (funext le64)

theorem bits (l : List Bool) : l.flatMap bit = (l.flatMap encB).map UInt8.toNat := by
  rw [List.map_flatMap]
  rfl

theorem chip_eq (c : Chip) : PpuStateIo.chip_code (absChip c) = (State.chip_code c).toNat := by
  cases c <;> rfl

theorem pstate_eq (s : PState) :
    PpuStateIo.pstate_code (absPState s) = (State.pstate_code s).toNat := by
  cases s <;> rfl

theorem vram_len (p : Ppu) :
    (PortLink.bytes p.vram).length % 4294967296 = p.vram.size.toUInt32.toNat := by
  show (p.vram.data.toList.map UInt8.toNat).length % 4294967296 = p.vram.size % 2 ^ 32
  rw [List.length_map, Array.length_toList]
  rfl

/-! ## The whole PPU -/

/-- **The specification's save bytes are the model's.** The two hypotheses are the lengths of the
two arrays the code walks with a constant bound. -/
theorem ppu_onto_eq (p : Ppu) (hp : p.pend_px.size = 32) (hq : p.fifo.q_due.size = 16) :
    ppu_onto [] (absPpu p) = (encPpu p).map UInt8.toNat := by
  have hp' : (p.pend_px.toList.map UInt64.toNat).length = 32 := by
    rw [List.length_map, Array.length_toList, hp]
  have hq' : (p.fifo.q_due.toList.map UInt64.toNat).length = 16 := by
    rw [List.length_map, Array.length_toList, hq]
  have hv := vram_len p
  simp only [ppu_onto, fifo_onto, fifo_head_onto, window_onto, pipeline_onto, pending_onto,
    flags_onto, sprites_onto, render_onto, render_tail_onto, state_onto, lcd_onto, registers_onto,
    memories_onto, memories_tail_onto, head_onto, head_tail_onto, absPpu, absCore, absFifo]
  simp only [PortLink.bytes] at hv ⊢
  simp only [hv, words_onto_eq _ _ _ 32 hp', words_onto_eq _ _ _ 16 hq',
    words_onto_eq _ _ _ _ rfl, bytes_onto_eq, bools_onto_eq, i64_onto_eq, le_onto_eq,
    push_onto_eq, b_onto_eq, words16, words32, words64, bits, le16, le32, le64, chip_eq, pstate_eq]
  simp only [encPpu, encMemories, encRegisters, encLcd, encRender, encSprites, encFifo, encWindow,
    encPipeline, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
    List.append_nil, List.nil_append]

/-! ## The wrappers and the key

`Ppu::save_state` appends `ppu_onto []` and `Ppu::key` appends `key_onto []` (their contracts in
`lib.rt`); these are the model's `save_state` and `key`. -/

theorem data_append (a c : ByteArray) : (a ++ c).data = a.data ++ c.data := by
  show (ByteArray.copySlice c 0 a a.size c.size false).data = _
  unfold ByteArray.copySlice
  show a.data.extract 0 a.data.size ++ c.data.extract 0 (0 + c.data.size)
    ++ a.data.extract (a.data.size + min c.data.size (c.data.size - 0)) a.data.size = _
  have h0 : ∀ (x : Array UInt8), x.extract 0 x.size = x := by
    intro x
    have := extract_all x
    rwa [Nat.zero_add] at this
  have h1 : ∀ k, a.data.extract (a.data.size + k) a.data.size = #[] := by
    intro k
    show Array.extract.loop a.data ((min a.data.size a.data.size).sub (a.data.size + k))
      (a.data.size + k) (Array.emptyWithCapacity
        ((min a.data.size a.data.size).sub (a.data.size + k))) = #[]
    have e : (min a.data.size a.data.size).sub (a.data.size + k) = 0 := by
      show min a.data.size a.data.size - (a.data.size + k) = 0
      omega
    rw [e]
    unfold Array.extract.loop
    split <;> rfl
  rw [h0, h1, extract_all, Array.append_empty]

theorem save_state_link (p : Ppu) (out : ByteArray) (hp : p.pend_px.size = 32)
    (hq : p.fifo.q_due.size = 16) :
    (Ppu.save_state p out).data.toList.map UInt8.toNat
      = out.data.toList.map UInt8.toNat ++ ppu_onto [] (absPpu p) := by
  rw [ppu_onto_eq p hp hq, save_state_eq]
  show (out ++ (⟨(encPpu p).toArray⟩ : ByteArray)).data.toList.map UInt8.toNat = _
  rw [data_append, Array.toList_append, List.map_append]

/-- The key writer `w` has written `o`, with base `b`. -/
structure K (b : UInt64) (w : W) (o : List Nat) : Prop where
  out : w.out.data.toList.map UInt8.toNat = o
  key : w.key = true
  base : w.base = b

variable {b : UInt64} {w : W} {o : List Nat}

theorem K_u8 (h : K b w o) (v : UInt8) : K b (w.u8 v) (push_onto o v.toNat) := by
  refine ⟨?_, h.key, h.base⟩
  show (w.out.data.push v).toList.map UInt8.toNat = o ++ [v.toNat]
  rw [Array.toList_push, List.map_append, h.out]
  rfl

theorem K_if (h : K b w o) (x : W) : K b (if !w.key then x else w) o := by
  rw [h.key]; exact h

theorem K_app (h : K b w o) (l : List UInt8) : K b (app w l) (o ++ l.map UInt8.toNat) := by
  refine ⟨?_, h.key, h.base⟩
  show (w.out.data ++ l.toArray).toList.map UInt8.toNat = _
  rw [Array.toList_append, List.map_append, h.out]

theorem K_b (h : K b w o) (v : Bool) : K b (w.b v) (b_onto o v) := by
  rw [b_eq, b_onto_eq]; exact K_app h _

theorem K_u16 (h : K b w o) (v : UInt16) : K b (w.u16 v) (le_onto o 2 v.toNat) := by
  rw [u16_eq, le_onto_eq, le16]; exact K_app h _

theorem K_u32 (h : K b w o) (v : UInt32) : K b (w.u32 v) (le_onto o 4 v.toNat) := by
  rw [u32_eq, le_onto_eq, le32]; exact K_app h _

theorem K_u64 (h : K b w o) (v : UInt64) : K b (w.u64 v) (le_onto o 8 v.toNat) := by
  rw [u64_eq, le_onto_eq, le64]; exact K_app h _

theorem K_i64 (h : K b w o) (v : Int64) : K b (w.i64 v) (i64_onto o v.toInt) := by
  rw [i64_eq, i64_onto_eq]; exact K_app h _

theorem K_time (h : K b w o) (v : UInt64) : K b (w.time v) (time_onto o v.toNat b.toNat) := by
  have hd : (v == DISABLED) = Nat.beq v.toNat 18446744073709551615 := by
    rw [Bool.eq_iff_iff, beq_iff_eq, ← UInt64.toNat_inj]
    exact ⟨fun e => by rw [e]; rfl, fun e => Nat.eq_of_beq_eq_true e⟩
  have h0 : (v == 0) = Nat.beq v.toNat 0 := by
    rw [Bool.eq_iff_iff, beq_iff_eq, ← UInt64.toNat_inj]
    exact ⟨fun e => by rw [e]; rfl, fun e => Nat.eq_of_beq_eq_true e⟩
  unfold W.time
  rw [h.key, hd, h0]
  cases hb : Nat.beq v.toNat 18446744073709551615
  · cases hz : Nat.beq v.toNat 0
    · have e : (v - w.base).toNat
          = (v.toNat + 18446744073709551616 - b.toNat) % 18446744073709551616 := by
        have := b.toNat_lt
        have := v.toNat_lt
        rw [h.base, UInt64.toNat_sub]
        omega
      simp only [time_onto, hb, hz, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [← e]
      exact K_u64 (K_u8 h 2) _
    · simp only [time_onto, hb, hz, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact K_u8 h 1
  · simp only [time_onto, hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact K_u8 h 0

theorem K_bytes (h : K b w o) (v : ByteArray) :
    K b (w.bytes v) (bytes_onto o (PortLink.bytes v) (PortLink.bytes v).length) := by
  have e : ∀ (l : List UInt8) (w : W) (o : List Nat), K b w o →
      K b (l.foldl (fun w x => w.u8 x) w) (o ++ l.map UInt8.toNat) := by
    intro l
    induction l with
    | nil => intro w o h; rw [List.map_nil, List.append_nil]; exact h
    | cons a l ih =>
      intro w o h
      have := ih _ _ (K_u8 h a)
      rwa [push_onto, List.append_assoc] at this
  rw [bytes_onto_eq]
  unfold W.bytes
  rw [byteArray_foldl]
  exact e _ _ _ h

theorem K_list {α : Type} (f : W → α → W) (g : α → List Nat)
    (hf : ∀ w o x, K b w o → K b (f w x) (o ++ g x)) (l : List α) :
    ∀ w o, K b w o → K b (l.foldl f w) (o ++ l.flatMap g) := by
  induction l with
  | nil => intro w o h; rw [List.flatMap_nil, List.append_nil]; exact h
  | cons a l ih =>
    intro w o h
    have := ih _ _ (hf _ _ a h)
    rwa [List.append_assoc, ← List.flatMap_cons] at this

theorem K_bools (h : K b w o) (v : Array Bool) :
    K b (w.bools v) (bools_onto o v.toList v.toList.length) := by
  rw [bools_onto_eq]
  unfold W.bools
  rw [← Array.foldl_toList]
  refine K_list _ bit (fun w o x h => ?_) _ _ _ h
  have := K_b h x
  rwa [b_onto_eq] at this

theorem K_u16s (h : K b w o) (v : Array UInt16) :
    K b (w.u16s v) (words_onto o 2 (v.toList.map UInt16.toNat) (v.toList.map UInt16.toNat).length) := by
  rw [words_onto_eq _ _ _ _ rfl, List.flatMap_map]
  unfold W.u16s
  rw [← Array.foldl_toList]
  refine K_list _ _ (fun w o x h => ?_) _ _ _ h
  have := K_u16 h x
  rwa [le_onto_eq] at this

theorem K_u32s (h : K b w o) (v : Array UInt32) :
    K b (w.u32s v) (words_onto o 4 (v.toList.map UInt32.toNat) (v.toList.map UInt32.toNat).length) := by
  rw [words_onto_eq _ _ _ _ rfl, List.flatMap_map]
  unfold W.u32s
  rw [← Array.foldl_toList]
  refine K_list _ _ (fun w o x h => ?_) _ _ _ h
  have := K_u32 h x
  rwa [le_onto_eq] at this

theorem K_times (h : K b w o) (v : Array UInt64) :
    K b (w.times v) (times_key_onto o (v.toList.map UInt64.toNat) b.toNat
      (v.toList.map UInt64.toNat).length) := by
  have take : ∀ (l : List UInt64) (n : Nat), n ≤ l.length → ∀ w o, K b w o →
      K b ((l.take n).foldl (fun w x => w.time x) w)
        (times_key_onto o (l.map UInt64.toNat) b.toNat n) := by
    intro l n
    induction n with
    | zero => intro _ w o h; exact h
    | succ n ih =>
      intro hn w o h
      have hl : n < l.length := hn
      have e : PpuPalette.at (l.map UInt64.toNat) n = l[n].toNat := by
        rw [at_lt _ _ (by rw [List.length_map]; exact hl), List.getElem_map]
      rw [← List.take_append_getElem hl, List.foldl_append]
      show K b (W.time _ l[n]) (time_onto _ (PpuPalette.at (l.map UInt64.toNat) n) b.toNat)
      rw [e]
      exact K_time (ih (Nat.le_of_lt hl) _ _ h) _
  unfold W.times
  rw [← Array.foldl_toList, List.length_map]
  have := take v.toList _ (Nat.le_refl _) w o h
  rwa [List.take_length] at this

/-- **The specification's key bytes are the model's.** -/
theorem key_onto_eq (p : Ppu) :
    key_onto [] (absPpu p) p.cc.toNat
      = (State.put { out := .empty, key := true, base := p.cc } p).out.data.toList.map
          UInt8.toNat := by
  have h0 : K p.cc { out := .empty, key := true, base := p.cc } [] :=
    ⟨by simp [ByteArray.empty, ByteArray.emptyWithCapacity], rfl, rfl⟩
  have hv := vram_len p
  refine (K.out (b := p.cc) ?_).symm
  unfold State.put put_sprite_state put_render_state put_lcd put_registers put_memories
  dsimp only
  simp only [key_onto, head_key_onto, head_tail_onto, flags_key_onto, sprites_key_onto,
    render_key_onto, render_key_tail_onto, state_onto, lcd_key_onto, registers_onto,
    memories_onto, memories_tail_onto, absPpu, absCore]
  rw [hv, chip_eq, pstate_eq]
  repeat' first
    | with_reducible exact h0
    | with_reducible apply K_if
    | with_reducible apply K_u8
    | with_reducible apply K_b
    | with_reducible apply K_u16
    | with_reducible apply K_u32
    | with_reducible apply K_u64
    | with_reducible apply K_i64
    | with_reducible apply K_time
    | with_reducible apply K_bytes
    | with_reducible apply K_bools
    | with_reducible apply K_u16s
    | with_reducible apply K_u32s
    | with_reducible apply K_times

theorem key_link (p : Ppu) (out : ByteArray) :
    (Ppu.key p out).data.toList.map UInt8.toNat
      = out.data.toList.map UInt8.toNat ++ key_onto [] (absPpu p) p.cc.toNat := by
  rw [key_onto_eq]
  show (out ++ (State.put { out := .empty, key := true, base := p.cc } p).out).data.toList.map
    UInt8.toNat = _
  rw [data_append, Array.toList_append, List.map_append]

end Ratboy.Ppu.LinkStateIo
