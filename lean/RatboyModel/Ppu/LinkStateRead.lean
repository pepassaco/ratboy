/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.LinkStateIo
/-! The model's byte readers (`Ppu/State.lean`) are the specification's (`specs/PpuStateIo.antt`,
"Loading"): the specification reader goes on after an error with its flag off, the model's stops.
`Done x e P`: the model gave `x` where the specification ended at `e`. -/

namespace Ratboy.Ppu.LinkStateLoad

open Ratboy.Ppu Ratboy.Ppu.State Ratboy.Ppu.PortLink Ratboy.Ppu.LinkStateIo
open RatboyModel.Spec
open RatboyModel.Spec.PpuStateIo

/-- The bytes as the specification sees them. -/
abbrev nats (b : ByteArray) : List Nat := b.data.toList.map UInt8.toNat

def Done {γ : Type} (x : Option (γ × Nat)) (e : Rd) (P : γ → Prop) : Prop :=
  (e.ok = true → ∃ q, x = some (q, e.at) ∧ P q) ∧ (e.ok = false → x = none)

def Prim {α : Type} (b : ByteArray) (m : R α) (next : Rd → Rd) (P : Rd → α → Prop) : Prop :=
  ∀ r : Rd, r.ok = true → Done (m b r.at) (next r) (P r)

/-- A check: the flag goes off if `sp`. -/
def chkRd (sp : Bool) (q : Rd) : Rd :=
  { «at» := q.at, ok := match sp with | true => false | false => q.ok }

variable {α γ : Type} {b : ByteArray} {e : Rd} {Q : γ → Prop}

theorem fail {at_ : Nat} (h : e.ok = false) : Done ((R.fail : R γ) b at_) e Q :=
  ⟨fun h' => (Bool.false_ne_true (h.symm.trans h')).elim, fun _ => rfl⟩

theorem done {r : Rd} {q : γ} (h : r.ok = true) (hq : Q q) :
    Done ((pure q : R γ) b r.at) r Q :=
  ⟨fun _ => ⟨q, rfl, hq⟩, fun h' => (Bool.false_ne_true (h'.symm.trans h)).elim⟩

theorem call {m : R α} {f : α → R γ} {at_ : Nat} {e1 : Rd} {P : α → Prop}
    (hm : Done (m b at_) e1 P) (hE : e1.ok = false → e.ok = false)
    (hk : ∀ a, P a → e1.ok = true → Done (f a b e1.at) e Q) : Done ((m >>= f) b at_) e Q := by
  have eq : (m >>= f) b at_ = match m b at_ with
      | none => none
      | some (a, at') => f a b at' := rfl
  cases h : e1.ok with
  | false =>
    rw [eq, hm.2 h]
    exact ⟨fun h' => (Bool.false_ne_true ((hE h).symm.trans h')).elim, fun _ => rfl⟩
  | true =>
    obtain ⟨a, hx, hp⟩ := hm.1 h
    rw [eq, hx]
    exact hk a hp h

theorem bind {m : R α} {f : α → R γ} {next : Rd → Rd} {P : Rd → α → Prop}
    (hm : Prim b m next P) (r : Rd) (h : r.ok = true) (hE : (next r).ok = false → e.ok = false)
    (hk : ∀ a, P r a → (next r).ok = true → Done (f a b (next r).at) e Q) :
    Done ((m >>= f) b r.at) e Q :=
  call (hm r h) hE hk

theorem last {x : Option (γ × Nat)} {P : γ → Prop} (h : Done x e P) (hq : ∀ a, P a → Q a) :
    Done x e Q :=
  ⟨fun he => let ⟨a, hx, hp⟩ := h.1 he; ⟨a, hx, hq a hp⟩, h.2⟩

theorem chk {c : Prop} [Decidable c] {k : R γ} (sp : Bool) (q e' : Rd) (hdef : e' = chkRd sp q)
    (hm : sp = true ↔ c) (hq : q.ok = true) (hE : e'.ok = false → e.ok = false)
    (hk : ¬ c → e'.ok = true → Done (k b q.at) e Q) :
    Done ((if c then R.fail else k) b q.at) e Q := by
  by_cases h : c
  · rw [if_pos h]
    refine fail (hE ?_)
    rw [hdef]; unfold chkRd; rw [hm.mpr h]
  · rw [if_neg h]
    refine hk h ?_
    have : sp = false := Bool.eq_false_iff.mpr (fun x => h (hm.mp x))
    rw [hdef]; unfold chkRd; rw [this]; exact hq

/-! ## A failed reader stays failed -/

theorem rd_step_mono (I : List Nat) (r : Rd) (h : r.ok = false) : (rd_step I r).ok = false := by
  simp only [rd_step]
  cases Nat.blt r.at (List.length I)
  · rfl
  · exact h

theorem rd_skip_mono (I : List Nat) (r : Rd) (n : Nat) (h : r.ok = false) :
    (rd_skip I r n).ok = false := by
  induction n with
  | zero => exact h
  | succ n ih => exact rd_step_mono _ _ ih

theorem chk_mono (sp : Bool) (a : Nat) (o : Bool) (h : o = false) :
    ({ «at» := a, ok := match sp with | true => false | false => o } : Rd).ok = false := by
  cases sp
  · exact h
  · rfl

theorem rd_bool_end_mono (I : List Nat) (r : Rd) (h : r.ok = false) :
    (rd_bool_end I r).ok = false :=
  chk_mono _ _ _ (rd_step_mono _ _ h)

theorem rd_bools_end_mono (I : List Nat) (r : Rd) (n : Nat) (h : r.ok = false) :
    (rd_bools_end I r n).ok = false := by
  induction n with
  | zero => exact h
  | succ n ih => exact rd_bool_end_mono _ _ ih

theorem rd_words_end_mono (I : List Nat) (r : Rd) (w n : Nat) (h : r.ok = false) :
    (rd_words_end I r w n).ok = false := by
  induction n with
  | zero => exact h
  | succ n ih => exact rd_skip_mono _ _ _ ih

/-! ## The primitives -/

theorem p_u8 (b : ByteArray) : Prim b R.u8 (rd_step (nats b))
    (fun r a => a.toNat = PpuPalette.at (nats b) r.at) := by
  intro r h
  have len : (nats b).length = b.size := by
    rw [List.length_map, Array.length_toList]; rfl
  have eq : R.u8 b r.at = if r.at < b.size then some (b.get! r.at, r.at + 1) else none := rfl
  by_cases hl : r.at < b.size
  · have e1 : rd_step (nats b) r = { «at» := r.at + 1, ok := r.ok } := by
      have : Nat.blt r.at (nats b).length = true := by rw [Nat.blt_eq, len]; exact hl
      simp only [rd_step, this]
    rw [eq, if_pos hl, e1]
    refine ⟨fun _ => ⟨_, rfl, ?_⟩, fun x => (Bool.false_ne_true (x.symm.trans h)).elim⟩
    dsimp only
    rw [at_lt _ _ (len ▸ hl), List.getElem_map, Array.getElem_toList]
    have hd : r.at < b.data.size := hl
    have : b.get! r.at = b.data[r.at] := by
      show b.data[r.at]! = _
      exact getElem!_pos b.data r.at hd
    rw [this]
  · have e1 : rd_step (nats b) r = { «at» := r.at, ok := false } := by
      have : Nat.blt r.at (nats b).length = false := by
        rw [Bool.eq_false_iff, Ne, Nat.blt_eq, len]; exact hl
      simp only [rd_step, this]
    rw [eq, if_neg hl, e1]
    exact ⟨fun x => (Bool.false_ne_true x).elim, fun _ => rfl⟩

theorem p_b (b : ByteArray) : Prim b R.b (rd_bool_end (nats b))
    (fun r a => a = rd_bool (nats b) r) := by
  intro r h
  unfold R.b
  refine bind (p_u8 b) r h (fun x => chk_mono _ _ _ x) (fun x ex hs => ?_)
  refine chk (c := x > 1) (Nat.blt 1 (PpuPalette.at (nats b) r.at)) (rd_step (nats b) r)
    (rd_bool_end (nats b) r) rfl ?_ hs (fun y => y) (fun _ h1 => done h1 ?_)
  · rw [← ex, Nat.blt_eq]; exact Iff.symm UInt8.lt_iff_toNat_lt
  · simp only [rd_bool]
    rw [← ex, Bool.eq_iff_iff, beq_iff_eq]
    exact ⟨fun e => by rw [e]; rfl,
      fun e => UInt8.toNat_inj.mp (Nat.eq_of_beq_eq_true e)⟩

theorem le_go_reads (b : ByteArray) (r0 : Rd) (k i : Nat) (x : UInt64) (hik : i + k ≤ 8)
    (r : Rd) (hr : r = rd_skip (nats b) r0 i) (h : r.ok = true)
    (hx : x.toNat = rd_le (nats b) r0 i) :
    Done (R.u64n_go k i x b r.at) (rd_skip (nats b) r0 (i + k))
      (fun a => a.toNat = rd_le (nats b) r0 (i + k)) := by
  induction k generalizing i x r with
  | zero =>
    subst hr
    exact done h hx
  | succ k ih =>
    have en : rd_step (nats b) r = rd_skip (nats b) r0 (i + 1) := by rw [hr]; rfl
    have mono : (rd_step (nats b) r).ok = false → (rd_skip (nats b) r0 (i + (k + 1))).ok = false := by
      intro f
      rw [en] at f
      have : ∀ j, (rd_skip (nats b) r0 (i + 1 + j)).ok = false := by
        intro j
        induction j with
        | zero => exact f
        | succ j ihj => exact rd_step_mono _ _ ihj
      have := this k
      rwa [show i + 1 + k = i + (k + 1) by omega] at this
    show Done ((R.u8 >>= fun v => R.u64n_go k (i + 1) (x ||| (v.toUInt64 <<< (8 * i).toUInt64))) b
      r.at) _ _
    refine bind (p_u8 b) r h mono (fun v ev hs => ?_)
    have := ih (i + 1) (x ||| (v.toUInt64 <<< (8 * i).toUInt64)) (by omega) _ en hs (by
      show _ = Nat.lor (rd_le (nats b) r0 i)
        ((rd_byte (nats b) r0 i * 2 ^ (8 * i)) % 18446744073709551616)
      have s : ((8 * i).toUInt64).toNat % 64 = 8 * i := by
        have : ((8 * i).toUInt64).toNat = 8 * i := by
          show (8 * i) % 2 ^ 64 = 8 * i
          omega
        rw [this]; omega
      have byte : rd_byte (nats b) r0 i = v.toNat := by
        rw [ev, hr]; rfl
      rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, s, UInt8.toNat_toUInt64, Nat.shiftLeft_eq, hx,
        byte]
      rfl)
    rwa [show i + 1 + k = i + (k + 1) by omega] at this

theorem p_le (b : ByteArray) (n : Nat) (hn : n ≤ 8) :
    Prim b (R.u64n n) (fun r => rd_skip (nats b) r n)
      (fun r a => a.toNat = rd_le (nats b) r n) := by
  intro r h
  have := le_go_reads b r n 0 0 (by omega) r rfl h rfl
  rwa [Nat.zero_add] at this

theorem p_u16 (b : ByteArray) : Prim b R.u16 (fun r => rd_skip (nats b) r 2)
    (fun r a => a.toNat = rd_le (nats b) r 2 % 65536) := by
  intro r h
  refine bind (p_le b 2 (by omega)) r h (fun x => x) (fun a ea hs => done hs ?_)
  show a.toUInt16.toNat = _
  rw [UInt64.toNat_toUInt16, ea]

theorem p_u32 (b : ByteArray) : Prim b R.u32 (fun r => rd_skip (nats b) r 4)
    (fun r a => a.toNat = rd_le (nats b) r 4 % 4294967296) := by
  intro r h
  refine bind (p_le b 4 (by omega)) r h (fun x => x) (fun a ea hs => done hs ?_)
  show a.toUInt32.toNat = _
  rw [UInt64.toNat_toUInt32, ea]

theorem p_u64 (b : ByteArray) : Prim b R.u64 (fun r => rd_skip (nats b) r 8)
    (fun r a => a.toNat = rd_le (nats b) r 8) :=
  p_le b 8 (by omega)

theorem i64_of (x : UInt64) : x.toInt64.toInt = rd_i64 x.toNat := by
  have h : x.toInt64.toInt = x.toBitVec.toInt := rfl
  have n : x.toBitVec.toNat = x.toNat := rfl
  have lt := x.toNat_lt
  rw [h, BitVec.toInt_eq_toNat_cond, n]
  simp only [rd_i64]
  by_cases c : x.toNat < 9223372036854775808
  · have : Nat.blt x.toNat 9223372036854775808 = true := by rw [Nat.blt_eq]; exact c
    rw [this, if_pos (by omega)]
    rfl
  · have : Nat.blt x.toNat 9223372036854775808 = false := by
      rw [Bool.eq_false_iff, Ne, Nat.blt_eq]; exact c
    rw [this, if_neg (by omega)]
    show _ = RatboyModel.Prelude.intDifference x.toNat 18446744073709551616
    unfold RatboyModel.Prelude.intDifference
    have : Nat.ble 18446744073709551616 x.toNat = false := by
      rw [Bool.eq_false_iff, Ne, Nat.ble_eq]; omega
    rw [this]
    show _ = Int.negSucc (18446744073709551616 - Nat.succ x.toNat)
    rw [Int.negSucc_eq]
    omega

theorem p_i64 (b : ByteArray) : Prim b R.i64 (fun r => rd_skip (nats b) r 8)
    (fun r a => a.toInt = rd_i64 (rd_le (nats b) r 8)) := by
  intro r h
  refine bind (p_le b 8 (by omega)) r h (fun x => x) (fun a ea hs => done hs ?_)
  show a.toInt64.toInt = _
  rw [i64_of, ea]

/-! ## Arrays -/

theorem many_go_done {β : Type} (b : ByteArray) (x : R α) (conv : α → β) (next : Rd → Rd)
    (val : Rd → β) (hx : Prim b x next (fun r a => conv a = val r)) (E : Nat → Rd) (V : Nat → List β)
    (hE : ∀ i, E (i + 1) = next (E i)) (hV : ∀ i, V (i + 1) = V i ++ [val (E i)])
    (mono : ∀ r, r.ok = false → (next r).ok = false)
    (k i : Nat) (acc : Array α) (r : Rd) (hr : r = E i) (h : r.ok = true)
    (hacc : acc.toList.map conv = V i) :
    Done (R.many_go x k acc b r.at) (E (i + k)) (fun a => a.toList.map conv = V (i + k)) := by
  induction k generalizing i acc r with
  | zero =>
    subst hr
    exact done h hacc
  | succ k ih =>
    have en : next r = E (i + 1) := by rw [hr, hE]
    have m : (next r).ok = false → (E (i + (k + 1))).ok = false := by
      intro f
      rw [en] at f
      have : ∀ j, (E (i + 1 + j)).ok = false := by
        intro j
        induction j with
        | zero => exact f
        | succ j ihj => rw [show i + 1 + (j + 1) = i + 1 + j + 1 from rfl, hE]; exact mono _ ihj
      have := this k
      rwa [show i + 1 + k = i + (k + 1) by omega] at this
    show Done ((x >>= fun a => R.many_go x k (acc.push a)) b r.at) _ _
    refine bind hx r h m (fun a ea hs => ?_)
    have := ih (i + 1) (acc.push a) _ en hs (by
      rw [Array.toList_push, List.map_append, hacc, hV, ← hr, ← ea]
      rfl)
    rwa [show i + 1 + k = i + (k + 1) by omega] at this

theorem many_done {β : Type} (b : ByteArray) (x : R α) (conv : α → β) (next : Rd → Rd)
    (val : Rd → β) (hx : Prim b x next (fun r a => conv a = val r)) (E : Nat → Rd) (V : Nat → List β)
    (hE : ∀ i, E (i + 1) = next (E i)) (hV : ∀ i, V (i + 1) = V i ++ [val (E i)]) (hV0 : V 0 = [])
    (mono : ∀ r, r.ok = false → (next r).ok = false) (n : Nat) (h : (E 0).ok = true) :
    Done (R.many x n b (E 0).at) (E n) (fun a => a.toList.map conv = V n) := by
  have := many_go_done b x conv next val hx E V hE hV mono n 0 #[] (E 0) rfl h (by rw [hV0]; rfl)
  rwa [Nat.zero_add] at this

theorem p_bytes (b : ByteArray) (n m : Nat) (h : n = m) :
    Prim b (R.bytes n) (fun r => rd_skip (nats b) r m)
      (fun r a => PortLink.bytes a = rd_seg (nats b) r m) := by
  subst h
  intro r hr
  have := many_done b R.u8 UInt8.toNat (rd_step (nats b)) (fun r => PpuPalette.at (nats b) r.at)
    (p_u8 b) (rd_skip (nats b) r) (rd_seg (nats b) r) (fun _ => rfl) (fun _ => rfl) rfl
    (rd_step_mono _) n hr
  refine call this (fun x => x) (fun a ea hs => done hs ?_)
  exact ea

theorem p_bools (b : ByteArray) (n m : Nat) (h : n = m) :
    Prim b (R.many R.b n) (fun r => rd_bools_end (nats b) r m)
      (fun r a => a.toList = rd_bools (nats b) r m) := by
  subst h
  intro r hr
  have := many_done b R.b id (rd_bool_end (nats b)) (rd_bool (nats b)) (p_b b)
    (rd_bools_end (nats b) r) (rd_bools (nats b) r) (fun _ => rfl) (fun _ => rfl) rfl
    (rd_bool_end_mono _) n hr
  exact last this (fun a ea => by rwa [List.map_id] at ea)

theorem p_words {β : Type} (b : ByteArray) (x : R α) (conv : α → β) (val : Nat → β) (w : Nat)
    (hx : Prim b x (fun r => rd_skip (nats b) r w) (fun r a => conv a = val (rd_word (nats b) r w)))
    (V : Rd → Nat → List β) (hV : ∀ r i, V r (i + 1)
      = V r i ++ [val (rd_word (nats b) (rd_words_end (nats b) r w i) w)]) (hV0 : ∀ r, V r 0 = [])
    (n m : Nat) (h : n = m) :
    Prim b (R.many x n) (fun r => rd_words_end (nats b) r w m)
      (fun r a => a.toList.map conv = V r m) := by
  subst h
  intro r hr
  exact many_done b x conv _ _ hx (rd_words_end (nats b) r w) (V r) (fun _ => rfl) (hV r) (hV0 r)
    (fun r => rd_skip_mono _ r w) n hr

theorem p_words16 (b : ByteArray) (n m : Nat) (h : n = m) :
    Prim b (R.many R.u16 n) (fun r => rd_words_end (nats b) r 2 m)
      (fun r a => a.toList.map UInt16.toNat = rd_words (nats b) r 2 m) :=
  p_words b R.u16 UInt16.toNat id 2 (p_u16 b) (fun r => rd_words (nats b) r 2) (fun _ _ => rfl)
    (fun _ => rfl) n m h

theorem p_words32 (b : ByteArray) (n m : Nat) (h : n = m) :
    Prim b (R.many R.u32 n) (fun r => rd_words_end (nats b) r 4 m)
      (fun r a => a.toList.map UInt32.toNat = rd_words (nats b) r 4 m) :=
  p_words b R.u32 UInt32.toNat id 4 (p_u32 b) (fun r => rd_words (nats b) r 4) (fun _ _ => rfl)
    (fun _ => rfl) n m h

theorem p_words64 (b : ByteArray) (n m : Nat) (h : n = m) :
    Prim b (R.many R.u64 n) (fun r => rd_words_end (nats b) r 8 m)
      (fun r a => a.toList.map UInt64.toNat = rd_words (nats b) r 8 m) :=
  p_words b R.u64 UInt64.toNat id 8 (p_u64 b) (fun r => rd_words (nats b) r 8) (fun _ _ => rfl)
    (fun _ => rfl) n m h

/-! ## Sizes of what was read -/

theorem len_seg (I : List Nat) (r : Rd) (n : Nat) : (rd_seg I r n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => show (rd_seg I r n ++ [_]).length = _; rw [List.length_append, ih]; rfl

theorem len_bools (I : List Nat) (r : Rd) (n : Nat) : (rd_bools I r n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => show (rd_bools I r n ++ [_]).length = _; rw [List.length_append, ih]; rfl

theorem len_words (I : List Nat) (r : Rd) (w n : Nat) : (rd_words I r w n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => show (rd_words I r w n ++ [_]).length = _; rw [List.length_append, ih]; rfl

theorem size_bytes {a : ByteArray} {I r n} (h : PortLink.bytes a = rd_seg I r n) : a.size = n := by
  have := congrArg List.length h
  rw [len_seg] at this
  unfold PortLink.bytes at this
  rwa [List.length_map, Array.length_toList] at this

theorem size_bools {a : Array Bool} {I r n} (h : a.toList = rd_bools I r n) : a.size = n := by
  have := congrArg List.length h
  rwa [len_bools, Array.length_toList] at this

theorem size_words {β δ : Type} {a : Array β} {f : β → δ} {l : List δ} (h : a.toList.map f = l) :
    a.size = l.length := by
  rw [← h, List.length_map, Array.length_toList]

/-! ## The values with a check of their own -/

theorem vram_good (n : UInt32) {v : Nat} (e : n.toNat = v) (h : vram_fits v = true) :
    ¬ (n != 0x2000 && n != 0x4000) = true ∧ (n.toNat = 0x2000 ∨ n.toNat = 0x4000) := by
  have : n.toNat = 0x2000 ∨ n.toNat = 0x4000 := by
    unfold vram_fits at h
    rw [Bool.or_eq_true] at h
    exact h.imp (fun c => e.trans (Nat.eq_of_beq_eq_true c))
      (fun c => e.trans (Nat.eq_of_beq_eq_true c))
  refine ⟨?_, this⟩
  rcases this with c | c
  · have : n = 0x2000 := UInt32.toNat_inj.mp c
    rw [this]; decide
  · have : n = 0x4000 := UInt32.toNat_inj.mp c
    rw [this]; decide

theorem vram_bad (n : UInt32) {v : Nat} (e : n.toNat = v) (h : vram_fits v = false) :
    (n != 0x2000 && n != 0x4000) = true := by
  unfold vram_fits at h
  rw [Bool.or_eq_false_iff, ← e] at h
  have a : n ≠ 0x2000 := fun c => by
    rw [c] at h; exact Bool.false_ne_true h.1.symm
  have c : n ≠ 0x4000 := fun c => by
    rw [c] at h; exact Bool.false_ne_true h.2.symm
  rw [Bool.and_eq_true, bne_iff_ne, bne_iff_ne]
  exact ⟨a, c⟩

theorem chip_none (x : UInt8) (h : State.chip_of x = none) : 3 < x.toNat := by
  unfold State.chip_of at h
  split at h
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · rename_i h0 h1 h2 h3
    have a : x.toNat ≠ 0 := fun c => h0 (UInt8.toNat_inj.mp c)
    have b : x.toNat ≠ 1 := fun c => h1 (UInt8.toNat_inj.mp c)
    have c' : x.toNat ≠ 2 := fun c => h2 (UInt8.toNat_inj.mp c)
    have d : x.toNat ≠ 3 := fun c => h3 (UInt8.toNat_inj.mp c)
    omega

theorem chip_some (x : UInt8) (c : Chip) (h : State.chip_of x = some c) (old : PpuState.PpuChip) :
    x.toNat < 4 ∧ absChip c = rd_chip x.toNat old := by
  unfold State.chip_of at h
  split at h
  all_goals cases h
  all_goals exact ⟨by decide, rfl⟩

theorem pstate_of (st : UInt8) (h : st.toNat < 23) (old : PpuState.PpuPState) :
    absPState (PSTATES.getD st.toNat .M2Ly0) = rd_pstate st.toNat old := by
  generalize st.toNat = n at h ⊢
  iterate 23 (rcases n with _ | n; · rfl)
  exact absurd h (Nat.not_lt.mpr (Nat.le_add_left 23 n))

end Ratboy.Ppu.LinkStateLoad
