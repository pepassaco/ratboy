/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.CaseBlock
import RatboyModel.Quick.LinkLib
import RatboyModel.Quick.LinkBlockHigh
import RatboyModel.Spec.QuickBlockRun
/-! # The formal link of `block::run`

`QuickBlockRun.run_loop` is what the Rattle compiler proves `block.rt` `run`'s loop computes;
`CaseBlock.run_loop` is the loop of the model `CaseBlock.blk`. This file: they are the same. -/

namespace Ratboy.Quick.LinkBlock

open Ratboy.Gb Ratboy.Cpu Ratboy.Quick Ratboy.Quick.Loop Ratboy.Quick.CaseBlock
open Ratboy.Quick.Behind Ratboy.Quick.Lib Ratboy.Quick.LinkLib
open Ratboy.Quick.Block (Plan exec restore finalize may_hit_oam near_oam)
open RatboyModel RatboyModel.Spec

/-! ## `exec` writes at most two bytes -/

def Wl (r : Block.R) : Prop := r.2.1.writes.length ≤ 2

/-- Splits the handler's branches and closes each. -/
local macro "wl" h:ident : tactic => `(tactic| (
  repeat' (first | split | (dsimp only))
  all_goals (try dsimp only [Block.add_write])
  all_goals (simp [$h:ident])))

theorem low_wl (m : Block.Mem) (c : Cpu) (p : Plan) (op : UInt8) (hp : p.writes = []) :
    Wl (Block.low m c p op) := by
  unfold Wl Block.low Block.row0 Block.indirect Block.inc_dec_op Block.imm2 Block.imm Block.with_rd
  wl hp

theorem load_wl (m : Block.Mem) (c : Cpu) (p : Plan) (op : UInt8) (hp : p.writes = []) :
    Wl (Block.load m c p op) := by
  unfold Wl Block.load Block.with_rd
  wl hp

theorem alur_wl (m : Block.Mem) (c : Cpu) (p : Plan) (op : UInt8) (hp : p.writes = []) :
    Wl (Block.alu_r m c p op) := by
  unfold Wl Block.alu_r Block.with_rd
  wl hp

theorem high0_wl (m : Block.Mem) (c : Cpu) (p : Plan) (op : UInt8) (hp : p.writes = []) :
    Wl (Block.high0 m c p op) := by
  unfold Wl Block.high0 Block.pop2 Block.imm Block.with_rd
  wl hp

theorem high1_wl (m : Block.Mem) (c : Cpu) (p : Plan) (op : UInt8) (hp : p.writes = []) :
    Wl (Block.high1 m c p op) := by
  unfold Wl Block.high1 Block.pop2 Block.with_rd
  wl hp

theorem high2_wl (m : Block.Mem) (c : Cpu) (p : Plan) (op : UInt8) (hp : p.writes = []) :
    Wl (Block.high2 m c p op) := by
  unfold Wl Block.high2 Block.jump Block.imm2 Block.imm Block.with_rd
  wl hp

theorem high3_wl (m : Block.Mem) (c : Cpu) (p : Plan) (op : UInt8) (hp : p.writes = []) :
    Wl (Block.high3 m c p op) := by
  unfold Wl Block.high3 Block.jump Block.prefixed Block.imm2 Block.imm Block.with_rd
  wl hp

theorem high_wl (m : Block.Mem) (c : Cpu) (p : Plan) (op : UInt8) (hp : p.writes = []) :
    Wl (Block.high m c p op) := by
  unfold Block.high
  split
  · exact high0_wl m c p op hp
  · exact high1_wl m c p op hp
  · exact high2_wl m c p op hp
  · exact high3_wl m c p op hp
  all_goals (unfold Wl)
  all_goals (try unfold Block.call)
  all_goals (try unfold Block.push2)
  all_goals (try unfold Block.imm2)
  all_goals (try unfold Block.imm)
  all_goals (try unfold Block.with_rd)
  all_goals wl hp

theorem exec_wl (m : Block.Mem) (c : Cpu) (p : Plan) (op : UInt8) (hp : p.writes = []) :
    Wl (exec m c p op) := by
  have h : Wl (Block.dispatch m (Block.fetched c op) p op) := by
    unfold Block.dispatch
    split
    · exact low_wl m _ p op hp
    · exact load_wl m _ p op hp
    · exact alur_wl m _ p op hp
    · exact high_wl m _ p op hp
  exact h

theorem exec_pos (m : Block.Mem) (c : Cpu) (p : Plan) (op : UInt8)
    (h : (exec m c p op).2.2 = true) : 1 ≤ (exec m c p op).2.1.n := by
  have e : (exec m c p op).2.2 = ((Block.dispatch m (Block.fetched c op) p op).2.2 &&
      decide ((Block.dispatch m (Block.fetched c op) p op).2.1.n > 0)) := rfl
  have n : (exec m c p op).2.1.n = (Block.dispatch m (Block.fetched c op) p op).2.1.n := rfl
  rw [e, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [n]; exact h.2

/-! ## The console's plain memory as `BMem` -/

variable {P A : Type} [LibPpu P] [QuickApu A]

def bytes (b : ByteArray) : List Nat := b.data.toList.map UInt8.toNat

/-- block.rt `Mem`, read off the console and the map `q`. -/
def absMem (q : Loop.Quick) (vbase : Nat) (g : Gb P A) : QuickBlock.BMem :=
  { rom := bytes g.cart.rom, rom_lo := q.rom_lo, rom_hi := q.rom_hi,
    boot := if q.boot then bytes g.boot else [], boot_split := decide (0x100 < g.boot.size),
    wram := bytes g.wram, wram_hi := q.wram_hi, hram := bytes g.hram,
    vram := bytes (PpuPort.vram g.ppu), vram_base := vbase, ie := g.ie.toNat }

/-- What `run` needs of the map and the VRAM base so that no address wraps. -/
structure Small (q : Loop.Quick) (vbase : Nat) : Prop where
  lo : q.rom_lo + 16384 < 18446744073709551616
  hi : q.rom_hi + 16384 < 18446744073709551616
  wram : q.wram_hi + 8192 < 18446744073709551616
  vram : vbase + 8192 < 18446744073709551616

theorem listGet_eq {α : Type} (l : List α) (i : Nat) : RatboyModel.Prelude.listGetElem? l i = l[i]? := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i => simpa [RatboyModel.Prelude.listGetElem?] using ih i

theorem byte_at_bytes (b : ByteArray) (i : Nat) :
    QuickBlock.byte_at (bytes b) i = (b.get! i).toNat := by
  show QuickBlock.byte_of (RatboyModel.Prelude.listGetElem? (b.data.toList.map UInt8.toNat) i) = _
  rw [listGet_eq, List.getElem?_map]
  show _ = (b.data[i]!).toNat
  rw [getElem!_def, Array.getElem?_toList]
  cases b.data[i]? <;> rfl

theorem length_bytes (b : ByteArray) : (bytes b).length = b.size := by
  simp [bytes, ByteArray.size]

theorem set_bytes (b : ByteArray) (i : Nat) (v : UInt8) :
    (bytes b).set i v.toNat = bytes (b.set! i v) := by
  unfold bytes
  rw [← List.map_set]
  congr 1
  show _ = (b.data.set! i v).toList
  simp [Array.set!_eq_setIfInBounds]

theorem and_nat (a m : UInt16) : (a &&& m).toNat = Nat.land a.toNat m.toNat := by
  rw [UInt16.toNat_and]; rfl

theorem wram_index_abs (q : Loop.Quick) (vbase : Nat) (g : Gb P A) (s : Small q vbase) (a : UInt16) :
    QuickBlock.wram_index (absMem q vbase g) a.toNat = wram_at q a := by
  unfold QuickBlock.wram_index wram_at
  have h13 : (a &&& 0x1FFF).toNat = Nat.land a.toNat 8191 := and_nat _ _
  have hb : Nat.land a.toNat 8191 ≤ 8191 := Nat.and_le_right
  dsimp only
  rw [h13]
  by_cases h : Nat.land a.toNat 8191 < 4096
  · rw [if_pos h, show Nat.blt (Nat.land a.toNat 8191) 4096 = true by rw [blt_dec]; exact decide_eq_true h]
  · rw [if_neg h, show Nat.blt (Nat.land a.toNat 8191) 4096 = false by rw [blt_dec]; exact decide_eq_false h]
    show QuickBlock.wadd q.wram_hi _ = _
    unfold QuickBlock.wadd
    have := s.wram
    exact Nat.mod_eq_of_lt (by omega)

theorem reads (q : Loop.Quick) (vbase : Nat) (g : Gb P A) (s : Small q vbase) :
    Reads ⟨rd q g⟩ (QuickBlock.mrd (absMem q vbase g)) := by
  intro a
  have lt : ∀ k : UInt16, (a < k) ↔ a.toNat < k.toNat := fun k => UInt16.lt_iff_toNat_lt
  have le : ∀ k : UInt16, (k ≤ a) ↔ k.toNat ≤ a.toNat := fun k => UInt16.le_iff_toNat_le
  show _ = (rd q g a).map UInt8.toNat
  unfold rd QuickBlock.mrd
  simp only [blt_dec, ble_dec, lt, le, ge_iff_le, UInt16.reduceToNat]
  by_cases h1 : a.toNat < 32768
  · rw [if_pos h1, decide_eq_true h1]
    dsimp only
    have bm : QuickBlock.boot_mapped (absMem q vbase g) a.toNat = decide (q.boot = true ∧ a.toNat < g.boot.size ∧
        (¬ 0x100 < g.boot.size ∨ a.toNat < 0x100 ∨ 0x200 ≤ a.toNat)) := by
      unfold QuickBlock.boot_mapped absMem
      dsimp only
      cases q.boot
      · simp [blt_dec]
      · have e : (!decide (256 < g.boot.size)) = decide (g.boot.size ≤ 256) := by
          rw [← decide_not]; exact decide_eq_decide.2 ⟨fun h => by omega, fun h => by omega⟩
        simp [blt_dec, ble_dec, length_bytes, Bool.decide_and, Bool.decide_or, e, Bool.or_assoc]
    rw [bm]
    by_cases hb : q.boot = true ∧ a.toNat < g.boot.size ∧
        (¬ 0x100 < g.boot.size ∨ a.toNat < 0x100 ∨ 0x200 ≤ a.toNat)
    · rw [if_pos hb, decide_eq_true hb]
      show some (QuickBlock.byte_at (if q.boot then bytes g.boot else []) a.toNat) = _
      rw [if_pos hb.1, byte_at_bytes]; rfl
    · rw [if_neg hb, decide_eq_false hb]
      show some (QuickBlock.rom_read (absMem q vbase g) a.toNat) = _
      unfold QuickBlock.rom_read absMem
      dsimp only
      rw [byte_at_bytes, show Nat.land a.toNat 16383 = (a &&& 0x3FFF).toNat from (and_nat a 0x3FFF).symm]
      have h3 : (a &&& 0x3FFF).toNat ≤ 16383 := by rw [and_nat]; exact Nat.and_le_right
      have e : ∀ base, base + 16384 < 18446744073709551616 →
          QuickBlock.wadd base (a &&& 0x3FFF).toNat = base + (a &&& 0x3FFF).toNat := by
        intro base hbase; exact Nat.mod_eq_of_lt (by omega)
      by_cases h4 : a.toNat < 16384
      · rw [show Nat.blt a.toNat 16384 = true by rw [blt_dec]; exact decide_eq_true h4]; dsimp only; rw [if_pos h4, e _ s.lo]; rfl
      · rw [show Nat.blt a.toNat 16384 = false by rw [blt_dec]; exact decide_eq_false h4]; dsimp only; rw [if_neg h4, e _ s.hi]; rfl
  · rw [if_neg h1, decide_eq_false h1]
    dsimp only
    by_cases h2 : 49152 ≤ a.toNat ∧ a.toNat < 65024
    · rw [if_pos (by rw [decide_eq_true h2.1, decide_eq_true h2.2]; rfl),
        decide_eq_true h2.1, decide_eq_true h2.2]
      show some (QuickBlock.byte_at (bytes g.wram) (QuickBlock.wram_index (absMem q vbase g) a.toNat)) = _
      rw [wram_index_abs q vbase g s, byte_at_bytes]; rfl
    · have e2 : (decide (49152 ≤ a.toNat) && decide (a.toNat < 65024)) = false := by
        rw [← Bool.decide_and]; exact decide_eq_false h2
      rw [if_neg (by rw [e2]; exact Bool.false_ne_true), e2]
      dsimp only
      by_cases h3 : 65408 ≤ a.toNat
      · rw [if_pos h3, decide_eq_true h3]
        unfold QuickBlock.mrd_high
        dsimp only
        have be : (a == 0xFFFF) = decide (a.toNat = 65535) := by
          rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt16.toNat_inj]; rfl
        rw [beq_dec, be]
        by_cases h4 : a.toNat = 65535
        · rw [decide_eq_true h4]; rfl
        · rw [decide_eq_false h4]
          show some (QuickBlock.byte_at (bytes g.hram) (a.toNat - 65408)) = some (g.hram.get! (a - 0xFF80).toNat).toNat
          rw [byte_at_bytes, UInt16.toNat_sub_of_le a 0xFF80 ((le _).2 h3)]; rfl
      · rw [if_neg h3, decide_eq_false h3]; rfl

/-- The one law of the PPU port `run` uses: VRAM written is VRAM read back. -/
def VramPut (P : Type) [LibPpu P] : Prop :=
  ∀ (p : P) (b : ByteArray), PpuPort.vram (PpuPort.set_vram p b) = b

theorem write_abs (law : VramPut P) (q : Loop.Quick) (vbase : Nat) (g : Gb P A) (s : Small q vbase)
    (a : UInt16) (v : UInt8) (hw : a.toNat < 65024 ∨ 65408 ≤ a.toNat) :
    absMem q vbase (wr q vbase g a v) = QuickBlock.mwr (absMem q vbase g) a.toNat v.toNat := by
  have lt : ∀ k : UInt16, (a < k) ↔ a.toNat < k.toNat := fun k => UInt16.lt_iff_toNat_lt
  unfold wr QuickBlock.mwr
  simp only [blt_dec, lt, UInt16.reduceToNat]
  by_cases h1 : a.toNat < 40960
  · rw [if_pos h1, decide_eq_true h1]
    have e : QuickBlock.wadd vbase (Nat.land a.toNat 8191) = vbase + (a &&& 0x1FFF).toNat := by
      rw [and_nat]
      have : Nat.land a.toNat 8191 ≤ 8191 := Nat.and_le_right
      have := s.vram
      exact Nat.mod_eq_of_lt (show _ from (by show vbase + Nat.land a.toNat 8191 < _; omega))
    show absMem q vbase _ = { absMem q vbase g with
      vram := (bytes (PpuPort.vram g.ppu)).set (QuickBlock.wadd vbase (Nat.land a.toNat 8191)) v.toNat }
    rw [e, set_bytes]
    unfold absMem
    dsimp only
    rw [law]
  · rw [if_neg h1, decide_eq_false h1]
    dsimp only
    by_cases h2 : a.toNat < 65024
    · rw [if_pos h2, decide_eq_true h2]
      show absMem q vbase _ = { absMem q vbase g with
        wram := (bytes g.wram).set (QuickBlock.wram_index (absMem q vbase g) a.toNat) v.toNat }
      rw [wram_index_abs q vbase g s, set_bytes]; rfl
    · rw [if_neg h2, decide_eq_false h2]
      have e : (a - 0xFF80).toNat = a.toNat - 65408 := by
        have : 65408 ≤ a.toNat := by omega
        rw [UInt16.toNat_sub_of_le a 0xFF80 (by rw [UInt16.le_iff_toNat_le]; exact this)]; rfl
      show absMem q vbase _ = { absMem q vbase g with
        hram := (bytes g.hram).set (a.toNat - 65408) v.toNat }
      rw [← e, set_bytes]; rfl

/-! ## The writes of an accepted instruction are writable ones -/

/-- `B`, remembering what was written. -/
def logged {M : Type} (B : Block.Bus M) : Block.Bus (M × List (UInt16 × UInt8)) :=
  ⟨fun s => B.rd s.1, fun s a d => (B.wr s.1 a d, s.2 ++ [(a, d)])⟩

def Ok (a : UInt16) : Prop := a.toNat < 65024 ∨ 65408 ≤ a.toNat

theorem apply_logged {M : Type} (B : Block.Bus M) (w : List (UInt16 × UInt8))
    (s : M × List (UInt16 × UInt8)) :
    (Block.apply_writes (logged B) s w).2 = s.2 ++ w := by
  induction w generalizing s with
  | nil => simp [Block.apply_writes]
  | cons x w ih =>
    show (Block.apply_writes (logged B) ((logged B).wr s x.1 x.2) w).2 = _
    rw [ih]; simp [logged]

theorem busRun_logged {M : Type} (B : Block.Bus M) (v : Bool) (n : Nat) :
    ∀ (irqs : Nat → Irq) (x y : Cpu × (M × List (UInt16 × UInt8))),
      Block.busRun (logged B) v irqs n x = some y → (∀ w ∈ x.2.2, Ok w.1) → ∀ w ∈ y.2.2, Ok w.1 := by
  induction n with
  | zero => intro irqs x y h hx; cases h; exact hx
  | succ n ih =>
    intro irqs x y h hx
    unfold Block.busRun at h
    have step : ∀ z, Block.busStep (logged B) v (irqs 0) x = some z → ∀ w ∈ z.2.2, Ok w.1 := by
      intro z hz
      unfold Block.busStep at hz
      split at hz
      · split at hz
        · cases hz; exact hx
        · cases hz
      · rename_i a d _
        split at hz
        · rename_i hw
          cases hz
          intro w hmem
          rcases List.mem_append.1 hmem with m | m
          · exact hx w m
          · rw [List.mem_singleton] at m
            subst m
            have r := writable_ranges a (writable_true v a hw)
            show a.toNat < 65024 ∨ 65408 ≤ a.toNat
            omega
        · cases hz
      · cases hz; exact hx
    split at h
    · rename_i z hz
      split at h
      · exact ih _ z y h (step z hz)
      · cases h
    · cases h

theorem exec_writes_ok {M : Type} (B : Block.Bus M) (s : M) (v : Bool) (c c' : Cpu) (p : Plan)
    (op : UInt8) (hhb : c.halt_bug = false) (hop : B.rd s c.pc = some op)
    (hex : exec ⟨B.rd s⟩ c { vram := v } op = (c', p, true)) : ∀ w ∈ p.writes, Ok w.1 := by
  have h := (Block.block_eq (logged B) v (fun _ => ⟨0⟩) (s, []) c c' p op hhb
    (fun h => absurd h.2 (show ¬((0 &&& 0x1F : UInt8) != 0) = true by decide)) hop hex).2
  have := busRun_logged B v p.n _ _ _ h (fun w m => nomatch m)
  intro w m
  refine this w ?_
  rw [apply_logged]; simpa using m

/-! ## The loop -/

theorem apply_abs (law : VramPut P) (q : Loop.Quick) (vbase : Nat) (g : Gb P A) (s : Small q vbase)
    (p : Plan) (hl : p.writes.length ≤ 2) (hw : ∀ w ∈ p.writes, Ok w.1) :
    absMem q vbase (Block.apply_writes (CaseBlock.bus q vbase) g p.writes) =
      QuickBlockRun.apply_writes (absP p).count (absP p) (absMem q vbase g) := by
  have step : ∀ (g : Gb P A) (a : UInt16) (v : UInt8), Ok a →
      absMem q vbase (wr q vbase g a v) = QuickBlock.mwr (absMem q vbase g) a.toNat v.toNat :=
    fun g a v h => write_abs law q vbase g s a v h
  obtain ⟨n, w, vr⟩ := p
  match w, hl, hw with
  | [], _, _ => rfl
  | [x], _, hw => exact step g x.1 x.2 (hw x (by simp))
  | [x, y], _, hw =>
    show absMem q vbase (wr q vbase (wr q vbase g x.1 x.2) y.1 y.2) = _
    rw [step _ y.1 y.2 (hw y (by simp)), step _ x.1 x.2 (hw x (by simp))]
    rfl
  | _ :: _ :: _ :: _, hl, _ => exact absurd hl (by simp)

def absS (q : Loop.Quick) (vbase : Nat) (s : St P A) : QuickBlockRun.RunSt :=
  { cpu := abs s.c, mem := absMem q vbase s.g, ticks := s.ticks.toNat, cycles := s.cycles.toNat,
    count := s.count.toNat }

def absX (e : Env) : QuickBlockRun.RunCtx :=
  { mt := e.mt.toNat, limit := e.limit.toNat, room := e.room.toNat, pending := e.pending.toNat,
    single := e.single, dmg := e.dmg, vram_until := e.vu.toNat }

theorem abs_restore (a b : Cpu) : abs (restore a b) = QuickBlockRun.restore (abs a) (abs b) := rfl

theorem abs_finalize (c : Cpu) : abs (finalize c) = QuickBlockRun.finished (abs c) := rfl

theorem abs_may_hit_oam (c : Cpu) : may_hit_oam c = QuickBlockRun.may_hit_oam (abs c) := by
  have h : ∀ v : UInt16, near_oam v = QuickLib.near_oam v.toNat := by
    intro v
    unfold near_oam QuickLib.near_oam
    rw [blt_dec]
    apply decide_eq_decide.2
    rw [UInt16.lt_iff_toNat_lt, UInt16.toNat_sub]
    have := v.toNat_lt
    simp only [UInt16.reduceToNat]
    exact ⟨fun h => by omega, fun h => by omega⟩
  unfold may_hit_oam QuickBlockRun.may_hit_oam
  simp only [h]
  have pr : ∀ x y : UInt8, (Block.pair x y).toNat = Spec.Alu.pair x.toNat y.toNat := by
    intro x y
    exact pair_q x y
  simp only [pr]
  rfl

/-- An accepted instruction, in both. -/
theorem accept_abs (law : VramPut P) (q : Loop.Quick) (vbase : Nat) (e : Env) (st : St P A)
    (s : Small q vbase) (c' : Cpu) (p : Plan) (hn : p.n ≤ 6) (hl : p.writes.length ≤ 2)
    (hw : ∀ w ∈ p.writes, Ok w.1) :
    absS q vbase (st.accept q vbase e c' p) =
      QuickBlockRun.committed (absX e) (absS q vbase st) (abs c') (absP p) := by
  have n64 : (UInt64.ofNat p.n).toNat = p.n := UInt64.toNat_ofNat_of_lt' (by
    have : p.n < 2 ^ 64 := by omega
    exact this)
  unfold St.accept absS QuickBlockRun.committed absX
  dsimp only
  rw [apply_abs law q vbase st.g s p hl hw]
  simp only [UInt64.toNat_add, UInt64.toNat_mul, n64, QuickBlock.wadd]
  rfl

/-- **The loop of `CaseBlock.blk` is the specification's.** -/
theorem run_loop_link (law : VramPut P) (q : Loop.Quick) (vbase : Nat) (e : Env) (s : Small q vbase)
    (hlim : e.limit.toNat + 5 * e.mt.toNat < 18446744073709551616) :
    ∀ (fuel : Nat) (st : St P A), st.c.halt_bug = false →
      absS q vbase (CaseBlock.run_loop q vbase e fuel st) =
        QuickBlockRun.run_loop fuel (absX e) (absS q vbase st) := by
  intro fuel
  induction fuel with
  | zero => intro st _; rfl
  | succ fuel ih =>
    intro st hhb
    have key : ∀ (next : St P A) (more : Bool) (out : St P A),
        QuickBlockRun.turn (absX e) (absS q vbase st) = { state := absS q vbase next, more := more } →
        out = (if more then CaseBlock.run_loop q vbase e fuel next else next) →
        next.c.halt_bug = false →
        absS q vbase out = QuickBlockRun.run_loop (fuel + 1) (absX e) (absS q vbase st) := by
      intro next more out ht ho hb
      show _ = (match (QuickBlockRun.turn (absX e) (absS q vbase st)).more with
        | true => QuickBlockRun.run_loop fuel (absX e) (QuickBlockRun.turn (absX e) (absS q vbase st)).state
        | false => (QuickBlockRun.turn (absX e) (absS q vbase st)).state)
      rw [ht, ho]
      cases more
      · rfl
      · exact ih next hb
    have stop : ∀ out : St P A, out = st →
        QuickBlockRun.turn (absX e) (absS q vbase st) = { state := absS q vbase st, more := false } →
        absS q vbase out = QuickBlockRun.run_loop (fuel + 1) (absX e) (absS q vbase st) :=
      fun out ho ht => key st false out ht ho hhb
    have w6 : (st.cycles + 6).toNat = QuickBlock.wadd st.cycles.toNat 6 := by
      rw [UInt64.toNat_add]; rfl
    have pend : Nat.beq e.pending.toNat 0 = (e.pending == 0) := by
      rw [beq_dec, Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq, ← UInt8.toNat_inj]; rfl
    have bl : QuickBlockRun.blocked (absX e) (absS q vbase st) =
        (((st.c.ime && e.pending != 0) || decide (st.ticks ≥ e.limit) || decide (st.cycles + 6 > e.room)) ||
          (e.dmg && may_hit_oam st.c)) := by
      simp only [QuickBlockRun.blocked, absX, absS]
      try dsimp only
      rw [abs_may_hit_oam, pend, ble_dec, blt_dec, ← w6]
      simp only [ge_iff_le, gt_iff_lt, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
      rfl
    have turn_stop : QuickBlockRun.blocked (absX e) (absS q vbase st) = true →
        QuickBlockRun.turn (absX e) (absS q vbase st) = { state := absS q vbase st, more := false } := by
      intro h; simp only [QuickBlockRun.turn]; rw [h]; rfl
    by_cases h1 : ((st.c.ime && e.pending != 0) || decide (st.ticks ≥ e.limit) ||
        decide (st.cycles + 6 > e.room)) = true
    · refine stop _ ?_ (turn_stop (by rw [bl, h1]; rfl))
      unfold CaseBlock.run_loop; rw [if_pos h1]
    by_cases h2 : (e.dmg && may_hit_oam st.c) = true
    · refine stop _ ?_ (turn_stop (by rw [bl, h2, Bool.or_true]))
      unfold CaseBlock.run_loop; rw [if_neg h1, if_pos h2]
    have nb : QuickBlockRun.blocked (absX e) (absS q vbase st) = false := by
      rw [bl, Bool.eq_false_iff.2 h1, Bool.eq_false_iff.2 h2]; rfl
    have hr := reads q vbase st.g s
    have rdpc : QuickBlock.mrd (absS q vbase st).mem (absS q vbase st).cpu.pc =
        (rd q st.g st.c.pc).map UInt8.toNat := hr st.c.pc
    have turn_eq : QuickBlockRun.turn (absX e) (absS q vbase st) =
        QuickBlockRun.turn_op (absX e) (absS q vbase st) ((rd q st.g st.c.pc).map UInt8.toNat) := by
      simp only [QuickBlockRun.turn]; rw [nb, ← rdpc]
    cases hop : rd q st.g st.c.pc with
    | none =>
      refine stop _ ?_ (by rw [turn_eq, hop]; rfl)
      unfold CaseBlock.run_loop; rw [if_neg h1, if_neg h2, hop]
    | some op =>
      have lt' : st.ticks.toNat < e.limit.toNat := by
        have : ¬ st.ticks ≥ e.limit := fun h => h1 (by simp [h])
        rw [ge_iff_le, UInt64.le_iff_toNat_le] at this; omega
      have m5 : (e.mt * 5).toNat = e.mt.toNat * 5 := by
        rw [UInt64.toNat_mul]; show (_ * 5) % _ = _; omega
      have lastn : (st.ticks + e.mt * 5).toNat =
          QuickBlockRun.last_at (absX e) (absS q vbase st) := by
        simp only [QuickBlockRun.last_at, absX, absS, QuickBlock.wadd]
        try dsimp only
        rw [UInt64.toNat_add, UInt64.toNat_mul]; rfl
      have lastv : (st.ticks + e.mt * 5).toNat = st.ticks.toNat + e.mt.toNat * 5 := by
        rw [UInt64.toNat_add, m5]; omega
      generalize hres : exec ⟨rd q st.g⟩ st.c { vram := decide (st.ticks + e.mt * 5 < e.vu) } op = r
      have tr : QuickBlockRun.tried (absX e) (absS q vbase st) op.toNat = absR r := by
        rw [← hres]
        have v : Nat.blt (QuickBlockRun.last_at (absX e) (absS q vbase st)) (absX e).vram_until =
            decide (st.ticks + e.mt * 5 < e.vu) := by
          rw [← lastn, blt_dec]
          exact decide_eq_decide.2 UInt64.lt_iff_toNat_lt.symm
        simp only [QuickBlockRun.tried]
        rw [v]
        exact (exec_link (m := ⟨rd q st.g⟩) hr st.c { vram := decide (st.ticks + e.mt * 5 < e.vu) } rfl op).symm
      have sh := exec_sh ⟨rd q st.g⟩ st.c { vram := decide (st.ticks + e.mt * 5 < e.vu) } op
        (by show (0 : Nat) ≤ 6; omega)
      have wl := exec_wl ⟨rd q st.g⟩ st.c { vram := decide (st.ticks + e.mt * 5 < e.vu) } op rfl
      have pos := exec_pos ⟨rd q st.g⟩ st.c { vram := decide (st.ticks + e.mt * 5 < e.vu) } op
      have wok : r.2.2 = true → ∀ w ∈ r.2.1.writes, Ok w.1 := by
        intro hk
        exact exec_writes_ok (CaseBlock.bus q vbase) st.g (decide (st.ticks + e.mt * 5 < e.vu))
          st.c r.1 r.2.1 op hhb hop (by show exec ⟨rd q st.g⟩ _ _ _ = _; rw [hres, ← hk])
      rw [hres] at sh wl pos
      have acc : r.2.2 = true → QuickBlockRun.committed (absX e) (absS q vbase st) (abs r.1) (absP r.2.1) =
          absS q vbase (st.accept q vbase e r.1 r.2.1) := fun hk =>
        (accept_abs law q vbase e st s r.1 r.2.1 sh.2 wl (wok hk)).symm
      have hb' : (st.accept q vbase e r.1 r.2.1).c.halt_bug = false := sh.1.trans hhb
      have top : CaseBlock.run_loop q vbase e (fuel + 1) st =
          (let next := st.accept q vbase e r.1 r.2.1
           if decide (st.ticks + e.mt * 5 ≥ e.limit) then
             if (!r.2.2) || decide (st.ticks + (UInt64.ofNat r.2.1.n - 1) * e.mt ≥ e.limit) then st
             else if e.single then next else CaseBlock.run_loop q vbase e fuel next
           else
             if !r.2.2 then { st with c := restore st.c r.1 }
             else if e.single then next else CaseBlock.run_loop q vbase e fuel next) := by
        rw [CaseBlock.run_loop, if_neg h1, if_neg h2, hop]
        dsimp only
        rw [hres]
      have go : ∀ out : St P A, r.2.2 = true →
          out = (if e.single then st.accept q vbase e r.1 r.2.1
            else CaseBlock.run_loop q vbase e fuel (st.accept q vbase e r.1 r.2.1)) →
          QuickBlockRun.turn (absX e) (absS q vbase st) =
            QuickBlockRun.decided (absX e) (absS q vbase st) true (abs r.1) (absP r.2.1) →
          absS q vbase out = QuickBlockRun.run_loop (fuel + 1) (absX e) (absS q vbase st) := by
        intro out hk ho ht
        refine key (st.accept q vbase e r.1 r.2.1) (!e.single) out ?_ ?_ hb'
        · rw [ht]; simp only [QuickBlockRun.decided]; (try dsimp only); rw [acc hk]; rfl
        · rw [ho]; cases e.single <;> rfl
      have near : Nat.ble (absX e).limit (QuickBlockRun.last_at (absX e) (absS q vbase st)) =
          decide (st.ticks + e.mt * 5 ≥ e.limit) := by
        rw [← lastn, ble_dec]
        exact decide_eq_decide.2 (by rw [ge_iff_le, UInt64.le_iff_toNat_le]; rfl)
      rw [hop] at turn_eq
      have turn_r : QuickBlockRun.turn (absX e) (absS q vbase st) =
          (match decide (st.ticks + e.mt * 5 ≥ e.limit) with
            | true => QuickBlockRun.near_turn (absX e) (absS q vbase st) (absR r)
            | false => QuickBlockRun.far_turn (absX e) (absS q vbase st) (absR r)) := by
        rw [turn_eq, ← near, ← tr]; rfl
      by_cases hn : st.ticks + e.mt * 5 ≥ e.limit
      · rw [decide_eq_true hn] at turn_r
        dsimp only at turn_r
        have nok : QuickBlockRun.near_ok (absX e).limit (absS q vbase st).ticks (absX e).mt (absR r) =
            !((!r.2.2) || decide (st.ticks + (UInt64.ofNat r.2.1.n - 1) * e.mt ≥ e.limit)) := by
          simp only [QuickBlockRun.near_ok]
          show (!((!r.2.2) || Nat.ble e.limit.toNat (st.ticks.toNat + (r.2.1.n - 1) * e.mt.toNat))) = _
          cases hk : r.2.2
          · rfl
          have p1 := pos hk
          have n6 := sh.2
          have n64 : (UInt64.ofNat r.2.1.n).toNat = r.2.1.n := UInt64.toNat_ofNat_of_lt' (by
            have : r.2.1.n < 2 ^ 64 := by omega
            exact this)
          have sub : (UInt64.ofNat r.2.1.n - 1).toNat = r.2.1.n - 1 := by
            rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, n64]; exact p1), n64]; rfl
          have le5 : (r.2.1.n - 1) * e.mt.toNat ≤ 5 * e.mt.toNat := Nat.mul_le_mul_right _ (by omega)
          have v : (st.ticks + (UInt64.ofNat r.2.1.n - 1) * e.mt).toNat =
              st.ticks.toNat + (r.2.1.n - 1) * e.mt.toNat := by
            rw [UInt64.toNat_add, UInt64.toNat_mul, sub]
            generalize (r.2.1.n - 1) * e.mt.toNat = k at le5 ⊢
            omega
          have d : Nat.ble e.limit.toNat (st.ticks.toNat + (r.2.1.n - 1) * e.mt.toNat) =
              decide (st.ticks + (UInt64.ofNat r.2.1.n - 1) * e.mt ≥ e.limit) := by
            rw [ble_dec, ← v]
            exact decide_eq_decide.2 (by rw [ge_iff_le, UInt64.le_iff_toNat_le])
          rw [d]
        simp only [QuickBlockRun.near_turn] at turn_r
        rw [nok] at turn_r
        rw [top]
        dsimp only
        rw [if_pos (decide_eq_true hn)]
        cases hb : ((!r.2.2) || decide (st.ticks + (UInt64.ofNat r.2.1.n - 1) * e.mt ≥ e.limit)) with
        | true =>
          rw [hb] at turn_r
          exact stop _ rfl turn_r
        | false =>
          rw [hb] at turn_r
          have hk : r.2.2 = true := by
            cases h : r.2.2
            · rw [h] at hb; exact absurd hb (by simp)
            · rfl
          exact go _ hk rfl turn_r
      · rw [decide_eq_false hn] at turn_r
        dsimp only at turn_r
        simp only [QuickBlockRun.far_turn, QuickBlockRun.far_cpu] at turn_r
        rw [top]
        dsimp only
        rw [if_neg (by rw [decide_eq_false hn]; exact Bool.false_ne_true)]
        cases hk : r.2.2 with
        | true =>
          have a : (absR r).ok = true := hk
          rw [a] at turn_r
          exact go _ hk rfl turn_r
        | false =>
          have a : (absR r).ok = false := hk
          rw [a] at turn_r
          refine key { st with c := restore st.c r.1 } false _ ?_ rfl ?_
          · rw [turn_r]; rfl
          · show r.1.halt_bug = false
            exact sh.1.trans hhb

/-- The loop leaves the counters alone: they are added at the end. -/
theorem run_loop_counters (q : Loop.Quick) (vbase : Nat) (e : Env) :
    ∀ (fuel : Nat) (st : St P A),
      (CaseBlock.run_loop q vbase e fuel st).g.counters = st.g.counters := by
  intro fuel
  induction fuel with
  | zero => intro st; rfl
  | succ fuel ih =>
    intro st
    have a : ∀ c p, (st.accept q vbase e c p).g.counters = st.g.counters :=
      fun c p => apply_writes_counters q vbase p.writes st.g
    unfold CaseBlock.run_loop
    repeat' (first | split | (dsimp only))
    all_goals first | rfl | exact a _ _ | exact (ih _).trans (a _ _)

/-- `run`'s entry test. -/
def enters (c : Cpu) : Bool := !(c.phase != .fetch || c.halt_bug)

/-- **`CaseBlock.blk` is the specification's `run`**: entry, loop, and the CPU and counters left. -/
theorem blk_link (law : VramPut P) (q : Loop.Quick) (g : Gb P A) (mt limit room : UInt64)
    (pending : UInt8) (single : Bool) (s : Small q (vram_base g))
    (hlim : limit.toNat + 5 * mt.toNat < 18446744073709551616) :
    let e := env q g mt limit room pending single
    let init : St P A := ⟨g.cpu, g, g.counters.ticks, 0, 0⟩
    let out := if enters g.cpu then CaseBlock.run_loop q (vram_base g) e 100000 init else init
    blk q g mt limit room pending single = (if enters g.cpu then finish_run g out else (0, g)) ∧
    absS q (vram_base g) out =
      QuickBlockRun.entered (enters g.cpu) (absX e) (absS q (vram_base g) init) ∧
    abs (finish_run g out).2.cpu = QuickBlockRun.left_of out.count.toNat (abs out.c) ∧
    (finish_run g out).2.counters.cycles.toNat =
      QuickBlockRun.added_to out.count.toNat g.counters.cycles.toNat
        (if 0 < out.count then out.cycles.toNat else 0) := by
  intro e init out
  have pos : (0 < out.count) ↔ 0 < out.count.toNat := UInt64.lt_iff_toNat_lt
  have kept : out.g.counters = g.counters := by
    unfold out
    split
    · exact run_loop_counters q (vram_base g) e 100000 init
    · rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · show blk q g mt limit room pending single = _
    unfold blk out enters
    cases h : (g.cpu.phase != .fetch || g.cpu.halt_bug)
    · rfl
    · rfl
  · unfold out
    cases h : enters g.cpu
    · rfl
    · have hhb : g.cpu.halt_bug = false := by
        unfold enters at h
        cases hb : g.cpu.halt_bug
        · rfl
        · rw [hb, Bool.or_true] at h; exact absurd h (by decide)
      exact run_loop_link law q (vram_base g) e s hlim 100000 init hhb
  · unfold finish_run; simp only [QuickBlockRun.left_of]
    by_cases h : 0 < out.count
    · rw [if_pos h, show Nat.blt 0 out.count.toNat = true by rw [blt_dec]; exact decide_eq_true (pos.1 h)]
      exact abs_finalize _
    · rw [if_neg h, show Nat.blt 0 out.count.toNat = false by
        rw [blt_dec]; exact decide_eq_false (fun c => h (pos.2 c))]
  · unfold finish_run; simp only [QuickBlockRun.added_to]
    by_cases h : 0 < out.count
    · rw [if_pos h, if_pos h, show Nat.blt 0 out.count.toNat = true by
        rw [blt_dec]; exact decide_eq_true (pos.1 h)]
      exact UInt64.toNat_add _ _
    · rw [if_neg h, if_neg h, show Nat.blt 0 out.count.toNat = false by
        rw [blt_dec]; exact decide_eq_false (fun c => h (pos.2 c))]
      exact congrArg (fun c => c.cycles.toNat) kept

end Ratboy.Quick.LinkBlock
