/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.LinkFrame
import RatboyModel.Quick.Final
import RatboyModel.Quick.Assembly
import RatboyModel.Ppu.QuickDma
import RatboyModel.Ppu.QuickBulk
import RatboyModel.Ppu.GoodPpu
/-! # More frame lemmas: the picture switch, the power latch, the PPU under a quick M-cycle -/

namespace Ratboy.Quick.LinkFrame2

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Quick.Behind Ratboy.Quick.Lib Ratboy.Quick.Loop
open Ratboy.Quick.LinkStep (U)
open Ratboy.Quick.LinkFrame (K k_of_eq)

/-! ## R4: the state `behind_cycle`'s body starts from -/

theorem tail_flush (l : Lag) (g : U) :
    Assembly.tail g = { Assembly.tail (apu_flush l g).2 with apu := (Assembly.tail g).apu } := by
  unfold apu_flush
  dsimp only
  split <;> rfl

theorem pre_real (chunk : Bool) (q : Loop.Quick) (g : U)
    (hc : q.lag.synced.toNat ≤ q.lag.cart_at.toNat ∧ q.lag.cart_at.toNat ≤ g.counters.ticks.toNat) :
    LinkStep.pre chunk q g =
      { Assembly.real chunk q.lag g with apu := (LinkStep.pre chunk q g).apu } := by
  have s : Assembly.real chunk q.lag g =
      Assembly.tail (apu_flush (sync chunk q.lag g).1 (sync chunk q.lag g).2).2 := by
    rw [← Final.settle_real chunk q g hc]
    unfold Loop.settle Assembly.tail
    dsimp only
    rw [Final.sync_cart chunk q.lag g hc]
  have p : LinkStep.pre chunk q g = Assembly.tail
      (if touches_apu (sync chunk q.lag g).2 then
        apu_flush (sync chunk q.lag g).1 (sync chunk q.lag g).2 else sync chunk q.lag g).2 := by
    unfold LinkStep.pre LinkStep.pre_of LinkStep.flushPart Assembly.tail
    dsimp only
    rw [Final.sync_cart chunk q.lag g hc]
  rw [s, p]
  generalize sync chunk q.lag g = r
  cases touches_apu r.2
  · exact tail_flush r.1 r.2
  · rfl

/-! ## R5: `ly_time` is bounded while the LCD is on -/

theorem ly_bound (u : Ratboy.Ppu.Unit) (g : Ratboy.Ppu.GoodPpu.Good u) (room : u.ppu.cc.toNat < 2 ^ 60)
    (on : (u.ppu.lcdc &&& 0x80 == 0) = false) : u.ppu.ly_time.toNat < 2 ^ 63 := by
  have s := ((g.2 room).tm on).soon
  have n : Ratboy.Ppu.CatchUp.stepN u.ppu.toCore ≤ 2 := by
    unfold Ratboy.Ppu.CatchUp.stepN; split <;> omega
  have c : u.ppu.toCore.cc.toNat < 2 ^ 60 := room
  show u.ppu.toCore.ly_time.toNat < 2 ^ 63
  omega

/-- `ly_bound` in the forms of `LinkLib.vram_until_link` and `LinkMachine.Fits.ly_time`. -/
theorem ly_bound_fits (u : Ratboy.Ppu.Unit) (g : Ratboy.Ppu.GoodPpu.Good u)
    (room : u.ppu.cc.toNat < 2 ^ 60) :
    LibPpu.render u = false → (Behind.QuickPpu.lcdc u &&& 0x80 == 0) = false →
      (LibPpu.ly_time u).toNat < 2 ^ 63 :=
  fun _ on => ly_bound u g room on

/-! ## R6: the PPU after a quick M-cycle or a block -/

theorem set_vram_keeps (u : Ratboy.Ppu.Unit) (b : ByteArray) :
    LibPpu.render (PpuPort.set_vram u b) = LibPpu.render u ∧
    Behind.QuickPpu.lcdc (PpuPort.set_vram u b) = Behind.QuickPpu.lcdc u ∧
    LibPpu.ly_time (PpuPort.set_vram u b) = LibPpu.ly_time u ∧
    DmaPpu.hdma_enabled (PpuPort.set_vram u b) = DmaPpu.hdma_enabled u ∧
    DmaPpu.cc (PpuPort.set_vram u b) = DmaPpu.cc u :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem write_ppu (q : Loop.Quick) (g : U) (a : UInt16) (v : UInt8) :
    (quick_write_t q g a v).2.2.ppu = g.ppu ∨
      ∃ b, (quick_write_t q g a v).2.2.ppu = PpuPort.set_vram g.ppu b := by
  have key : ∀ q' g', quick_write q g a v = some (q', g') →
      g'.ppu = g.ppu ∨ ∃ b, g'.ppu = PpuPort.set_vram g.ppu b := by
    intro q' g' h
    unfold quick_write at h
    split at h
    · cases h; exact Or.inl rfl
    split at h
    · cases h; exact Or.inl rfl
    split at h
    · cases h; exact Or.inr ⟨_, rfl⟩
    split at h
    · dsimp only at h
      have e := LinkFrame.cart_sync_eq q.lag g
      generalize cart_sync q.lag g = s at h e
      obtain ⟨l, k⟩ := s
      dsimp only at h e
      have kp : k.ppu = g.ppu := by rw [e]
      cases h; exact Or.inl kp
    · cases h
  unfold quick_write_t
  cases h : quick_write q g a v with
  | none => exact Or.inl rfl
  | some r => exact key r.1 r.2 h

theorem read_ppu (q : Loop.Quick) (g : U) (a : UInt16) : (quick_read_t q g a).2.2.ppu = g.ppu := by
  unfold quick_read_t
  split
  · split <;> rfl
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · dsimp only
    rw [LinkFrame.cart_sync_eq]
  split
  · rfl
  split <;> rfl

theorem done_ppu (g : U) (fetch : Bool) (d : UInt8) (m : UInt64)
    (h : DmaPpu.hdma_enabled g.ppu = false) : (quick_done g fetch d m).ppu = g.ppu := by
  unfold quick_done
  dsimp only
  obtain ⟨c, hd, p, e, k⟩ := LinkFrame.complete_eq { g with counters := { g.counters with
    cycles := g.counters.cycles + 1,
    instructions := if fetch = true then g.counters.instructions + 1 else g.counters.instructions } } d
  rw [e, k h]

theorem qc_ppu (q : Loop.Quick) (g : U) (m : UInt64) (h : DmaPpu.hdma_enabled g.ppu = false) :
    ∃ b, (Loop.quick_cycle q g m).2.2.ppu = g.ppu ∨
      (Loop.quick_cycle q g m).2.2.ppu = PpuPort.set_vram g.ppu b := by
  have key : (Loop.quick_cycle q g m).2.2.ppu = g.ppu ∨
      ∃ b, (Loop.quick_cycle q g m).2.2.ppu = PpuPort.set_vram g.ppu b := by
    have dn : ∀ (g' : U) (fetch : Bool) (d : UInt8),
        (g'.ppu = g.ppu ∨ ∃ b, g'.ppu = PpuPort.set_vram g.ppu b) →
        ((quick_done g' fetch d m).ppu = g.ppu ∨
          ∃ b, (quick_done g' fetch d m).ppu = PpuPort.set_vram g.ppu b) := by
      intro g' fetch d x
      have h' : DmaPpu.hdma_enabled g'.ppu = false := by
        cases x with
        | inl x => rw [x]; exact h
        | inr x => obtain ⟨b, x⟩ := x; rw [x]; exact h
      rw [done_ppu g' fetch d m h']
      exact x
    unfold Loop.quick_cycle
    split
    · exact Or.inl rfl
    split
    · rename_i a _
      have f := read_ppu q g a
      generalize quick_read_t q g a = s at f ⊢
      obtain ⟨r, q', g'⟩ := s
      dsimp only at f ⊢
      cases r with
      | none => exact Or.inl f
      | some d =>
        dsimp only
        split
        · exact Or.inl f
        · exact dn _ _ _ (Or.inl f)
    · rename_i a v _
      have f := write_ppu q g a v
      generalize quick_write_t q g a v = s at f ⊢
      obtain ⟨ok, q', g'⟩ := s
      dsimp only at f ⊢
      cases ok
      · exact f
      · exact dn _ _ _ f
    · exact dn _ _ _ (Or.inl rfl)
  cases key with
  | inl x => exact ⟨ByteArray.empty, Or.inl x⟩
  | inr x => obtain ⟨b, x⟩ := x; exact ⟨b, Or.inr x⟩

/-- A block's console has the PPU and power latch of one that differs from `g` in the stores only
(or is `g`). -/
theorem blk_wrote (q : Loop.Quick) (g : U) (mt limit room : UInt64) (pending : UInt8) (single : Bool) :
    ∃ g1 : U, (LinkGbStep.Wrote g g1 ∨ g1 = g) ∧
      (CaseBlock.blk q g mt limit room pending single).2.ppu = g1.ppu ∧
      (CaseBlock.blk q g mt limit room pending single).2.powered = g1.powered := by
  have w0 : LinkGbStep.Wrote g g := by unfold LinkGbStep.Wrote; rfl
  unfold CaseBlock.blk
  try dsimp only
  split
  · exact ⟨g, Or.inr rfl, rfl, rfl⟩
  · have o := LinkGbStep.wrote_loop q (CaseBlock.vram_base g)
      (CaseBlock.env q g mt limit room pending single) g 100000 ⟨g.cpu, g, g.counters.ticks, 0, 0⟩ w0
    generalize CaseBlock.run_loop q (CaseBlock.vram_base g)
      (CaseBlock.env q g mt limit room pending single) 100000 ⟨g.cpu, g, g.counters.ticks, 0, 0⟩ = s at o ⊢
    refine ⟨s.g, Or.inl o, ?_⟩
    unfold CaseBlock.finish_run
    split <;> exact ⟨rfl, rfl⟩

theorem blk_ppu (q : Loop.Quick) (g : U) (mt limit room : UInt64) (pending : UInt8) (single : Bool) :
    ∃ b, (CaseBlock.blk q g mt limit room pending single).2.ppu = PpuPort.set_vram g.ppu b ∨
      (CaseBlock.blk q g mt limit room pending single).2.ppu = g.ppu := by
  obtain ⟨g1, w, p, -⟩ := blk_wrote q g mt limit room pending single
  cases w with
  | inl w =>
    unfold LinkGbStep.Wrote at w
    have e : g1.ppu = PpuPort.set_vram g.ppu g1.ppu.ppu.vram := congrArg (fun x : U => x.ppu) w
    exact ⟨_, Or.inl (p.trans e)⟩
  | inr w => exact ⟨ByteArray.empty, Or.inr (p.trans (congrArg (fun x : U => x.ppu) w))⟩

/-- The five PPU readings the loop takes. -/
def SamePpu (p p' : Ratboy.Ppu.Unit) : Prop :=
  LibPpu.render p' = LibPpu.render p ∧ Behind.QuickPpu.lcdc p' = Behind.QuickPpu.lcdc p ∧
    LibPpu.ly_time p' = LibPpu.ly_time p ∧ DmaPpu.hdma_enabled p' = DmaPpu.hdma_enabled p ∧
    DmaPpu.cc p' = DmaPpu.cc p

theorem qc_same_ppu (q : Loop.Quick) (g : U) (m : UInt64) (h : DmaPpu.hdma_enabled g.ppu = false) :
    SamePpu g.ppu (Loop.quick_cycle q g m).2.2.ppu := by
  obtain ⟨b, e | e⟩ := qc_ppu q g m h <;> rw [e]
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact set_vram_keeps _ _

theorem blk_same_ppu (q : Loop.Quick) (g : U) (mt limit room : UInt64) (pending : UInt8) (single : Bool) :
    SamePpu g.ppu (CaseBlock.blk q g mt limit room pending single).2.ppu := by
  obtain ⟨b, e | e⟩ := blk_ppu q g mt limit room pending single <;> rw [e]
  · exact set_vram_keeps _ _
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## R1: the catch-up keeps the picture switch and the power latch -/

/-- `g'` has the picture switch and the power latch of `g`. -/
def S (g g' : U) : Prop := g'.ppu.ppu.render = g.ppu.ppu.render ∧ g'.powered = g.powered

theorem S.refl (g : U) : S g g := ⟨rfl, rfl⟩

theorem S.trans {a b c : U} (x : S a b) (y : S b c) : S a c :=
  ⟨y.1.trans x.1, y.2.trans x.2⟩

theorem cart_sync_s (l : Lag) (g : U) : S g (cart_sync l g).2 := by
  rw [LinkFrame.cart_sync_eq]; exact ⟨rfl, rfl⟩

theorem apu_flush_s (l : Lag) (g : U) : S g (apu_flush l g).2 := by
  unfold apu_flush; dsimp only; split <;> exact ⟨rfl, rfl⟩

theorem take_ppu_irqs_s (g : U) : S g (take_ppu_irqs g) := by
  unfold take_ppu_irqs
  dsimp only
  repeat' split
  all_goals exact ⟨rfl, rfl⟩

theorem paint_blank_s (g : U) : S g (paint_blank g) := by
  unfold paint_blank
  dsimp only
  repeat' split
  all_goals exact ⟨rfl, rfl⟩

theorem blit_s (g : U) : S g (blit g) := by
  have a : S g (if (DmaPpu.lcd_on g.ppu || g.blank_lcd) = true then paint_blank g else g) := by
    split
    · exact paint_blank_s g
    · exact S.refl g
  unfold blit
  dsimp only
  exact ⟨a.1, a.2⟩

theorem count_frame_s (g : U) : S g (count_frame g) := by
  have b := blit_s g
  unfold count_frame
  dsimp only
  generalize blit g = x at b ⊢
  split <;> exact b

theorem ppu_dot_s (g : U) : S g (ppu_dot g) := by
  have d : S g { g with ppu := DmaPpu.dot g.ppu } :=
    ⟨Ratboy.Ppu.dot_render g.ppu.ppu g.ppu.video, rfl⟩
  have t := d.trans (take_ppu_irqs_s _)
  unfold ppu_dot after_dot
  dsimp only
  split
  · exact t.trans (count_frame_s _)
  · exact t

theorem ppu_dots_s (chunk : Bool) (fuel : Nat) :
    ∀ (left : Nat) (g : U), S g (ppu_dots_loop chunk fuel left g) := by
  induction fuel with
  | zero => intro _ g; exact S.refl g
  | succ fuel ih =>
    intro left g
    unfold ppu_dots_loop
    split
    · exact S.refl g
    · dsimp only
      refine S.trans ?_ (ih _ _)
      refine S.trans ?_ (ppu_dot_s _)
      exact ⟨rfl, rfl⟩

theorem serial_s (n : Nat) (g : U) : S g (serial n g) := by
  induction n generalizing g with
  | zero => exact S.refl g
  | succ n ih =>
    unfold serial
    split
    · exact S.refl g
    · dsimp only
      refine S.trans ?_ (ih _)
      exact ⟨rfl, rfl⟩

theorem counters_sync_s (n : Nat) (g : U) : S g (counters_sync n g) := by
  unfold counters_sync
  split
  · dsimp only
    refine S.trans ?_ (serial_s _ _)
    exact ⟨rfl, rfl⟩
  · exact S.refl g

theorem sync_s (chunk : Bool) (l : Lag) (g : U) : S g (sync chunk l g).2 := by
  unfold sync
  dsimp only
  split
  · exact S.refl g
  · have a := (cart_sync_s l g).trans (counters_sync_s
      ((g.counters.ticks - l.synced).toNat / ticks_per_t (cart_sync l g).2) _)
    have b := a.trans (ppu_dots_s chunk
      (hits (cart_sync l g).2.tick_phase.toNat (g.counters.ticks - l.synced).toNat 2)
      (hits (cart_sync l g).2.tick_phase.toNat (g.counters.ticks - l.synced).toNat 2) _)
    exact ⟨b.1, b.2⟩

theorem tail_s (g : U) : S g (Assembly.tail g) := ⟨rfl, rfl⟩

theorem catch_up_s (chunk : Bool) (q : Loop.Quick) (g : U) : S g (Loop.catch_up chunk q g).2 :=
  sync_s chunk q.lag g

theorem real_s (chunk : Bool) (q : Lag) (g : U) : S g (Assembly.real chunk q g) := by
  have a : S g (Ratboy.Quick.Behind.flushed chunk q g) :=
    (sync_s chunk q g).trans (apu_flush_s _ _)
  exact a.trans (tail_s _)

theorem real_render (chunk : Bool) (q : Lag) (g : U) :
    (Assembly.real chunk q g).ppu.ppu.render = g.ppu.ppu.render := (real_s chunk q g).1

theorem real_powered (chunk : Bool) (q : Lag) (g : U) :
    (Assembly.real chunk q g).powered = g.powered := (real_s chunk q g).2

theorem catch_up_render (chunk : Bool) (q : Loop.Quick) (g : U) :
    (Loop.catch_up chunk q g).2.ppu.ppu.render = g.ppu.ppu.render := (catch_up_s chunk q g).1

theorem catch_up_powered (chunk : Bool) (q : Loop.Quick) (g : U) :
    (Loop.catch_up chunk q g).2.powered = g.powered := (catch_up_s chunk q g).2

/-- What `Final.obs` leaves alone, for any reflexive transitive relation the three parts keep. -/
theorem obs_ind (R : U → U → Prop) (refl : ∀ g, R g g) (trans : ∀ {a b c}, R a b → R b c → R a c)
    (cu : ∀ chunk q g, R g (Loop.catch_up chunk q g).2) (cs : ∀ l g, R g (cart_sync l g).2)
    (af : ∀ l g, R g (apu_flush l g).2)
    (chunk : Bool) (stop : Stop) (l : Final.L Ratboy.Ppu.Unit Ratboy.Apu.Apu) :
    R l.2.1 (Final.obs chunk stop l).2.1 := by
  obtain ⟨q, g, out⟩ := l
  unfold Final.obs
  dsimp only
  have a : R g (if decide (g.counters.ticks ≥ q.next_event) = true
      then Loop.catch_up chunk q g else (q, g)).2 := by
    split
    · exact cu _ _ _
    · exact refl g
  generalize (if decide (g.counters.ticks ≥ q.next_event) = true
      then Loop.catch_up chunk q g else (q, g)) = r at a ⊢
  obtain ⟨q1, g1⟩ := r
  dsimp only at a ⊢
  split
  · exact trans a (trans (cu chunk q1 g1) (trans (cs _ _) (af _ _)))
  · exact a

theorem obs_s (chunk : Bool) (stop : Stop) (l : Final.L Ratboy.Ppu.Unit Ratboy.Apu.Apu) :
    S l.2.1 (Final.obs chunk stop l).2.1 :=
  obs_ind S S.refl S.trans catch_up_s cart_sync_s apu_flush_s chunk stop l

theorem obs_render (chunk : Bool) (stop : Stop) (l : Final.L Ratboy.Ppu.Unit Ratboy.Apu.Apu) :
    (Final.obs chunk stop l).2.1.ppu.ppu.render = l.2.1.ppu.ppu.render := (obs_s chunk stop l).1

theorem obs_powered (chunk : Bool) (stop : Stop) (l : Final.L Ratboy.Ppu.Unit Ratboy.Apu.Apu) :
    (Final.obs chunk stop l).2.1.powered = l.2.1.powered := (obs_s chunk stop l).2

theorem obs_k (chunk : Bool) (stop : Stop) (l : Final.L Ratboy.Ppu.Unit Ratboy.Apu.Apu) :
    K l.2.1 (Final.obs chunk stop l).2.1 :=
  obs_ind K LinkFrame.K.refl LinkFrame.K.trans LinkFrame.catch_up_k LinkFrame.cart_sync_k
    LinkFrame.apu_flush_k chunk stop l

/-! ## R2: the fast paths -/

theorem set_oam_dma_render (p : Ratboy.Ppu.Ppu) (on : Bool) : (Ratboy.Ppu.Ppu.set_oam_dma p on).render = p.render :=
  rfl

theorem dma_write_render (p : Ratboy.Ppu.Ppu) (i v : UInt8) : (Ratboy.Ppu.Ppu.dma_write p i v).render = p.render := by
  unfold Ratboy.Ppu.Ppu.dma_write; split <;> rfl

theorem advance_s (g : U) : S g (Dma.advance g) := by
  unfold Dma.advance
  dsimp only
  split <;> exact ⟨rfl, rfl⟩

theorem finish_dma_s (g : U) : S g (Dma.finish_dma g) := by
  unfold Dma.finish_dma
  dsimp only
  split <;> exact ⟨rfl, rfl⟩

theorem dma_step_s (g : U) : S g (Dma.step g) := by
  have a := advance_s g
  unfold Dma.step
  dsimp only
  generalize Dma.advance g = x at a ⊢
  split
  · exact a.trans ⟨dma_write_render _ _ _, rfl⟩
  split
  · exact a.trans (finish_dma_s _)
  · exact a

theorem begin_s (g : U) : S g (Dma.«begin» g) := by
  unfold Dma.«begin»
  dsimp only
  split
  · exact ⟨rfl, rfl⟩
  · refine S.trans ?_ (dma_step_s _)
    exact ⟨rfl, rfl⟩

theorem halt_check_s (g : U) : S g (Hdma.halt_check g) := by
  unfold Hdma.halt_check
  split
  · exact ⟨rfl, rfl⟩
  · unfold Hdma.enabled_in_period Hdma.hdma_period
    cases DmaPpu.hdma_enabled g.ppu <;> exact ⟨rfl, rfl⟩

theorem complete_s (g : U) (d : UInt8) : S g (complete g d) := by
  have key : S g (if (g.cpu.phase == .exec && g.cpu.opcode == 0x76 && g.cpu.step == 1) = true
      then Hdma.halt_check g else g) := by
    split
    · exact halt_check_s g
    · exact S.refl g
  unfold complete
  dsimp only
  generalize (if (g.cpu.phase == .exec && g.cpu.opcode == 0x76 && g.cpu.step == 1) = true
      then Hdma.halt_check g else g) = x at key ⊢
  split <;> exact key

theorem done_s (g : U) (fetch : Bool) (d : UInt8) (m : UInt64) : S g (quick_done g fetch d m) := by
  have c := complete_s { g with counters := { g.counters with
    cycles := g.counters.cycles + 1,
    instructions := if fetch = true then g.counters.instructions + 1 else g.counters.instructions } } d
  unfold quick_done
  dsimp only
  exact ⟨c.1, c.2⟩

theorem read_s (q : Loop.Quick) (g : U) (a : UInt16) : S g (quick_read_t q g a).2.2 := by
  unfold quick_read_t
  split
  · split <;> exact S.refl g
  split
  · exact S.refl g
  split
  · exact S.refl g
  split
  · exact S.refl g
  split
  · exact cart_sync_s q.lag g
  split
  · exact S.refl g
  split <;> exact S.refl g

theorem write_s (q : Loop.Quick) (g : U) (a : UInt16) (v : UInt8) : S g (quick_write_t q g a v).2.2 := by
  have key : ∀ q' g', quick_write q g a v = some (q', g') → S g g' := by
    intro q' g' h
    unfold quick_write at h
    split at h
    · cases h; exact ⟨rfl, rfl⟩
    split at h
    · cases h; exact ⟨rfl, rfl⟩
    split at h
    · cases h; exact ⟨rfl, rfl⟩
    split at h
    · dsimp only at h
      have e := cart_sync_s q.lag g
      generalize cart_sync q.lag g = s at h e
      obtain ⟨l, k⟩ := s
      dsimp only at h e
      cases h; exact ⟨e.1, e.2⟩
    · cases h
  unfold quick_write_t
  cases h : quick_write q g a v with
  | none => exact S.refl g
  | some r => exact key r.1 r.2 h

theorem qc_s (q : Loop.Quick) (g : U) (m : UInt64) : S g (Loop.quick_cycle q g m).2.2 := by
  unfold Loop.quick_cycle
  split
  · exact S.refl g
  split
  · rename_i a _
    have f := read_s q g a
    generalize quick_read_t q g a = s at f ⊢
    obtain ⟨r, q', g'⟩ := s
    dsimp only at f ⊢
    cases r with
    | none => exact f
    | some d =>
      dsimp only
      split
      · exact f
      · exact f.trans (done_s _ _ _ _)
  · rename_i a v _
    have f := write_s q g a v
    generalize quick_write_t q g a v = s at f ⊢
    obtain ⟨ok, q', g'⟩ := s
    dsimp only at f ⊢
    cases ok
    · exact f
    · exact f.trans (done_s _ _ _ _)
  · exact done_s _ _ _ _

theorem blk_s (q : Loop.Quick) (g : U) (mt limit room : UInt64) (pending : UInt8) (single : Bool) :
    S g (CaseBlock.blk q g mt limit room pending single).2 := by
  obtain ⟨g1, w, p, o⟩ := blk_wrote q g mt limit room pending single
  have k : S g g1 := by
    cases w with
    | inl w =>
      unfold LinkGbStep.Wrote at w
      rw [w]; exact ⟨rfl, rfl⟩
    | inr w => rw [w]; exact S.refl g
  exact ⟨(congrArg (fun x : Ratboy.Ppu.Unit => x.ppu.render) p).trans k.1, o.trans k.2⟩

/-- The loop of `quick_run`, for any reflexive transitive relation blocks and M-cycles keep. -/
theorem loop_ind (R : U → U → Prop) (refl : ∀ g, R g g) (trans : ∀ {a b c}, R a b → R b c → R a c)
    (qc : ∀ q g m, R g (Loop.quick_cycle q g m).2.2)
    (bk : ∀ q g mt limit room pending single, R g (CaseBlock.blk q g mt limit room pending single).2)
    (stop : Stop) (limit : UInt64) (look : Bool) (m : UInt64) (pending : UInt8) (fuel : Nat) :
    ∀ (passes : Nat) (q : Loop.Quick) (g : U),
      R g (Loop.quick_loop CaseBlock.blk stop limit look m pending fuel passes q g).2 := by
  induction fuel with
  | zero => intro _ _ g; exact refl g
  | succ fuel ih =>
    intro passes q g
    unfold Loop.quick_loop
    split
    · exact refl g
    dsimp only
    split
    · exact refl g
    split
    · exact refl g
    generalize ran : (if (g.cpu.phase == Cpu.Phase.fetch) = true then
        if (CaseBlock.blk q g m limit (stop.cycles - g.counters.cycles) pending look).1 > 0
        then some (CaseBlock.blk q g m limit (stop.cycles - g.counters.cycles) pending look).2 else none
      else none) = o
    cases o with
    | some g' =>
      dsimp only
      have e : g' = (CaseBlock.blk q g m limit (stop.cycles - g.counters.cycles) pending look).2 := by
        split at ran
        · split at ran
          · exact (Option.some.inj ran).symm
          · cases ran
        · cases ran
      rw [e]
      exact trans (bk _ _ _ _ _ _ _) (ih _ _ _)
    | none =>
      dsimp only
      have c := qc q g m
      generalize Loop.quick_cycle q g m = s at c ⊢
      obtain ⟨ok, q', g'⟩ := s
      dsimp only at c ⊢
      split
      · exact c
      split
      · exact c
      · exact trans c (ih _ _ _)

theorem quick_run_s (q : Loop.Quick) (g : U) (stop : Stop) : S g (Loop.quick_run CaseBlock.blk q g stop).2 := by
  unfold Loop.quick_run
  exact loop_ind S S.refl S.trans qc_s blk_s _ _ _ _ _ _ _ _ _

theorem qc_k (q : Loop.Quick) (g : U) (m : UInt64) : K g (Loop.quick_cycle q g m).2.2 := by
  have f := LinkFrame.qc_frame q g m
  exact k_of_eq f.2.2.2.1 f.2.2.1

theorem blk_k (q : Loop.Quick) (g : U) (mt limit room : UInt64) (pending : UInt8) (single : Bool) :
    K g (CaseBlock.blk q g mt limit room pending single).2 := by
  have f := LinkFrame.blk_frame q g mt limit room pending single
  exact k_of_eq f.2.2.2 f.1

theorem quick_run_k (q : Loop.Quick) (g : U) (stop : Stop) : K g (Loop.quick_run CaseBlock.blk q g stop).2 := by
  unfold Loop.quick_run
  exact loop_ind K LinkFrame.K.refl LinkFrame.K.trans qc_k blk_k _ _ _ _ _ _ _ _ _

theorem dma_cycle_s (g g' : U) (h : Loop.dma_cycle g = some g') : S g g' := by
  unfold Loop.dma_cycle at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  · rename_i data store _
    cases h
    refine ⟨(complete_s _ _).1.trans ?_, (complete_s _ _).2.trans ?_⟩
    · cases store with
      | none => exact (begin_s _).1
      | some s => exact (begin_s _).1
    · cases store with
      | none => exact (begin_s _).2
      | some s => exact (begin_s _).2

theorem skip_stall_s (g g' : U) (u : UInt64) (stop : Stop) (h : skip_stall g u stop = some g') : S g g' := by
  unfold Lib.skip_stall at h
  dsimp only at h
  split at h
  · cases h
  generalize (if cycles_to g u stop > g.stall.toNat then g.stall.toNat else cycles_to g u stop) = n at h
  split at h
  · cases h
  · cases h; exact ⟨rfl, rfl⟩

theorem skip_halt_s (g g' : U) (u : UInt64) (stop : Stop) (h : skip_halt g u stop = some g') : S g g' := by
  unfold Lib.skip_halt at h
  dsimp only at h
  split at h
  · cases h
  generalize cycles_to g u stop = n at h
  split at h
  · cases h
  · cases h; exact ⟨rfl, rfl⟩

theorem halted_cycle_s (g g' : U) (h : halted_cycle g = some g') : S g g' := by
  unfold Lib.halted_cycle at h
  dsimp only at h
  split at h
  · cases h
  · cases h
    refine ⟨(complete_s _ _).1.trans ?_, (complete_s _ _).2.trans ?_⟩
    all_goals cases g.hdma.was_halted <;> rfl

theorem leave_halt_s (g g' : U) (h : leave_halt g = some g') : S g g' := by
  unfold Lib.leave_halt at h
  split at h
  · cases h
  split at h
  · cases h
  · cases h
    dsimp only
    cases g.hdma.was_halted <;> exact ⟨rfl, rfl⟩

/-- The fast part, for any reflexive transitive relation its five paths keep. -/
theorem fast_ind (R : U → U → Prop) (refl : ∀ g, R g g) (trans : ∀ {a b c}, R a b → R b c → R a c)
    (dc : ∀ g g', Loop.dma_cycle g = some g' → R g g')
    (ss : ∀ g g' u stop, skip_stall g u stop = some g' → R g g')
    (sh : ∀ g g' u stop, skip_halt g u stop = some g' → R g g')
    (hc : ∀ g g', halted_cycle g = some g' → R g g')
    (lh : ∀ g g', leave_halt g = some g' → R g g')
    (qr : ∀ q g stop, R g (Loop.quick_run CaseBlock.blk q g stop).2)
    (q : Loop.Quick) (g : U) (input : Input) (stop : Stop) :
    R g (Loop.fast CaseBlock.blk q g input stop).2.2 := by
  unfold Loop.fast
  split
  · cases h : Loop.dma_cycle g with
    | none => exact refl g
    | some g' => exact dc _ _ h
  split
  · split
    · cases h : skip_stall g q.next_event stop with
      | none => exact refl g
      | some g' => exact ss _ _ _ _ h
    split
    · cases h : skip_halt g q.next_event stop with
      | some g' => exact sh _ _ _ _ h
      | none =>
        dsimp only
        cases h' : halted_cycle g with
        | none => exact refl g
        | some g' => exact hc _ _ h'
    · have a : ∀ g', (if runnable g = true then some g else leave_halt g) = some g' → R g g' := by
        intro g' e
        split at e
        · cases e; exact refl g
        · exact lh _ _ e
      generalize (if runnable g = true then some g else leave_halt g) = o at a ⊢
      cases o with
      | none => exact refl g
      | some g' => exact trans (a g' rfl) (qr _ _ _)
  · exact refl g

theorem fast_s (q : Loop.Quick) (g : U) (input : Input) (stop : Stop) :
    S g (Loop.fast CaseBlock.blk q g input stop).2.2 :=
  fast_ind S S.refl S.trans dma_cycle_s skip_stall_s skip_halt_s halted_cycle_s leave_halt_s
    quick_run_s q g input stop

theorem fast_render (q : Loop.Quick) (g : U) (input : Input) (stop : Stop) :
    (Loop.fast CaseBlock.blk q g input stop).2.2.ppu.ppu.render = g.ppu.ppu.render :=
  (fast_s q g input stop).1

theorem fast_powered (q : Loop.Quick) (g : U) (input : Input) (stop : Stop) :
    (Loop.fast CaseBlock.blk q g input stop).2.2.powered = g.powered :=
  (fast_s q g input stop).2

theorem fast_k (q : Loop.Quick) (g : U) (input : Input) (stop : Stop) :
    K g (Loop.fast CaseBlock.blk q g input stop).2.2 :=
  fast_ind K LinkFrame.K.refl LinkFrame.K.trans
    (fun g g' h => k_of_eq (LinkFrame.dma_cycle_keeps g g' h).1 (LinkFrame.dma_cycle_keeps g g' h).2)
    (fun g g' u stop h => k_of_eq (LinkFrame.skip_stall_keeps g g' u stop h).1
      (LinkFrame.skip_stall_keeps g g' u stop h).2)
    (fun g g' u stop h => k_of_eq (LinkFrame.skip_halt_keeps g g' u stop h).1
      (LinkFrame.skip_halt_keeps g g' u stop h).2)
    (fun g g' h => k_of_eq (LinkFrame.halted_cycle_keeps g g' h).1 (LinkFrame.halted_cycle_keeps g g' h).2)
    (fun g g' h => k_of_eq (LinkFrame.leave_halt_keeps g g' h).1 (LinkFrame.leave_halt_keeps g g' h).2)
    quick_run_k q g input stop

/-! ## R3: a whole step -/

theorem step_k (chunk : Bool) (q : Loop.Quick) (g : U) (input : Input) (out : Output) (stop : Stop) :
    K g (Loop.step chunk CaseBlock.blk q g input out stop).2.1 := by
  have f := fast_k q g input stop
  unfold Loop.step
  dsimp only
  generalize Loop.fast CaseBlock.blk q g input stop = r at f ⊢
  obtain ⟨ran, q', g'⟩ := r
  dsimp only at f ⊢
  split
  · exact f
  split
  · exact f.trans (LinkFrame.behind_cycle_k _ _ _ _)
  · exact f.trans ((LinkFrame.settle_k chunk q' g').trans (LinkFrame.whole_k _ _ _))

end Ratboy.Quick.LinkFrame2
