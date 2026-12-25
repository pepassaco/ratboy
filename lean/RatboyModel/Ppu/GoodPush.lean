/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.FifoSplit
import RatboyModel.Machine.ReachCc
/-! A CPU write to FF40-FF4B queues its effects in the pixel pipeline (`Fifo.Queue.cpu_write`); the
queue never moves the pipeline's clock. -/

namespace Ratboy.Ppu.Fifo.Queue
open Ratboy.Ppu

theorem lcd_on_cc (p : Ppu) (f : Fifo) : (lcd_on p f).cc = f.cc := rfl

theorem set_lcdc_cc (p : Ppu) (f : Fifo) (v : UInt8) : (set_lcdc p f v).cc = f.cc := by
  unfold set_lcdc
  dsimp only
  repeat' split
  all_goals rfl

theorem apply_lcdc_kind_cc (p : Ppu) (f : Fifo) (kind v : UInt8) : (apply_lcdc_kind p f kind v).cc = f.cc := by
  unfold apply_lcdc_kind
  dsimp only
  repeat' split
  all_goals first | rfl | exact set_lcdc_cc _ _ _ | (rw [set_lcdc_cc])

theorem update_wx_glitch_cc (p : Ppu) (f : Fifo) : (Fetch.update_wx_glitch p f).cc = f.cc := by
  unfold Fetch.update_wx_glitch
  dsimp only
  repeat' split
  all_goals rfl

theorem apply_cc (p : Ppu) (f : Fifo) (kind v : UInt8) : («apply» p f kind v).cc = f.cc := by
  unfold «apply»
  simp only [apply_ite Fifo.cc, set_lcdc_cc, update_wx_glitch_cc, apply_lcdc_kind_cc, ite_self]

theorem pop_shift_cc (n : Nat) : ∀ (fuel i : Nat) (f : Fifo), (pop_shift n fuel i f).cc = f.cc := by
  intro fuel
  induction fuel with
  | zero => intro i f; rfl
  | succ fuel ih =>
    intro i f
    unfold pop_shift
    split
    · rw [ih]
    · rfl

theorem pop_front_cc (p : Ppu) (f : Fifo) : (pop_front p f).cc = f.cc := by
  unfold pop_front
  dsimp only
  split
  · rfl
  · rw [apply_cc]; show (pop_shift _ _ 1 f).cc = f.cc; exact pop_shift_cc _ _ _ _

theorem push_shift_cc (due : UInt64) : ∀ (fuel i : Nat) (f : Fifo), (push_shift due fuel i f).1.cc = f.cc := by
  intro fuel
  induction fuel with
  | zero => intro i f; rfl
  | succ fuel ih =>
    intro i f
    unfold push_shift
    split
    · rw [ih]
    · rfl

theorem push_cc (p : Ppu) (f : Fifo) (due : UInt64) (kind v : UInt8) : (push p f due kind v).cc = f.cc := by
  unfold push
  dsimp only
  split
  · exact apply_cc _ _ _ _
  · show (push_shift due _ _ _).1.cc = f.cc
    rw [push_shift_cc]
    split
    · exact pop_front_cc _ _
    · rfl

theorem palette_cc (p : Ppu) (f : Fifo) (a : UInt64) (set v : UInt8) : (palette p f a set v).cc = f.cc := by
  unfold palette
  repeat' split
  all_goals exact push_cc _ _ _ _ _

/-- **The queue keeps the pipeline's clock.** -/
theorem cpu_write_cc (p : Ppu) (f : Fifo) (addr : UInt16) (v : UInt8) : (cpu_write p f addr v).cc = f.cc := by
  unfold cpu_write
  dsimp only
  repeat' split
  all_goals first | rfl | (simp only [push_cc, palette_cc]; done) | (rw [push_cc, push_cc]) |
    (rw [push_cc, push_cc, push_cc, push_cc])

end Ratboy.Ppu.Fifo.Queue

namespace Ratboy.Ppu.FifoSplit
open Ratboy.Ppu

/-- The pipeline is on the dot grid of every target (the field `fal` of `Good`). -/
def Fal (p : Ppu) : Prop :=
  p.render = true → p.ds = true → ∀ n, p.cc.toNat + n * (stepOf p).toNat < 2 ^ 62 → Aligned (target p n) 2 p.fifo

/-- **A display unit with the same clock, speed, switch and pipeline clock keeps `PipeOk` and `Fal`.**
On the dot grid `Good` holds by `Aligned`, whatever is queued. -/
theorem pipe_of_cc {p q : Ppu} (hc : q.cc = p.cc) (hd : q.ds = p.ds) (hr : q.render = p.render)
    (hf : q.fifo.cc = p.fifo.cc)
    (pipe : ∀ n, p.cc.toNat + n * (stepOf p).toNat < 2 ^ 62 → PipeOk p n) (fal : Fal p) :
    (∀ n, q.cc.toNat + n * (stepOf q).toNat < 2 ^ 62 → PipeOk q n) ∧ Fal q := by
  have hs : stepOf q = stepOf p := by unfold stepOf; rw [hd]
  have ht : ∀ n, target q n = target p n := fun n => by unfold target; rw [hc, hs]
  have hA : ∀ t s, Aligned t s q.fifo = Aligned t s p.fifo := fun t s => by unfold Aligned; rw [hf]
  refine ⟨fun n hn r => ?_, fun r d n hn => ?_⟩
  · rw [hc, hs] at hn; rw [hr] at r
    have k := pipe n hn r
    refine ⟨by unfold Fits; rw [hs, hf]; exact k.1, Or.inr (Or.inl ?_)⟩
    rw [hs, ht, hA]
    cases hd' : p.ds
    · have : stepOf p = 1 := by unfold stepOf; rw [hd']; rfl
      rw [this]; exact aligned_single _ _
    · have : stepOf p = 2 := by unfold stepOf; rw [hd']; rfl
      rw [this]; exact fal r hd' n hn
  · rw [hc, hs] at hn; rw [hr] at r; rw [hd] at d
    rw [ht, hA]; exact fal r d n hn

end Ratboy.Ppu.FifoSplit

namespace Ratboy.Ppu.FifoSplit
open Ratboy.Ppu

theorem write_cc (p : Ppu) (a : UInt16) (v : UInt8) : (Ppu.write p a v).cc = p.cc := by
  have k : (Ppu.refresh_ev_next (Lcd.cpu_write p.toCore a v)).cc = p.cc := by
    rw [refresh_ev_next_cc, Lcd.cpu_write_cc]
  unfold Ppu.write; dsimp only; split <;> exact k

theorem write_render (p : Ppu) (a : UInt16) (v : UInt8) : (Ppu.write p a v).render = p.render := by
  unfold Ppu.write; dsimp only; split <;> rfl

theorem write_fifo_cc (p : Ppu) (a : UInt16) (v : UInt8) : (Ppu.write p a v).fifo.cc = p.fifo.cc := by
  unfold Ppu.write; dsimp only; split
  · exact Fifo.Queue.cpu_write_cc _ _ _ _
  · rfl

/-- **The pipeline push of a register write keeps `PipeOk` and `Fal`** (given the write keeps the
speed). -/
theorem pipe_write (p : Ppu) (a : UInt16) (v : UInt8) (hd : (Ppu.write p a v).ds = p.ds)
    (pipe : ∀ n, p.cc.toNat + n * (stepOf p).toNat < 2 ^ 62 → PipeOk p n) (fal : Fal p) :
    (∀ n, (Ppu.write p a v).cc.toNat + n * (stepOf (Ppu.write p a v)).toNat < 2 ^ 62 →
      PipeOk (Ppu.write p a v) n) ∧ Fal (Ppu.write p a v) :=
  pipe_of_cc (write_cc p a v) hd (write_render p a v) (write_fifo_cc p a v) pipe fal

end Ratboy.Ppu.FifoSplit
