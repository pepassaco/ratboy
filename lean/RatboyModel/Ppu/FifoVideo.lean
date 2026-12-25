/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.RenderTheorems
/-! The pipeline's state never depends on the picture it draws into: nothing reads it back. -/

namespace Ratboy.Ppu.FifoVideo

open Ratboy.Ppu Ratboy.Ppu.Fifo

set_option maxHeartbeats 1000000

variable (p : Ppu) (v w : Video)

theorem render_fst (f : Fifo) : (Pixel.render p f v).1 = (Pixel.render p f w).1 := by
  unfold Pixel.render
  simp only [apply_ite Prod.fst]

theorem end_fill_fst (line : UInt32) : ∀ (n : Nat) (f : Fifo) (v w : Video),
    (Mode3.end_fill p line n f v).1 = (Mode3.end_fill p line n f w).1
  | 0, _, _, _ => rfl
  | n + 1, f, v, w => by
    unfold Mode3.end_fill
    simp only [apply_ite Prod.fst]
    split
    · exact end_fill_fst line n _ _ _
    · rfl

theorem end_fst (f : Fifo) : (Mode3.«end» p f v).1 = (Mode3.«end» p f w).1 := by
  unfold Mode3.«end»
  dsimp only
  simp only [end_fill_fst p _ 160 _ v w]

theorem abort_fill_fst (line : UInt8) (white : UInt16) : ∀ (n : Nat) (f : Fifo) (v w : Video),
    (Mode3.abort_fill line white n f v).1 = (Mode3.abort_fill line white n f w).1
  | 0, _, _, _ => rfl
  | n + 1, f, v, w => by
    unfold Mode3.abort_fill
    simp only [apply_ite Prod.fst]
    split
    · exact abort_fill_fst line white n _ _ _
    · rfl

theorem abort_line_fst (f : Fifo) (line : UInt8) :
    (Mode3.abort_line p f line v).1 = (Mode3.abort_line p f line w).1 := by
  unfold Mode3.abort_line
  dsimp only
  simp only [abort_fill_fst _ _ 160 _ v w]

theorem finish_fst (f : Fifo) : (Mode3.finish p f v).1 = (Mode3.finish p f w).1 := by
  unfold Mode3.finish
  simp only [apply_ite Prod.fst, render_fst p v w]
  split
  · exact end_fst p _ _ _
  · rfl

theorem obj_check_fst (f : Fifo) : (Mode3.obj_check p f v).1 = (Mode3.obj_check p f w).1 := by
  unfold Mode3.obj_check
  simp only [apply_ite Prod.fst, finish_fst p v w]

theorem after_window_fst (f : Fifo) :
    (Mode3.after_window p f v).1 = (Mode3.after_window p f w).1 := by
  unfold Mode3.after_window
  exact obj_check_fst p v w _

theorem top_fst (f : Fifo) : (Mode3.top p f v).1 = (Mode3.top p f w).1 := by
  unfold Mode3.top
  simp only [apply_ite Prod.fst, after_window_fst p v w]

theorem start_fst (f : Fifo) : (Mode3.start p f v).1 = (Mode3.start p f w).1 := by
  unfold Mode3.start
  exact top_fst p v w _

theorem obj_a_fst (f : Fifo) : (Mode3.obj_a p f v).1 = (Mode3.obj_a p f w).1 := by
  unfold Mode3.obj_a
  simp only [apply_ite Prod.fst, finish_fst p v w]

theorem obj_b_fst (f : Fifo) : (Mode3.obj_b p f v).1 = (Mode3.obj_b p f w).1 := by
  unfold Mode3.obj_b
  simp only [apply_ite Prod.fst, finish_fst p v w]

theorem obj_c_fst (f : Fifo) : (Mode3.obj_c p f v).1 = (Mode3.obj_c p f w).1 := by
  unfold Mode3.obj_c
  simp only [apply_ite Prod.fst, finish_fst p v w]

theorem obj_d_fst (f : Fifo) : (Mode3.obj_d p f v).1 = (Mode3.obj_d p f w).1 := by
  unfold Mode3.obj_d
  exact obj_check_fst p v w _

theorem tick_fst (f : Fifo) : (Mode3.tick p f v).1 = (Mode3.tick p f w).1 := by
  unfold Mode3.tick
  simp only [apply_ite Prod.fst]
  split
  · rfl
  dsimp only
  split
  · exact top_fst p v w _
  · exact after_window_fst p v w _
  · simp only [apply_ite Prod.fst, finish_fst p v w]
  · exact obj_a_fst p v w _
  · exact obj_b_fst p v w _
  · exact obj_c_fst p v w _
  · exact obj_d_fst p v w _

theorem line_start_fst (f : Fifo) :
    (Line.line_start p f v).1 = (Line.line_start p f w).1 := by
  unfold Line.line_start
  dsimp only
  generalize ea : (if f.m3 = true then
    Mode3.abort_line p f (if (f.line == 0) = true then 153 else f.line - 1) v else (f, v)) = a
  generalize eb : (if f.m3 = true then
    Mode3.abort_line p f (if (f.line == 0) = true then 153 else f.line - 1) w else (f, w)) = b
  have h : a.1 = b.1 := by
    rw [← ea, ← eb]
    split
    · exact abort_line_fst p v w _ _
    · rfl
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  cases h
  rfl

/-- The part of `Line.dot` after the line start. -/
private def dotTail (p : Ppu) (ln : UInt8) (d : UInt16) (r : Fifo × Video) : Fifo × Video :=
  let v := r.2
  let f : Fifo := if r.1.wy_check_pending then Line.scheduled_wy_check p r.1 else r.1
  if ln ≥ 144 then (f, v)
  else if f.m3 then Mode3.tick p f v
  else
    let f : Fifo := if d ≥ 4 && d ≤ 84 && (d &&& 1) == 0 then Line.scan_dot p f d else f
    if d == Line.mode3_start_dot p f then Mode3.start p f v else (f, v)

private theorem dotTail_fst (ln : UInt8) (d : UInt16) (g : Fifo) (a b : Video) :
    (dotTail p ln d (g, a)).1 = (dotTail p ln d (g, b)).1 := by
  unfold dotTail
  dsimp only
  generalize (if g.wy_check_pending = true then Line.scheduled_wy_check p g else g) = h
  split
  · rfl
  split
  · exact tick_fst p _ _ _
  generalize (if (d ≥ 4 && d ≤ 84 && (d &&& 1) == 0) = true then Line.scan_dot p h d else h) = k
  split
  · exact start_fst p _ _ _
  · rfl

theorem dot_fst (f : Fifo) (t : UInt64) : (Line.dot p f t v).1 = (Line.dot p f t w).1 := by
  have e : ∀ v : Video, ∃ (g : Fifo) (ln : UInt8) (d : UInt16), (∀ u : Video, Line.dot p f t u =
      dotTail p ln d (if (d == 0) = true then Line.line_start p g u else (g, u))) := fun _ =>
    ⟨_, _, _, fun _ => by with_unfolding_all rfl⟩
  obtain ⟨g, ln, d, e⟩ := e v
  rw [e v, e w]
  split
  · have h := line_start_fst p v w g
    generalize Line.line_start p g v = a at h
    generalize Line.line_start p g w = b at h
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    cases h
    exact dotTail_fst p _ _ _ _ _
  · exact dotTail_fst p _ _ _ _ _

/-- The part of a loop turn of `run_loop` before the dot. -/
private def turn (p : Ppu) (target step : UInt64) (f : Fifo) : Fifo × UInt64 :=
  let f : Fifo :=
    if f.q_n == 0 && (f.lcdc &&& 0x80) != 0 then
      let idle := (Line.idle_dots p f).toUInt64
      let room := (target - f.cc) / step - 1
      let k := if idle < room then idle else room
      if k > 0 then Line.skip p { f with cc := f.cc + k * step } k.toUInt16 else f
    else f
  let start := f.cc
  let f : Fifo := if f.q_n != 0 then Queue.apply_due p f start else f
  ({ f with cc := start + step }, start)

private def dotted (p : Ppu) (f : Fifo) (start : UInt64) (v : Video) : Fifo × Video :=
  if (f.lcdc &&& 0x80) != 0 then Line.dot p f start v else ({ f with synced := false }, v)

theorem run_loop_fst (target step : UInt64) : ∀ (n : Nat) (f : Fifo) (v w : Video),
    (run_loop p target step n f v).1 = (run_loop p target step n f w).1
  | 0, _, _, _ => rfl
  | n + 1, f, v, w => by
    have e : ∀ u : Video, run_loop p target step (n + 1) f u =
        if f.cc + step ≤ target then
          run_loop p target step n
            (dotted p (turn p target step f).1 (turn p target step f).2 u).1
            (dotted p (turn p target step f).1 (turn p target step f).2 u).2
        else (f, u) := fun u => by with_unfolding_all rfl
    rw [e v, e w]
    split
    · have h : ∀ (g : Fifo) (s : UInt64), (dotted p g s v).1 = (dotted p g s w).1 := fun g s => by
        unfold dotted
        split
        · exact dot_fst p v w _ _
        · rfl
      rw [h]
      exact run_loop_fst target step n _ _ _
    · rfl

theorem run_fst (f : Fifo) : (Fifo.run p f v).1 = (Fifo.run p f w).1 := by
  unfold Fifo.run
  simp only [apply_ite Prod.fst, run_loop_fst p _ _ _ _ v w]

theorem ppu_dot_fifo (q : Ppu) : (Ratboy.Ppu.Ppu.dot q v).1 = (Ratboy.Ppu.Ppu.dot q w).1 := by
  unfold Ratboy.Ppu.Ppu.dot
  simp only [apply_ite Prod.fst, dot_core_fst q.toCore v w,
    run_fst _ (Ratboy.Ppu.Ppu.dot_core q.toCore v).2 (Ratboy.Ppu.Ppu.dot_core q.toCore w).2]

end Ratboy.Ppu.FifoVideo
