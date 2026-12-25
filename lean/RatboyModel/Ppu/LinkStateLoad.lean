/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.LinkStateIo
import RatboyModel.Ppu.LinkStateRead
/-! Walk by walk: the model's readers (`State.get_*`) are the specification's
(`specs/PpuStateIo.antt`, "Loading"), and so is `load_state`. -/

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

namespace Ratboy.Ppu.LinkStateLoad

open Ratboy.Ppu Ratboy.Ppu.State Ratboy.Ppu.PortLink Ratboy.Ppu.LinkStateIo
open RatboyModel.Spec
open RatboyModel.Spec.PpuStateIo
open RatboyModel.Spec.PpuState

local macro "mono1" h:ident : tactic =>
  `(tactic| first
    | exact rd_step_mono _ _ $h
    | exact rd_skip_mono _ _ _ $h
    | exact rd_bool_end_mono _ _ $h
    | exact rd_bools_end_mono _ _ _ $h
    | exact rd_words_end_mono _ _ _ _ $h
    | exact chk_mono _ _ _ $h
    | exact chk_mono _ _ _ (rd_step_mono _ _ $h))

theorem mem_m8 (I : List Nat) (r : Rd) (p : PpuCore) (h : (mem_r8 I r p).ok = false) : (mem_r8 I r p).ok = false :=
  h

theorem mem_m7 (I : List Nat) (r : Rd) (p : PpuCore) (h : (mem_r7 I r p).ok = false) : (mem_r8 I r p).ok = false :=
  mem_m8 I r p (by
    show (mem_r8 I r p).ok = false
    unfold mem_r8
    exact rd_words_end_mono _ _ _ _ h)

theorem mem_m6 (I : List Nat) (r : Rd) (p : PpuCore) (h : (mem_r6 I r p).ok = false) : (mem_r8 I r p).ok = false :=
  mem_m7 I r p (by
    show (mem_r7 I r p).ok = false
    unfold mem_r7
    exact rd_words_end_mono _ _ _ _ h)

theorem mem_m5 (I : List Nat) (r : Rd) (p : PpuCore) (h : (mem_r5 I r p).ok = false) : (mem_r8 I r p).ok = false :=
  mem_m6 I r p (by
    show (mem_r6 I r p).ok = false
    unfold mem_r6
    exact rd_words_end_mono _ _ _ _ h)

theorem mem_m4 (I : List Nat) (r : Rd) (p : PpuCore) (h : (mem_r4 I r p).ok = false) : (mem_r8 I r p).ok = false :=
  mem_m5 I r p (by
    show (mem_r5 I r p).ok = false
    unfold mem_r5
    exact rd_skip_mono _ _ _ h)

theorem mem_m3 (I : List Nat) (r : Rd) (p : PpuCore) (h : (mem_r3 I r p).ok = false) : (mem_r8 I r p).ok = false :=
  mem_m4 I r p (by
    show (mem_r4 I r p).ok = false
    unfold mem_r4
    exact rd_skip_mono _ _ _ h)

theorem mem_m2 (I : List Nat) (r : Rd) (p : PpuCore) (h : (mem_r2 I r p).ok = false) : (mem_r8 I r p).ok = false :=
  mem_m3 I r p (by
    show (mem_r3 I r p).ok = false
    unfold mem_r3
    exact rd_skip_mono _ _ _ h)

theorem mem_m1 (I : List Nat) (r : Rd) (p : PpuCore) (h : (mem_r1 I r p).ok = false) : (mem_r8 I r p).ok = false :=
  mem_m2 I r p (by
    show (mem_r2 I r p).ok = false
    unfold mem_r2
    exact rd_skip_mono _ _ _ h)

theorem mem_m0 (I : List Nat) (r : Rd) (p : PpuCore) (h : (rd_skip I r 4).ok = false) : (mem_r8 I r p).ok = false :=
  mem_m1 I r p (by
    show (mem_r1 I r p).ok = false
    unfold mem_r1
    exact rd_skip_mono _ _ _ h)

theorem memories_mend (I : List Nat) (r : Rd) (p : PpuCore) (h : r.ok = false) :
    (memories_end I r p).ok = false := by
  simp only [memories_end]
  cases vram_fits ((rd_le I r 4) % 4294967296)
  · rfl
  · exact mem_m0 I r p (rd_skip_mono _ _ _ h)

theorem registers_m16 (I : List Nat) (r : Rd) (p : PpuCore) (h : (registers_r16 I r p).ok = false) : (registers_r16 I r p).ok = false :=
  h

theorem registers_m15 (I : List Nat) (r : Rd) (p : PpuCore) (h : (registers_r15 I r p).ok = false) : (registers_r16 I r p).ok = false :=
  registers_m16 I r p (by
    show (registers_r16 I r p).ok = false
    unfold registers_r16
    exact rd_step_mono _ _ h)

theorem registers_m14 (I : List Nat) (r : Rd) (p : PpuCore) (h : (registers_r14 I r p).ok = false) : (registers_r16 I r p).ok = false :=
  registers_m15 I r p (by
    show (registers_r15 I r p).ok = false
    unfold registers_r15
    exact rd_step_mono _ _ h)

theorem registers_m13 (I : List Nat) (r : Rd) (p : PpuCore) (h : (registers_r13 I r p).ok = false) : (registers_r16 I r p).ok = false :=
  registers_m14 I r p (by
    show (registers_r14 I r p).ok = false
    unfold registers_r14
    exact rd_step_mono _ _ h)

theorem registers_m12 (I : List Nat) (r : Rd) (p : PpuCore) (h : (registers_r12 I r p).ok = false) : (registers_r16 I r p).ok = false :=
  registers_m13 I r p (by
    show (registers_r13 I r p).ok = false
    unfold registers_r13
    exact rd_step_mono _ _ h)

theorem registers_m11 (I : List Nat) (r : Rd) (p : PpuCore) (h : (registers_r11 I r p).ok = false) : (registers_r16 I r p).ok = false :=
  registers_m12 I r p (by
    show (registers_r12 I r p).ok = false
    unfold registers_r12
    exact rd_step_mono _ _ h)

theorem registers_m10 (I : List Nat) (r : Rd) (p : PpuCore) (h : (registers_r10 I r p).ok = false) : (registers_r16 I r p).ok = false :=
  registers_m11 I r p (by
    show (registers_r11 I r p).ok = false
    unfold registers_r11
    exact rd_step_mono _ _ h)

theorem registers_m9 (I : List Nat) (r : Rd) (p : PpuCore) (h : (registers_r9 I r p).ok = false) : (registers_r16 I r p).ok = false :=
  registers_m10 I r p (by
    show (registers_r10 I r p).ok = false
    unfold registers_r10
    exact rd_step_mono _ _ h)

theorem registers_m8 (I : List Nat) (r : Rd) (p : PpuCore) (h : (registers_r8 I r p).ok = false) : (registers_r16 I r p).ok = false :=
  registers_m9 I r p (by
    show (registers_r9 I r p).ok = false
    unfold registers_r9
    exact rd_step_mono _ _ h)

theorem registers_m7 (I : List Nat) (r : Rd) (p : PpuCore) (h : (registers_r7 I r p).ok = false) : (registers_r16 I r p).ok = false :=
  registers_m8 I r p (by
    show (registers_r8 I r p).ok = false
    unfold registers_r8
    exact rd_step_mono _ _ h)

theorem registers_m6 (I : List Nat) (r : Rd) (p : PpuCore) (h : (registers_r6 I r p).ok = false) : (registers_r16 I r p).ok = false :=
  registers_m7 I r p (by
    show (registers_r7 I r p).ok = false
    unfold registers_r7
    exact rd_step_mono _ _ h)

theorem registers_m5 (I : List Nat) (r : Rd) (p : PpuCore) (h : (registers_r5 I r p).ok = false) : (registers_r16 I r p).ok = false :=
  registers_m6 I r p (by
    show (registers_r6 I r p).ok = false
    unfold registers_r6
    exact rd_step_mono _ _ h)

theorem registers_m4 (I : List Nat) (r : Rd) (p : PpuCore) (h : (registers_r4 I r p).ok = false) : (registers_r16 I r p).ok = false :=
  registers_m5 I r p (by
    show (registers_r5 I r p).ok = false
    unfold registers_r5
    exact rd_step_mono _ _ h)

theorem registers_m3 (I : List Nat) (r : Rd) (p : PpuCore) (h : (registers_r3 I r p).ok = false) : (registers_r16 I r p).ok = false :=
  registers_m4 I r p (by
    show (registers_r4 I r p).ok = false
    unfold registers_r4
    exact rd_step_mono _ _ h)

theorem registers_m2 (I : List Nat) (r : Rd) (p : PpuCore) (h : (registers_r2 I r p).ok = false) : (registers_r16 I r p).ok = false :=
  registers_m3 I r p (by
    show (registers_r3 I r p).ok = false
    unfold registers_r3
    exact rd_step_mono _ _ h)

theorem registers_m1 (I : List Nat) (r : Rd) (p : PpuCore) (h : (registers_r1 I r p).ok = false) : (registers_r16 I r p).ok = false :=
  registers_m2 I r p (by
    show (registers_r2 I r p).ok = false
    unfold registers_r2
    exact rd_step_mono _ _ h)

theorem registers_m0 (I : List Nat) (r : Rd) (p : PpuCore) (h : (r).ok = false) : (registers_r16 I r p).ok = false :=
  registers_m1 I r p (by
    show (registers_r1 I r p).ok = false
    unfold registers_r1
    exact rd_step_mono _ _ h)

theorem registers_mend (I : List Nat) (r : Rd) (p : PpuCore) (h : r.ok = false) : (registers_end I r p).ok = false := registers_m0 I r p h

theorem lcd_m15 (I : List Nat) (r : Rd) (p : PpuCore) (h : (lcd_r15 I r p).ok = false) : (lcd_r15 I r p).ok = false :=
  h

theorem lcd_m14 (I : List Nat) (r : Rd) (p : PpuCore) (h : (lcd_r14 I r p).ok = false) : (lcd_r15 I r p).ok = false :=
  lcd_m15 I r p (by
    show (lcd_r15 I r p).ok = false
    unfold lcd_r15
    exact rd_bool_end_mono _ _ h)

theorem lcd_m13 (I : List Nat) (r : Rd) (p : PpuCore) (h : (lcd_r13 I r p).ok = false) : (lcd_r15 I r p).ok = false :=
  lcd_m14 I r p (by
    show (lcd_r14 I r p).ok = false
    unfold lcd_r14
    exact rd_skip_mono _ _ _ h)

theorem lcd_m12 (I : List Nat) (r : Rd) (p : PpuCore) (h : (lcd_r12 I r p).ok = false) : (lcd_r15 I r p).ok = false :=
  lcd_m13 I r p (by
    show (lcd_r13 I r p).ok = false
    unfold lcd_r13
    exact rd_step_mono _ _ h)

theorem lcd_m11 (I : List Nat) (r : Rd) (p : PpuCore) (h : (lcd_r11 I r p).ok = false) : (lcd_r15 I r p).ok = false :=
  lcd_m12 I r p (by
    show (lcd_r12 I r p).ok = false
    unfold lcd_r12
    exact rd_step_mono _ _ h)

theorem lcd_m10 (I : List Nat) (r : Rd) (p : PpuCore) (h : (lcd_r10 I r p).ok = false) : (lcd_r15 I r p).ok = false :=
  lcd_m11 I r p (by
    show (lcd_r11 I r p).ok = false
    unfold lcd_r11
    exact rd_step_mono _ _ h)

theorem lcd_m9 (I : List Nat) (r : Rd) (p : PpuCore) (h : (lcd_r9 I r p).ok = false) : (lcd_r15 I r p).ok = false :=
  lcd_m10 I r p (by
    show (lcd_r10 I r p).ok = false
    unfold lcd_r10
    exact rd_step_mono _ _ h)

theorem lcd_m8 (I : List Nat) (r : Rd) (p : PpuCore) (h : (lcd_r8 I r p).ok = false) : (lcd_r15 I r p).ok = false :=
  lcd_m9 I r p (by
    show (lcd_r9 I r p).ok = false
    unfold lcd_r9
    exact rd_step_mono _ _ h)

theorem lcd_m7 (I : List Nat) (r : Rd) (p : PpuCore) (h : (lcd_r7 I r p).ok = false) : (lcd_r15 I r p).ok = false :=
  lcd_m8 I r p (by
    show (lcd_r8 I r p).ok = false
    unfold lcd_r8
    exact rd_skip_mono _ _ _ h)

theorem lcd_m6 (I : List Nat) (r : Rd) (p : PpuCore) (h : (lcd_r6 I r p).ok = false) : (lcd_r15 I r p).ok = false :=
  lcd_m7 I r p (by
    show (lcd_r7 I r p).ok = false
    unfold lcd_r7
    exact rd_step_mono _ _ h)

theorem lcd_m5 (I : List Nat) (r : Rd) (p : PpuCore) (h : (lcd_r5 I r p).ok = false) : (lcd_r15 I r p).ok = false :=
  lcd_m6 I r p (by
    show (lcd_r6 I r p).ok = false
    unfold lcd_r6
    exact rd_step_mono _ _ h)

theorem lcd_m4 (I : List Nat) (r : Rd) (p : PpuCore) (h : (lcd_r4 I r p).ok = false) : (lcd_r15 I r p).ok = false :=
  lcd_m5 I r p (by
    show (lcd_r5 I r p).ok = false
    unfold lcd_r5
    exact rd_skip_mono _ _ _ h)

theorem lcd_m3 (I : List Nat) (r : Rd) (p : PpuCore) (h : (lcd_r3 I r p).ok = false) : (lcd_r15 I r p).ok = false :=
  lcd_m4 I r p (by
    show (lcd_r4 I r p).ok = false
    unfold lcd_r4
    exact rd_skip_mono _ _ _ h)

theorem lcd_m2 (I : List Nat) (r : Rd) (p : PpuCore) (h : (lcd_r2 I r p).ok = false) : (lcd_r15 I r p).ok = false :=
  lcd_m3 I r p (by
    show (lcd_r3 I r p).ok = false
    unfold lcd_r3
    exact rd_skip_mono _ _ _ h)

theorem lcd_m1 (I : List Nat) (r : Rd) (p : PpuCore) (h : (lcd_r1 I r p).ok = false) : (lcd_r15 I r p).ok = false :=
  lcd_m2 I r p (by
    show (lcd_r2 I r p).ok = false
    unfold lcd_r2
    exact rd_words_end_mono _ _ _ _ h)

theorem lcd_m0 (I : List Nat) (r : Rd) (p : PpuCore) (h : (r).ok = false) : (lcd_r15 I r p).ok = false :=
  lcd_m1 I r p (by
    show (lcd_r1 I r p).ok = false
    unfold lcd_r1
    exact rd_step_mono _ _ h)

theorem lcd_mend (I : List Nat) (r : Rd) (p : PpuCore) (h : r.ok = false) : (lcd_end I r p).ok = false := lcd_m0 I r p h

theorem render_m22 (I : List Nat) (r : Rd) (p : PpuCore) (h : (render_r22 I r p).ok = false) : (render_r22 I r p).ok = false :=
  h

theorem render_m21 (I : List Nat) (r : Rd) (p : PpuCore) (h : (render_r21 I r p).ok = false) : (render_r22 I r p).ok = false :=
  render_m22 I r p (by
    show (render_r22 I r p).ok = false
    unfold render_r22
    exact rd_bool_end_mono _ _ h)

theorem render_m20 (I : List Nat) (r : Rd) (p : PpuCore) (h : (render_r20 I r p).ok = false) : (render_r22 I r p).ok = false :=
  render_m21 I r p (by
    show (render_r21 I r p).ok = false
    unfold render_r21
    exact rd_step_mono _ _ h)

theorem render_m19 (I : List Nat) (r : Rd) (p : PpuCore) (h : (render_r19 I r p).ok = false) : (render_r22 I r p).ok = false :=
  render_m20 I r p (by
    show (render_r20 I r p).ok = false
    unfold render_r20
    exact rd_step_mono _ _ h)

theorem render_m18 (I : List Nat) (r : Rd) (p : PpuCore) (h : (render_r18 I r p).ok = false) : (render_r22 I r p).ok = false :=
  render_m19 I r p (by
    show (render_r19 I r p).ok = false
    unfold render_r19
    exact rd_step_mono _ _ h)

theorem render_m17 (I : List Nat) (r : Rd) (p : PpuCore) (h : (render_r17 I r p).ok = false) : (render_r22 I r p).ok = false :=
  render_m18 I r p (by
    show (render_r18 I r p).ok = false
    unfold render_r18
    exact rd_step_mono _ _ h)

theorem render_m16 (I : List Nat) (r : Rd) (p : PpuCore) (h : (render_r16 I r p).ok = false) : (render_r22 I r p).ok = false :=
  render_m17 I r p (by
    show (render_r17 I r p).ok = false
    unfold render_r17
    exact rd_step_mono _ _ h)

theorem render_m15 (I : List Nat) (r : Rd) (p : PpuCore) (h : (render_r15 I r p).ok = false) : (render_r22 I r p).ok = false :=
  render_m16 I r p (by
    show (render_r16 I r p).ok = false
    unfold render_r16
    exact rd_step_mono _ _ h)

theorem render_m14 (I : List Nat) (r : Rd) (p : PpuCore) (h : (render_r14 I r p).ok = false) : (render_r22 I r p).ok = false :=
  render_m15 I r p (by
    show (render_r15 I r p).ok = false
    unfold render_r15
    exact rd_step_mono _ _ h)

theorem render_m13 (I : List Nat) (r : Rd) (p : PpuCore) (h : (render_r13 I r p).ok = false) : (render_r22 I r p).ok = false :=
  render_m14 I r p (by
    show (render_r14 I r p).ok = false
    unfold render_r14
    exact rd_step_mono _ _ h)

theorem render_m12 (I : List Nat) (r : Rd) (p : PpuCore) (h : (render_r12 I r p).ok = false) : (render_r22 I r p).ok = false :=
  render_m13 I r p (by
    show (render_r13 I r p).ok = false
    unfold render_r13
    exact rd_step_mono _ _ h)

theorem render_m11 (I : List Nat) (r : Rd) (p : PpuCore) (h : (render_r11 I r p).ok = false) : (render_r22 I r p).ok = false :=
  render_m12 I r p (by
    show (render_r12 I r p).ok = false
    unfold render_r12
    exact rd_step_mono _ _ h)

theorem render_m10 (I : List Nat) (r : Rd) (p : PpuCore) (h : (render_r10 I r p).ok = false) : (render_r22 I r p).ok = false :=
  render_m11 I r p (by
    show (render_r11 I r p).ok = false
    unfold render_r11
    exact rd_step_mono _ _ h)

theorem render_m9 (I : List Nat) (r : Rd) (p : PpuCore) (h : (render_r9 I r p).ok = false) : (render_r22 I r p).ok = false :=
  render_m10 I r p (by
    show (render_r10 I r p).ok = false
    unfold render_r10
    exact rd_step_mono _ _ h)

theorem render_m8 (I : List Nat) (r : Rd) (p : PpuCore) (h : (render_r8 I r p).ok = false) : (render_r22 I r p).ok = false :=
  render_m9 I r p (by
    show (render_r9 I r p).ok = false
    unfold render_r9
    exact rd_step_mono _ _ h)

theorem render_m7 (I : List Nat) (r : Rd) (p : PpuCore) (h : (render_r7 I r p).ok = false) : (render_r22 I r p).ok = false :=
  render_m8 I r p (by
    show (render_r8 I r p).ok = false
    unfold render_r8
    exact rd_step_mono _ _ h)

theorem render_m6 (I : List Nat) (r : Rd) (p : PpuCore) (h : (render_r6 I r p).ok = false) : (render_r22 I r p).ok = false :=
  render_m7 I r p (by
    show (render_r7 I r p).ok = false
    unfold render_r7
    exact rd_step_mono _ _ h)

theorem render_m5 (I : List Nat) (r : Rd) (p : PpuCore) (h : (render_r5 I r p).ok = false) : (render_r22 I r p).ok = false :=
  render_m6 I r p (by
    show (render_r6 I r p).ok = false
    unfold render_r6
    exact rd_skip_mono _ _ _ h)

theorem render_m4 (I : List Nat) (r : Rd) (p : PpuCore) (h : (render_r4 I r p).ok = false) : (render_r22 I r p).ok = false :=
  render_m5 I r p (by
    show (render_r5 I r p).ok = false
    unfold render_r5
    exact rd_skip_mono _ _ _ h)

theorem render_m3 (I : List Nat) (r : Rd) (p : PpuCore) (h : (render_r3 I r p).ok = false) : (render_r22 I r p).ok = false :=
  render_m4 I r p (by
    show (render_r4 I r p).ok = false
    unfold render_r4
    exact rd_skip_mono _ _ _ h)

theorem render_m2 (I : List Nat) (r : Rd) (p : PpuCore) (h : (render_r2 I r p).ok = false) : (render_r22 I r p).ok = false :=
  render_m3 I r p (by
    show (render_r3 I r p).ok = false
    unfold render_r3
    exact rd_skip_mono _ _ _ h)

theorem render_m1 (I : List Nat) (r : Rd) (p : PpuCore) (h : (render_r1 I r p).ok = false) : (render_r22 I r p).ok = false :=
  render_m2 I r p (by
    show (render_r2 I r p).ok = false
    unfold render_r2
    exact rd_skip_mono _ _ _ h)

theorem render_m0 (I : List Nat) (r : Rd) (p : PpuCore) (h : (r).ok = false) : (render_r22 I r p).ok = false :=
  render_m1 I r p (by
    show (render_r1 I r p).ok = false
    unfold render_r1
    exact chk_mono _ _ _ (rd_step_mono _ _ h))

theorem render_mend (I : List Nat) (r : Rd) (p : PpuCore) (h : r.ok = false) : (render_end I r p).ok = false := render_m0 I r p h

theorem sprites_m15 (I : List Nat) (r : Rd) (p : PpuCore) (h : (sprites_r15 I r p).ok = false) : (sprites_r15 I r p).ok = false :=
  h

theorem sprites_m14 (I : List Nat) (r : Rd) (p : PpuCore) (h : (sprites_r14 I r p).ok = false) : (sprites_r15 I r p).ok = false :=
  sprites_m15 I r p (by
    show (sprites_r15 I r p).ok = false
    unfold sprites_r15
    exact rd_skip_mono _ _ _ h)

theorem sprites_m13 (I : List Nat) (r : Rd) (p : PpuCore) (h : (sprites_r13 I r p).ok = false) : (sprites_r15 I r p).ok = false :=
  sprites_m14 I r p (by
    show (sprites_r14 I r p).ok = false
    unfold sprites_r14
    exact rd_skip_mono _ _ _ h)

theorem sprites_m12 (I : List Nat) (r : Rd) (p : PpuCore) (h : (sprites_r12 I r p).ok = false) : (sprites_r15 I r p).ok = false :=
  sprites_m13 I r p (by
    show (sprites_r13 I r p).ok = false
    unfold sprites_r13
    exact rd_bool_end_mono _ _ h)

theorem sprites_m11 (I : List Nat) (r : Rd) (p : PpuCore) (h : (sprites_r11 I r p).ok = false) : (sprites_r15 I r p).ok = false :=
  sprites_m12 I r p (by
    show (sprites_r12 I r p).ok = false
    unfold sprites_r12
    exact rd_step_mono _ _ h)

theorem sprites_m10 (I : List Nat) (r : Rd) (p : PpuCore) (h : (sprites_r10 I r p).ok = false) : (sprites_r15 I r p).ok = false :=
  sprites_m11 I r p (by
    show (sprites_r11 I r p).ok = false
    unfold sprites_r11
    exact rd_skip_mono _ _ _ h)

theorem sprites_m9 (I : List Nat) (r : Rd) (p : PpuCore) (h : (sprites_r9 I r p).ok = false) : (sprites_r15 I r p).ok = false :=
  sprites_m10 I r p (by
    show (sprites_r10 I r p).ok = false
    unfold sprites_r10
    exact rd_bools_end_mono _ _ _ h)

theorem sprites_m8 (I : List Nat) (r : Rd) (p : PpuCore) (h : (sprites_r8 I r p).ok = false) : (sprites_r15 I r p).ok = false :=
  sprites_m9 I r p (by
    show (sprites_r9 I r p).ok = false
    unfold sprites_r9
    exact rd_skip_mono _ _ _ h)

theorem sprites_m7 (I : List Nat) (r : Rd) (p : PpuCore) (h : (sprites_r7 I r p).ok = false) : (sprites_r15 I r p).ok = false :=
  sprites_m8 I r p (by
    show (sprites_r8 I r p).ok = false
    unfold sprites_r8
    exact rd_step_mono _ _ h)

theorem sprites_m6 (I : List Nat) (r : Rd) (p : PpuCore) (h : (sprites_r6 I r p).ok = false) : (sprites_r15 I r p).ok = false :=
  sprites_m7 I r p (by
    show (sprites_r7 I r p).ok = false
    unfold sprites_r7
    exact rd_step_mono _ _ h)

theorem sprites_m5 (I : List Nat) (r : Rd) (p : PpuCore) (h : (sprites_r5 I r p).ok = false) : (sprites_r15 I r p).ok = false :=
  sprites_m6 I r p (by
    show (sprites_r6 I r p).ok = false
    unfold sprites_r6
    exact rd_step_mono _ _ h)

theorem sprites_m4 (I : List Nat) (r : Rd) (p : PpuCore) (h : (sprites_r4 I r p).ok = false) : (sprites_r15 I r p).ok = false :=
  sprites_m5 I r p (by
    show (sprites_r5 I r p).ok = false
    unfold sprites_r5
    exact rd_words_end_mono _ _ _ _ h)

theorem sprites_m3 (I : List Nat) (r : Rd) (p : PpuCore) (h : (sprites_r3 I r p).ok = false) : (sprites_r15 I r p).ok = false :=
  sprites_m4 I r p (by
    show (sprites_r4 I r p).ok = false
    unfold sprites_r4
    exact rd_skip_mono _ _ _ h)

theorem sprites_m2 (I : List Nat) (r : Rd) (p : PpuCore) (h : (sprites_r2 I r p).ok = false) : (sprites_r15 I r p).ok = false :=
  sprites_m3 I r p (by
    show (sprites_r3 I r p).ok = false
    unfold sprites_r3
    exact rd_skip_mono _ _ _ h)

theorem sprites_m1 (I : List Nat) (r : Rd) (p : PpuCore) (h : (sprites_r1 I r p).ok = false) : (sprites_r15 I r p).ok = false :=
  sprites_m2 I r p (by
    show (sprites_r2 I r p).ok = false
    unfold sprites_r2
    exact rd_skip_mono _ _ _ h)

theorem sprites_m0 (I : List Nat) (r : Rd) (p : PpuCore) (h : (r).ok = false) : (sprites_r15 I r p).ok = false :=
  sprites_m1 I r p (by
    show (sprites_r1 I r p).ok = false
    unfold sprites_r1
    exact rd_skip_mono _ _ _ h)

theorem sprites_mend (I : List Nat) (r : Rd) (p : PpuCore) (h : r.ok = false) : (sprites_end I r p).ok = false := sprites_m0 I r p h

theorem window_m21 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (window_r21 I r p).ok = false) : (window_r21 I r p).ok = false :=
  h

theorem window_m20 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (window_r20 I r p).ok = false) : (window_r21 I r p).ok = false :=
  window_m21 I r p (by
    show (window_r21 I r p).ok = false
    unfold window_r21
    exact rd_bool_end_mono _ _ h)

theorem window_m19 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (window_r19 I r p).ok = false) : (window_r21 I r p).ok = false :=
  window_m20 I r p (by
    show (window_r20 I r p).ok = false
    unfold window_r20
    exact rd_bool_end_mono _ _ h)

theorem window_m18 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (window_r18 I r p).ok = false) : (window_r21 I r p).ok = false :=
  window_m19 I r p (by
    show (window_r19 I r p).ok = false
    unfold window_r19
    exact rd_skip_mono _ _ _ h)

theorem window_m17 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (window_r17 I r p).ok = false) : (window_r21 I r p).ok = false :=
  window_m18 I r p (by
    show (window_r18 I r p).ok = false
    unfold window_r18
    exact rd_skip_mono _ _ _ h)

theorem window_m16 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (window_r16 I r p).ok = false) : (window_r21 I r p).ok = false :=
  window_m17 I r p (by
    show (window_r17 I r p).ok = false
    unfold window_r17
    exact rd_step_mono _ _ h)

theorem window_m15 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (window_r15 I r p).ok = false) : (window_r21 I r p).ok = false :=
  window_m16 I r p (by
    show (window_r16 I r p).ok = false
    unfold window_r16
    exact rd_step_mono _ _ h)

theorem window_m14 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (window_r14 I r p).ok = false) : (window_r21 I r p).ok = false :=
  window_m15 I r p (by
    show (window_r15 I r p).ok = false
    unfold window_r15
    exact rd_skip_mono _ _ _ h)

theorem window_m13 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (window_r13 I r p).ok = false) : (window_r21 I r p).ok = false :=
  window_m14 I r p (by
    show (window_r14 I r p).ok = false
    unfold window_r14
    exact rd_skip_mono _ _ _ h)

theorem window_m12 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (window_r12 I r p).ok = false) : (window_r21 I r p).ok = false :=
  window_m13 I r p (by
    show (window_r13 I r p).ok = false
    unfold window_r13
    exact rd_skip_mono _ _ _ h)

theorem window_m11 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (window_r11 I r p).ok = false) : (window_r21 I r p).ok = false :=
  window_m12 I r p (by
    show (window_r12 I r p).ok = false
    unfold window_r12
    exact chk_mono _ _ _ h)

theorem window_m10 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (window_r10 I r p).ok = false) : (window_r21 I r p).ok = false :=
  window_m11 I r p (by
    show (window_r11 I r p).ok = false
    unfold window_r11
    exact rd_step_mono _ _ h)

theorem window_m9 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (window_r9 I r p).ok = false) : (window_r21 I r p).ok = false :=
  window_m10 I r p (by
    show (window_r10 I r p).ok = false
    unfold window_r10
    exact rd_bool_end_mono _ _ h)

theorem window_m8 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (window_r8 I r p).ok = false) : (window_r21 I r p).ok = false :=
  window_m9 I r p (by
    show (window_r9 I r p).ok = false
    unfold window_r9
    exact rd_step_mono _ _ h)

theorem window_m7 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (window_r7 I r p).ok = false) : (window_r21 I r p).ok = false :=
  window_m8 I r p (by
    show (window_r8 I r p).ok = false
    unfold window_r8
    exact rd_bool_end_mono _ _ h)

theorem window_m6 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (window_r6 I r p).ok = false) : (window_r21 I r p).ok = false :=
  window_m7 I r p (by
    show (window_r7 I r p).ok = false
    unfold window_r7
    exact rd_bool_end_mono _ _ h)

theorem window_m5 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (window_r5 I r p).ok = false) : (window_r21 I r p).ok = false :=
  window_m6 I r p (by
    show (window_r6 I r p).ok = false
    unfold window_r6
    exact rd_bool_end_mono _ _ h)

theorem window_m4 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (window_r4 I r p).ok = false) : (window_r21 I r p).ok = false :=
  window_m5 I r p (by
    show (window_r5 I r p).ok = false
    unfold window_r5
    exact rd_bool_end_mono _ _ h)

theorem window_m3 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (window_r3 I r p).ok = false) : (window_r21 I r p).ok = false :=
  window_m4 I r p (by
    show (window_r4 I r p).ok = false
    unfold window_r4
    exact rd_step_mono _ _ h)

theorem window_m2 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (window_r2 I r p).ok = false) : (window_r21 I r p).ok = false :=
  window_m3 I r p (by
    show (window_r3 I r p).ok = false
    unfold window_r3
    exact rd_step_mono _ _ h)

theorem window_m1 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (window_r1 I r p).ok = false) : (window_r21 I r p).ok = false :=
  window_m2 I r p (by
    show (window_r2 I r p).ok = false
    unfold window_r2
    exact rd_bool_end_mono _ _ h)

theorem window_m0 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (r).ok = false) : (window_r21 I r p).ok = false :=
  window_m1 I r p (by
    show (window_r1 I r p).ok = false
    unfold window_r1
    exact rd_bool_end_mono _ _ h)

theorem window_mend (I : List Nat) (r : Rd) (p : PpuFifo) (h : r.ok = false) : (window_end I r p).ok = false := window_m0 I r p h

theorem pipeline_m32 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (pipeline_r32 I r p).ok = false) : (pipeline_r32 I r p).ok = false :=
  h

theorem pipeline_m31 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (pipeline_r31 I r p).ok = false) : (pipeline_r32 I r p).ok = false :=
  pipeline_m32 I r p (by
    show (pipeline_r32 I r p).ok = false
    unfold pipeline_r32
    exact chk_mono _ _ _ h)

theorem pipeline_m30 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (pipeline_r30 I r p).ok = false) : (pipeline_r32 I r p).ok = false :=
  pipeline_m31 I r p (by
    show (pipeline_r31 I r p).ok = false
    unfold pipeline_r31
    exact rd_skip_mono _ _ _ h)

theorem pipeline_m29 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (pipeline_r29 I r p).ok = false) : (pipeline_r32 I r p).ok = false :=
  pipeline_m30 I r p (by
    show (pipeline_r30 I r p).ok = false
    unfold pipeline_r30
    exact rd_skip_mono _ _ _ h)

theorem pipeline_m28 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (pipeline_r28 I r p).ok = false) : (pipeline_r32 I r p).ok = false :=
  pipeline_m29 I r p (by
    show (pipeline_r29 I r p).ok = false
    unfold pipeline_r29
    exact rd_bool_end_mono _ _ h)

theorem pipeline_m27 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (pipeline_r27 I r p).ok = false) : (pipeline_r32 I r p).ok = false :=
  pipeline_m28 I r p (by
    show (pipeline_r28 I r p).ok = false
    unfold pipeline_r28
    exact rd_step_mono _ _ h)

theorem pipeline_m26 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (pipeline_r26 I r p).ok = false) : (pipeline_r32 I r p).ok = false :=
  pipeline_m27 I r p (by
    show (pipeline_r27 I r p).ok = false
    unfold pipeline_r27
    exact rd_step_mono _ _ h)

theorem pipeline_m25 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (pipeline_r25 I r p).ok = false) : (pipeline_r32 I r p).ok = false :=
  pipeline_m26 I r p (by
    show (pipeline_r26 I r p).ok = false
    unfold pipeline_r26
    exact rd_skip_mono _ _ _ h)

theorem pipeline_m24 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (pipeline_r24 I r p).ok = false) : (pipeline_r32 I r p).ok = false :=
  pipeline_m25 I r p (by
    show (pipeline_r25 I r p).ok = false
    unfold pipeline_r25
    exact rd_step_mono _ _ h)

theorem pipeline_m23 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (pipeline_r23 I r p).ok = false) : (pipeline_r32 I r p).ok = false :=
  pipeline_m24 I r p (by
    show (pipeline_r24 I r p).ok = false
    unfold pipeline_r24
    exact rd_bool_end_mono _ _ h)

theorem pipeline_m22 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (pipeline_r22 I r p).ok = false) : (pipeline_r32 I r p).ok = false :=
  pipeline_m23 I r p (by
    show (pipeline_r23 I r p).ok = false
    unfold pipeline_r23
    exact rd_step_mono _ _ h)

theorem pipeline_m21 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (pipeline_r21 I r p).ok = false) : (pipeline_r32 I r p).ok = false :=
  pipeline_m22 I r p (by
    show (pipeline_r22 I r p).ok = false
    unfold pipeline_r22
    exact rd_step_mono _ _ h)

theorem pipeline_m20 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (pipeline_r20 I r p).ok = false) : (pipeline_r32 I r p).ok = false :=
  pipeline_m21 I r p (by
    show (pipeline_r21 I r p).ok = false
    unfold pipeline_r21
    exact rd_skip_mono _ _ _ h)

theorem pipeline_m19 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (pipeline_r19 I r p).ok = false) : (pipeline_r32 I r p).ok = false :=
  pipeline_m20 I r p (by
    show (pipeline_r20 I r p).ok = false
    unfold pipeline_r20
    exact rd_bools_end_mono _ _ _ h)

theorem pipeline_m18 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (pipeline_r18 I r p).ok = false) : (pipeline_r32 I r p).ok = false :=
  pipeline_m19 I r p (by
    show (pipeline_r19 I r p).ok = false
    unfold pipeline_r19
    exact rd_skip_mono _ _ _ h)

theorem pipeline_m17 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (pipeline_r17 I r p).ok = false) : (pipeline_r32 I r p).ok = false :=
  pipeline_m18 I r p (by
    show (pipeline_r18 I r p).ok = false
    unfold pipeline_r18
    exact rd_skip_mono _ _ _ h)

theorem pipeline_m16 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (pipeline_r16 I r p).ok = false) : (pipeline_r32 I r p).ok = false :=
  pipeline_m17 I r p (by
    show (pipeline_r17 I r p).ok = false
    unfold pipeline_r17
    exact rd_step_mono _ _ h)

theorem pipeline_m15 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (pipeline_r15 I r p).ok = false) : (pipeline_r32 I r p).ok = false :=
  pipeline_m16 I r p (by
    show (pipeline_r16 I r p).ok = false
    unfold pipeline_r16
    exact rd_step_mono _ _ h)

theorem pipeline_m14 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (pipeline_r14 I r p).ok = false) : (pipeline_r32 I r p).ok = false :=
  pipeline_m15 I r p (by
    show (pipeline_r15 I r p).ok = false
    unfold pipeline_r15
    exact rd_bools_end_mono _ _ _ h)

theorem pipeline_m13 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (pipeline_r13 I r p).ok = false) : (pipeline_r32 I r p).ok = false :=
  pipeline_m14 I r p (by
    show (pipeline_r14 I r p).ok = false
    unfold pipeline_r14
    exact rd_skip_mono _ _ _ h)

theorem pipeline_m12 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (pipeline_r12 I r p).ok = false) : (pipeline_r32 I r p).ok = false :=
  pipeline_m13 I r p (by
    show (pipeline_r13 I r p).ok = false
    unfold pipeline_r13
    exact rd_skip_mono _ _ _ h)

theorem pipeline_m11 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (pipeline_r11 I r p).ok = false) : (pipeline_r32 I r p).ok = false :=
  pipeline_m12 I r p (by
    show (pipeline_r12 I r p).ok = false
    unfold pipeline_r12
    exact rd_step_mono _ _ h)

theorem pipeline_m10 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (pipeline_r10 I r p).ok = false) : (pipeline_r32 I r p).ok = false :=
  pipeline_m11 I r p (by
    show (pipeline_r11 I r p).ok = false
    unfold pipeline_r11
    exact rd_step_mono _ _ h)

theorem pipeline_m9 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (pipeline_r9 I r p).ok = false) : (pipeline_r32 I r p).ok = false :=
  pipeline_m10 I r p (by
    show (pipeline_r10 I r p).ok = false
    unfold pipeline_r10
    exact rd_skip_mono _ _ _ h)

theorem pipeline_m8 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (pipeline_r8 I r p).ok = false) : (pipeline_r32 I r p).ok = false :=
  pipeline_m9 I r p (by
    show (pipeline_r9 I r p).ok = false
    unfold pipeline_r9
    exact rd_skip_mono _ _ _ h)

theorem pipeline_m7 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (pipeline_r7 I r p).ok = false) : (pipeline_r32 I r p).ok = false :=
  pipeline_m8 I r p (by
    show (pipeline_r8 I r p).ok = false
    unfold pipeline_r8
    exact rd_step_mono _ _ h)

theorem pipeline_m6 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (pipeline_r6 I r p).ok = false) : (pipeline_r32 I r p).ok = false :=
  pipeline_m7 I r p (by
    show (pipeline_r7 I r p).ok = false
    unfold pipeline_r7
    exact rd_bool_end_mono _ _ h)

theorem pipeline_m5 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (pipeline_r5 I r p).ok = false) : (pipeline_r32 I r p).ok = false :=
  pipeline_m6 I r p (by
    show (pipeline_r6 I r p).ok = false
    unfold pipeline_r6
    exact rd_skip_mono _ _ _ h)

theorem pipeline_m4 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (pipeline_r4 I r p).ok = false) : (pipeline_r32 I r p).ok = false :=
  pipeline_m5 I r p (by
    show (pipeline_r5 I r p).ok = false
    unfold pipeline_r5
    exact rd_step_mono _ _ h)

theorem pipeline_m3 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (pipeline_r3 I r p).ok = false) : (pipeline_r32 I r p).ok = false :=
  pipeline_m4 I r p (by
    show (pipeline_r4 I r p).ok = false
    unfold pipeline_r4
    exact rd_step_mono _ _ h)

theorem pipeline_m2 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (pipeline_r2 I r p).ok = false) : (pipeline_r32 I r p).ok = false :=
  pipeline_m3 I r p (by
    show (pipeline_r3 I r p).ok = false
    unfold pipeline_r3
    exact rd_skip_mono _ _ _ h)

theorem pipeline_m1 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (pipeline_r1 I r p).ok = false) : (pipeline_r32 I r p).ok = false :=
  pipeline_m2 I r p (by
    show (pipeline_r2 I r p).ok = false
    unfold pipeline_r2
    exact rd_skip_mono _ _ _ h)

theorem pipeline_m0 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (r).ok = false) : (pipeline_r32 I r p).ok = false :=
  pipeline_m1 I r p (by
    show (pipeline_r1 I r p).ok = false
    unfold pipeline_r1
    exact rd_step_mono _ _ h)

theorem pipeline_mend (I : List Nat) (r : Rd) (p : PpuFifo) (h : r.ok = false) : (pipeline_end I r p).ok = false := pipeline_m0 I r p h

theorem fifo_m25 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (fifo_r25 I r p).ok = false) : (fifo_r25 I r p).ok = false :=
  h

theorem fifo_m24 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (fifo_r24 I r p).ok = false) : (fifo_r25 I r p).ok = false :=
  fifo_m25 I r p (by
    show (fifo_r25 I r p).ok = false
    unfold fifo_r25
    exact pipeline_mend _ _ _ h)

theorem fifo_m23 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (fifo_r23 I r p).ok = false) : (fifo_r25 I r p).ok = false :=
  fifo_m24 I r p (by
    show (fifo_r24 I r p).ok = false
    unfold fifo_r24
    exact window_mend _ _ _ h)

theorem fifo_m22 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (fifo_r22 I r p).ok = false) : (fifo_r25 I r p).ok = false :=
  fifo_m23 I r p (by
    show (fifo_r23 I r p).ok = false
    unfold fifo_r23
    exact rd_bool_end_mono _ _ h)

theorem fifo_m21 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (fifo_r21 I r p).ok = false) : (fifo_r25 I r p).ok = false :=
  fifo_m22 I r p (by
    show (fifo_r22 I r p).ok = false
    unfold fifo_r22
    exact rd_bool_end_mono _ _ h)

theorem fifo_m20 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (fifo_r20 I r p).ok = false) : (fifo_r25 I r p).ok = false :=
  fifo_m21 I r p (by
    show (fifo_r21 I r p).ok = false
    unfold fifo_r21
    exact rd_bool_end_mono _ _ h)

theorem fifo_m19 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (fifo_r19 I r p).ok = false) : (fifo_r25 I r p).ok = false :=
  fifo_m20 I r p (by
    show (fifo_r20 I r p).ok = false
    unfold fifo_r20
    exact rd_bool_end_mono _ _ h)

theorem fifo_m18 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (fifo_r18 I r p).ok = false) : (fifo_r25 I r p).ok = false :=
  fifo_m19 I r p (by
    show (fifo_r19 I r p).ok = false
    unfold fifo_r19
    exact rd_bool_end_mono _ _ h)

theorem fifo_m17 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (fifo_r17 I r p).ok = false) : (fifo_r25 I r p).ok = false :=
  fifo_m18 I r p (by
    show (fifo_r18 I r p).ok = false
    unfold fifo_r18
    exact rd_step_mono _ _ h)

theorem fifo_m16 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (fifo_r16 I r p).ok = false) : (fifo_r25 I r p).ok = false :=
  fifo_m17 I r p (by
    show (fifo_r17 I r p).ok = false
    unfold fifo_r17
    exact chk_mono _ _ _ h)

theorem fifo_m15 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (fifo_r15 I r p).ok = false) : (fifo_r25 I r p).ok = false :=
  fifo_m16 I r p (by
    show (fifo_r16 I r p).ok = false
    unfold fifo_r16
    exact rd_step_mono _ _ h)

theorem fifo_m14 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (fifo_r14 I r p).ok = false) : (fifo_r25 I r p).ok = false :=
  fifo_m15 I r p (by
    show (fifo_r15 I r p).ok = false
    unfold fifo_r15
    exact rd_skip_mono _ _ _ h)

theorem fifo_m13 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (fifo_r13 I r p).ok = false) : (fifo_r25 I r p).ok = false :=
  fifo_m14 I r p (by
    show (fifo_r14 I r p).ok = false
    unfold fifo_r14
    exact rd_skip_mono _ _ _ h)

theorem fifo_m12 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (fifo_r12 I r p).ok = false) : (fifo_r25 I r p).ok = false :=
  fifo_m13 I r p (by
    show (fifo_r13 I r p).ok = false
    unfold fifo_r13
    exact rd_words_end_mono _ _ _ _ h)

theorem fifo_m11 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (fifo_r11 I r p).ok = false) : (fifo_r25 I r p).ok = false :=
  fifo_m12 I r p (by
    show (fifo_r12 I r p).ok = false
    unfold fifo_r12
    exact rd_step_mono _ _ h)

theorem fifo_m10 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (fifo_r10 I r p).ok = false) : (fifo_r25 I r p).ok = false :=
  fifo_m11 I r p (by
    show (fifo_r11 I r p).ok = false
    unfold fifo_r11
    exact rd_step_mono _ _ h)

theorem fifo_m9 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (fifo_r9 I r p).ok = false) : (fifo_r25 I r p).ok = false :=
  fifo_m10 I r p (by
    show (fifo_r10 I r p).ok = false
    unfold fifo_r10
    exact rd_step_mono _ _ h)

theorem fifo_m8 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (fifo_r8 I r p).ok = false) : (fifo_r25 I r p).ok = false :=
  fifo_m9 I r p (by
    show (fifo_r9 I r p).ok = false
    unfold fifo_r9
    exact rd_step_mono _ _ h)

theorem fifo_m7 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (fifo_r7 I r p).ok = false) : (fifo_r25 I r p).ok = false :=
  fifo_m8 I r p (by
    show (fifo_r8 I r p).ok = false
    unfold fifo_r8
    exact rd_step_mono _ _ h)

theorem fifo_m6 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (fifo_r6 I r p).ok = false) : (fifo_r25 I r p).ok = false :=
  fifo_m7 I r p (by
    show (fifo_r7 I r p).ok = false
    unfold fifo_r7
    exact rd_step_mono _ _ h)

theorem fifo_m5 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (fifo_r5 I r p).ok = false) : (fifo_r25 I r p).ok = false :=
  fifo_m6 I r p (by
    show (fifo_r6 I r p).ok = false
    unfold fifo_r6
    exact rd_step_mono _ _ h)

theorem fifo_m4 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (fifo_r4 I r p).ok = false) : (fifo_r25 I r p).ok = false :=
  fifo_m5 I r p (by
    show (fifo_r5 I r p).ok = false
    unfold fifo_r5
    exact rd_step_mono _ _ h)

theorem fifo_m3 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (fifo_r3 I r p).ok = false) : (fifo_r25 I r p).ok = false :=
  fifo_m4 I r p (by
    show (fifo_r4 I r p).ok = false
    unfold fifo_r4
    exact rd_bool_end_mono _ _ h)

theorem fifo_m2 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (fifo_r2 I r p).ok = false) : (fifo_r25 I r p).ok = false :=
  fifo_m3 I r p (by
    show (fifo_r3 I r p).ok = false
    unfold fifo_r3
    exact rd_skip_mono _ _ _ h)

theorem fifo_m1 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (fifo_r1 I r p).ok = false) : (fifo_r25 I r p).ok = false :=
  fifo_m2 I r p (by
    show (fifo_r2 I r p).ok = false
    unfold fifo_r2
    exact rd_step_mono _ _ h)

theorem fifo_m0 (I : List Nat) (r : Rd) (p : PpuFifo) (h : (r).ok = false) : (fifo_r25 I r p).ok = false :=
  fifo_m1 I r p (by
    show (fifo_r1 I r p).ok = false
    unfold fifo_r1
    exact rd_skip_mono _ _ _ h)

theorem fifo_mend (I : List Nat) (r : Rd) (p : PpuFifo) (h : r.ok = false) : (fifo_end I r p).ok = false := fifo_m0 I r p h

theorem head_m9 (I : List Nat) (r : Rd) (p : PpuState) (h : (head_r9 I r p).ok = false) : (head_r9 I r p).ok = false :=
  h

theorem head_m8 (I : List Nat) (r : Rd) (p : PpuState) (h : (head_r8 I r p).ok = false) : (head_r9 I r p).ok = false :=
  head_m9 I r p (by
    show (head_r9 I r p).ok = false
    unfold head_r9
    exact rd_step_mono _ _ h)

theorem head_m7 (I : List Nat) (r : Rd) (p : PpuState) (h : (head_r7 I r p).ok = false) : (head_r9 I r p).ok = false :=
  head_m8 I r p (by
    show (head_r8 I r p).ok = false
    unfold head_r8
    exact rd_skip_mono _ _ _ h)

theorem head_m6 (I : List Nat) (r : Rd) (p : PpuState) (h : (head_r6 I r p).ok = false) : (head_r9 I r p).ok = false :=
  head_m7 I r p (by
    show (head_r7 I r p).ok = false
    unfold head_r7
    exact rd_bool_end_mono _ _ h)

theorem head_m5 (I : List Nat) (r : Rd) (p : PpuState) (h : (head_r5 I r p).ok = false) : (head_r9 I r p).ok = false :=
  head_m6 I r p (by
    show (head_r6 I r p).ok = false
    unfold head_r6
    exact rd_bool_end_mono _ _ h)

theorem head_m4 (I : List Nat) (r : Rd) (p : PpuState) (h : (head_r4 I r p).ok = false) : (head_r9 I r p).ok = false :=
  head_m5 I r p (by
    show (head_r5 I r p).ok = false
    unfold head_r5
    exact rd_bool_end_mono _ _ h)

theorem head_m3 (I : List Nat) (r : Rd) (p : PpuState) (h : (head_r3 I r p).ok = false) : (head_r9 I r p).ok = false :=
  head_m4 I r p (by
    show (head_r4 I r p).ok = false
    unfold head_r4
    exact rd_bool_end_mono _ _ h)

theorem head_m2 (I : List Nat) (r : Rd) (p : PpuState) (h : (head_r2 I r p).ok = false) : (head_r9 I r p).ok = false :=
  head_m3 I r p (by
    show (head_r3 I r p).ok = false
    unfold head_r3
    exact rd_bool_end_mono _ _ h)

theorem head_m1 (I : List Nat) (r : Rd) (p : PpuState) (h : (head_r1 I r p).ok = false) : (head_r9 I r p).ok = false :=
  head_m2 I r p (by
    show (head_r2 I r p).ok = false
    unfold head_r2
    exact rd_bool_end_mono _ _ h)

theorem head_m0 (I : List Nat) (r : Rd) (p : PpuState) (h : (r).ok = false) : (head_r9 I r p).ok = false :=
  head_m1 I r p (by
    show (head_r1 I r p).ok = false
    unfold head_r1
    exact chk_mono _ _ _ (rd_step_mono _ _ h))

theorem head_mend (I : List Nat) (r : Rd) (p : PpuState) (h : r.ok = false) : (head_end I r p).ok = false := head_m0 I r p h

theorem flags_m6 (I : List Nat) (r : Rd) (p : PpuCore) (h : (flags_r6 I r p).ok = false) : (flags_r6 I r p).ok = false :=
  h

theorem flags_m5 (I : List Nat) (r : Rd) (p : PpuCore) (h : (flags_r5 I r p).ok = false) : (flags_r6 I r p).ok = false :=
  flags_m6 I r p (by
    show (flags_r6 I r p).ok = false
    unfold flags_r6
    exact rd_skip_mono _ _ _ h)

theorem flags_m4 (I : List Nat) (r : Rd) (p : PpuCore) (h : (flags_r4 I r p).ok = false) : (flags_r6 I r p).ok = false :=
  flags_m5 I r p (by
    show (flags_r5 I r p).ok = false
    unfold flags_r5
    exact rd_bool_end_mono _ _ h)

theorem flags_m3 (I : List Nat) (r : Rd) (p : PpuCore) (h : (flags_r3 I r p).ok = false) : (flags_r6 I r p).ok = false :=
  flags_m4 I r p (by
    show (flags_r4 I r p).ok = false
    unfold flags_r4
    exact rd_bool_end_mono _ _ h)

theorem flags_m2 (I : List Nat) (r : Rd) (p : PpuCore) (h : (flags_r2 I r p).ok = false) : (flags_r6 I r p).ok = false :=
  flags_m3 I r p (by
    show (flags_r3 I r p).ok = false
    unfold flags_r3
    exact rd_bool_end_mono _ _ h)

theorem flags_m1 (I : List Nat) (r : Rd) (p : PpuCore) (h : (flags_r1 I r p).ok = false) : (flags_r6 I r p).ok = false :=
  flags_m2 I r p (by
    show (flags_r2 I r p).ok = false
    unfold flags_r2
    exact rd_skip_mono _ _ _ h)

theorem flags_m0 (I : List Nat) (r : Rd) (p : PpuCore) (h : (r).ok = false) : (flags_r6 I r p).ok = false :=
  flags_m1 I r p (by
    show (flags_r1 I r p).ok = false
    unfold flags_r1
    exact rd_step_mono _ _ h)

theorem flags_mend (I : List Nat) (r : Rd) (p : PpuCore) (h : r.ok = false) : (flags_end I r p).ok = false := flags_m0 I r p h

theorem ppu_m10 (I : List Nat) (r : Rd) (p : PpuState) (h : (ppu_r10 I r p).ok = false) : (ppu_r10 I r p).ok = false :=
  h

theorem ppu_m9 (I : List Nat) (r : Rd) (p : PpuState) (h : (ppu_r9 I r p).ok = false) : (ppu_r10 I r p).ok = false :=
  ppu_m10 I r p (by
    show (ppu_r10 I r p).ok = false
    unfold ppu_r10
    exact fifo_mend _ _ _ h)

theorem ppu_m8 (I : List Nat) (r : Rd) (p : PpuState) (h : (ppu_r8 I r p).ok = false) : (ppu_r10 I r p).ok = false :=
  ppu_m9 I r p (by
    show (ppu_r9 I r p).ok = false
    unfold ppu_r9
    exact rd_step_mono _ _ h)

theorem ppu_m7 (I : List Nat) (r : Rd) (p : PpuState) (h : (ppu_r7 I r p).ok = false) : (ppu_r10 I r p).ok = false :=
  ppu_m8 I r p (by
    show (ppu_r8 I r p).ok = false
    unfold ppu_r8
    exact rd_words_end_mono _ _ _ _ h)

theorem ppu_m6 (I : List Nat) (r : Rd) (p : PpuState) (h : (ppu_r6 I r p).ok = false) : (ppu_r10 I r p).ok = false :=
  ppu_m7 I r p (by
    show (ppu_r7 I r p).ok = false
    unfold ppu_r7
    exact flags_mend _ _ _ h)

theorem ppu_m5 (I : List Nat) (r : Rd) (p : PpuState) (h : (ppu_r5 I r p).ok = false) : (ppu_r10 I r p).ok = false :=
  ppu_m6 I r p (by
    show (ppu_r6 I r p).ok = false
    unfold ppu_r6
    exact sprites_mend _ _ _ h)

theorem ppu_m4 (I : List Nat) (r : Rd) (p : PpuState) (h : (ppu_r4 I r p).ok = false) : (ppu_r10 I r p).ok = false :=
  ppu_m5 I r p (by
    show (ppu_r5 I r p).ok = false
    unfold ppu_r5
    exact render_mend _ _ _ h)

theorem ppu_m3 (I : List Nat) (r : Rd) (p : PpuState) (h : (ppu_r3 I r p).ok = false) : (ppu_r10 I r p).ok = false :=
  ppu_m4 I r p (by
    show (ppu_r4 I r p).ok = false
    unfold ppu_r4
    exact lcd_mend _ _ _ h)

theorem ppu_m2 (I : List Nat) (r : Rd) (p : PpuState) (h : (ppu_r2 I r p).ok = false) : (ppu_r10 I r p).ok = false :=
  ppu_m3 I r p (by
    show (ppu_r3 I r p).ok = false
    unfold ppu_r3
    exact registers_mend _ _ _ h)

theorem ppu_m1 (I : List Nat) (r : Rd) (p : PpuState) (h : (ppu_r1 I r p).ok = false) : (ppu_r10 I r p).ok = false :=
  ppu_m2 I r p (by
    show (ppu_r2 I r p).ok = false
    unfold ppu_r2
    exact memories_mend _ _ _ h)

theorem ppu_m0 (I : List Nat) (r : Rd) (p : PpuState) (h : (r).ok = false) : (ppu_r10 I r p).ok = false :=
  ppu_m1 I r p (by
    show (ppu_r1 I r p).ok = false
    unfold ppu_r1
    exact head_mend _ _ _ h)

theorem ppu_mend (I : List Nat) (r : Rd) (p : PpuState) (h : r.ok = false) : (ppu_end I r p).ok = false := ppu_m0 I r p h

theorem get_memories_ok (b : ByteArray) (q : Ppu) (wf : WellFormedCore q.toCore) (r : Rd) (h0 : r.ok = true) :
    Done (get_memories q b r.at) (memories_end (nats b) r (absCore q.toCore))
      (fun q' => absCore q'.toCore = memories_get (nats b) r (absCore q.toCore) ∧ WellFormedCore q'.toCore ∧ q'.render = q.render ∧ q'.fifo = q.fifo) := by
  have L_oam : (absCore q.toCore).oam.length = 160 := by
    simp only [absCore, PortLink.bytes, List.length_map, Array.length_toList]
    exact wf.oam
  have L_extra_oam : (absCore q.toCore).extra_oam.length = 96 := by
    simp only [absCore, PortLink.bytes, List.length_map, Array.length_toList]
    exact wf.extra_oam
  have L_bg_pal : (absCore q.toCore).bg_pal.length = 64 := by
    simp only [absCore, PortLink.bytes, List.length_map, Array.length_toList]
    exact wf.bg_pal
  have L_obj_pal : (absCore q.toCore).obj_pal.length = 64 := by
    simp only [absCore, PortLink.bytes, List.length_map, Array.length_toList]
    exact wf.obj_pal
  have L_dmg_colors : (absCore q.toCore).dmg_colors.length = 12 := by
    simp only [absCore, PortLink.bytes, List.length_map, Array.length_toList]
    exact wf.dmg_colors
  have L_bg_palette : (absCore q.toCore).bg_palette.length = 32 := by
    simp only [absCore, PortLink.bytes, List.length_map, Array.length_toList]
    exact wf.bg_palette
  have L_sp_palette : (absCore q.toCore).sp_palette.length = 32 := by
    simp only [absCore, PortLink.bytes, List.length_map, Array.length_toList]
    exact wf.sp_palette
  unfold get_memories
  refine bind (p_u32 b) r h0 (fun h => by
    simp only [memories_end]
    cases vram_fits ((rd_le (nats b) r 4) % 4294967296)
    · rfl
    · exact mem_m0 _ r _ h) (fun n e0 h4 => ?_)
  cases hf : vram_fits ((rd_le (nats b) r 4) % 4294967296)
  · rw [if_pos (vram_bad n e0 hf)]
    refine fail ?_
    simp only [memories_end]; rw [hf]
  have hn := vram_good n e0 hf
  rw [if_neg hn.1]
  have eE : memories_end (nats b) r (absCore q.toCore) = mem_r8 (nats b) r (absCore q.toCore) := by
    simp only [memories_end]; rw [hf]
  have eG : memories_get (nats b) r (absCore q.toCore) = mem_p8 (nats b) r (absCore q.toCore) := by
    simp only [memories_get]; rw [hf]
  simp only [eE, eG]
  refine bind (p_bytes b n.toNat _ e0) (rd_skip (nats b) r 4) h4 (mem_m1 _ r _) (fun vram e1 h1 => ?_)
  refine bind (p_bytes b 160 _ L_oam.symm) (mem_r1 (nats b) r (absCore q.toCore)) h1 (mem_m2 _ r _) (fun oam e2 h2 => ?_)
  refine bind (p_bytes b 96 _ L_extra_oam.symm) (mem_r2 (nats b) r (absCore q.toCore)) h2 (mem_m3 _ r _) (fun extra_oam e3 h3 => ?_)
  refine bind (p_bytes b 64 _ L_bg_pal.symm) (mem_r3 (nats b) r (absCore q.toCore)) h3 (mem_m4 _ r _) (fun bg_pal e4 h4 => ?_)
  refine bind (p_bytes b 64 _ L_obj_pal.symm) (mem_r4 (nats b) r (absCore q.toCore)) h4 (mem_m5 _ r _) (fun obj_pal e5 h5 => ?_)
  refine bind (p_words16 b 12 _ L_dmg_colors.symm) (mem_r5 (nats b) r (absCore q.toCore)) h5 (mem_m6 _ r _) (fun dmg_colors e6 h6 => ?_)
  refine bind (p_words16 b 32 _ L_bg_palette.symm) (mem_r6 (nats b) r (absCore q.toCore)) h6 (mem_m7 _ r _) (fun bg_palette e7 h7 => ?_)
  refine bind (p_words16 b 32 _ L_sp_palette.symm) (mem_r7 (nats b) r (absCore q.toCore)) h7 (mem_m8 _ r _) (fun sp_palette e8 h8 => ?_)
  refine done h8 ?_
  refine ⟨?_, { wf with vram := (by rw [size_bytes e1, ← e0]; exact hn.2), oam := (size_bytes e2).trans L_oam, extra_oam := (size_bytes e3).trans L_extra_oam, bg_pal := (size_bytes e4).trans L_bg_pal, obj_pal := (size_bytes e5).trans L_obj_pal, dmg_colors := (size_words e6).trans ((len_words _ _ _ _).trans L_dmg_colors), bg_palette := (size_words e7).trans ((len_words _ _ _ _).trans L_bg_palette), sp_palette := (size_words e8).trans ((len_words _ _ _ _).trans L_sp_palette) }, rfl, rfl⟩
  · simp only [mem_p1, mem_p2, mem_p3, mem_p4, mem_p5, mem_p6, mem_p7, mem_p8]
    simp only [← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8]
    rfl

theorem get_registers_ok (b : ByteArray) (q : Ppu) (wf : WellFormedCore q.toCore) (r : Rd) (h0 : r.ok = true) :
    Done (get_registers q b r.at) (registers_end (nats b) r (absCore q.toCore))
      (fun q' => absCore q'.toCore = registers_get (nats b) r (absCore q.toCore) ∧ WellFormedCore q'.toCore ∧ q'.render = q.render ∧ q'.fifo = q.fifo) := by
  unfold get_registers
  refine bind (p_u8 b) r h0 (registers_m1 _ r _) (fun io_lcdc e1 h1 => ?_)
  refine bind (p_u8 b) (registers_r1 (nats b) r (absCore q.toCore)) h1 (registers_m2 _ r _) (fun io_stat e2 h2 => ?_)
  refine bind (p_u8 b) (registers_r2 (nats b) r (absCore q.toCore)) h2 (registers_m3 _ r _) (fun io_scy e3 h3 => ?_)
  refine bind (p_u8 b) (registers_r3 (nats b) r (absCore q.toCore)) h3 (registers_m4 _ r _) (fun io_scx e4 h4 => ?_)
  refine bind (p_u8 b) (registers_r4 (nats b) r (absCore q.toCore)) h4 (registers_m5 _ r _) (fun io_lyc e5 h5 => ?_)
  refine bind (p_u8 b) (registers_r5 (nats b) r (absCore q.toCore)) h5 (registers_m6 _ r _) (fun io_dma e6 h6 => ?_)
  refine bind (p_u8 b) (registers_r6 (nats b) r (absCore q.toCore)) h6 (registers_m7 _ r _) (fun io_bgp e7 h7 => ?_)
  refine bind (p_u8 b) (registers_r7 (nats b) r (absCore q.toCore)) h7 (registers_m8 _ r _) (fun io_obp0 e8 h8 => ?_)
  refine bind (p_u8 b) (registers_r8 (nats b) r (absCore q.toCore)) h8 (registers_m9 _ r _) (fun io_obp1 e9 h9 => ?_)
  refine bind (p_u8 b) (registers_r9 (nats b) r (absCore q.toCore)) h9 (registers_m10 _ r _) (fun io_wy e10 h10 => ?_)
  refine bind (p_u8 b) (registers_r10 (nats b) r (absCore q.toCore)) h10 (registers_m11 _ r _) (fun io_wx e11 h11 => ?_)
  refine bind (p_u8 b) (registers_r11 (nats b) r (absCore q.toCore)) h11 (registers_m12 _ r _) (fun io_vbk e12 h12 => ?_)
  refine bind (p_u8 b) (registers_r12 (nats b) r (absCore q.toCore)) h12 (registers_m13 _ r _) (fun io_bcps e13 h13 => ?_)
  refine bind (p_u8 b) (registers_r13 (nats b) r (absCore q.toCore)) h13 (registers_m14 _ r _) (fun io_ocps e14 h14 => ?_)
  refine bind (p_u8 b) (registers_r14 (nats b) r (absCore q.toCore)) h14 (registers_m15 _ r _) (fun io_opri e15 h15 => ?_)
  refine bind (p_u8 b) (registers_r15 (nats b) r (absCore q.toCore)) h15 (registers_m16 _ r _) (fun vram_bank e16 h16 => ?_)
  refine done h16 ?_
  refine ⟨?_, { wf with }, rfl, rfl⟩
  · simp only [registers_get, registers_p1, registers_p2, registers_p3, registers_p4, registers_p5, registers_p6, registers_p7, registers_p8, registers_p9, registers_p10, registers_p11, registers_p12, registers_p13, registers_p14, registers_p15, registers_p16]
    simp only [← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8, ← e9, ← e10, ← e11, ← e12, ← e13, ← e14, ← e15, ← e16]
    rfl

theorem get_lcd_ok (b : ByteArray) (q : Ppu) (wf : WellFormedCore q.toCore) (r : Rd) (h0 : r.ok = true) :
    Done (get_lcd q b r.at) (lcd_end (nats b) r (absCore q.toCore))
      (fun q' => absCore q'.toCore = lcd_get (nats b) r (absCore q.toCore) ∧ WellFormedCore q'.toCore ∧ q'.render = q.render ∧ q'.fifo = q.fifo) := by
  have L_ev : (absCore q.toCore).ev.length = 8 := by
    simp only [absCore, PortLink.bytes, List.length_map, Array.length_toList]
    exact wf.ev
  unfold get_lcd
  refine bind (p_u8 b) r h0 (lcd_m1 _ r _) (fun stat_reg e1 h1 => ?_)
  refine bind (p_words64 b 8 _ L_ev.symm) (lcd_r1 (nats b) r (absCore q.toCore)) h1 (lcd_m2 _ r _) (fun ev e2 h2 => ?_)
  refine bind (p_u64 b) (lcd_r2 (nats b) r (absCore q.toCore)) h2 (lcd_m3 _ r _) (fun ev_ly e3 h3 => ?_)
  refine bind (p_u64 b) (lcd_r3 (nats b) r (absCore q.toCore)) h3 (lcd_m4 _ r _) (fun ev_next e4 h4 => ?_)
  refine bind (p_u64 b) (lcd_r4 (nats b) r (absCore q.toCore)) h4 (lcd_m5 _ r _) (fun next_m0_time e5 h5 => ?_)
  refine bind (p_u8 b) (lcd_r5 (nats b) r (absCore q.toCore)) h5 (lcd_m6 _ r _) (fun ms_lyc e6 h6 => ?_)
  refine bind (p_u8 b) (lcd_r6 (nats b) r (absCore q.toCore)) h6 (lcd_m7 _ r _) (fun ms_stat e7 h7 => ?_)
  refine bind (p_u64 b) (lcd_r7 (nats b) r (absCore q.toCore)) h7 (lcd_m8 _ r _) (fun lyc_time e8 h8 => ?_)
  refine bind (p_u8 b) (lcd_r8 (nats b) r (absCore q.toCore)) h8 (lcd_m9 _ r _) (fun lyc_src e9 h9 => ?_)
  refine bind (p_u8 b) (lcd_r9 (nats b) r (absCore q.toCore)) h9 (lcd_m10 _ r _) (fun lyc_stat_src e10 h10 => ?_)
  refine bind (p_u8 b) (lcd_r10 (nats b) r (absCore q.toCore)) h10 (lcd_m11 _ r _) (fun lyc_cur e11 h11 => ?_)
  refine bind (p_u8 b) (lcd_r11 (nats b) r (absCore q.toCore)) h11 (lcd_m12 _ r _) (fun lyc_stat_cur e12 h12 => ?_)
  refine bind (p_u8 b) (lcd_r12 (nats b) r (absCore q.toCore)) h12 (lcd_m13 _ r _) (fun ly e13 h13 => ?_)
  refine bind (p_u64 b) (lcd_r13 (nats b) r (absCore q.toCore)) h13 (lcd_m14 _ r _) (fun ly_time e14 h14 => ?_)
  refine bind (p_b b) (lcd_r14 (nats b) r (absCore q.toCore)) h14 (lcd_m15 _ r _) (fun ds e15 h15 => ?_)
  refine done h15 ?_
  refine ⟨?_, { wf with ev := (size_words e2).trans ((len_words _ _ _ _).trans L_ev) }, rfl, rfl⟩
  · simp only [lcd_get, lcd_p1, lcd_p2, lcd_p3, lcd_p4, lcd_p5, lcd_p6, lcd_p7, lcd_p8, lcd_p9, lcd_p10, lcd_p11, lcd_p12, lcd_p13, lcd_p14, lcd_p15]
    simp only [← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8, ← e9, ← e10, ← e11, ← e12, ← e13, ← e14, ← e15]
    rfl

theorem get_render_state_ok (b : ByteArray) (q : Ppu) (wf : WellFormedCore q.toCore) (r : Rd) (h0 : r.ok = true) :
    Done (get_render_state q b r.at) (render_end (nats b) r (absCore q.toCore))
      (fun q' => absCore q'.toCore = render_get (nats b) r (absCore q.toCore) ∧ WellFormedCore q'.toCore ∧ q'.render = q.render ∧ q'.fifo = q.fifo) := by
  unfold get_render_state
  refine bind (p_u8 b) r h0 (fun h => render_m1 _ r _ (chk_mono _ _ _ h)) (fun st e0 hs => ?_)
  refine chk (c := st.toNat ≥ 23) (Nat.blt 22 (RatboyModel.Spec.PpuPalette.at (nats b) r.at)) (rd_step (nats b) r)
    (render_r1 (nats b) r (absCore q.toCore)) rfl (by rw [← e0, Nat.blt_eq]; exact Iff.rfl) hs (render_m1 _ r _) (fun hc h1 => ?_)
  refine bind (p_u64 b) (render_r1 (nats b) r (absCore q.toCore)) h1 (render_m2 _ r _) (fun now e2 h2 => ?_)
  refine bind (p_u64 b) (render_r2 (nats b) r (absCore q.toCore)) h2 (render_m3 _ r _) (fun last_m0_time e3 h3 => ?_)
  refine bind (p_i64 b) (render_r3 (nats b) r (absCore q.toCore)) h3 (render_m4 _ r _) (fun cycles e4 h4 => ?_)
  refine bind (p_u32 b) (render_r4 (nats b) r (absCore q.toCore)) h4 (render_m5 _ r _) (fun tileword e5 h5 => ?_)
  refine bind (p_u32 b) (render_r5 (nats b) r (absCore q.toCore)) h5 (render_m6 _ r _) (fun ntileword e6 h6 => ?_)
  refine bind (p_u8 b) (render_r6 (nats b) r (absCore q.toCore)) h6 (render_m7 _ r _) (fun lcdc e7 h7 => ?_)
  refine bind (p_u8 b) (render_r7 (nats b) r (absCore q.toCore)) h7 (render_m8 _ r _) (fun scy e8 h8 => ?_)
  refine bind (p_u8 b) (render_r8 (nats b) r (absCore q.toCore)) h8 (render_m9 _ r _) (fun scx e9 h9 => ?_)
  refine bind (p_u8 b) (render_r9 (nats b) r (absCore q.toCore)) h9 (render_m10 _ r _) (fun wy e10 h10 => ?_)
  refine bind (p_u8 b) (render_r10 (nats b) r (absCore q.toCore)) h10 (render_m11 _ r _) (fun wy2 e11 h11 => ?_)
  refine bind (p_u8 b) (render_r11 (nats b) r (absCore q.toCore)) h11 (render_m12 _ r _) (fun wx e12 h12 => ?_)
  refine bind (p_u8 b) (render_r12 (nats b) r (absCore q.toCore)) h12 (render_m13 _ r _) (fun win_draw_state e13 h13 => ?_)
  refine bind (p_u8 b) (render_r13 (nats b) r (absCore q.toCore)) h13 (render_m14 _ r _) (fun wscx e14 h14 => ?_)
  refine bind (p_u8 b) (render_r14 (nats b) r (absCore q.toCore)) h14 (render_m15 _ r _) (fun win_ypos e15 h15 => ?_)
  refine bind (p_u8 b) (render_r15 (nats b) r (absCore q.toCore)) h15 (render_m16 _ r _) (fun reg0 e16 h16 => ?_)
  refine bind (p_u8 b) (render_r16 (nats b) r (absCore q.toCore)) h16 (render_m17 _ r _) (fun reg1 e17 h17 => ?_)
  refine bind (p_u8 b) (render_r17 (nats b) r (absCore q.toCore)) h17 (render_m18 _ r _) (fun attrib e18 h18 => ?_)
  refine bind (p_u8 b) (render_r18 (nats b) r (absCore q.toCore)) h18 (render_m19 _ r _) (fun nattrib e19 h19 => ?_)
  refine bind (p_u8 b) (render_r19 (nats b) r (absCore q.toCore)) h19 (render_m20 _ r _) (fun xpos e20 h20 => ?_)
  refine bind (p_u8 b) (render_r20 (nats b) r (absCore q.toCore)) h20 (render_m21 _ r _) (fun endx e21 h21 => ?_)
  refine bind (p_b b) (render_r21 (nats b) r (absCore q.toCore)) h21 (render_m22 _ r _) (fun we_master e22 h22 => ?_)
  refine done h22 ⟨?_, { wf with }, rfl, rfl⟩
  have es : absPState (PSTATES.getD st.toNat .M2Ly0)
      = rd_pstate (RatboyModel.Spec.PpuPalette.at (nats b) r.at) (absCore q.toCore).state := by
    rw [← e0]; exact pstate_of st (Nat.not_le.mp hc) _
  simp only [render_get, render_p1, render_p2, render_p3, render_p4, render_p5, render_p6, render_p7, render_p8, render_p9, render_p10, render_p11, render_p12, render_p13, render_p14, render_p15, render_p16, render_p17, render_p18, render_p19, render_p20, render_p21, render_p22]
  simp only [← e2, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8, ← e9, ← e10, ← e11, ← e12, ← e13, ← e14, ← e15, ← e16, ← e17, ← e18, ← e19, ← e20, ← e21, ← e22]
  simp only [← es]
  rfl

theorem get_sprite_state_ok (b : ByteArray) (q : Ppu) (wf : WellFormedCore q.toCore) (r : Rd) (h0 : r.ok = true) :
    Done (get_sprite_state q b r.at) (sprites_end (nats b) r (absCore q.toCore))
      (fun q' => absCore q'.toCore = sprites_get (nats b) r (absCore q.toCore) ∧ WellFormedCore q'.toCore ∧ q'.render = q.render ∧ q'.fifo = q.fifo) := by
  have L_sp_x : (absCore q.toCore).sp_x.length = 11 := by
    simp only [absCore, PortLink.bytes, List.length_map, Array.length_toList]
    exact wf.sp_x
  have L_sp_oampos : (absCore q.toCore).sp_oampos.length = 11 := by
    simp only [absCore, PortLink.bytes, List.length_map, Array.length_toList]
    exact wf.sp_oampos
  have L_sp_line : (absCore q.toCore).sp_line.length = 11 := by
    simp only [absCore, PortLink.bytes, List.length_map, Array.length_toList]
    exact wf.sp_line
  have L_sp_attrib : (absCore q.toCore).sp_attrib.length = 11 := by
    simp only [absCore, PortLink.bytes, List.length_map, Array.length_toList]
    exact wf.sp_attrib
  have L_sp_word : (absCore q.toCore).sp_word.length = 11 := by
    simp only [absCore, PortLink.bytes, List.length_map, Array.length_toList]
    exact wf.sp_word
  have L_oam_buf : (absCore q.toCore).oam_buf.length = 80 := by
    simp only [absCore, PortLink.bytes, List.length_map, Array.length_toList]
    exact wf.oam_buf
  have L_oam_lsbuf : (absCore q.toCore).oam_lsbuf.length = 40 := by
    simp only [absCore, PortLink.bytes, List.length_map, Array.length_toList]
    exact wf.oam_lsbuf
  have L_sprite_map : (absCore q.toCore).sprite_map.length = 1440 := by
    simp only [absCore, PortLink.bytes, List.length_map, Array.length_toList]
    exact wf.sprite_map
  have L_sprite_num : (absCore q.toCore).sprite_num.length = 144 := by
    simp only [absCore, PortLink.bytes, List.length_map, Array.length_toList]
    exact wf.sprite_num
  unfold get_sprite_state
  refine bind (p_bytes b 11 _ L_sp_x.symm) r h0 (sprites_m1 _ r _) (fun sp_x e1 h1 => ?_)
  refine bind (p_bytes b 11 _ L_sp_oampos.symm) (sprites_r1 (nats b) r (absCore q.toCore)) h1 (sprites_m2 _ r _) (fun sp_oampos e2 h2 => ?_)
  refine bind (p_bytes b 11 _ L_sp_line.symm) (sprites_r2 (nats b) r (absCore q.toCore)) h2 (sprites_m3 _ r _) (fun sp_line e3 h3 => ?_)
  refine bind (p_bytes b 11 _ L_sp_attrib.symm) (sprites_r3 (nats b) r (absCore q.toCore)) h3 (sprites_m4 _ r _) (fun sp_attrib e4 h4 => ?_)
  refine bind (p_words32 b 11 _ L_sp_word.symm) (sprites_r4 (nats b) r (absCore q.toCore)) h4 (sprites_m5 _ r _) (fun sp_word e5 h5 => ?_)
  refine bind (p_u8 b) (sprites_r5 (nats b) r (absCore q.toCore)) h5 (sprites_m6 _ r _) (fun next_sprite e6 h6 => ?_)
  refine bind (p_u8 b) (sprites_r6 (nats b) r (absCore q.toCore)) h6 (sprites_m7 _ r _) (fun current_sprite e7 h7 => ?_)
  refine bind (p_u8 b) (sprites_r7 (nats b) r (absCore q.toCore)) h7 (sprites_m8 _ r _) (fun fb_line e8 h8 => ?_)
  refine bind (p_bytes b 80 _ L_oam_buf.symm) (sprites_r8 (nats b) r (absCore q.toCore)) h8 (sprites_m9 _ r _) (fun oam_buf e9 h9 => ?_)
  refine bind (p_bools b 40 _ L_oam_lsbuf.symm) (sprites_r9 (nats b) r (absCore q.toCore)) h9 (sprites_m10 _ r _) (fun oam_lsbuf e10 h10 => ?_)
  refine bind (p_u64 b) (sprites_r10 (nats b) r (absCore q.toCore)) h10 (sprites_m11 _ r _) (fun oam_lu e11 h11 => ?_)
  refine bind (p_u8 b) (sprites_r11 (nats b) r (absCore q.toCore)) h11 (sprites_m12 _ r _) (fun oam_last_change e12 h12 => ?_)
  refine bind (p_b b) (sprites_r12 (nats b) r (absCore q.toCore)) h12 (sprites_m13 _ r _) (fun large_sprites_src e13 h13 => ?_)
  refine bind (p_bytes b 1440 _ L_sprite_map.symm) (sprites_r13 (nats b) r (absCore q.toCore)) h13 (sprites_m14 _ r _) (fun sprite_map e14 h14 => ?_)
  refine bind (p_bytes b 144 _ L_sprite_num.symm) (sprites_r14 (nats b) r (absCore q.toCore)) h14 (sprites_m15 _ r _) (fun sprite_num e15 h15 => ?_)
  refine done h15 ?_
  refine ⟨?_, { wf with sp_x := (size_bytes e1).trans L_sp_x, sp_oampos := (size_bytes e2).trans L_sp_oampos, sp_line := (size_bytes e3).trans L_sp_line, sp_attrib := (size_bytes e4).trans L_sp_attrib, sp_word := (size_words e5).trans ((len_words _ _ _ _).trans L_sp_word), oam_buf := (size_bytes e9).trans L_oam_buf, oam_lsbuf := (size_bools e10).trans L_oam_lsbuf, sprite_map := (size_bytes e14).trans L_sprite_map, sprite_num := (size_bytes e15).trans L_sprite_num }, rfl, rfl⟩
  · simp only [sprites_get, sprites_p1, sprites_p2, sprites_p3, sprites_p4, sprites_p5, sprites_p6, sprites_p7, sprites_p8, sprites_p9, sprites_p10, sprites_p11, sprites_p12, sprites_p13, sprites_p14, sprites_p15]
    simp only [← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8, ← e9, ← e10, ← e11, ← e12, ← e13, ← e14, ← e15]
    rfl

theorem get_fifo_window_objects_ok (b : ByteArray) (q : Fifo) (wf : WellFormedFifo q) (r : Rd) (h0 : r.ok = true) :
    Done (get_fifo_window_objects q b r.at) (window_end (nats b) r (absFifo q))
      (fun q' => absFifo q' = window_get (nats b) r (absFifo q) ∧ WellFormedFifo q') := by
  have L_vis_idx : (absFifo q).vis_idx.length = 10 := by
    simp only [absFifo, PortLink.bytes, List.length_map, Array.length_toList]
    exact wf.vis_idx
  have L_vis_x : (absFifo q).vis_x.length = 10 := by
    simp only [absFifo, PortLink.bytes, List.length_map, Array.length_toList]
    exact wf.vis_x
  have L_vis_y : (absFifo q).vis_y.length = 10 := by
    simp only [absFifo, PortLink.bytes, List.length_map, Array.length_toList]
    exact wf.vis_y
  have L_obj_data : (absFifo q).obj_data.length = 2 := by
    simp only [absFifo, PortLink.bytes, List.length_map, Array.length_toList]
    exact wf.obj_data
  unfold get_fifo_window_objects
  refine bind (p_b b) r h0 (window_m1 _ r _) (fun wy_triggered e1 h1 => ?_)
  refine bind (p_b b) (window_r1 (nats b) r (absFifo q)) h1 (window_m2 _ r _) (fun wx_triggered e2 h2 => ?_)
  refine bind (p_u8 b) (window_r2 (nats b) r (absFifo q)) h2 (window_m3 _ r _) (fun window_y e3 h3 => ?_)
  refine bind (p_u8 b) (window_r3 (nats b) r (absFifo q)) h3 (window_m4 _ r _) (fun window_tile_x e4 h4 => ?_)
  refine bind (p_b b) (window_r4 (nats b) r (absFifo q)) h4 (window_m5 _ r _) (fun window_is_being_fetched e5 h5 => ?_)
  refine bind (p_b b) (window_r5 (nats b) r (absFifo q)) h5 (window_m6 _ r _) (fun cgb_wx_glitch e6 h6 => ?_)
  refine bind (p_b b) (window_r6 (nats b) r (absFifo q)) h6 (window_m7 _ r _) (fun disable_window_pixel_insertion_glitch e7 h7 => ?_)
  refine bind (p_b b) (window_r7 (nats b) r (absFifo q)) h7 (window_m8 _ r _) (fun insert_bg_pixel e8 h8 => ?_)
  refine bind (p_u8 b) (window_r8 (nats b) r (absFifo q)) h8 (window_m9 _ r _) (fun win_pending e9 h9 => ?_)
  refine bind (p_b b) (window_r9 (nats b) r (absFifo q)) h9 (window_m10 _ r _) (fun win_start_req e10 h10 => ?_)
  refine bind (p_u8 b) (window_r10 (nats b) r (absFifo q)) h10 (window_m11 _ r _) (fun n_vis e11 h11 => ?_)
  refine chk (c := n_vis > 10) (Nat.blt 10 (window_p11 (nats b) r (absFifo q)).n_vis) (window_r11 (nats b) r (absFifo q)) (window_r12 (nats b) r (absFifo q)) rfl ?_ h11 (window_m12 _ r _) (fun _ h12 => ?_)
  · simp only [window_p1, window_p2, window_p3, window_p4, window_p5, window_p6, window_p7, window_p8, window_p9, window_p10, window_p11]
    simp only [← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8, ← e9, ← e10, ← e11]
    simp [Nat.blt_eq, UInt8.lt_iff_toNat_lt, or_assoc]
  refine bind (p_bytes b 10 _ L_vis_idx.symm) (window_r12 (nats b) r (absFifo q)) h12 (window_m13 _ r _) (fun vis_idx e13 h13 => ?_)
  refine bind (p_bytes b 10 _ L_vis_x.symm) (window_r13 (nats b) r (absFifo q)) h13 (window_m14 _ r _) (fun vis_x e14 h14 => ?_)
  refine bind (p_bytes b 10 _ L_vis_y.symm) (window_r14 (nats b) r (absFifo q)) h14 (window_m15 _ r _) (fun vis_y e15 h15 => ?_)
  refine bind (p_u8 b) (window_r15 (nats b) r (absFifo q)) h15 (window_m16 _ r _) (fun obj_tile e16 h16 => ?_)
  refine bind (p_u8 b) (window_r16 (nats b) r (absFifo q)) h16 (window_m17 _ r _) (fun obj_flags e17 h17 => ?_)
  refine bind (p_u16 b) (window_r17 (nats b) r (absFifo q)) h17 (window_m18 _ r _) (fun obj_addr e18 h18 => ?_)
  refine bind (p_bytes b 2 _ L_obj_data.symm) (window_r18 (nats b) r (absFifo q)) h18 (window_m19 _ r _) (fun obj_data e19 h19 => ?_)
  refine bind (p_b b) (window_r19 (nats b) r (absFifo q)) h19 (window_m20 _ r _) (fun during_object_fetch e20 h20 => ?_)
  refine bind (p_b b) (window_r20 (nats b) r (absFifo q)) h20 (window_m21 _ r _) (fun object_fetch_aborted e21 h21 => ?_)
  refine done h21 ?_
  refine ⟨?_, ?_⟩
  · simp only [window_get, window_p1, window_p2, window_p3, window_p4, window_p5, window_p6, window_p7, window_p8, window_p9, window_p10, window_p11, window_p12, window_p13, window_p14, window_p15, window_p16, window_p17, window_p18, window_p19, window_p20, window_p21]
    simp only [← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8, ← e9, ← e10, ← e11, ← e13, ← e14, ← e15, ← e16, ← e17, ← e18, ← e19, ← e20, ← e21]
    rfl
  · exact { wf with vis_idx := (size_bytes e13).trans L_vis_idx, vis_x := (size_bytes e14).trans L_vis_x, vis_y := (size_bytes e15).trans L_vis_y, obj_data := (size_bytes e19).trans L_obj_data, n_vis := UInt8.not_lt.mp ‹¬ n_vis > 10› }

theorem get_fifo_pipeline_ok (b : ByteArray) (q : Fifo) (wf : WellFormedFifo q) (r : Rd) (h0 : r.ok = true) :
    Done (get_fifo_pipeline q b r.at) (pipeline_end (nats b) r (absFifo q))
      (fun q' => absFifo q' = pipeline_get (nats b) r (absFifo q) ∧ WellFormedFifo q') := by
  have L_cur_data : (absFifo q).cur_data.length = 2 := by
    simp only [absFifo, PortLink.bytes, List.length_map, Array.length_toList]
    exact wf.cur_data
  have L_oam_old : (absFifo q).oam_old.length = 160 := by
    simp only [absFifo, PortLink.bytes, List.length_map, Array.length_toList]
    exact wf.oam_old
  have L_bg_px : (absFifo q).bg_px.length = 8 := by
    simp only [absFifo, PortLink.bytes, List.length_map, Array.length_toList]
    exact wf.bg_px
  have L_bg_pal : (absFifo q).bg_pal.length = 8 := by
    simp only [absFifo, PortLink.bytes, List.length_map, Array.length_toList]
    exact wf.bg_pal
  have L_bg_pri : (absFifo q).bg_pri.length = 8 := by
    simp only [absFifo, PortLink.bytes, List.length_map, Array.length_toList]
    exact wf.bg_pri
  have L_ob_px : (absFifo q).ob_px.length = 8 := by
    simp only [absFifo, PortLink.bytes, List.length_map, Array.length_toList]
    exact wf.ob_px
  have L_ob_pal : (absFifo q).ob_pal.length = 8 := by
    simp only [absFifo, PortLink.bytes, List.length_map, Array.length_toList]
    exact wf.ob_pal
  have L_ob_pri : (absFifo q).ob_pri.length = 8 := by
    simp only [absFifo, PortLink.bytes, List.length_map, Array.length_toList]
    exact wf.ob_pri
  have L_ob_order : (absFifo q).ob_order.length = 8 := by
    simp only [absFifo, PortLink.bytes, List.length_map, Array.length_toList]
    exact wf.ob_order
  unfold get_fifo_pipeline
  refine bind (p_u8 b) r h0 (pipeline_m1 _ r _) (fun fetcher_state e1 h1 => ?_)
  refine bind (p_u16 b) (pipeline_r1 (nats b) r (absFifo q)) h1 (pipeline_m2 _ r _) (fun tile_index_addr e2 h2 => ?_)
  refine bind (p_u16 b) (pipeline_r2 (nats b) r (absFifo q)) h2 (pipeline_m3 _ r _) (fun tile_data_addr e3 h3 => ?_)
  refine bind (p_u8 b) (pipeline_r3 (nats b) r (absFifo q)) h3 (pipeline_m4 _ r _) (fun cur_tile e4 h4 => ?_)
  refine bind (p_u8 b) (pipeline_r4 (nats b) r (absFifo q)) h4 (pipeline_m5 _ r _) (fun cur_attr e5 h5 => ?_)
  refine bind (p_bytes b 2 _ L_cur_data.symm) (pipeline_r5 (nats b) r (absFifo q)) h5 (pipeline_m6 _ r _) (fun cur_data e6 h6 => ?_)
  refine bind (p_b b) (pipeline_r6 (nats b) r (absFifo q)) h6 (pipeline_m7 _ r _) (fun last_tileset e7 h7 => ?_)
  refine bind (p_u8 b) (pipeline_r7 (nats b) r (absFifo q)) h7 (pipeline_m8 _ r _) (fun data_for_sel_glitch e8 h8 => ?_)
  refine bind (p_u64 b) (pipeline_r8 (nats b) r (absFifo q)) h8 (pipeline_m9 _ r _) (fun dma_t0 e9 h9 => ?_)
  refine bind (p_bytes b 160 _ L_oam_old.symm) (pipeline_r9 (nats b) r (absFifo q)) h9 (pipeline_m10 _ r _) (fun oam_old e10 h10 => ?_)
  refine bind (p_u8 b) (pipeline_r10 (nats b) r (absFifo q)) h10 (pipeline_m11 _ r _) (fun scan_y e11 h11 => ?_)
  refine bind (p_u8 b) (pipeline_r11 (nats b) r (absFifo q)) h11 (pipeline_m12 _ r _) (fun scan_x e12 h12 => ?_)
  refine bind (p_bytes b 8 _ L_bg_px.symm) (pipeline_r12 (nats b) r (absFifo q)) h12 (pipeline_m13 _ r _) (fun bg_px e13 h13 => ?_)
  refine bind (p_bytes b 8 _ L_bg_pal.symm) (pipeline_r13 (nats b) r (absFifo q)) h13 (pipeline_m14 _ r _) (fun bg_pal e14 h14 => ?_)
  refine bind (p_bools b 8 _ L_bg_pri.symm) (pipeline_r14 (nats b) r (absFifo q)) h14 (pipeline_m15 _ r _) (fun bg_pri e15 h15 => ?_)
  refine bind (p_u8 b) (pipeline_r15 (nats b) r (absFifo q)) h15 (pipeline_m16 _ r _) (fun bg_read e16 h16 => ?_)
  refine bind (p_u8 b) (pipeline_r16 (nats b) r (absFifo q)) h16 (pipeline_m17 _ r _) (fun bg_size e17 h17 => ?_)
  refine bind (p_bytes b 8 _ L_ob_px.symm) (pipeline_r17 (nats b) r (absFifo q)) h17 (pipeline_m18 _ r _) (fun ob_px e18 h18 => ?_)
  refine bind (p_bytes b 8 _ L_ob_pal.symm) (pipeline_r18 (nats b) r (absFifo q)) h18 (pipeline_m19 _ r _) (fun ob_pal e19 h19 => ?_)
  refine bind (p_bools b 8 _ L_ob_pri.symm) (pipeline_r19 (nats b) r (absFifo q)) h19 (pipeline_m20 _ r _) (fun ob_pri e20 h20 => ?_)
  refine bind (p_bytes b 8 _ L_ob_order.symm) (pipeline_r20 (nats b) r (absFifo q)) h20 (pipeline_m21 _ r _) (fun ob_order e21 h21 => ?_)
  refine bind (p_u8 b) (pipeline_r21 (nats b) r (absFifo q)) h21 (pipeline_m22 _ r _) (fun ob_read e22 h22 => ?_)
  refine bind (p_u8 b) (pipeline_r22 (nats b) r (absFifo q)) h22 (pipeline_m23 _ r _) (fun ob_size e23 h23 => ?_)
  refine bind (p_b b) (pipeline_r23 (nats b) r (absFifo q)) h23 (pipeline_m24 _ r _) (fun m3 e24 h24 => ?_)
  refine bind (p_u8 b) (pipeline_r24 (nats b) r (absFifo q)) h24 (pipeline_m25 _ r _) (fun step e25 h25 => ?_)
  refine bind (p_u16 b) (pipeline_r25 (nats b) r (absFifo q)) h25 (pipeline_m26 _ r _) (fun wait e26 h26 => ?_)
  refine bind (p_u8 b) (pipeline_r26 (nats b) r (absFifo q)) h26 (pipeline_m27 _ r _) (fun position_in_line e27 h27 => ?_)
  refine bind (p_u8 b) (pipeline_r27 (nats b) r (absFifo q)) h27 (pipeline_m28 _ r _) (fun lcd_x e28 h28 => ?_)
  refine bind (p_b b) (pipeline_r28 (nats b) r (absFifo q)) h28 (pipeline_m29 _ r _) (fun line_has_fractional_scrolling e29 h29 => ?_)
  refine bind (p_u16 b) (pipeline_r29 (nats b) r (absFifo q)) h29 (pipeline_m30 _ r _) (fun last_color e30 h30 => ?_)
  refine bind (p_u16 b) (pipeline_r30 (nats b) r (absFifo q)) h30 (pipeline_m31 _ r _) (fun m3_end e31 h31 => ?_)
  refine chk (c := bg_read > 7 || bg_size > 8 || ob_read > 7 || ob_size > 8) (((((((Nat.blt 7 (pipeline_p31 (nats b) r (absFifo q)).bg_read) || (Nat.blt 8 (pipeline_p31 (nats b) r (absFifo q)).bg_size))) || (Nat.blt 7 (pipeline_p31 (nats b) r (absFifo q)).ob_read))) || (Nat.blt 8 (pipeline_p31 (nats b) r (absFifo q)).ob_size))) (pipeline_r31 (nats b) r (absFifo q)) (pipeline_r32 (nats b) r (absFifo q)) rfl ?_ h31 (pipeline_m32 _ r _) (fun _ h32 => ?_)
  · simp only [pipeline_p1, pipeline_p2, pipeline_p3, pipeline_p4, pipeline_p5, pipeline_p6, pipeline_p7, pipeline_p8, pipeline_p9, pipeline_p10, pipeline_p11, pipeline_p12, pipeline_p13, pipeline_p14, pipeline_p15, pipeline_p16, pipeline_p17, pipeline_p18, pipeline_p19, pipeline_p20, pipeline_p21, pipeline_p22, pipeline_p23, pipeline_p24, pipeline_p25, pipeline_p26, pipeline_p27, pipeline_p28, pipeline_p29, pipeline_p30, pipeline_p31]
    simp only [← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8, ← e9, ← e10, ← e11, ← e12, ← e13, ← e14, ← e15, ← e16, ← e17, ← e18, ← e19, ← e20, ← e21, ← e22, ← e23, ← e24, ← e25, ← e26, ← e27, ← e28, ← e29, ← e30, ← e31]
    simp [Nat.blt_eq, UInt8.lt_iff_toNat_lt, or_assoc]
  refine done h32 ?_
  refine ⟨?_, ?_⟩
  · simp only [pipeline_get, pipeline_p1, pipeline_p2, pipeline_p3, pipeline_p4, pipeline_p5, pipeline_p6, pipeline_p7, pipeline_p8, pipeline_p9, pipeline_p10, pipeline_p11, pipeline_p12, pipeline_p13, pipeline_p14, pipeline_p15, pipeline_p16, pipeline_p17, pipeline_p18, pipeline_p19, pipeline_p20, pipeline_p21, pipeline_p22, pipeline_p23, pipeline_p24, pipeline_p25, pipeline_p26, pipeline_p27, pipeline_p28, pipeline_p29, pipeline_p30, pipeline_p31, pipeline_p32]
    simp only [← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8, ← e9, ← e10, ← e11, ← e12, ← e13, ← e14, ← e15, ← e16, ← e17, ← e18, ← e19, ← e20, ← e21, ← e22, ← e23, ← e24, ← e25, ← e26, ← e27, ← e28, ← e29, ← e30, ← e31]
    rfl
  · have hc := ‹¬ (_ || _ || _ || _) = true›
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc
    exact { wf with cur_data := (size_bytes e6).trans L_cur_data, oam_old := (size_bytes e10).trans L_oam_old, bg_px := (size_bytes e13).trans L_bg_px, bg_pal := (size_bytes e14).trans L_bg_pal, bg_pri := (size_bools e15).trans L_bg_pri, ob_px := (size_bytes e18).trans L_ob_px, ob_pal := (size_bytes e19).trans L_ob_pal, ob_pri := (size_bools e20).trans L_ob_pri, ob_order := (size_bytes e21).trans L_ob_order, bg_read := UInt8.not_lt.mp hc.1.1.1, bg_size := UInt8.not_lt.mp hc.1.1.2,
                     ob_read := UInt8.not_lt.mp hc.1.2, ob_size := UInt8.not_lt.mp hc.2 }

theorem get_fifo_ok (b : ByteArray) (q : Fifo) (wf : WellFormedFifo q) (r : Rd) (h0 : r.ok = true) :
    Done (get_fifo q b r.at) (fifo_end (nats b) r (absFifo q))
      (fun q' => absFifo q' = fifo_get (nats b) r (absFifo q) ∧ WellFormedFifo q') := by
  have L_q_due : (absFifo q).q_due.length = 16 := by
    simp only [absFifo, PortLink.bytes, List.length_map, Array.length_toList]
    exact wf.q_due
  have L_q_kind : (absFifo q).q_kind.length = 16 := by
    simp only [absFifo, PortLink.bytes, List.length_map, Array.length_toList]
    exact wf.q_kind
  have L_q_val : (absFifo q).q_val.length = 16 := by
    simp only [absFifo, PortLink.bytes, List.length_map, Array.length_toList]
    exact wf.q_val
  unfold get_fifo
  refine bind (p_u64 b) r h0 (fifo_m1 _ r _) (fun cc e1 h1 => ?_)
  refine bind (p_u8 b) (fifo_r1 (nats b) r (absFifo q)) h1 (fifo_m2 _ r _) (fun line e2 h2 => ?_)
  refine bind (p_u16 b) (fifo_r2 (nats b) r (absFifo q)) h2 (fifo_m3 _ r _) (fun dot e3 h3 => ?_)
  refine bind (p_b b) (fifo_r3 (nats b) r (absFifo q)) h3 (fifo_m4 _ r _) (fun synced e4 h4 => ?_)
  refine bind (p_u8 b) (fifo_r4 (nats b) r (absFifo q)) h4 (fifo_m5 _ r _) (fun lcdc e5 h5 => ?_)
  refine bind (p_u8 b) (fifo_r5 (nats b) r (absFifo q)) h5 (fifo_m6 _ r _) (fun scx e6 h6 => ?_)
  refine bind (p_u8 b) (fifo_r6 (nats b) r (absFifo q)) h6 (fifo_m7 _ r _) (fun scy e7 h7 => ?_)
  refine bind (p_u8 b) (fifo_r7 (nats b) r (absFifo q)) h7 (fifo_m8 _ r _) (fun bgp e8 h8 => ?_)
  refine bind (p_u8 b) (fifo_r8 (nats b) r (absFifo q)) h8 (fifo_m9 _ r _) (fun obp0 e9 h9 => ?_)
  refine bind (p_u8 b) (fifo_r9 (nats b) r (absFifo q)) h9 (fifo_m10 _ r _) (fun obp1 e10 h10 => ?_)
  refine bind (p_u8 b) (fifo_r10 (nats b) r (absFifo q)) h10 (fifo_m11 _ r _) (fun wy e11 h11 => ?_)
  refine bind (p_u8 b) (fifo_r11 (nats b) r (absFifo q)) h11 (fifo_m12 _ r _) (fun wx e12 h12 => ?_)
  refine bind (p_words64 b 16 _ L_q_due.symm) (fifo_r12 (nats b) r (absFifo q)) h12 (fifo_m13 _ r _) (fun q_due e13 h13 => ?_)
  refine bind (p_bytes b 16 _ L_q_kind.symm) (fifo_r13 (nats b) r (absFifo q)) h13 (fifo_m14 _ r _) (fun q_kind e14 h14 => ?_)
  refine bind (p_bytes b 16 _ L_q_val.symm) (fifo_r14 (nats b) r (absFifo q)) h14 (fifo_m15 _ r _) (fun q_val e15 h15 => ?_)
  refine bind (p_u8 b) (fifo_r15 (nats b) r (absFifo q)) h15 (fifo_m16 _ r _) (fun q_n e16 h16 => ?_)
  refine chk (c := q_n > 16) (Nat.blt 16 (fifo_p16 (nats b) r (absFifo q)).q_n) (fifo_r16 (nats b) r (absFifo q)) (fifo_r17 (nats b) r (absFifo q)) rfl ?_ h16 (fifo_m17 _ r _) (fun _ h17 => ?_)
  · simp only [fifo_p1, fifo_p2, fifo_p3, fifo_p4, fifo_p5, fifo_p6, fifo_p7, fifo_p8, fifo_p9, fifo_p10, fifo_p11, fifo_p12, fifo_p13, fifo_p14, fifo_p15, fifo_p16]
    simp only [← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8, ← e9, ← e10, ← e11, ← e12, ← e13, ← e14, ← e15, ← e16]
    simp [Nat.blt_eq, UInt8.lt_iff_toNat_lt, or_assoc]
  refine bind (p_u8 b) (fifo_r17 (nats b) r (absFifo q)) h17 (fifo_m18 _ r _) (fun lcdc_conflict_old e18 h18 => ?_)
  refine bind (p_b b) (fifo_r18 (nats b) r (absFifo q)) h18 (fifo_m19 _ r _) (fun wx_just_changed e19 h19 => ?_)
  refine bind (p_b b) (fifo_r19 (nats b) r (absFifo q)) h19 (fifo_m20 _ r _) (fun tile_sel_glitch e20 h20 => ?_)
  refine bind (p_b b) (fifo_r20 (nats b) r (absFifo q)) h20 (fifo_m21 _ r _) (fun wy_check_pending e21 h21 => ?_)
  refine bind (p_b b) (fifo_r21 (nats b) r (absFifo q)) h21 (fifo_m22 _ r _) (fun wy_just_checked e22 h22 => ?_)
  refine bind (p_b b) (fifo_r22 (nats b) r (absFifo q)) h22 (fifo_m23 _ r _) (fun first_line e23 h23 => ?_)
  have hc : absFifo { q with cc, line, dot, synced, lcdc, scx, scy, bgp, obp0, obp1, wy, wx, q_due, q_kind, q_val, q_n, lcdc_conflict_old, wx_just_changed, tile_sel_glitch, wy_check_pending, wy_just_checked, first_line } = fifo_p23 (nats b) r (absFifo q) := by
    simp only [fifo_p1, fifo_p2, fifo_p3, fifo_p4, fifo_p5, fifo_p6, fifo_p7, fifo_p8, fifo_p9, fifo_p10, fifo_p11, fifo_p12, fifo_p13, fifo_p14, fifo_p15, fifo_p16, fifo_p17, fifo_p18, fifo_p19, fifo_p20, fifo_p21, fifo_p22, fifo_p23]
    simp only [← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8, ← e9, ← e10, ← e11, ← e12, ← e13, ← e14, ← e15, ← e16, ← e18, ← e19, ← e20, ← e21, ← e22, ← e23]
    rfl
  have w1 : WellFormedFifo { q with cc, line, dot, synced, lcdc, scx, scy, bgp, obp0, obp1, wy, wx, q_due, q_kind, q_val, q_n, lcdc_conflict_old, wx_just_changed, tile_sel_glitch, wy_check_pending, wy_just_checked, first_line } :=
    { wf with q_due := (size_words e13).trans ((len_words _ _ _ _).trans L_q_due), q_kind := (size_bytes e14).trans L_q_kind, q_val := (size_bytes e15).trans L_q_val, q_n := UInt8.not_lt.mp ‹¬ q_n > 16› }
  have s1 := get_fifo_window_objects_ok b _ w1 (fifo_r23 (nats b) r (absFifo q)) h23
  rw [hc] at s1
  refine call s1 (fifo_m24 _ r _) (fun f1 p1 g1 => ?_)
  have s2 := get_fifo_pipeline_ok b f1 p1.2 (fifo_r24 (nats b) r (absFifo q)) g1
  have c1 : absFifo f1 = fifo_p24 (nats b) r (absFifo q) := p1.1
  rw [c1] at s2
  refine last s2 (fun f2 p2 => ?_)
  exact ⟨p2.1, p2.2⟩

theorem get_ok (b : ByteArray) (q : Ppu) (wf : WellFormed q) (r : Rd) (h0 : r.ok = true) :
    Done (State.get q b r.at) (ppu_end (nats b) r (absPpu q)) (fun q' => absPpu q' = ppu_get (nats b) r (absPpu q) ∧ q'.ev.size = 8) := by
  have L_pend_px : (absPpu q).core.pend_px.length = 32 := by
    simp only [absPpu, absCore, List.length_map, Array.length_toList]
    exact wf.pend_px
  unfold State.get
  refine bind (p_u8 b) r h0 (fun h => ppu_m1 _ r _ (head_m1 _ r _ (chk_mono _ _ _ h))) (fun chip e0 hs => ?_)
  cases hc : State.chip_of chip with
  | none =>
    refine fail (ppu_m1 _ r _ (head_m1 _ r _ ?_))
    have : Nat.blt 3 (RatboyModel.Spec.PpuPalette.at (nats b) r.at) = true := by
      rw [← e0, Nat.blt_eq]; exact chip_none chip hc
    simp only [head_r1, this]
  | some c =>
  have hc4 := chip_some chip c hc (absPpu q).core.chip
  have h1 : (head_r1 (nats b) r (absPpu q)).ok = true := by
    have : Nat.blt 3 (RatboyModel.Spec.PpuPalette.at (nats b) r.at) = false := by
      rw [← e0, Bool.eq_false_iff, Ne, Nat.blt_eq]; exact Nat.not_lt.mpr (Nat.le_of_lt_succ hc4.1)
    simp only [head_r1, this]; exact hs
  have ec : absChip c = rd_chip (RatboyModel.Spec.PpuPalette.at (nats b) r.at) (absPpu q).core.chip := by
    rw [← e0]; exact hc4.2
  dsimp only
  refine bind (p_b b) (head_r1 (nats b) r (absPpu q)) h1 (fun h => ppu_m1 _ r _ (head_m2 _ r _ h)) (fun cgb e2 h2 => ?_)
  refine bind (p_b b) (head_r2 (nats b) r (absPpu q)) h2 (fun h => ppu_m1 _ r _ (head_m3 _ r _ h)) (fun cgb_dmg e3 h3 => ?_)
  refine bind (p_b b) (head_r3 (nats b) r (absPpu q)) h3 (fun h => ppu_m1 _ r _ (head_m4 _ r _ h)) (fun cpu_halted e4 h4 => ?_)
  refine bind (p_b b) (head_r4 (nats b) r (absPpu q)) h4 (fun h => ppu_m1 _ r _ (head_m5 _ r _ h)) (fun oam_dma e5 h5 => ?_)
  refine bind (p_b b) (head_r5 (nats b) r (absPpu q)) h5 (fun h => ppu_m1 _ r _ (head_m6 _ r _ h)) (fun render e6 h6 => ?_)
  refine bind (p_b b) (head_r6 (nats b) r (absPpu q)) h6 (fun h => ppu_m1 _ r _ (head_m7 _ r _ h)) (fun r717_pixels e7 h7 => ?_)
  refine bind (p_u64 b) (head_r7 (nats b) r (absPpu q)) h7 (fun h => ppu_m1 _ r _ (head_m8 _ r _ h)) (fun cc e8 h8 => ?_)
  refine bind (p_u8 b) (head_r8 (nats b) r (absPpu q)) h8 (fun h => ppu_m1 _ r _ (head_m9 _ r _ h)) (fun accessed_oam_row e9 h9 => ?_)
  have c1 : absPpu { q with chip := c, cgb, cgb_dmg, cpu_halted, oam_dma, render, r717_pixels, cc, accessed_oam_row } = ppu_p1 (nats b) r (absPpu q) := by
    show _ = head_p9 (nats b) r (absPpu q)
    simp only [head_p1, head_p2, head_p3, head_p4, head_p5, head_p6, head_p7, head_p8, head_p9]
    simp only [← ec, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8, ← e9]
    rfl
  have w1 : WellFormed { q with chip := c, cgb, cgb_dmg, cpu_halted, oam_dma, render, r717_pixels, cc, accessed_oam_row } := { wf with }
  have g1 : (ppu_r1 (nats b) r (absPpu q)).ok = true := h9
  show Done ((get_memories _ >>= _) b (ppu_r1 (nats b) r (absPpu q)).at) _ _
  have s1 := get_memories_ok b _ w1.toWellFormedCore (ppu_r1 (nats b) r (absPpu q)) g1
  rw [show absCore _ = (ppu_p1 (nats b) r (absPpu q)).core from congrArg (·.core) c1] at s1
  refine call s1 (ppu_m2 _ r _) (fun q2 t1 g2 => ?_)
  have c2 : absPpu q2 = ppu_p2 (nats b) r (absPpu q) := by
    rw [show ppu_p2 (nats b) r (absPpu q) = { ppu_p1 (nats b) r (absPpu q) with core := memories_get (nats b) (ppu_r1 (nats b) r (absPpu q)) (ppu_p1 (nats b) r (absPpu q)).core } from rfl]
    rw [← c1]
    simp only [absPpu, t1.1, t1.2.2.1, t1.2.2.2]
    have e1 := congrArg (·.core) c1
    simp only [absPpu] at e1
    rw [← e1]
  have w2 : WellFormed q2 := { t1.2.1 with fifo := by rw [t1.2.2.2]; exact w1.fifo }
  have s2 := get_registers_ok b _ w2.toWellFormedCore (ppu_r2 (nats b) r (absPpu q)) g2
  rw [show absCore _ = (ppu_p2 (nats b) r (absPpu q)).core from congrArg (·.core) c2] at s2
  refine call s2 (ppu_m3 _ r _) (fun q3 t2 g3 => ?_)
  have c3 : absPpu q3 = ppu_p3 (nats b) r (absPpu q) := by
    rw [show ppu_p3 (nats b) r (absPpu q) = { ppu_p2 (nats b) r (absPpu q) with core := registers_get (nats b) (ppu_r2 (nats b) r (absPpu q)) (ppu_p2 (nats b) r (absPpu q)).core } from rfl]
    rw [← c2]
    simp only [absPpu, t2.1, t2.2.2.1, t2.2.2.2]
    have e1 := congrArg (·.core) c2
    simp only [absPpu] at e1
    rw [← e1]
  have w3 : WellFormed q3 := { t2.2.1 with fifo := by rw [t2.2.2.2]; exact w2.fifo }
  have s3 := get_lcd_ok b _ w3.toWellFormedCore (ppu_r3 (nats b) r (absPpu q)) g3
  rw [show absCore _ = (ppu_p3 (nats b) r (absPpu q)).core from congrArg (·.core) c3] at s3
  refine call s3 (ppu_m4 _ r _) (fun q4 t3 g4 => ?_)
  have c4 : absPpu q4 = ppu_p4 (nats b) r (absPpu q) := by
    rw [show ppu_p4 (nats b) r (absPpu q) = { ppu_p3 (nats b) r (absPpu q) with core := lcd_get (nats b) (ppu_r3 (nats b) r (absPpu q)) (ppu_p3 (nats b) r (absPpu q)).core } from rfl]
    rw [← c3]
    simp only [absPpu, t3.1, t3.2.2.1, t3.2.2.2]
    have e1 := congrArg (·.core) c3
    simp only [absPpu] at e1
    rw [← e1]
  have w4 : WellFormed q4 := { t3.2.1 with fifo := by rw [t3.2.2.2]; exact w3.fifo }
  have s4 := get_render_state_ok b _ w4.toWellFormedCore (ppu_r4 (nats b) r (absPpu q)) g4
  rw [show absCore _ = (ppu_p4 (nats b) r (absPpu q)).core from congrArg (·.core) c4] at s4
  refine call s4 (ppu_m5 _ r _) (fun q5 t4 g5 => ?_)
  have c5 : absPpu q5 = ppu_p5 (nats b) r (absPpu q) := by
    rw [show ppu_p5 (nats b) r (absPpu q) = { ppu_p4 (nats b) r (absPpu q) with core := render_get (nats b) (ppu_r4 (nats b) r (absPpu q)) (ppu_p4 (nats b) r (absPpu q)).core } from rfl]
    rw [← c4]
    simp only [absPpu, t4.1, t4.2.2.1, t4.2.2.2]
    have e1 := congrArg (·.core) c4
    simp only [absPpu] at e1
    rw [← e1]
  have w5 : WellFormed q5 := { t4.2.1 with fifo := by rw [t4.2.2.2]; exact w4.fifo }
  have s5 := get_sprite_state_ok b _ w5.toWellFormedCore (ppu_r5 (nats b) r (absPpu q)) g5
  rw [show absCore _ = (ppu_p5 (nats b) r (absPpu q)).core from congrArg (·.core) c5] at s5
  refine call s5 (ppu_m6 _ r _) (fun q6 t5 g6 => ?_)
  have c6 : absPpu q6 = ppu_p6 (nats b) r (absPpu q) := by
    rw [show ppu_p6 (nats b) r (absPpu q) = { ppu_p5 (nats b) r (absPpu q) with core := sprites_get (nats b) (ppu_r5 (nats b) r (absPpu q)) (ppu_p5 (nats b) r (absPpu q)).core } from rfl]
    rw [← c5]
    simp only [absPpu, t5.1, t5.2.2.1, t5.2.2.2]
    have e1 := congrArg (·.core) c5
    simp only [absPpu] at e1
    rw [← e1]
  have w6 : WellFormed q6 := { t5.2.1 with fifo := by rw [t5.2.2.2]; exact w5.fifo }
  have f0 : (ppu_r6 (nats b) r (absPpu q)).ok = true := g6
  refine bind (p_u8 b) (ppu_r6 (nats b) r (absPpu q)) f0 (fun h => ppu_m7 _ r _ (flags_m1 _ _ _ h)) (fun irq d1 f1 => ?_)
  refine bind (p_u64 b) (flags_r1 (nats b) (ppu_r6 (nats b) r (absPpu q)) (ppu_p6 (nats b) r (absPpu q)).core) f1 (fun h => ppu_m7 _ r _ (flags_m2 _ _ _ h)) (fun irq_time d2 f2 => ?_)
  refine bind (p_b b) (flags_r2 (nats b) (ppu_r6 (nats b) r (absPpu q)) (ppu_p6 (nats b) r (absPpu q)).core) f2 (fun h => ppu_m7 _ r _ (flags_m3 _ _ _ h)) (fun hdma_request d3 f3 => ?_)
  refine bind (p_b b) (flags_r3 (nats b) (ppu_r6 (nats b) r (absPpu q)) (ppu_p6 (nats b) r (absPpu q)).core) f3 (fun h => ppu_m7 _ r _ (flags_m4 _ _ _ h)) (fun hblank_edge d4 f4 => ?_)
  refine bind (p_b b) (flags_r4 (nats b) (ppu_r6 (nats b) r (absPpu q)) (ppu_p6 (nats b) r (absPpu q)).core) f4 (fun h => ppu_m7 _ r _ (flags_m5 _ _ _ h)) (fun vblank_edge d5 f5 => ?_)
  refine bind (p_u64 b) (flags_r5 (nats b) (ppu_r6 (nats b) r (absPpu q)) (ppu_p6 (nats b) r (absPpu q)).core) f5 (fun h => ppu_m7 _ r _ (flags_m6 _ _ _ h)) (fun off_cycles d6 f6 => ?_)
  have g7 : (ppu_r7 (nats b) r (absPpu q)).ok = true := f6
  have c7 : absPpu { q6 with irq, irq_time, hdma_request, hblank_edge, vblank_edge, off_cycles } = ppu_p7 (nats b) r (absPpu q) := by
    rw [show ppu_p7 (nats b) r (absPpu q) = { ppu_p6 (nats b) r (absPpu q) with core := flags_p6 (nats b) (ppu_r6 (nats b) r (absPpu q)) (ppu_p6 (nats b) r (absPpu q)).core } from rfl]
    simp only [flags_p1, flags_p2, flags_p3, flags_p4, flags_p5, flags_p6]
    simp only [← d1, ← d2, ← d3, ← d4, ← d5, ← d6]
    rw [← c6]
    rfl
  refine bind (p_words64 b 32 _ L_pend_px.symm) (ppu_r7 (nats b) r (absPpu q)) g7 (ppu_m8 _ r _) (fun pend_px d7 g8 => ?_)
  refine bind (p_u8 b) (ppu_r8 (nats b) r (absPpu q)) g8 (ppu_m9 _ r _) (fun pend_n d8 g9 => ?_)
  have c9 : absPpu { q6 with irq, irq_time, hdma_request, hblank_edge, vblank_edge, off_cycles, pend_px, pend_n } = ppu_p9 (nats b) r (absPpu q) := by
    rw [show ppu_p9 (nats b) r (absPpu q) = { ppu_p8 (nats b) r (absPpu q) with core := { (ppu_p8 (nats b) r (absPpu q)).core with pend_n := RatboyModel.Spec.PpuPalette.at (nats b) (ppu_r8 (nats b) r (absPpu q)).at } } from rfl]
    unfold ppu_p8
    simp only [← d7, ← d8]
    rw [← c7]
    rfl
  have wq : WellFormedFifo q6.fifo := w6.fifo
  have s := get_fifo_ok b q6.fifo wq (ppu_r9 (nats b) r (absPpu q)) g9
  rw [show absFifo q6.fifo = (ppu_p9 (nats b) r (absPpu q)).fifo from congrArg (·.fifo) c9] at s
  refine call s (fun h => h) (fun f2 p2 h => done h ⟨?_, w6.ev⟩)
  rw [show ppu_get (nats b) r (absPpu q) = { ppu_p9 (nats b) r (absPpu q) with fifo := fifo_get (nats b) (ppu_r9 (nats b) r (absPpu q)) (ppu_p9 (nats b) r (absPpu q)).fifo } from rfl]
  rw [← p2.1, ← c9]
  rfl

/-! ## `load_state` -/

theorem at_bytes (a : ByteArray) (i : Nat) : PpuPalette.at (PortLink.bytes a) i = (a.get! i).toNat := by
  have len : (PortLink.bytes a).length = a.size := by
    unfold PortLink.bytes; rw [List.length_map, Array.length_toList]; rfl
  have g : a.get! i = a.data[i]! := rfl
  by_cases h : i < a.size
  · have hd : i < a.data.size := h
    rw [at_lt _ _ (len ▸ h), g, getElem!_pos a.data i hd]
    show (a.data.toList.map UInt8.toNat)[i]'_ = _
    rw [List.getElem_map, Array.getElem_toList]
  · have hd : ¬ i < a.data.size := h
    have z : (a.data[i]!).toNat = 0 := by
      rw [getElem!_neg a.data i hd]; rfl
    have key : ∀ (l : List Nat) (j : Nat), l.length ≤ j → PpuPalette.at l j = 0 := by
      intro l
      induction l with
      | nil => intro j _; cases j <;> rfl
      | cons x l ih =>
        intro j hj
        cases j with
        | zero => exact absurd hj (Nat.not_succ_le_zero _)
        | succ j => exact ih j (Nat.le_of_succ_le_succ hj)
    rw [g, z]
    exact key _ _ (len ▸ Nat.le_of_not_lt h)

theorem nums_eq (a : ByteArray) (n : Nat) :
    nums_ok (PortLink.bytes a) n
      = (List.range n).all (fun i => decide ((a.get! i &&& 0x7F).toNat ≤ 10)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : Nat.ble (Nat.land (PpuPalette.at (PortLink.bytes a) n) 127) 10
        = decide ((a.get! n &&& 0x7F).toNat ≤ 10) := by
      rw [at_bytes, Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_eq, UInt8.toNat_and]
      exact Iff.rfl
    show (nums_ok (PortLink.bytes a) n && _) = _
    rw [List.range_succ, List.all_append, ih, e, List.all_cons, List.all_nil, Bool.and_true]

theorem map_eq (a : ByteArray) (n : Nat) :
    map_ok (PortLink.bytes a) n = (List.range n).all (fun i => decide ((a.get! i).toNat ≤ 78)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : Nat.ble (PpuPalette.at (PortLink.bytes a) n) 78 = decide ((a.get! n).toNat ≤ 78) := by
      rw [at_bytes, Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_eq]
    show (map_ok (PortLink.bytes a) n && _) = _
    rw [List.range_succ, List.all_append, ih, e, List.all_cons, List.all_nil, Bool.and_true]

theorem blt_dec (x y : Nat) : Nat.blt x y = decide (x < y) := by
  rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_eq]

theorem ble_dec (x y : Nat) : Nat.ble x y = decide (x ≤ y) := by
  rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_eq]

theorem in_bounds_eq (q : Ppu) :
    in_bounds (absPpu q).core (absPpu q).fifo = Ppu.in_bounds q := by
  show ((((Nat.blt q.ly.toNat 154 && Nat.blt q.fifo.line.toNat 154)
      && Nat.blt q.fifo.dot.toNat 456) && nums_ok (PortLink.bytes q.sprite_num) 144)
      && map_ok (PortLink.bytes q.sprite_map) 1440) = _
  rw [blt_dec, blt_dec, blt_dec, nums_eq, map_eq]
  rfl

theorem close_eq (t c : UInt64) : close t.toNat c.toNat = Ppu.close t c := by
  show Nat.ble ((t.toNat + 18446744073709551616 - c.toNat + 524288) % 18446744073709551616) 1048576
    = decide (t - c + 524288 ≤ 1048576)
  rw [ble_dec]
  apply decide_eq_decide.mpr
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, UInt64.toNat_sub]
  have := t.toNat_lt
  have := c.toNat_lt
  have a : (524288 : UInt64).toNat = 524288 := rfl
  have b : (1048576 : UInt64).toNat = 1048576 := rfl
  rw [a, b]
  constructor <;> intro h <;> omega

theorem beq_max (t : UInt64) : Nat.beq t.toNat 18446744073709551615 = (t == DISABLED) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, ← UInt64.toNat_inj]
  exact ⟨fun e => Nat.eq_of_beq_eq_true e, fun e => by rw [e]; rfl⟩

theorem close_or_off_eq (t c : UInt64) :
    close_or_off t.toNat c.toNat = Ppu.close_or_off t c := by
  show (Nat.beq t.toNat 18446744073709551615 || close t.toNat c.toNat)
    = (t == DISABLED || Ppu.close t c)
  rw [close_eq, beq_max]

theorem not_ahead_eq (t c : UInt64) : not_ahead t.toNat c.toNat = Ppu.not_ahead t c := by
  show (Nat.beq t.toNat 18446744073709551615 || Nat.ble t.toNat c.toNat
      || Nat.ble (t.toNat - c.toNat) 524288)
    = (t == DISABLED || decide (t ≤ c) || decide (t - c ≤ 524288))
  have a : Nat.ble t.toNat c.toNat = decide (t ≤ c) := by
    rw [ble_dec]; exact decide_eq_decide.mpr UInt64.le_iff_toNat_le.symm
  have d : Nat.ble (t.toNat - c.toNat) 524288 = (decide (t ≤ c) || decide (t - c ≤ 524288)) := by
    have e : (524288 : UInt64).toNat = 524288 := rfl
    rw [ble_dec, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    rw [UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le, UInt64.toNat_sub, e]
    have := t.toNat_lt
    have := c.toNat_lt
    constructor
    · intro h
      by_cases x : c.toNat ≤ t.toNat
      · by_cases y : t.toNat ≤ c.toNat
        · exact Or.inl y
        · exact Or.inr (by omega)
      · exact Or.inl (by omega)
    · intro h
      rcases h with h | h <;> omega
  rw [beq_max, Bool.or_assoc, Bool.or_assoc, a, d, ← Bool.or_assoc (decide (t ≤ c)), Bool.or_self]

theorem ly_close_eq (e t c : UInt64) :
    ly_close e.toNat t.toNat c.toNat = Ppu.ly_close e t c := by
  show (Nat.beq e.toNat t.toNat
      && Nat.ble ((t.toNat + 18446744073709551616 - c.toNat + 1024) % 18446744073709551616) 2048)
    = (e == t && decide (t - c + 1024 ≤ 2048))
  have a : Nat.beq e.toNat t.toNat = (e == t) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, ← UInt64.toNat_inj]
    exact ⟨fun h => Nat.eq_of_beq_eq_true h, fun h => by rw [h]; exact Nat.beq_refl _⟩
  rw [a, ble_dec]
  congr 1
  apply decide_eq_decide.mpr
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, UInt64.toNat_sub]
  have := t.toNat_lt
  have := c.toNat_lt
  have x : (1024 : UInt64).toNat = 1024 := rfl
  have y : (2048 : UInt64).toNat = 2048 := rfl
  rw [x, y]
  constructor <;> intro h <;> omega

theorem at_ev (q : Ppu) (h : q.ev.size = 8) (i : Nat) (hi : i < 8) :
    PpuPalette.at (q.ev.toList.map UInt64.toNat) i = (q.toCore.evAt i).toNat := by
  have hs : i < q.ev.size := h.symm ▸ hi
  have hl : i < (q.ev.toList.map UInt64.toNat).length := by
    rw [List.length_map, Array.length_toList]; exact hs
  have e : q.toCore.evAt i = q.ev[i] := by
    show q.ev.getD i DISABLED = _
    simp [Array.getD, hs]
  rw [at_lt _ _ hl, List.getElem_map, Array.getElem_toList, e]

theorem lcdc_eq (x : UInt8) : Nat.beq (Nat.land x.toNat 128) 0 = (x &&& 0x80 == 0) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, ← UInt8.toNat_inj, UInt8.toNat_and]
  exact ⟨fun e => Nat.eq_of_beq_eq_true e,
    fun e => (congrArg (fun n => Nat.beq n 0) e).trans rfl⟩

theorem times_ok_eq (q : Ppu) (h : q.ev.size = 8) :
    times_ok (absPpu q).core (absPpu q).render (absPpu q).fifo.cc = Ppu.times_ok q := by
  have c1 : Nat.ble 4611686018427387904 q.cc.toNat
      = decide (4611686018427387904 ≤ q.cc) := by
    have e : (4611686018427387904 : UInt64).toNat = 4611686018427387904 := rfl
    rw [ble_dec]; apply decide_eq_decide.mpr; rw [UInt64.le_iff_toNat_le, e]
  have c2 : Nat.blt 140448 q.off_cycles.toNat
      = decide (2 * FRAME_CYCLES < q.off_cycles) := by
    have e : (2 * FRAME_CYCLES).toNat = 140448 := rfl
    rw [blt_dec]; apply decide_eq_decide.mpr; rw [UInt64.lt_iff_toNat_lt, e]
  have l : lcd_times_ok (absPpu q).core
      = (Ppu.close q.now q.cc && Ppu.ly_close q.ev_ly q.ly_time q.cc
          && Ppu.close_or_off q.ev_next q.cc
          && (List.range 8).all (fun i => Ppu.close_or_off (q.toCore.evAt i) q.cc)
          && Ppu.not_ahead q.next_m0_time q.cc && Ppu.not_ahead q.lyc_time q.cc
          && Ppu.not_ahead q.irq_time q.cc) := by
    have r8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
    unfold lcd_times_ok
    dsimp only [absPpu, absCore]
    rw [r8]
    simp only [List.all_cons, List.all_nil, Bool.and_true, at_ev q h 0 (by omega),
      at_ev q h 1 (by omega), at_ev q h 2 (by omega), at_ev q h 3 (by omega),
      at_ev q h 4 (by omega), at_ev q h 5 (by omega), at_ev q h 6 (by omega),
      at_ev q h 7 (by omega), close_eq, ly_close_eq, close_or_off_eq, not_ahead_eq,
      Bool.and_assoc]
  simp only [times_ok, Ppu.times_ok]
  rw [l]
  dsimp only [absPpu, absCore, absFifo]
  rw [c1, c2, close_eq, lcdc_eq]
  cases (decide (4611686018427387904 ≤ q.cc) || decide (2 * FRAME_CYCLES < q.off_cycles))
  · cases (q.render && !Ppu.close q.fifo.cc q.cc)
    · cases (q.lcdc &&& 0x80 == 0) <;> rfl
    · rfl
  · rfl

/-- **`load_state` is the model's.** `Ppu::load_state`'s contract (`lib.rt`) says its result, PPU
and offset are `load`; the model's are these. -/
theorem load_state_link (p : Ppu) (wf : WellFormed p) (b : ByteArray) (a : Nat) :
    load (nats b) a (absPpu p)
      = match Ppu.load_state p b a with
        | some (q, n) => { state := absPpu q, «at» := n, ok := true }
        | none => { state := absPpu p, «at» := a, ok := false } := by
  have d := get_ok b p wf { «at» := a, ok := true } rfl
  have le : load_end (nats b) a (absPpu p)
      = ppu_end (nats b) { «at» := a, ok := true } (absPpu p) := rfl
  have lg : load_get (nats b) a (absPpu p)
      = ppu_get (nats b) { «at» := a, ok := true } (absPpu p) := rfl
  rw [← le, ← lg] at d
  simp only [load, Ppu.load_state]
  generalize load_end (nats b) a (absPpu p) = e at d ⊢
  generalize load_get (nats b) a (absPpu p) = g at d ⊢
  cases h : e.ok with
  | false =>
    have acc : accepts e g = false := by
      simp only [accepts]; rw [h]; rfl
    rw [d.2 h, acc]
  | true =>
    obtain ⟨q, hx, hg, hev⟩ := d.1 h
    have pend : Nat.ble q.pend_n.toNat 32 = !decide (q.pend_n > 32) := by
      have e32 : (32 : UInt8).toNat = 32 := rfl
      rw [Bool.eq_iff_iff, Nat.ble_eq, Bool.not_eq_true', decide_eq_false_iff_not]
      show _ ↔ ¬ (32 : UInt8) < q.pend_n
      rw [UInt8.lt_iff_toNat_lt, e32]
      exact ⟨Nat.not_lt.mpr, Nat.not_lt.mp⟩
    have acc : accepts e g
        = !(q.r717_pixels || decide (q.pend_n > 32) || !Ppu.in_bounds q || !Ppu.times_ok q) := by
      subst hg
      simp only [accepts]
      rw [h, in_bounds_eq, times_ok_eq q hev]
      have r : (absPpu q).core.r717_pixels = q.r717_pixels := rfl
      have n : (absPpu q).core.pend_n = q.pend_n.toNat := rfl
      rw [r, n, pend]
      cases q.r717_pixels <;> cases decide (q.pend_n > 32) <;> cases Ppu.in_bounds q <;>
        cases Ppu.times_ok q <;> rfl
    rw [hx, acc]
    cases hc : (q.r717_pixels || decide (q.pend_n > 32) || !Ppu.in_bounds q || !Ppu.times_ok q) with
    | false => simp only [hc, hg, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    | true => simp only [hc, Bool.not_true, ↓reduceIte]

end Ratboy.Ppu.LinkStateLoad
