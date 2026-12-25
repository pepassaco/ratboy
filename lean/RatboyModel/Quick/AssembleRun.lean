/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.RunSide
import RatboyModel.Quick.BlockCpu
import RatboyModel.Quick.LeaveHalt
/-! # quick = cycle: the `run` step for `Cases.InvX`

`StepKind.run`: after `leave_halt` (which the reference's first M-cycle does by itself), `quick_run`
runs blocks and single `quick_cycle`s until the limit (the stop tick or the next event), the stop's
M-cycle count, a stop point or a refusal. `CaseRun.loop_sim` does the induction; this file gives
its loop invariant `J` and the three facts it asks for (`blk_step`, `cyc_step`, `clear`), from
`Inv`, the plain facts of the start and the reachable machine (`SaneFacts`) at every real state. -/

namespace Ratboy.Quick.AssembleRun

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Quick.Behind Ratboy.Quick.Lib Ratboy.Quick.Loop
  Ratboy.Quick.Assembly Ratboy.Quick.CaseCart

variable {P A : Type} [LibPpu P] [QuickApu A]

/-! ## The CPU keeps what it noted of the joypad -/

section Jh
open Ratboy.Cpu (Cpu Irq)

theorem jh_set_rr (c : Cpu) (n : UInt8) (v : UInt16) : (Ratboy.Cpu.set_rr c n v).joypad_held = c.joypad_held := by
  unfold Ratboy.Cpu.set_rr; split <;> rfl
theorem jh_set_r (c : Cpu) (n v : UInt8) : (Ratboy.Cpu.set_r c n v).joypad_held = c.joypad_held := by
  unfold Ratboy.Cpu.set_r; split <;> rfl
theorem jh_arith (c : Cpu) (o v : UInt8) : (Ratboy.Cpu.arith c o v).joypad_held = c.joypad_held := by
  unfold Ratboy.Cpu.arith; split <;> rfl
theorem jh_shift (c : Cpu) (o v : UInt8) : (Ratboy.Cpu.shift c o v).1.joypad_held = c.joypad_held := rfl
theorem jh_step_value (c : Cpu) (v : UInt8) (d : Bool) : (Ratboy.Cpu.step_value c v d).1.joypad_held = c.joypad_held := by
  unfold Ratboy.Cpu.step_value; split <;> rfl
theorem jh_apply_cb (c : Cpu) (v : UInt8) : (Ratboy.Cpu.apply_cb c v).1.joypad_held = c.joypad_held := by
  unfold Ratboy.Cpu.apply_cb; dsimp only; split <;> rfl

local macro "jh" : tactic =>
  `(tactic| (repeat' (first | split | dsimp only))
    <;> (try simp only [Ratboy.Cpu.finish, Ratboy.Cpu.idle, Ratboy.Cpu.read, Ratboy.Cpu.write,
          Ratboy.Cpu.read_imm, Ratboy.Cpu.pop, Ratboy.Cpu.push, Ratboy.Cpu.lock, jh_set_r, jh_set_rr,
          jh_arith, jh_shift, jh_step_value, jh_apply_cb])
    <;> first | rfl | skip)

theorem jh_cb (c : Cpu) (d : UInt8) : (Ratboy.Cpu.exec_cb c d).joypad_held = c.joypad_held := by
  unfold Ratboy.Cpu.exec_cb; jh
theorem jh_load_rr (c : Cpu) (d : UInt8) : (Ratboy.Cpu.load_rr c d).joypad_held = c.joypad_held := by
  unfold Ratboy.Cpu.load_rr; jh
theorem jh_add_hl (c : Cpu) : (Ratboy.Cpu.add_hl c).joypad_held = c.joypad_held := by
  unfold Ratboy.Cpu.add_hl Ratboy.Cpu.add_hl_alu; jh
theorem jh_load_indirect (c : Cpu) (d : UInt8) : (Ratboy.Cpu.load_indirect c d).joypad_held = c.joypad_held := by
  unfold Ratboy.Cpu.load_indirect; jh
theorem jh_inc_rr (c : Cpu) : (Ratboy.Cpu.inc_rr c).joypad_held = c.joypad_held := by
  unfold Ratboy.Cpu.inc_rr; jh
theorem jh_inc_dec (c : Cpu) (d : UInt8) (b : Bool) : (Ratboy.Cpu.inc_dec c d b).joypad_held = c.joypad_held := by
  unfold Ratboy.Cpu.inc_dec; jh
theorem jh_load_imm (c : Cpu) (d : UInt8) : (Ratboy.Cpu.load_imm c d).joypad_held = c.joypad_held := by
  unfold Ratboy.Cpu.load_imm; jh
theorem jh_accumulator (c : Cpu) : (Ratboy.Cpu.accumulator c).joypad_held = c.joypad_held := by
  unfold Ratboy.Cpu.accumulator Ratboy.Cpu.daa; jh
theorem jh_store_sp (c : Cpu) (d : UInt8) : (Ratboy.Cpu.store_sp c d).joypad_held = c.joypad_held := by
  unfold Ratboy.Cpu.store_sp; jh
theorem jh_jr (c : Cpu) (d : UInt8) : (Ratboy.Cpu.jr c d).joypad_held = c.joypad_held := by
  unfold Ratboy.Cpu.jr; jh
theorem jh_stop (c : Cpu) (irq : Irq) : (Ratboy.Cpu.stop c irq).joypad_held = c.joypad_held := by
  unfold Ratboy.Cpu.stop Ratboy.Cpu.wait; jh

theorem jh_low (c : Cpu) (d : UInt8) (irq : Irq) : (Ratboy.Cpu.exec_low c d irq).joypad_held = c.joypad_held := by
  unfold Ratboy.Cpu.exec_low
  dsimp only
  split
  · unfold Ratboy.Cpu.row0_low
    split
    · rfl
    · exact jh_store_sp c d
    · exact jh_stop c irq
    · exact jh_jr c d
  · split
    · exact jh_load_rr c d
    · exact jh_add_hl c
  · exact jh_load_indirect c d
  · exact jh_inc_rr c
  · exact jh_inc_dec c d _
  · exact jh_inc_dec c d _
  · exact jh_load_imm c d
  · exact jh_accumulator c

theorem jh_ctl (c : Cpu) (d : UInt8) : (Ratboy.Cpu.exec_ctl c d).joypad_held = c.joypad_held := by
  have ret_cond : (Ratboy.Cpu.ret_cond c d).joypad_held = c.joypad_held := by unfold Ratboy.Cpu.ret_cond; jh
  have high_imm : ∀ b, (Ratboy.Cpu.high_imm c d b).joypad_held = c.joypad_held := by
    intro b; unfold Ratboy.Cpu.high_imm; jh
  have add_sp : (Ratboy.Cpu.add_sp c d).joypad_held = c.joypad_held := by
    unfold Ratboy.Cpu.add_sp Ratboy.Cpu.sp_offset; jh
  have load_hl_sp : (Ratboy.Cpu.load_hl_sp c d).joypad_held = c.joypad_held := by
    unfold Ratboy.Cpu.load_hl_sp Ratboy.Cpu.sp_offset; jh
  have ret : ∀ b, (Ratboy.Cpu.ret c d b).joypad_held = c.joypad_held := by
    intro b; unfold Ratboy.Cpu.ret; jh
  have pop_rr : (Ratboy.Cpu.pop_rr c d).joypad_held = c.joypad_held := by unfold Ratboy.Cpu.pop_rr; jh
  have high_c : ∀ b, (Ratboy.Cpu.high_c c d b).joypad_held = c.joypad_held := by
    intro b; unfold Ratboy.Cpu.high_c; jh
  have absolute : ∀ b, (Ratboy.Cpu.absolute c d b).joypad_held = c.joypad_held := by
    intro b; unfold Ratboy.Cpu.absolute; jh
  have jump : ∀ b, (Ratboy.Cpu.jump c d b).joypad_held = c.joypad_held := by
    intro b; unfold Ratboy.Cpu.jump; jh
  have lock : (Ratboy.Cpu.lock c).joypad_held = c.joypad_held := rfl
  have call : ∀ b, (Ratboy.Cpu.call c d b).joypad_held = c.joypad_held := by
    intro b; unfold Ratboy.Cpu.call; jh
  have push_rr : (Ratboy.Cpu.push_rr c).joypad_held = c.joypad_held := by unfold Ratboy.Cpu.push_rr; jh
  have alu_imm : (Ratboy.Cpu.alu_imm c d).joypad_held = c.joypad_held := by unfold Ratboy.Cpu.alu_imm; jh
  have rst : (Ratboy.Cpu.rst c).joypad_held = c.joypad_held := by unfold Ratboy.Cpu.rst; jh
  unfold Ratboy.Cpu.exec_ctl
  split
  · unfold Ratboy.Cpu.row0; split
    · exact high_imm _
    · exact high_imm _
    · exact add_sp
    · exact load_hl_sp
    · exact ret_cond
  · unfold Ratboy.Cpu.row1; split
    · exact ret _
    · exact ret _
    · rfl
    · split <;> rfl
    · exact pop_rr
  · unfold Ratboy.Cpu.row2; split
    · exact high_c _
    · exact high_c _
    · exact absolute _
    · exact absolute _
    · exact jump _
  · unfold Ratboy.Cpu.row3; split
    · exact jump _
    · exact jh_cb c d
    · rfl
    · rfl
    · exact lock
  · unfold Ratboy.Cpu.call_cond; split
    · exact lock
    · exact call _
  · unfold Ratboy.Cpu.row5; split
    · exact push_rr
    · split
      · exact call _
      · exact lock
  · exact alu_imm
  · exact rst

theorem jh_int_begin (c : Cpu) : (Ratboy.Cpu.int_begin c).joypad_held = c.joypad_held := by
  unfold Ratboy.Cpu.int_begin; dsimp only; split <;> rfl

theorem jh_exec (again : Cpu → Cpu) (c : Cpu) (d : UInt8) (irq : Irq)
    (hagain : ∀ x : Cpu, (again x).joypad_held = x.joypad_held) :
    (Ratboy.Cpu.exec_with again c d irq).joypad_held = c.joypad_held := by
  unfold Ratboy.Cpu.exec_with
  split
  · exact jh_low c d irq
  · unfold Ratboy.Cpu.exec_load
    dsimp only
    split
    · unfold Ratboy.Cpu.halt Ratboy.Cpu.halt_hw
      split
      · jh
      split
      · rfl
      split
      · rfl
      split
      · exact jh_int_begin _
      · exact hagain _
    · jh
  · unfold Ratboy.Cpu.exec_arith; jh
  · exact jh_ctl c d

theorem jh_start_instr (c : Cpu) (d : UInt8) : (Ratboy.Cpu.start_instr c d).joypad_held = c.joypad_held := by
  unfold Ratboy.Cpu.start_instr; jh

theorem jh_fetch (again : Cpu → Cpu) (c : Cpu) (d : UInt8) (irq : Irq)
    (hagain : ∀ x : Cpu, (again x).joypad_held = x.joypad_held) :
    (Ratboy.Cpu.fetch_with again c d irq).joypad_held = c.joypad_held := by
  unfold Ratboy.Cpu.fetch_with
  split
  · exact jh_int_begin _
  · rw [jh_exec again _ d irq hagain, jh_start_instr]

/-- **No M-cycle of the CPU changes what it noted of the joypad.** -/
theorem clock_jh (c : Cpu) (d : UInt8) (irq : Irq) :
    (Ratboy.Cpu.clock c d irq).joypad_held = c.joypad_held := by
  have inner : ∀ x : Cpu, (Ratboy.Cpu.fetch_inner x d irq).joypad_held = x.joypad_held :=
    fun x => jh_fetch _ x d irq (fun _ => rfl)
  unfold Ratboy.Cpu.clock
  split
  · exact jh_fetch _ c d irq inner
  · exact jh_exec _ c d irq inner
  · unfold Ratboy.Cpu.int_step; jh
    unfold Ratboy.Cpu.acknowledge; dsimp only; split <;> rfl
  · unfold Ratboy.Cpu.halted_done; split <;> rfl
  · rfl
  · rfl

end Jh

/-! ## The loop invariant -/

/-- **The loop invariant of a run**, for the fixed output `out`, frame count `f0` and `limit`. -/
structure J (chunk : Bool) (Good Sane : Gb P A → Prop) (input : Input) (out : Output) (stop : Stop)
    (f0 limit m : UInt64) (pending : UInt8) (q : Quick) (g : Gb P A) : Prop where
  x : Cases.InvX chunk Good Sane (q, g, out)
  /-- The IF cache is exact for the console itself too. -/
  ifg : q.if_valid = true → ∀ c, Stop.Win q.if_until 0x1F q g c
  pl : CaseHalt.Plain g input
  rqf : LibPpu.hdma_request g.ppu = false
  hold0 : g.ppu_irq_hold = 0
  was : g.hdma.was_halted = false
  stall : g.stall = 0
  halt : g.halt_cycles = 0
  before : g.dma.halted_before = false
  pw : g.powered = true
  lim : limit.toNat ≤ q.next_event.toNat
  fr : stop.on_frame = true → g.counters.frames = f0
  mt : m_ticks g = m
  pd : g.ie &&& g.iflag &&& 0x1F = pending

theorem ar_lt_lim {s n t c l e : Nat} (h1 : t - s = n) (h2 : s ≤ c) (h3 : c ≤ t) (h4 : t < l) (h5 : l ≤ e) :
    s + n < e := by omega
theorem ar_room {s n t c : Nat} (h1 : t - s = n) (h2 : s ≤ c) (h3 : c ≤ t) (h4 : t < 2 ^ 59 - 2 ^ 18) :
    s + n < 2 ^ 59 - 2 ^ 18 := by omega
theorem ar_syn {s t c : Nat} (h2 : s ≤ c) (h3 : c ≤ t) (h4 : t < 2 ^ 59 - 2 ^ 18) :
    s < 2 ^ 59 - 2 ^ 18 := by omega
theorem ar_far {t l st : Nat} (h1 : t < l) (h2 : l ≤ st) (h3 : st ≤ 2 ^ 59 - 2 ^ 18 - 64) :
    t + 48 < 2 ^ 59 - 2 ^ 18 := by omega
theorem ar_clk {cc s n t c d h : Nat} (h1 : cc ≤ 2 * s + 2 ^ 19) (h2 : t - s = n) (h3 : s ≤ c) (h4 : c ≤ t)
    (h5 : t < 2 ^ 59 - 2 ^ 18) (h6 : d ≤ 2) (h7 : h ≤ n) : cc + d * h < 2 ^ 64 := by
  have : d * h ≤ 2 * n := Nat.mul_le_mul h6 h7
  omega
theorem ar_cc {cc s c t : Nat} (h1 : cc ≤ 2 * s + 2 ^ 19) (h3 : s ≤ c) (h4 : c ≤ t)
    (h5 : t < 2 ^ 59 - 2 ^ 18) : cc < 2 ^ 60 := by omega
theorem ar_lyt {ly cc : Nat} (h1 : ly ≤ cc + 1000) (h2 : cc < 2 ^ 60) : ly + 2 < 2 ^ 64 := by omega
theorem ar_owed8 {t : Nat} (h : t + 48 < 2 ^ 59 - 2 ^ 18) : t + 0 * 8 + 8 < 2 ^ 59 - 2 ^ 18 := by omega

theorem ds_le (g : Gb P A) : ds_step g ≤ 2 := by unfold ds_step; split <;> omega

theorem tpt_le (g : Gb P A) : 4 * ticks_per_t g ≤ 8 := by unfold ticks_per_t; split <;> omega

/-- The window at the lag's end. -/
theorem win_at {lim : UInt64} {m : UInt8} {q : Quick} {g : Gb P A} {n : Nat} {Good : Gb P A → Prop}
    (w : LagW Good q.lag g n) (hw : Stop.Win lim m q g g.cart) (hl : g.counters.ticks.toNat < lim.toNat) :
    (run_t n (base q.lag g g.cart)).iflag &&& m = g.iflag &&& m ∧
      (run_t n (base q.lag g g.cart)).ppu_irq_hold &&& m = g.ppu_irq_hold &&& m ∧
      (run_t n (base q.lag g g.cart)).counters.frames = g.counters.frames :=
  hw n (ar_lt_lim w.len w.sync w.cart hl (Nat.le_refl _)) (ar_room w.len w.sync w.cart w.tick)

/-- **`At` for a `quick_cycle` from the loop invariant.** -/
theorem at_of (chunk : Bool) {input : Input} {stop : Stop} {Good Idle Owned Sane : Gb P A → Prop}
    (E : Cases.Env chunk input stop Good Idle Owned Sane) {out : Output} {f0 limit m : UInt64} {pending : UInt8} {q : Quick}
    {g : Gb P A} {n : Nat} (j : J chunk Good Sane input out stop f0 limit m pending q g) (w : LagW Good q.lag g n)
    (hlt : g.counters.ticks.toNat < limit.toNat) (hls : limit.toNat ≤ stop.ticks.toNat)
    (hp1 : g.cpu.phase ≠ .halted) (hp2 : g.cpu.phase ≠ .stopped) : CaseQCycle.At chunk Good Idle q g n := by
  have sf := E.facts _ j.x.sane
  have rr := AssemblyW.rest_real_w chunk E.law w
  have F := flushed_lagW chunk E.law w g.cart
  have before := ar_lt_lim w.len w.sync w.cart hlt j.lim
  have room := ar_room w.len w.sync w.cart w.tick
  have room' := ar_syn w.sync w.cart w.tick
  have howe : q.lag.apu_owed.toNat < 2 ^ 59 - 2 ^ 18 := Cases.ar_owed j.x.owed w.sync w.cart w.tick
  have en := Cases.hen_flushed chunk E.law E.hdma w j.pl.en
  have hcc := ar_cc w.clock w.sync w.cart w.tick
  have far := ar_far hlt hls E.ticks64
  refine { lag := w, map := ⟨j.x.inv.map.1, j.x.inv.map.2.1, j.x.inv.map.2.2.1, j.x.inv.map.2.2.2⟩,
           lines := j.pl.lines, jheld := j.pl.jheld, stop := j.pl.stop, copy := j.pl.copy, req := j.pl.req,
           pre := j.pl.pre, noirq := j.pl.noirq, pause := j.pl.pause, dma := j.pl.dma, off := j.pl.en,
           phase := hp1, phase2 := hp2, was := j.was, stall := j.stall, halt := j.halt, before := j.before,
           ack0 := ?_, istep := ?_, wrchk := ?_, far := far,
           owed := CaseHalt.owed_ok w howe g.tick_phase.toNat 0 (by have := tpt_le g; omega),
           clk := ar_clk w.clock w.len w.sync w.cart w.tick (ds_le g) (CaseHalt.hits_two_le _ _),
           lyt := fun off => ar_lyt (E.lyt g w.good hcc off) hcc,
           pend := ?_, en := en,
           rq := Cases.hrq_real chunk E.law E.hdma w j.pl.en (E.hdma.rq_flag _ j.rqf),
           idle := fun c0 => Cases.idle_base chunk E.law E.back w (sf.idle (by rw [rr.dma]; exact j.pl.dma)) c0,
           chkq := ?_, ifx := ?_ }
  · have := sf.ack; rw [rr.cpu] at this; exact this
  · intro e; have := sf.istep; rw [rr.cpu] at this; exact this e
  · intro a v e; have := sf.wrchk; rw [rr.cpu] at this; exact this a v e
  · have e : (flushed chunk q.lag g).iflag = (run_t n (base q.lag g g.cart)).iflag := by rw [F]; rfl
    rw [e, CaseHalt.and_swap, (j.x.inv.quiet g.cart n before room).1, CaseHalt.and_swap]
  · intro _
    refine ⟨?_, ?_⟩
    · have e : (real chunk q.lag g).ppu_irq_hold = (run_t n (base q.lag g g.cart)).ppu_irq_hold := by
        show (flushed chunk q.lag g).ppu_irq_hold = _; rw [F]; rfl
      rw [e, j.x.inv.hold g.cart n before room, j.hold0, UInt8.zero_and]
    · show DmaPpu.hdma_enabled (DmaPpu.set_halted (flushed chunk q.lag g).ppu _) = false
      rw [E.hdma.en_halted]; exact en
  · intro _ hx
    have e : (flushed chunk q.lag g).iflag = (run_t n (base q.lag g g.cart)).iflag := by rw [F]; rfl
    rw [e]
    have hx' : g.counters.ticks.toNat < (if_exact q g).2.if_until.toNat := by
      have := of_decide_eq_true hx
      exact UInt64.lt_iff_toNat_lt.mp this
    cases hv : q.if_valid
    · have hu : (if_exact q g).2.if_until = next_event_for g q.lag 0x1F := by unfold if_exact; rw [hv]; rfl
      rw [hu] at hx'
      exact (win_at w (CaseObs.win_fresh E.quiet E.obs q g 0x1F w.good room' w.clock g.cart) hx').1
    · have hu : (if_exact q g).2.if_until = q.if_until := by unfold if_exact; rw [hv]; rfl
      rw [hu] at hx'
      exact (win_at w (j.ifg hv g.cart) hx').1

/-! ## Carrying the invariant over a `Side` change -/

/-- What a `Side` change leaves alone. -/
theorem side_keep {g g' : Gb P A} (a : RunSide.Side g g') :
    g'.dma = g.dma ∧ g'.stall = g.stall ∧ g'.halt_cycles = g.halt_cycles ∧ g'.joypad = g.joypad ∧
      g'.stop_mode = g.stop_mode ∧ g'.switch_pause = g.switch_pause ∧ g'.powered = g.powered ∧
      g'.ppu_irq_hold = g.ppu_irq_hold ∧ g'.double_speed = g.double_speed ∧ g'.serial = g.serial ∧
      g'.counters.frames = g.counters.frames ∧ g'.ie = g.ie ∧ g'.iflag = g.iflag ∧
      (g'.ppu = g.ppu ∨ ∃ b, g'.ppu = PpuPort.set_vram g.ppu b) := by
  rcases a with ⟨c, w, h, hd, k, cy, ins, t, e, _, _⟩ | ⟨b, c, w, h, hd, k, cy, ins, t, e, _, _⟩
  · subst e
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl⟩
  · subst e
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inr ⟨b, rfl⟩⟩

/-- A window for the console and for every VRAM content carries over a `Side` change. -/
theorem win_carry {Good : Gb P A → Prop} (vl : Stop.VramLaws Good) {lim : UInt64} {m : UInt8}
    {q q' : Quick} {g g' : Gb P A} {c : Cart.Cart} (hs : q'.lag.synced = q.lag.synced)
    (ho : q'.lag.apu_owed = q.lag.apu_owed) (a : RunSide.Side g g') (hw : Stop.Win lim m q g c)
    (hwv : ∀ b, Stop.Win lim m q (Stop.vr g b) c) :
    Stop.Win lim m q' g' c ∧ ∀ b, Stop.Win lim m q' (Stop.vr g' b) c := by
  refine ⟨?_, RunSide.winv_side vl hs ho a hwv⟩
  rcases a with a | ⟨b0, a⟩
  · exact RunSide.win_side hs ho a hw
  · exact RunSide.win_side hs ho a (hwv b0)

/-- A fresh IF window, for the console and every VRAM content. -/
theorem win_fresh_all (chunk : Bool) {input : Input} {stop : Stop} {Good Idle Owned Sane : Gb P A → Prop}
    (E : Cases.Env chunk input stop Good Idle Owned Sane) (q : Quick) (g : Gb P A) {n : Nat}
    (w : LagW Good q.lag g n) (c : Cart.Cart) :
    Stop.Win (next_event_for g q.lag 0x1F) 0x1F q g c ∧
      ∀ b, Stop.Win (next_event_for g q.lag 0x1F) 0x1F q (Stop.vr g b) c := by
  have room' := ar_syn w.sync w.cart w.tick
  refine ⟨CaseObs.win_fresh E.quiet E.obs q g 0x1F w.good room' w.clock c, fun b => ?_⟩
  rw [← CaseObs.next_event_vr E.quiet.vram g q.lag 0x1F b]
  exact CaseObs.win_fresh E.quiet E.obs q (Stop.vr g b) 0x1F (E.quiet.vram.good g b w.good) room'
    (by show (DmaPpu.cc (PpuPort.set_vram g.ppu b)).toNat ≤ _; rw [E.quiet.vram.cc]; exact w.clock) c

/-- **The loop invariant after a `Side` change** that keeps `Quick`'s window and at most fills the
IF cache. -/
theorem j_next (chunk : Bool) {input : Input} {stop : Stop} {Good Idle Owned Sane : Gb P A → Prop}
    (E : Cases.Env chunk input stop Good Idle Owned Sane) {out : Output} {f0 limit m : UInt64} {pending : UInt8}
    {q q' : Quick} {g g' : Gb P A} {n' : Nat} (j : J chunk Good Sane input out stop f0 limit m pending q g)
    (a : RunSide.Side g g') (hs : q'.lag.synced = q.lag.synced) (ho : q'.lag.apu_owed = q.lag.apu_owed)
    (hn : q'.next_event = q.next_event)
    (hi1 : q.if_valid = true → q'.if_valid = true ∧ q'.if_until = q.if_until)
    (hi2 : q'.if_valid = true → q.if_valid = false → q'.if_until = next_event_for g q.lag 0x1F)
    (hd : g'.hdma.copying = g.hdma.copying ∧ g'.hdma.request = g.hdma.request ∧
      g'.hdma.prefetched = g.hdma.prefetched ∧ g'.hdma.no_irq = g.hdma.no_irq ∧
      g'.hdma.was_halted = g.hdma.was_halted)
    (hjh : g'.cpu.joypad_held = g.cpu.joypad_held) (w' : LagW Good q'.lag g' n') (mp : CaseBlock.Map q' g')
    (hsane : Sane (real chunk q'.lag g')) : J chunk Good Sane input out stop f0 limit m pending q' g' := by
  obtain ⟨n, w⟩ := j.x.inv.lag
  have vl := E.quiet.vram
  obtain ⟨kdma, kstall, khalt, kjoy, kstop, kpause, kpow, khold, kds, kser, kfr, kie, kif, kppu⟩ := side_keep a
  obtain ⟨d1, d2, d3, d4, d5⟩ := hd
  have hen : DmaPpu.hdma_enabled g'.ppu = false := by
    rcases kppu with e | ⟨b, e⟩
    · rw [e]; exact j.pl.en
    · rw [e, vl.en]; exact j.pl.en
  have hrq : LibPpu.hdma_request g'.ppu = false := by
    rcases kppu with e | ⟨b, e⟩
    · rw [e]; exact j.rqf
    · rw [e, E.vrq]; exact j.rqf
  -- the IF cache's window
  have ifw : q'.if_valid = true → ∀ c, Stop.Win q'.if_until 0x1F q' g' c ∧
      ∀ b, Stop.Win q'.if_until 0x1F q' (Stop.vr g' b) c := by
    intro hv' c
    cases hv : q.if_valid
    · rw [hi2 hv' hv]
      obtain ⟨f1, f2⟩ := win_fresh_all chunk E q g w c
      exact win_carry vl hs ho a f1 f2
    · rw [(hi1 hv).2]
      exact win_carry vl hs ho a (j.ifg hv c) (j.x.inv.ifc hv c)
  refine { x := { inv := { lag := ⟨n', w'⟩, quiet := ?_, map := ⟨mp.boot, mp.lo, mp.hi, mp.wram⟩,
                           room := w'.tick, hold := ?_, vq := ?_, ifc := ?_ },
                  sane := hsane, serial := ?_, owed := ?_ },
           ifg := fun hv c => (ifw hv c).1,
           pl := ⟨by rw [kdma]; exact j.pl.dma, by rw [d1]; exact j.pl.copy, by rw [d2]; exact j.pl.req,
             by rw [d3]; exact j.pl.pre, by rw [d4]; exact j.pl.noirq, hen, by rw [kstop]; exact j.pl.stop,
             by rw [kpause]; exact j.pl.pause, by rw [kjoy]; exact j.pl.buttons,
             by rw [kjoy]; exact j.pl.lines, by rw [hjh, kjoy]; exact j.pl.jheld⟩,
           rqf := hrq, hold0 := by rw [khold]; exact j.hold0, was := by rw [d5]; exact j.was,
           stall := by rw [kstall]; exact j.stall, halt := by rw [khalt]; exact j.halt,
           before := by rw [kdma]; exact j.before, pw := by rw [kpow]; exact j.pw,
           lim := by rw [hn]; exact j.lim, fr := fun h => by rw [kfr]; exact j.fr h,
           mt := by unfold m_ticks; rw [kds]; exact j.mt, pd := by rw [kie, kif]; exact j.pd }
  · intro c
    exact (RunSide.quietv_side (Good := Good) hs ho hn a (j.x.inv.quiet c) (j.x.inv.hold c) (j.x.inv.vq c)).1
  · intro c
    exact (RunSide.quietv_side (Good := Good) hs ho hn a (j.x.inv.quiet c) (j.x.inv.hold c) (j.x.inv.vq c)).2
  · intro c b
    have := RunSide.winv_side vl hs ho a (j.x.inv.vq c) b
    show Stop.Win q'.next_event g'.ie q' (Stop.vr g' b) c
    rw [hn, kie]; exact this
  · intro hv c b
    exact (ifw hv c).2 b
  · show CaseObs.SerialOk g'
    unfold CaseObs.SerialOk; rw [kser]; exact j.x.serial
  · show q'.lag.apu_owed.toNat ≤ q'.lag.synced.toNat
    rw [hs, ho]; exact j.x.owed

/-! ## A `quick_cycle` pass -/

theorem phase_of {g : Gb P A} (h : CaseRun.PhaseOk g) : g.cpu.phase ≠ .halted ∧ g.cpu.phase ≠ .stopped := by
  unfold CaseRun.PhaseOk at h
  cases e : g.cpu.phase <;> rw [e] at h <;>
    first
      | exact ⟨fun x => Cpu.Phase.noConfusion x, fun x => Cpu.Phase.noConfusion x⟩
      | exact absurd h (by decide)

theorem ar_succ {c s : Nat} (h1 : c < s) (h2 : s < 2 ^ 64) : (c + 1) % 2 ^ 64 = c + 1 :=
  Nat.mod_eq_of_lt (by omega)

theorem cycles_succ {c s : UInt64} (h : c < s) : (c + 1).toNat = c.toNat + 1 := by
  rw [UInt64.toNat_add]
  exact ar_succ (UInt64.lt_iff_toNat_lt.mp h) s.toNat_lt

theorem real_sane (chunk : Bool) {input : Input} {stop : Stop} {Good Idle Owned Sane : Gb P A → Prop}
    (E : Cases.Env chunk input stop Good Idle Owned Sane) {q q' : Lag} {g g' : Gb P A} {out : Output}
    (k : Nat) (hs : Sane (real chunk q g))
    (hr : (real chunk q' g', out) = Sim.iter (Final.ref input) k (real chunk q g, out))
    (ht : ∀ i, i < k → (Sim.iter (Final.ref input) i (real chunk q g, out)).1.counters.ticks.toNat < 2 ^ 59 - 2 ^ 18) :
    Sane (real chunk q' g') := by
  have := Cases.sane_iter E.sane k (real chunk q g, out) hs ht
  rw [← hr] at this
  exact this

/-- **A `quick_cycle` pass keeps the invariant** and is one reference cycle. -/
theorem cyc_step (chunk : Bool) {input : Input} {stop : Stop} {Good Idle Owned Sane : Gb P A → Prop}
    {Caught : P → Prop} (E : Cases.Env chunk input stop Good Idle Owned Sane) (io : CaseIo.IoLaws Good Idle Caught)
    (hcs : ∀ g : Gb P A, Sane g → g.counters.ticks.toNat < 2 ^ 59 - 2 ^ 18 → Caught g.ppu)
    (hi : input.power = true) {out : Output} {f0 limit m : UInt64} {pending : UInt8}
    (hls : limit.toNat ≤ stop.ticks.toNat) {q q' : Quick} {g g' : Gb P A}
    (j : J chunk Good Sane input out stop f0 limit m pending q g) (hlt : g.counters.ticks < limit)
    (hcy : g.counters.cycles < stop.cycles) (hpo : CaseRun.PhaseOk g) (hq' : quick_cycle q g m = (true, q', g')) :
    J chunk Good Sane input out stop f0 limit m pending q' g' ∧
      (real chunk q'.lag g', out) = Final.ref input (real chunk q.lag g, out) ∧
      g'.counters.cycles.toNat = g.counters.cycles.toNat + 1 := by
  have hq := Loop.quick_cycle_opt_of q q' g g' m hq'
  obtain ⟨n, w⟩ := j.x.inv.lag
  have hp := phase_of hpo
  have ht := UInt64.lt_iff_toNat_lt.mp hlt
  have At := at_of chunk E j w ht hls hp.1 hp.2
  rw [← j.mt] at hq
  obtain ⟨re, lg, mp⟩ := CaseQCycle.qcycle_step chunk E.law io input hi out At j.pw j.pl.buttons (hcs _ j.x.sane (by rw [Stop.real_ticks]; exact j.x.inv.room)) hq
  obtain ⟨d, sh⟩ := CaseQCycle.qcycle_shape io j.pl.req j.pl.en hq
  obtain ⟨a, hs, ho, hn, hi1, hi2⟩ := RunSide.qcycle_side E.quiet.vram j.pl.req j.pl.en hp.2 hq
  have hsane : Sane (real chunk q'.lag g') :=
    real_sane chunk E 1 j.x.sane re (fun i hi' => by
      have e : i = 0 := by omega
      subst e
      show (real chunk q.lag g).counters.ticks.toNat < _
      rw [Stop.real_ticks]; have := E.ticks64; omega)
  have hd : g'.hdma.copying = g.hdma.copying ∧ g'.hdma.request = g.hdma.request ∧
      g'.hdma.prefetched = g.hdma.prefetched ∧ g'.hdma.no_irq = g.hdma.no_irq ∧
      g'.hdma.was_halted = g.hdma.was_halted := by
    rw [sh.hdma]; unfold CaseQCycle.chk; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hjh : g'.cpu.joypad_held = g.cpu.joypad_held := by rw [sh.cpu]; exact clock_jh _ _ _
  refine ⟨j_next chunk E j a hs ho hn hi1 hi2 hd hjh lg mp hsane, re, ?_⟩
  rw [sh.cycles]; exact cycles_succ hcy

/-! ## A refused `quick_cycle` -/

/-- What a refused `quick_cycle` leaves: nothing changed, the cartridge crystal caught up, or the
IF cache filled. -/
def RefSide (q q' : Quick) (g g' : Gb P A) : Prop :=
  (q' = q ∧ g' = g) ∨ (q' = { q with lag := (cart_sync q.lag g).1 } ∧ g' = (cart_sync q.lag g).2) ∨
    (q' = (if_exact q g).2 ∧ g' = g)

theorem read_t_side (q : Quick) (g : Gb P A) (a : UInt16) (r : Option UInt8) (q' : Quick) (g' : Gb P A)
    (h : quick_read_t q g a = (r, q', g')) : RefSide q q' g g' := by
  unfold quick_read_t at h
  by_cases h1 : a < 0x8000
  · rw [if_pos h1] at h
    split at h <;> (simp only [Prod.mk.injEq] at h; obtain ⟨_, rfl, rfl⟩ := h; exact Or.inl ⟨rfl, rfl⟩)
  rw [if_neg h1] at h
  by_cases h2 : (decide (a ≥ 0xC000) && decide (a < 0xFE00)) = true
  · rw [if_pos h2] at h; simp only [Prod.mk.injEq] at h; obtain ⟨_, rfl, rfl⟩ := h; exact Or.inl ⟨rfl, rfl⟩
  rw [if_neg h2] at h
  by_cases h3 : (decide (a ≥ 0xFF80) && decide (a < 0xFFFF)) = true
  · rw [if_pos h3] at h; simp only [Prod.mk.injEq] at h; obtain ⟨_, rfl, rfl⟩ := h; exact Or.inl ⟨rfl, rfl⟩
  rw [if_neg h3] at h
  by_cases h4 : (a == 0xFFFF) = true
  · rw [if_pos h4] at h; simp only [Prod.mk.injEq] at h; obtain ⟨_, rfl, rfl⟩ := h; exact Or.inl ⟨rfl, rfl⟩
  rw [if_neg h4] at h
  by_cases h5 : (decide (a ≥ 0xA000) && decide (a < 0xC000)) = true
  · rw [if_pos h5] at h
    generalize hc : cart_sync q.lag g = cs at h
    obtain ⟨l1, g1⟩ := cs
    dsimp only at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨_, rfl, rfl⟩ := h
    exact Or.inr (Or.inl ⟨by rw [hc], by rw [hc]⟩)
  rw [if_neg h5] at h
  by_cases h6 : (a == 0xFF0F) = true
  · rw [if_pos h6] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨_, rfl, rfl⟩ := h
    refine Or.inr (Or.inr ⟨?_, rfl⟩)
    unfold if_exact
    rfl
  rw [if_neg h6] at h
  by_cases h7 : (a == 0xFF44) = true
  · rw [if_pos h7] at h; simp only [Prod.mk.injEq] at h; obtain ⟨_, rfl, rfl⟩ := h; exact Or.inl ⟨rfl, rfl⟩
  rw [if_neg h7] at h
  simp only [Prod.mk.injEq] at h; obtain ⟨_, rfl, rfl⟩ := h; exact Or.inl ⟨rfl, rfl⟩

theorem qcycle_ref (q q' : Quick) (g g' : Gb P A) (m : UInt64) (h : quick_cycle q g m = (false, q', g')) :
    RefSide q q' g g' := by
  unfold quick_cycle at h
  split at h
  · simp only [Prod.mk.injEq] at h; obtain ⟨_, rfl, rfl⟩ := h; exact Or.inl ⟨rfl, rfl⟩
  · split at h
    · rename_i a _
      generalize hr : quick_read_t q g a = r at h
      obtain ⟨r1, q1, g1⟩ := r
      have side := read_t_side q g a r1 q1 g1 hr
      cases r1 with
      | none =>
        dsimp only at h; simp only [Prod.mk.injEq] at h; obtain ⟨_, rfl, rfl⟩ := h; exact side
      | some d =>
        dsimp only at h
        split at h
        · simp only [Prod.mk.injEq] at h; obtain ⟨_, rfl, rfl⟩ := h; exact side
        · simp only [Prod.mk.injEq] at h; exact absurd h.1 (by decide)
    · rename_i a v _
      generalize hw : quick_write_t q g a v = r at h
      obtain ⟨ok, q1, g1⟩ := r
      cases ok with
      | false =>
        dsimp only at h; simp only [Prod.mk.injEq] at h; obtain ⟨_, rfl, rfl⟩ := h
        unfold quick_write_t at hw
        split at hw
        · simp only [Prod.mk.injEq] at hw; exact absurd hw.1 (by decide)
        · simp only [Prod.mk.injEq] at hw; obtain ⟨_, rfl, rfl⟩ := hw; exact Or.inl ⟨rfl, rfl⟩
      | true =>
        dsimp only at h; simp only [Prod.mk.injEq] at h; exact absurd h.1 (by decide)
    · simp only [Prod.mk.injEq] at h; exact absurd h.1 (by decide)

theorem if_exact_lag (q : Quick) (g : Gb P A) : (if_exact q g).2.lag = q.lag ∧
    (if_exact q g).2.next_event = q.next_event ∧ (CaseBlock.Map q g → CaseBlock.Map (if_exact q g).2 g) := by
  unfold if_exact
  cases q.if_valid
  · exact ⟨rfl, rfl, fun m => ⟨m.boot, m.lo, m.hi, m.wram⟩⟩
  · exact ⟨rfl, rfl, fun m => ⟨m.boot, m.lo, m.hi, m.wram⟩⟩

/-- **A refused `quick_cycle` keeps the invariant and the real state.** -/
theorem ref_step (chunk : Bool) {input : Input} {stop : Stop} {Good Idle Owned Sane : Gb P A → Prop}
    (E : Cases.Env chunk input stop Good Idle Owned Sane) {out : Output} {f0 limit m : UInt64}
    {pending : UInt8} {q q' : Quick} {g g' : Gb P A}
    (j : J chunk Good Sane input out stop f0 limit m pending q g) (hpo : CaseRun.PhaseOk g)
    (hq : quick_cycle q g m = (false, q', g')) :
    J chunk Good Sane input out stop f0 limit m pending q' g' ∧
      (real chunk q'.lag g', out) = (real chunk q.lag g, out) ∧
      g'.counters.cycles.toNat = g.counters.cycles.toNat := by
  obtain ⟨n, w⟩ := j.x.inv.lag
  have hp := phase_of hpo
  have mp0 : CaseBlock.Map q g :=
    ⟨j.x.inv.map.1, j.x.inv.map.2.1, j.x.inv.map.2.2.1, j.x.inv.map.2.2.2⟩
  have hd0 : g.hdma.copying = g.hdma.copying ∧ g.hdma.request = g.hdma.request ∧
      g.hdma.prefetched = g.hdma.prefetched ∧ g.hdma.no_irq = g.hdma.no_irq ∧
      g.hdma.was_halted = g.hdma.was_halted := ⟨rfl, rfl, rfl, rfl, rfl⟩
  rcases qcycle_ref q q' g g' m hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hg⟩
  · exact ⟨j, rfl, rfl⟩
  · -- the cartridge crystal caught up
    have hcs : cart_sync q.lag g = ((cart_sync q.lag g).1, (cart_sync q.lag g).2) := rfl
    obtain ⟨lg, _, er⟩ := synced_facts chunk E.law w hcs
    obtain ⟨k, e, sk⟩ := CaseQCycle.cs_form q.lag g
    have ao := RunSide.acc_cs q g
    have a : RunSide.Side g (cart_sync q.lag g).2 := by
      rw [e]
      exact Or.inl ⟨g.cpu, g.wram, g.hram, g.hdma, k, g.counters.cycles, g.counters.instructions,
        g.counters.ticks, rfl, hp.2, hp.2⟩
    have hd : (cart_sync q.lag g).2.hdma.copying = g.hdma.copying ∧
        (cart_sync q.lag g).2.hdma.request = g.hdma.request ∧
        (cart_sync q.lag g).2.hdma.prefetched = g.hdma.prefetched ∧
        (cart_sync q.lag g).2.hdma.no_irq = g.hdma.no_irq ∧
        (cart_sync q.lag g).2.hdma.was_halted = g.hdma.was_halted := by
      rw [e]; exact hd0
    have hjh : (cart_sync q.lag g).2.cpu.joypad_held = g.cpu.joypad_held := by rw [e]; rfl
    have mp : CaseBlock.Map { q with lag := (cart_sync q.lag g).1 } (cart_sync q.lag g).2 := by
      rw [e]
      exact ⟨mp0.boot, by rw [mp0.lo]; exact (sk.2 0).symm, by rw [mp0.hi]; exact (sk.2 0x4000).symm,
        mp0.wram⟩
    have hsane : Sane (real chunk ({ q with lag := (cart_sync q.lag g).1 } : Quick).lag (cart_sync q.lag g).2) := by
      show Sane (real chunk (cart_sync q.lag g).1 (cart_sync q.lag g).2)
      rw [← er]; exact j.x.sane
    refine ⟨j_next chunk E j a ao.2.1 ao.2.2.1 ao.2.2.2.1 ao.2.2.2.2.1 ao.2.2.2.2.2 hd hjh lg mp hsane,
      ?_, ?_⟩
    · show (real chunk (cart_sync q.lag g).1 (cart_sync q.lag g).2, out) = _
      rw [← er]
    · rw [e]; rfl
  · -- the IF cache filled
    rw [hg]
    obtain ⟨hl, hn, hm⟩ := if_exact_lag q g
    have ao := RunSide.acc_if q g
    have w' : LagW Good (if_exact q g).2.lag g n := by rw [hl]; exact w
    have mp : CaseBlock.Map (if_exact q g).2 g := hm mp0
    have hsane : Sane (real chunk (if_exact q g).2.lag g) := by rw [hl]; exact j.x.sane
    refine ⟨j_next chunk E j (RunSide.Side.refl g hp.2) ao.2.1 ao.2.2.1 ao.2.2.2.1 ao.2.2.2.2.1
      ao.2.2.2.2.2 hd0 rfl w' mp hsane, ?_, rfl⟩
    rw [hl]

/-! ## The stop condition between passes -/

theorem mstep_jh (q : Quick) (vbase : Nat) (g : Gb P A) :
    (CaseBlock.mstep q vbase g).cpu.joypad_held = g.cpu.joypad_held := clock_jh _ _ _

theorem msteps_jh (q : Quick) (vbase : Nat) :
    ∀ (k : Nat) (g : Gb P A), (CaseBlock.msteps q vbase k g).cpu.joypad_held = g.cpu.joypad_held
  | 0, _ => rfl
  | k + 1, g => (msteps_jh q vbase k (CaseBlock.mstep q vbase g)).trans (mstep_jh q vbase g)

/-- Before the next event the real state's frame count is the lagging console's. -/
theorem real_frames_w (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Quick}
    {g : Gb P A} {n : Nat} (w : LagW Good q.lag g n) (hq : Stop.Quiet q g g.cart)
    (hlt : g.counters.ticks.toNat < q.next_event.toNat) :
    (real chunk q.lag g).counters.frames = g.counters.frames := by
  show (flushed chunk q.lag g).counters.frames = _
  rw [flushed_lagW chunk law w g.cart]
  exact (hq n (ar_lt_lim w.len w.sync w.cart hlt (Nat.le_refl _)) (ar_room w.len w.sync w.cart w.tick)).2

/-- `at_stop_pc` away from a fetch. -/
theorem at_stop_nf {g : Gb P A} (stop : Stop) (h : g.cpu.phase ≠ .fetch) : at_stop_pc g stop = false := by
  unfold at_stop_pc
  have e : Cpu.at_fetch g.cpu = false := by
    unfold Cpu.at_fetch; cases x : g.cpu.phase <;> first | rfl | exact absurd x h
  rw [e]; simp

/-- **The stop condition is false** below the stop tick and M-cycle count, with the frame count
and serial output unchanged and no stop point. -/
theorem clear_of (h : Gb P A) (out : Output) (stop : Stop) (f0 : UInt64) (s0 : Nat)
    (ht : h.counters.ticks < stop.ticks) (hc : h.counters.cycles < stop.cycles)
    (hfr : stop.on_frame = true → h.counters.frames = f0)
    (hser : stop.on_serial = true → out.serial.length = s0)
    (hat : (decide (stop.pc ≤ 0xFFFF) || decide (stop.opcode ≤ 0xFF)) = true → at_stop_pc h stop = false) :
    should_stop h out stop f0 s0 = false := by
  unfold should_stop
  rw [if_neg (by
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    intro x
    rcases x with x | x
    · exact absurd ht (UInt64.not_lt.mpr x)
    · exact absurd hc (UInt64.not_lt.mpr x))]
  rw [if_neg (by
    cases e : stop.on_frame
    · simp
    · rw [hfr e]; simp)]
  rw [if_neg (by
    cases e : stop.on_serial
    · simp
    · rw [hser e]; simp)]
  split
  · rename_i hw; exact hat hw
  · rfl

/-- **A state the loop head lets through is not a stop point.** -/
theorem clear_head (chunk : Bool) {input : Input} {stop : Stop} {Good Idle Owned Sane : Gb P A → Prop}
    (E : Cases.Env chunk input stop Good Idle Owned Sane) {out : Output} {f0 limit m : UInt64}
    {pending : UInt8} {s0 : Nat} (hls : limit.toNat ≤ stop.ticks.toNat)
    (hser : stop.on_serial = true → out.serial.length = s0) {q : Quick} {g : Gb P A} {passes : Nat}
    (j : J chunk Good Sane input out stop f0 limit m pending q g) (hp : 0 < passes)
    (hh : CaseRun.Head stop limit (decide (stop.pc ≤ 0xFFFF) || decide (stop.opcode ≤ 0xFF)) passes g) :
    Final.refStop stop f0 s0 (real chunk q.lag g, out) = false := by
  obtain ⟨n, w⟩ := j.x.inv.lag
  dsimp only at w
  have rr := AssemblyW.rest_real_w chunk E.law w
  have hrom := AssemblyW.rom_real_w chunk E.law w
  have ht := UInt64.lt_iff_toNat_lt.mp hh.1
  apply clear_of _ out stop f0 s0
  · rw [Stop.real_ticks, UInt64.lt_iff_toNat_lt]; omega
  · rw [rr.cycles]; exact hh.2.1
  · intro hf
    rw [real_frames_w chunk E.law w (j.x.inv.quiet g.cart) (by have := j.lim; omega)]
    exact j.fr hf
  · exact hser
  · intro hlook
    by_cases hf : g.cpu.phase = .fetch
    · obtain ⟨hpk, hat⟩ := hh.2.2 (by rw [hf]; rfl) hlook hp
      rw [Stop.at_stop_pc_agree g _ stop rr (fun hw => Stop.peek_plain_rest g _ rr hrom _ (by
        revert hpk; rw [hw]; cases plain_pc g.cpu.pc <;> intro hpk <;> first | rfl | exact absurd hpk (by decide)))]
      exact hat
    · exact at_stop_nf stop (by rw [rr.cpu]; exact hf)

/-! ## A block pass -/

theorem ar_t8 {t i : Nat} (h : t + 8 * (i + 1) < 2 ^ 62) : t + 8 * i < 2 ^ 62 := by omega
theorem ar_t8' {t i x y : Nat} (h1 : x ≤ t + 8 * i) (h2 : y ≤ x + 8) : y ≤ t + 8 * (i + 1) := by omega

/-- The reference moves the tick count by at most an M-cycle per cycle. -/
theorem iter_ticks (chunk : Bool) {input : Input} {stop : Stop} {Good Idle Owned Sane : Gb P A → Prop}
    (E : Cases.Env chunk input stop Good Idle Owned Sane) (s : Gb P A × Output) :
    ∀ i, s.1.counters.ticks.toNat + 8 * i < 2 ^ 62 →
      (Sim.iter (Final.ref input) i s).1.counters.ticks.toNat ≤ s.1.counters.ticks.toNat + 8 * i := by
  intro i
  induction i with
  | zero => intro _; exact Nat.le_refl _
  | succ i ih =>
    intro h
    have a := ih (ar_t8 h)
    rw [Sim.iter_succ']
    have b := E.step_ticks (Sim.iter (Final.ref input) i s).1 (Sim.iter (Final.ref input) i s).2
      (by omega)
    exact ar_t8' a b

theorem msteps_map {q : Quick} {vbase : Nat} :
    ∀ (k : Nat) {g : Gb P A}, CaseBlock.Map q g → CaseBlock.Map q (CaseBlock.msteps q vbase k g)
  | 0, _, m => m
  | k + 1, _, m => msteps_map k (CaseBlock.map_mstep m)

/-- **`StepAtV` at an M-cycle inside a block**, from the loop invariant there and the block's CPU facts. -/
theorem stepat_of (chunk : Bool) {input : Input} {stop : Stop} {Good Idle Owned Sane : Gb P A → Prop}
    {Caught : P → Prop} (E : Cases.Env chunk input stop Good Idle Owned Sane) (hcs : ∀ g : Gb P A, Sane g → g.counters.ticks.toNat < 2 ^ 59 - 2 ^ 18 → Caught g.ppu) {out : Output} {f0 limit m : UInt64}
    {pending : UInt8} {q : Quick} {g h : Gb P A} {n : Nat}
    (j : J chunk Good Sane input out stop f0 limit m pending q h) (inner : BlockCpu.InnerOk g h.cpu)
    (hcfg : h.config = g.config) (hlt : h.counters.ticks.toNat < limit.toNat)
    (hls : limit.toNat ≤ stop.ticks.toNat) (w : LagW Good q.lag h n) :
    CaseBlockW.StepAtV chunk Idle Caught q g.cart h n := by
  have hp1 : h.cpu.phase ≠ .halted := by
    rcases inner.1 with x | ⟨x, _⟩ <;> rw [x] <;> intro e <;> cases e
  have hp2 : h.cpu.phase ≠ .stopped := by
    rcases inner.1 with x | ⟨x, _⟩ <;> rw [x] <;> intro e <;> cases e
  have hni : h.cpu.phase ≠ .interrupt := by
    rcases inner.1 with x | ⟨x, _⟩ <;> rw [x] <;> intro e <;> cases e
  have At := at_of chunk E j w hlt hls hp1 hp2
  have chk : Ratboy.Gb.Clock.halt_checking h.cpu = false := by
    unfold Ratboy.Gb.Clock.halt_checking
    rcases inner.1 with x | ⟨x1, x2, _⟩
    · rw [x]; rfl
    · have : (h.cpu.opcode == 0x76) = false := by simpa using x2
      rw [this]; simp
  refine ⟨⟨j.pl.lines, j.pl.jheld, j.pl.stop, hp1, hp2, j.was, j.pl.copy, j.stall, j.halt, j.pl.req,
    j.pl.dma, j.before, j.pl.pre, j.pl.noirq, chk, j.pl.pause,
    fun hm x hx => inner.2 (by rw [← hcfg]; exact hm) x hx, ?_, ?_⟩,
    At.far, At.owed, At.pend, At.en, At.rq, At.idle g.cart, hcs _ j.x.sane (by rw [Stop.real_ticks]; exact j.x.inv.room)⟩
  · rw [CaseQCycle.clock_ak _ _ _ (fun e => absurd e hni)]; exact At.ack0
  · refine CaseQCycle.clock_ns _ _ _ (fun hf _ => ?_) hp2
    rcases inner.1 with x | x
    · exact absurd x hf
    · exact x.2.2

theorem ar_far23 {t l s : Nat} (h1 : t < l) (h2 : l ≤ s) (h3 : s ≤ 2 ^ 59 - 2 ^ 18 - 64) :
    t + 2 ^ 23 < 2 ^ 64 := by omega
theorem ar_fit {c s : Nat} (h1 : c < s) (h2 : s < 2 ^ 64) : c + (s - c) < 2 ^ 64 := by omega
theorem ar_59 {t l s : Nat} (h1 : t < l) (h2 : l ≤ s) (h3 : s ≤ 2 ^ 59 - 2 ^ 18 - 64) : t < 2 ^ 59 := by
  omega
theorem ar_cy {x c s : Nat} (h : x < c + (s - c)) (h2 : c < s) : x < s := by omega

theorem ar_iter {t i k x : Nat} (h1 : t < 2 ^ 59) (h2 : i ≤ k) (h3 : k ≤ 600000) (h4 : x ≤ t + 8 * i) :
    x < 2 ^ 62 := by
  have : 8 * i ≤ 8 * 600000 := Nat.mul_le_mul_left 8 (Nat.le_trans h2 h3)
  omega
theorem ar_iter2 {t i k x l st : Nat} (h0 : t < l) (hl : l ≤ st) (hs : st ≤ 2 ^ 59 - 2 ^ 18 - 2 ^ 23)
    (h2 : i ≤ k) (h3 : k ≤ 600000) (h4 : x ≤ t + 8 * i) : x < 2 ^ 59 - 2 ^ 18 := by
  have : 8 * i ≤ 8 * 600000 := Nat.mul_le_mul_left 8 (Nat.le_trans h2 h3)
  omega
theorem ar_iter' {t i k : Nat} (h1 : t < 2 ^ 59) (h2 : i ≤ k) (h3 : k ≤ 600000) : t + 8 * i < 2 ^ 62 := by
  have : 8 * i ≤ 8 * 600000 := Nat.mul_le_mul_left 8 (Nat.le_trans h2 h3)
  omega

/-- **A block pass keeps the invariant**, is as many reference cycles as M-cycles, and passes no
stop point. -/
theorem blk_step (chunk : Bool) {input : Input} {stop : Stop} {Good Idle Owned Sane : Gb P A → Prop}
    {Caught : P → Prop} (E : Cases.Env chunk input stop Good Idle Owned Sane) (io : CaseIo.IoLaws Good Idle Caught)
    (hcs : ∀ g : Gb P A, Sane g → g.counters.ticks.toNat < 2 ^ 59 - 2 ^ 18 → Caught g.ppu)
    (pl : CaseBlockW.PutLaws P) (hi : input.power = true) {out : Output}
    {f0 limit m : UInt64} {pending : UInt8} {s0 : Nat} (hls : limit.toNat ≤ stop.ticks.toNat)
    (hser : stop.on_serial = true → out.serial.length = s0) {q : Quick} {g g' : Gb P A} {passes k : Nat}
    (j : J chunk Good Sane input out stop f0 limit m pending q g)
    (hh : CaseRun.Head stop limit (decide (stop.pc ≤ 0xFFFF) || decide (stop.opcode ≤ 0xFF)) passes g)
    (hf : g.cpu.phase = .fetch)
    (hb : CaseBlock.blk q g m limit (stop.cycles - g.counters.cycles) pending
      (decide (stop.pc ≤ 0xFFFF) || decide (stop.opcode ≤ 0xFF)) = (k, g')) (hk : 0 < k) :
    J chunk Good Sane input out stop f0 limit m pending q g' ∧
      (real chunk q.lag g', out) = Sim.iter (Final.ref input) k (real chunk q.lag g, out) ∧
      (∀ i, 0 < i → i < k → Final.refStop stop f0 s0
        (Sim.iter (Final.ref input) i (real chunk q.lag g, out)) = false) ∧
      g'.counters.cycles.toNat = g.counters.cycles.toNat + k ∧ g'.cpu.phase = .fetch := by
  obtain ⟨n, w⟩ := j.x.inv.lag
  dsimp only at w
  have rr := AssemblyW.rest_real_w chunk E.law w
  have hfin : Block.finalize g.cpu = g.cpu := by
    have := E.fin _ j.x.sane hi (by rw [rr.powered]; exact j.pw) (by rw [rr.cpu]; exact hf)
    rw [rr.cpu] at this; exact this
  rw [← j.mt, ← j.pd] at hb
  have ht0 := UInt64.lt_iff_toNat_lt.mp hh.1
  have hcy0 := UInt64.lt_iff_toNat_lt.mp hh.2.1
  have hst := E.ticks64
  have bt := CaseRunBlk.blk_ticks q g limit _ _ hfin (ar_far23 ht0 hls hst) k g' hb
  have hsub : (stop.cycles - g.counters.cycles).toNat = stop.cycles.toNat - g.counters.cycles.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt hcy0))
  have bcn := CaseRunBlk.blk_cycles_nat q g limit _ _ hfin
    (by rw [hsub]; exact ar_fit hcy0 stop.cycles.toNat_lt) k g' hb
  have inner := BlockCpu.blk_inner q g limit _ _ hfin k g' hb
  have keep := CaseRunBlk.blk_keeps q g limit _ _ hfin k g' hb
  have e' := (CaseBlock.blk_msteps q g limit _ _ hfin k g' hb).1
  have hp' : g'.cpu.phase = .fetch := by rw [← keep.2.1]; rfl
  have lytg : CaseIo.LytOk g.ppu :=
    (at_of chunk E j w ht0 hls (by rw [hf]; intro x; cases x) (by rw [hf]; intro x; cases x)).lyt
  have hmap : CaseBlock.Map q g := ⟨j.x.inv.map.1, j.x.inv.map.2.1, j.x.inv.map.2.2.1, j.x.inv.map.2.2.2⟩
  have nst : ∀ i, i ≤ k → (CaseBlock.msteps q (CaseBlock.vram_base g) i g).cpu.phase ≠ .stopped := by
    intro i hi'
    rcases Nat.lt_or_ge i k with c | c
    · rcases (inner i c).1 with x | ⟨x, _⟩ <;> rw [x] <;> intro e <;> cases e
    · have : i = k := Nat.le_antisymm hi' c
      subst this
      rw [← e', hp']; intro x; cases x
  have side : ∀ i, i ≤ k → RunSide.Side g (CaseBlock.msteps q (CaseBlock.vram_base g) i g) :=
    fun i hi' => RunSide.side_of0 (RunSide.msteps_side0 E.quiet.vram q _ i g) (nst i hi')
      (by rw [hf]; intro x; cases x)
  have hg59 : g.counters.ticks.toNat < 2 ^ 59 := ar_59 ht0 hls hst
  have hT : ∀ i, i ≤ k →
      (Sim.iter (Final.ref input) i (real chunk q.lag g, out)).1.counters.ticks.toNat < 2 ^ 59 - 2 ^ 18 := by
    intro i hi'
    have c : (real chunk q.lag g, out).1.counters.ticks.toNat = g.counters.ticks.toNat := by
      show (real chunk q.lag g).counters.ticks.toNat = _
      rw [Stop.real_ticks]
    have b := iter_ticks chunk E (real chunk q.lag g, out) i (by rw [c]; exact ar_iter' hg59 hi' bt.2.2)
    rw [c] at b
    exact ar_iter2 ht0 hls E.ticks23 hi' bt.2.2 b
  have jat : ∀ i, i ≤ k → LagW Good q.lag (CaseBlock.msteps q (CaseBlock.vram_base g) i g) (n + 4 * i) →
      (real chunk q.lag (CaseBlock.msteps q (CaseBlock.vram_base g) i g), out) =
        Sim.iter (Final.ref input) i (real chunk q.lag g, out) →
      J chunk Good Sane input out stop f0 limit m pending q (CaseBlock.msteps q (CaseBlock.vram_base g) i g) :=
    fun i hi' lg re => j_next chunk E j (side i hi') rfl rfl rfl (fun h => ⟨h, rfl⟩)
      (fun h1 h2 => by rw [h1] at h2; cases h2)
      (by rw [(CaseRunBlk.msteps_kept q _ i g).hdma]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
      (msteps_jh q _ i g) lg (msteps_map i hmap)
      (real_sane chunk E i j.x.sane re (fun i' hi'' => hT i' (Nat.le_of_lt (Nat.lt_of_lt_of_le hi'' hi'))))
  have hat : ∀ i, i < k → LagW Good q.lag (CaseBlock.msteps q (CaseBlock.vram_base g) i g) (n + 4 * i) →
      (real chunk q.lag (CaseBlock.msteps q (CaseBlock.vram_base g) i g), out) =
        Sim.iter (fun s => Ratboy.Gb.cycle m_cycle s.1 input s.2) i (real chunk q.lag g, out) →
      CaseBlockW.StepAtV chunk Idle Caught q g.cart (CaseBlock.msteps q (CaseBlock.vram_base g) i g) (n + 4 * i) :=
    fun i hi' lg re => stepat_of chunk E hcs (jat i (Nat.le_of_lt hi') lg re) (inner i hi')
      (CaseRunBlk.msteps_kept q _ i g).config (bt.1 i hi').2 hls lg
  have mid := CaseRunBlk.blk_mid_real chunk E.law io pl input hi out q g n g.cart w hmap j.pw j.pl.buttons
    hfin lytg limit _ _ k g' hb hat
  have midR : ∀ i, i ≤ k → (real chunk q.lag (CaseBlock.msteps q (CaseBlock.vram_base g) i g), out) =
      Sim.iter (Final.ref input) i (real chunk q.lag g, out) := fun i hi' => (mid i hi').1
  refine ⟨?_, ?_, ?_, bcn.2.2.1, hp'⟩
  · rw [e']; exact jat k (Nat.le_refl _) (mid k (Nat.le_refl _)).2.1 (midR k (Nat.le_refl _))
  · rw [e']; exact midR k (Nat.le_refl _)
  · intro i h0 hik
    have lg := (mid i (Nat.le_of_lt hik)).2.1
    have ji := jat i (Nat.le_of_lt hik) lg (midR i (Nat.le_of_lt hik))
    have rri := AssemblyW.rest_real_w chunk E.law lg
    rw [← midR i (Nat.le_of_lt hik)]
    show should_stop (real chunk q.lag (CaseBlock.msteps q (CaseBlock.vram_base g) i g)) out stop f0 s0 = false
    have hti := (bt.1 i hik).2
    apply clear_of _ out stop f0 s0
    · rw [Stop.real_ticks, UInt64.lt_iff_toNat_lt]; exact Nat.lt_of_lt_of_le hti hls
    · rw [rri.cycles, UInt64.lt_iff_toNat_lt]
      have := bcn.2.1 i hik
      rw [hsub] at this; exact ar_cy this hcy0
    · intro hfr
      rw [real_frames_w chunk E.law lg (ji.x.inv.quiet _) (Nat.lt_of_lt_of_le hti ji.lim)]
      exact ji.fr hfr
    · exact hser
    · intro hlook
      have hb1 := hb
      rw [hlook] at hb1
      have ex := (CaseRunBlk.blk_single_exec q g limit _ hfin k g' hb1).1 i h0 hik
      exact at_stop_nf stop (by rw [rri.cpu, ex]; intro x; cases x)

/-! ## The start of the run: `leave_halt` -/

theorem fr_of {gb : Gb P A} {out : Output} {stop : Stop} {f0 : UInt64} {s0 : Nat}
    (hs : should_stop gb out stop f0 s0 = false) : stop.on_frame = true → gb.counters.frames = f0 := by
  intro h
  have := (CaseHalt.not_stopped hs).2.2.1
  rw [h, Bool.true_and] at this
  simpa using this

theorem ser_of {gb : Gb P A} {out : Output} {stop : Stop} {f0 : UInt64} {s0 : Nat}
    (hs : should_stop gb out stop f0 s0 = false) : stop.on_serial = true → out.serial.length = s0 := by
  intro h
  have := (CaseHalt.not_stopped hs).2.2.2
  rw [h, Bool.true_and] at this
  simpa using this

/-- The cleared console as a `Commute.Wr` change. -/
def clr (gb : Gb P A) : Gb P A :=
  Commute.Wr 0 (LeaveHalt.clearedHdma gb) { gb.dma with halted_before := false } gb.ie gb.joypad gb

theorem cleared_clr (gb : Gb P A) : LeaveHalt.cleared gb = clr gb := LeaveHalt.cleared_wr gb

/-- A window carries over a `Wr` change that keeps IE. -/
theorem win_wr {lim : UInt64} {m : UInt8} {q : Quick} {g : Gb P A} {c : Cart.Cart} (h : UInt32)
    (hd : Ratboy.Gb.Hdma) (d : OamDma) (hw : Stop.Win lim m q g c) :
    Stop.Win lim m q (Commute.Wr h hd d g.ie g.joypad g) c := by
  intro j h1 h2
  have e : base q.lag (Commute.Wr h hd d g.ie g.joypad g) c = Commute.Wr h hd d g.ie g.joypad (base q.lag g c) := rfl
  rw [e, Commute.run_t_Wr]
  exact hw j h1 h2

theorem quiet_wr {q : Quick} {g : Gb P A} {c : Cart.Cart} (h : UInt32) (hd : Ratboy.Gb.Hdma) (d : OamDma)
    (hq : Stop.Quiet q g c) : Stop.Quiet q (Commute.Wr h hd d g.ie g.joypad g) c := by
  intro j h1 h2
  have e : base q.lag (Commute.Wr h hd d g.ie g.joypad g) c = Commute.Wr h hd d g.ie g.joypad (base q.lag g c) := rfl
  rw [e, Commute.run_t_Wr]
  exact hq j h1 h2

theorem quieth_wr {q : Quick} {g : Gb P A} {c : Cart.Cart} (h : UInt32) (hd : Ratboy.Gb.Hdma) (d : OamDma)
    (hq : Stop.QuietH q g c) : Stop.QuietH q (Commute.Wr h hd d g.ie g.joypad g) c := by
  intro j h1 h2
  have e : base q.lag (Commute.Wr h hd d g.ie g.joypad g) c = Commute.Wr h hd d g.ie g.joypad (base q.lag g c) := rfl
  rw [e, Commute.run_t_Wr]
  exact hq j h1 h2

/-- **The real state of the cleared console is the cleared real state.** -/
theorem real_clr (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag} {gb : Gb P A}
    {n : Nat} (w : LagW Good q gb n) (w' : LagW Good q (clr gb) n) :
    real chunk q (clr gb) = clr (real chunk q gb) := by
  have rr := AssemblyW.rest_real_w chunk law w
  have f1 := flushed_lagW chunk law w' gb.cart
  have f0 := flushed_lagW chunk law w gb.cart
  have ec : (cart_sync q (clr gb)).2.cart = (cart_sync q gb).2.cart := by
    rw [cart_sync_eq, cart_sync_eq]; rfl
  have eb : base q (clr gb) gb.cart = Commute.Wr 0 (LeaveHalt.clearedHdma gb) { gb.dma with halted_before := false }
      gb.ie gb.joypad (base q gb gb.cart) := rfl
  have ef : flushed chunk q (clr gb) = Commute.Wr 0 (LeaveHalt.clearedHdma gb)
      { gb.dma with halted_before := false } gb.ie gb.joypad (flushed chunk q gb) := by
    rw [f1, f0, ec, eb, Commute.run_t_Wr]; rfl
  have eh : LeaveHalt.clearedHdma (real chunk q gb) = LeaveHalt.clearedHdma gb := by
    unfold LeaveHalt.clearedHdma; rw [rr.hdma]
  unfold clr
  rw [eh, rr.dma, rr.ie, rr.joypad]
  show tail (flushed chunk q (clr gb)) = _
  rw [ef]; rfl

theorem lagw_clr {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag} {gb : Gb P A} {n : Nat}
    (w : LagW Good q gb n) : LagW Good q (clr gb) n :=
  ⟨law.good_wr _ _ _ _ _ _ w.good, w.sync, w.cart, w.len, w.owed, w.clock, w.tick, w.apu⟩

theorem ar_lim {s e : UInt64} : (if s < e then s else e).toNat ≤ e.toNat ∧ (if s < e then s else e).toNat ≤ s.toNat := by
  split
  · rename_i h; exact ⟨Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp h), Nat.le_refl _⟩
  · rename_i h; exact ⟨Nat.le_refl _, UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp h)⟩

theorem run_phase {gb : Gb P A} (h : running gb = true) : CaseRun.PhaseOk gb := by
  unfold running at h; unfold CaseRun.PhaseOk
  revert h
  cases gb.cpu.phase <;> simp

theorem vr_self (vs : ∀ p : P, PpuPort.set_vram p (PpuPort.vram p) = p) (g : Gb P A) :
    Stop.vr g (PpuPort.vram g.ppu) = g := by
  unfold Stop.vr; rw [vs]

/-- **The loop invariant at the start of the run**, and the reference from there. -/
theorem start_j (chunk : Bool) {input : Input} {stop : Stop} {Good Idle Owned Sane : Gb P A → Prop}
    (E : Cases.Env chunk input stop Good Idle Owned Sane)
    (vs : ∀ p : P, PpuPort.set_vram p (PpuPort.vram p) = p)
    (sc : ∀ g : Gb P A, Sane g → g.cpu.phase ≠ .halted → Sane (LeaveHalt.cleared g))
    (f0 : UInt64) (s0 : Nat) (q : Quick) (gb g0 : Gb P A) (out : Output)
    (hx : Cases.InvX chunk Good Sane (q, gb, out)) (hs : should_stop gb out stop f0 s0 = false)
    (hi : input.power = true) (hpw : gb.powered = true) (hpl : plain gb input = true)
    (hstall : ¬ gb.stall > 0) (hph : gb.cpu.phase ≠ .halted)
    (hg0 : (if runnable gb then some gb else leave_halt gb) = some g0) :
    running g0 = true ∧
      J chunk Good Sane input out stop f0 (if stop.ticks < q.next_event then stop.ticks else q.next_event)
        (m_ticks g0) (g0.ie &&& g0.iflag &&& 0x1F) q g0 ∧
      g0.counters.cycles = gb.counters.cycles ∧
      ∀ K, 0 < K → Sim.iter (Final.ref input) K (real chunk q.lag g0, out) =
        Sim.iter (Final.ref input) K (real chunk q.lag gb, out) := by
  obtain ⟨n, w⟩ := hx.inv.lag
  dsimp only at w
  have p := CaseHalt.plain_facts hpl
  have rr := AssemblyW.rest_real_w chunk E.law w
  have hst0 : gb.stall = 0 := CaseHalt.stall_zero hstall
  have hpbd : plain_but_dma gb input = true := by
    unfold plain at hpl; simp only [Bool.and_eq_true] at hpl; exact hpl.2
  have hold0 := AssembleDma.plain_hold hpbd
  have hrqf := Cases.plain_rq' hpl
  have hlim := (ar_lim (s := stop.ticks) (e := q.next_event)).1
  by_cases hr : runnable gb = true
  · rw [if_pos hr] at hg0
    injection hg0 with e
    subst e
    unfold runnable at hr
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hr
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hr
    have ifg : q.if_valid = true → ∀ c, Stop.Win q.if_until 0x1F q gb c := fun hv c => by
      have := hx.inv.ifc hv c (PpuPort.vram gb.ppu)
      rw [vr_self vs] at this; exact this
    refine ⟨h1, ?_, rfl, fun _ _ => rfl⟩
    exact { x := hx, ifg := ifg, pl := p, rqf := hrqf, hold0 := hold0, was := h3,
            stall := hst0, halt := h2, before := h4, pw := hpw, lim := hlim, fr := fr_of hs, mt := rfl,
            pd := rfl }
  · rw [if_neg hr] at hg0
    have e := LeaveHalt.leave_halt_eq gb g0 hg0
    rw [cleared_clr] at e
    subst e
    have hl : running gb = true ∧ ¬ (gb.hdma.was_halted = true ∧
        (gb.hdma.halt_state = 2 ∨ DmaPpu.hdma_enabled gb.ppu = true)) := by
      unfold Lib.leave_halt at hg0
      split at hg0
      · cases hg0
      rename_i c1
      split at hg0
      · cases hg0
      rename_i c2
      refine ⟨?_, ?_⟩
      · cases x : running gb
        · rw [x] at c1; simp at c1
        · rfl
      · intro ⟨a, b⟩
        apply c2
        rw [a]
        rcases b with b | b
        · rw [b]; rfl
        · rw [b]; simp
    have w' := lagw_clr E.law w
    have hreal := real_clr chunk E.law w w'
    have hsane : Sane (real chunk q.lag (clr gb)) := by
      rw [hreal, ← cleared_clr]
      exact sc _ hx.sane (by rw [rr.cpu]; exact hph)
    have hwas : (LeaveHalt.clearedHdma gb).was_halted = false := by
      unfold LeaveHalt.clearedHdma; split
      · rfl
      · rename_i x; simpa using x
    have hhd : (LeaveHalt.clearedHdma gb).copying = gb.hdma.copying ∧
        (LeaveHalt.clearedHdma gb).request = gb.hdma.request ∧
        (LeaveHalt.clearedHdma gb).prefetched = gb.hdma.prefetched ∧
        (LeaveHalt.clearedHdma gb).no_irq = gb.hdma.no_irq := by
      unfold LeaveHalt.clearedHdma; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
    have vclr : ∀ b, Stop.vr (clr gb) b = Commute.Wr 0 (LeaveHalt.clearedHdma gb)
        { gb.dma with halted_before := false } (Stop.vr gb b).ie (Stop.vr gb b).joypad (Stop.vr gb b) :=
      fun b => rfl
    have ifc' : q.if_valid = true → ∀ c b, Stop.Win q.if_until 0x1F q (Stop.vr (clr gb) b) c :=
      fun hv c b => by rw [vclr]; exact win_wr _ _ _ (hx.inv.ifc hv c b)
    have hJ : J chunk Good Sane input out stop f0 (if stop.ticks < q.next_event then stop.ticks else q.next_event)
        (m_ticks (clr gb)) ((clr gb).ie &&& (clr gb).iflag &&& 0x1F) q (clr gb) :=
      { x := { inv := { lag := ⟨n, w'⟩, quiet := fun c => quiet_wr _ _ _ (hx.inv.quiet c),
                        map := hx.inv.map, room := hx.inv.room, hold := fun c => quieth_wr _ _ _ (hx.inv.hold c),
                        vq := fun c b => by rw [vclr]; exact win_wr _ _ _ (hx.inv.vq c b),
                        ifc := ifc' },
               sane := hsane, serial := hx.serial, owed := hx.owed },
        ifg := fun hv c => by
          have := ifc' hv c (PpuPort.vram (clr gb).ppu)
          rw [vr_self vs] at this; exact this,
        pl := ⟨p.dma, hhd.1.trans p.copy, hhd.2.1.trans p.req,
               hhd.2.2.1.trans p.pre, hhd.2.2.2.trans p.noirq, p.en, p.stop, p.pause,
               p.buttons, p.lines, p.jheld⟩,
        rqf := hrqf, hold0 := hold0, was := hwas, stall := hst0, halt := rfl, before := rfl, pw := hpw,
        lim := hlim, fr := (fr_of hs : stop.on_frame = true → gb.counters.frames = f0), mt := rfl, pd := rfl }
    refine ⟨hl.1, hJ, rfl, ?_⟩
    -- the first reference cycle does `leave_halt`'s clearing itself
    have hen : DmaPpu.hdma_enabled (real chunk q.lag gb).ppu = false := by
      show DmaPpu.hdma_enabled (DmaPpu.set_halted (flushed chunk q.lag gb).ppu _) = false
      rw [E.hdma.en_halted]; exact Cases.hen_flushed chunk E.law E.hdma w p.en
    have hrq := Cases.hrq_real chunk E.law E.hdma w p.en (E.hdma.rq_flag _ hrqf)
    have hns : gb.cpu.phase ≠ .stopped := AssembleDma.run_ns hl.1
    have first : Final.ref input (real chunk q.lag (clr gb), out) = Final.ref input (real chunk q.lag gb, out) := by
      show Ratboy.Gb.cycle m_cycle (real chunk q.lag (clr gb)) input out =
        Ratboy.Gb.cycle m_cycle (real chunk q.lag gb) input out
      have rr' := AssemblyW.rest_real_w chunk E.law w'
      rw [whole_m_cycle _ input out (by rw [rr'.powered]; exact hpw) hi (by rw [rr'.joypad]; exact p.buttons),
        whole_m_cycle _ input out (by rw [rr.powered]; exact hpw) hi (by rw [rr.joypad]; exact p.buttons),
        hreal, ← cleared_clr]
      exact (LeaveHalt.m_cycle_leave _ out
        ⟨by rw [rr.joypad]; exact p.lines, by rw [rr.cpu, rr.joypad]; exact p.jheld,
          by rw [rr.stop_mode]; exact p.stop, hrq⟩
        (by rw [rr.cpu]; exact hph) (by rw [rr.cpu]; exact hns) (by rw [rr.hdma]; exact p.copy)
        (by rw [rr.stall]; exact hst0) (by rw [rr.hdma]; exact p.req) hen (by rw [rr.dma]; exact p.dma)
        (by
          rw [rr.hdma]
          intro hw h2
          exact hl.2 ⟨hw, Or.inl h2⟩)).symm
    intro K hK
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    show Sim.iter (Final.ref input) K' (Final.ref input (real chunk q.lag (clr gb), out)) =
      Sim.iter (Final.ref input) K' (Final.ref input (real chunk q.lag gb, out))
    rw [first]

/-! ## The run step -/

/-- **`StepKind.run`.** -/
theorem step_run (chunk : Bool) {input : Input} {stop : Stop} {Good Idle Owned Sane : Gb P A → Prop}
    {Caught : P → Prop} (E : Cases.Env chunk input stop Good Idle Owned Sane) (io : CaseIo.IoLaws Good Idle Caught)
    (hcs : ∀ g : Gb P A, Sane g → g.counters.ticks.toNat < 2 ^ 59 - 2 ^ 18 → Caught g.ppu)
    (pl : CaseBlockW.PutLaws P) (vs : ∀ p : P, PpuPort.set_vram p (PpuPort.vram p) = p)
    (sc : ∀ g : Gb P A, Sane g → g.cpu.phase ≠ .halted → Sane (LeaveHalt.cleared g))
    (f0 : UInt64) (s0 : Nat) (l : Final.L P A) (g0 : Gb P A) (q' : Quick) (g' : Gb P A)
    (hx : Cases.InvX chunk Good Sane l) (hs : should_stop l.2.1 l.2.2 stop f0 s0 = false)
    (hi : input.power = true) (hpw : l.2.1.powered = true) (hpl : plain l.2.1 input = true)
    (hstall : ¬ l.2.1.stall > 0) (hph : l.2.1.cpu.phase ≠ .halted)
    (hg0 : (if runnable l.2.1 then some l.2.1 else leave_halt l.2.1) = some g0)
    (hqr : quick_run CaseBlock.blk l.1 g0 stop = (q', g'))
    (hne : g'.counters.cycles ≠ l.2.1.counters.cycles) :
    Sound.CaseOk chunk input stop f0 s0 (Cases.InvX chunk Good Sane) l (q', g', l.2.2) := by
  obtain ⟨q, gb, out⟩ := l
  dsimp only at hx hs hpw hpl hstall hph hg0 hqr hne ⊢
  obtain ⟨hrun, J0, hcy0, hit⟩ := start_j chunk E vs sc f0 s0 q gb g0 out hx hs hi hpw hpl hstall hph hg0
  have hls := (ar_lim (s := stop.ticks) (e := q.next_event)).2
  have hser := ser_of hs
  unfold quick_run at hqr
  dsimp only at hqr
  have H : CaseRun.LoopHyps CaseBlock.blk stop (if stop.ticks < q.next_event then stop.ticks else q.next_event)
      (decide (stop.pc ≤ 0xFFFF) || decide (stop.opcode ≤ 0xFF)) (m_ticks g0) (g0.ie &&& g0.iflag &&& 0x1F)
      (J chunk Good Sane input out stop f0 (if stop.ticks < q.next_event then stop.ticks else q.next_event)
        (m_ticks g0) (g0.ie &&& g0.iflag &&& 0x1F))
      (fun q g => (real chunk q.lag g, out)) (Final.ref input)
      (fun s => Final.refStop stop f0 s0 s = false) :=
    { blk_step := fun _ _ _ _ _ hj hh hf hb hk => blk_step chunk E io hcs pl hi hls hser hj hh hf hb hk
      cyc_step := fun _ _ _ _ _ hj hh hpo hq => cyc_step chunk E io hcs hi hls hj hh.1 hh.2.1 hpo hq
      ref_step := fun _ _ _ _ _ hj _ hpo hq => ref_step chunk E hj hpo hq
      clear := fun _ _ _ hj hp hh => clear_head chunk E hls hser hj hp hh }
  have L := CaseRun.loop_sim CaseBlock.blk stop _ _ _ _ _ _ _ _ H
    (cycles_to g0 (if stop.ticks < q.next_event then stop.ticks else q.next_event) stop) 0 q g0 J0
    (run_phase hrun)
  rw [hqr] at L
  obtain ⟨jE, K, hcyK, hR, _, hcl⟩ := L
  have hK : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h0 | h0
    · exfalso
      apply hne
      apply UInt64.toNat_inj.mp
      rw [hcyK, h0, Nat.add_zero, hcy0]
    · exact h0
  refine ⟨K, hK, ?_, ?_, jE.x⟩
  · show (real chunk q'.lag g', out) = Sim.iter (Final.ref input) K (real chunk q.lag gb, out)
    rw [← hit K hK]; exact hR
  · intro j h0 hjk
    have := hcl j h0 hjk
    rw [hit j h0] at this
    exact this

theorem g0_ticks {gb g0 : Gb P A} (hg0 : (if runnable gb then some gb else leave_halt gb) = some g0) :
    g0.counters.ticks = gb.counters.ticks := by
  split at hg0
  · injection hg0 with e; rw [← e]
  · rw [LeaveHalt.leave_halt_eq gb g0 hg0, cleared_clr]; rfl

/-- **A `quick_run` that ran no M-cycle** (`Sound.Fall.run`): the invariant holds where it left
off, with the same reference future as the state it started from. -/
theorem fall_run (chunk : Bool) {input : Input} {stop : Stop} {Good Idle Owned Sane : Gb P A → Prop}
    {Caught : P → Prop} (E : Cases.Env chunk input stop Good Idle Owned Sane) (io : CaseIo.IoLaws Good Idle Caught)
    (hcs : ∀ g : Gb P A, Sane g → g.counters.ticks.toNat < 2 ^ 59 - 2 ^ 18 → Caught g.ppu)
    (pl : CaseBlockW.PutLaws P) (vs : ∀ p : P, PpuPort.set_vram p (PpuPort.vram p) = p)
    (sc : ∀ g : Gb P A, Sane g → g.cpu.phase ≠ .halted → Sane (LeaveHalt.cleared g))
    (f0 : UInt64) (s0 : Nat) (l : Final.L P A) (g0 : Gb P A) (q' : Quick) (g' : Gb P A)
    (hx : Cases.InvX chunk Good Sane l) (hs : should_stop l.2.1 l.2.2 stop f0 s0 = false)
    (hi : input.power = true) (hpw : l.2.1.powered = true) (hpl : plain l.2.1 input = true)
    (hstall : ¬ l.2.1.stall > 0) (hph : l.2.1.cpu.phase ≠ .halted)
    (hg0 : (if runnable l.2.1 then some l.2.1 else leave_halt l.2.1) = some g0)
    (hqr : quick_run CaseBlock.blk l.1 g0 stop = (q', g'))
    (hne : g'.counters.cycles = l.2.1.counters.cycles) :
    Cases.InvX chunk Good Sane (q', g', l.2.2) ∧
      (∀ K, 0 < K → Sim.iter (Final.ref input) K (real chunk q'.lag g', l.2.2) =
        Sim.iter (Final.ref input) K (real chunk l.1.lag l.2.1, l.2.2)) ∧
      g'.counters.ticks.toNat < stop.ticks.toNat := by
  obtain ⟨q, gb, out⟩ := l
  dsimp only at hx hs hpw hpl hstall hph hg0 hqr hne ⊢
  obtain ⟨hrun, J0, hcy0, hit⟩ := start_j chunk E vs sc f0 s0 q gb g0 out hx hs hi hpw hpl hstall hph hg0
  have hls := (ar_lim (s := stop.ticks) (e := q.next_event)).2
  have hser := ser_of hs
  unfold quick_run at hqr
  dsimp only at hqr
  have H : CaseRun.LoopHyps CaseBlock.blk stop (if stop.ticks < q.next_event then stop.ticks else q.next_event)
      (decide (stop.pc ≤ 0xFFFF) || decide (stop.opcode ≤ 0xFF)) (m_ticks g0) (g0.ie &&& g0.iflag &&& 0x1F)
      (J chunk Good Sane input out stop f0 (if stop.ticks < q.next_event then stop.ticks else q.next_event)
        (m_ticks g0) (g0.ie &&& g0.iflag &&& 0x1F))
      (fun q g => (real chunk q.lag g, out)) (Final.ref input)
      (fun s => Final.refStop stop f0 s0 s = false) :=
    { blk_step := fun _ _ _ _ _ hj hh hf hb hk => blk_step chunk E io hcs pl hi hls hser hj hh hf hb hk
      cyc_step := fun _ _ _ _ _ hj hh hpo hq => cyc_step chunk E io hcs hi hls hj hh.1 hh.2.1 hpo hq
      ref_step := fun _ _ _ _ _ hj _ hpo hq => ref_step chunk E hj hpo hq
      clear := fun _ _ _ hj hp hh => clear_head chunk E hls hser hj hp hh }
  have L := CaseRun.loop_sim CaseBlock.blk stop _ _ _ _ _ _ _ _ H
    (cycles_to g0 (if stop.ticks < q.next_event then stop.ticks else q.next_event) stop) 0 q g0 J0
    (run_phase hrun)
  rw [hqr] at L
  obtain ⟨jE, K, hcyK, hR, _, _⟩ := L
  have hK : K = 0 := by
    have e := congrArg UInt64.toNat hne
    rw [hcyK, hcy0] at e
    omega
  subst hK
  have hR' : (real chunk q'.lag g', out) = (real chunk q.lag g0, out) := hR
  refine ⟨jE.x, fun K hK => by rw [hR']; exact hit K hK, ?_⟩
  have et : g'.counters.ticks = gb.counters.ticks := by
    have e := congrArg (fun s => s.1.counters.ticks) hR'
    dsimp only at e
    rw [Stop.real_ticks, Stop.real_ticks] at e
    rw [e, g0_ticks hg0]
  rw [et]; exact (CaseHalt.not_stopped hs).1

/-- A step's `CaseOk` from a state with the same reference future. -/
theorem caseOk_shift {chunk : Bool} {input : Input} {stop : Stop} {f0 : UInt64} {s0 : Nat}
    {I : Final.L P A → Prop} {l : Final.L P A} {q1 : Quick} {g1 : Gb P A} {r : Final.L P A}
    (h : Sound.CaseOk chunk input stop f0 s0 I (q1, g1, l.2.2) r)
    (hit : ∀ K, 0 < K → Sim.iter (Final.ref input) K (real chunk q1.lag g1, l.2.2) =
      Sim.iter (Final.ref input) K (real chunk l.1.lag l.2.1, l.2.2)) :
    Sound.CaseOk chunk input stop f0 s0 I l r := by
  obtain ⟨k, hk, hr, hb, hI⟩ := h
  refine ⟨k, hk, ?_, ?_, hI⟩
  · rw [hr]; exact hit k hk
  · intro j h0 hj
    rw [← hit j h0]
    exact hb j h0 hj

/-! ## All the cases -/

/-- **`Assemble.CasesL` for `Cases.InvX`**: every kind of step, and the loop head. -/
theorem casesL (chunk : Bool) {input : Input} {stop : Stop} {Good Idle Owned Sane : Gb P A → Prop}
    {Caught : P → Prop} (E : Cases.Env chunk input stop Good Idle Owned Sane) {Pre : Gb P A → Prop}
    (BL : BehindCase.BodyLaws Good Pre)
    (pre_ok : ∀ (g : Gb P A) (a : A) (ph : UInt8), Sane g → g.counters.ticks.toNat < 2 ^ 59 - 2 ^ 18 →
      Pre (Assembly.tail { g with apu := a, tick_phase := ph }))
    (io : CaseIo.IoLaws Good Idle Caught) (hcs : ∀ g : Gb P A, Sane g → g.counters.ticks.toNat < 2 ^ 59 - 2 ^ 18 → Caught g.ppu) (pl : CaseBlockW.PutLaws P) (sl : CaseStallDma.StallLaws Good Idle)
    (dl : CaseStallDma.DmaLaws Good Owned) (vs : ∀ p : P, PpuPort.set_vram p (PpuPort.vram p) = p)
    (sc : ∀ g : Gb P A, Sane g → g.cpu.phase ≠ .halted → Sane (LeaveHalt.cleared g))
    (peek : ∀ (p : P) (b : Bool) (a : UInt16), PpuPort.peek (DmaPpu.set_halted p b) a = PpuPort.peek p a)
    (f0 : UInt64) (s0 : Nat) :
    Assemble.CasesL chunk CaseBlock.blk input stop f0 s0 (Cases.InvX chunk Good Sane) where
  obs_inv l hl := Assemble.obs_inv_x chunk stop E BL l hl
  obs_real l hl := Sound.obs_keeps_real chunk stop hl.inv
  obs_lt l hl := (CaseObs.obs_lt chunk stop E.law E.quiet E.obs l hl.inv hl.serial).1
  stop_eq l hl := Sound.stop_eq_obs chunk E.law stop f0 s0 l (Assemble.obs_inv_x chunk stop E BL l hl).inv peek
  step l r hl hlt hs hk := by
    cases hk with
    | dma g h1 h2 h3 h4 h5 => exact AssembleDma.step_dma chunk E dl f0 s0 l g hl hs hlt h1 h2 h3 h4 h5
    | stall g h1 h2 h3 h4 h5 => exact AssembleStall.step_stall chunk E sl f0 s0 l g hl hs h1 h2 h3 h4 h5
    | skip g h1 h2 h3 h4 h5 h6 => exact Cases.step_skip chunk E f0 s0 l g hl hs h1 h2 h3 h4 h5 h6
    | halted g h1 h2 h3 h4 h5 _ h7 =>
      exact Assemble.step_halted chunk E f0 s0 l g hl hs hlt h1 h2 h3 h4 h5 h7
    | run g0 q' g' h1 h2 h3 h4 h5 h6 h7 h8 =>
      exact step_run chunk E io hcs pl vs sc f0 s0 l g0 q' g' hl hs h1 h2 h3 h4 h5 h6 h7 h8
    | behind q1 g1 hf h1 h2 h3 _ =>
      cases hf with
      | same =>
        obtain ⟨q, gb, out⟩ := l
        exact BehindCase.case_behind chunk E BL pre_ok f0 s0 q gb out hl (CaseHalt.not_stopped hs).1 h1 h2 h3
      | run g0 _ _ a1 a2 a3 a4 a5 a6 a7 a8 =>
        obtain ⟨hx', hit, hst'⟩ := fall_run chunk E io hcs pl vs sc f0 s0 l g0 q1 g1 hl hs a1 a2 a3 a4 a5 a6 a7 a8
        exact caseOk_shift (BehindCase.case_behind chunk E BL pre_ok f0 s0 q1 g1 l.2.2 hx' hst' h1 h2 h3) hit
    | whole q1 g1 hf =>
      cases hf with
      | same => exact Assemble.step_whole chunk E f0 s0 l hl (CaseHalt.not_stopped hs).1
      | run g0 _ _ a1 a2 a3 a4 a5 a6 a7 a8 =>
        obtain ⟨hx', hit, hst'⟩ := fall_run chunk E io hcs pl vs sc f0 s0 l g0 q1 g1 hl hs a1 a2 a3 a4 a5 a6 a7 a8
        exact caseOk_shift (Assemble.step_whole chunk E f0 s0 (q1, g1, l.2.2) hx' hst') hit

end Ratboy.Quick.AssembleRun
