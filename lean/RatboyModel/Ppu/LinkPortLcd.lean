/-
The port methods of `crates/ppu/src/lib.rt` that run the LCD (`dot`, `sync_ahead`, `read`, `peek`,
`write`, the HDMA and blocking queries, `oam_bug`, `set_oam_dma`, `set_double_speed`,
`set_render`): the model (`Ppu/Ppu.lean`) computes the functions of `Spec/PpuPortLcd.lean`. As in
`LinkLcdOps.lean`, the runs of the LCD a method makes are hypotheses (`UpL`, `CatchL`), and so is
`ly ≤ 153`. `trigger_link_lcd` is `LinkOamBug.trigger_link` with its two LCD hypotheses proved.
SPDX-License-Identifier: GPL-2.0-only.
-/
import RatboyModel.Ppu.LinkLcdWrite
import RatboyModel.Ppu.Link
import RatboyModel.Ppu.LinkOamBug
import RatboyModel.Ppu.LinkFifoBDot
import RatboyModel.Spec.PpuPortLcd
import RatboyModel.Ppu.RunBounds

namespace Ratboy.Ppu.LinkPortLcd

open Ratboy.Ppu Ratboy.Ppu.PortLink Ratboy.Ppu.Lcd
open RatboyModel.Spec
open RatboyModel.Prelude
open Ratboy.Ppu.LinkLcd (nblt nble nbeq)
open Ratboy.Ppu.LinkCore (w64_add)
open Ratboy.Ppu.LinkLcdOps
open Ratboy.Ppu.LinkLcdRegs
open Ratboy.Ppu.LinkLcdWrite

attribute [local irreducible] Lcd.update Lcd.cpu_read Lcd.cpu_write Lcd.is_hdma_period
  Lcd.enable_hdma Lcd.oam_readable Lcd.oam_writable Lcd.speed_change Ppu.refresh_ev_next
  Ppu.flush Render.update Fifo.run Fifo.follow Fifo.Queue.cpu_write
  PpuLcd.cpu_read PpuLcd.is_hdma_period PpuLcd.enable_hdma PpuLcd.oam_readable
  PpuLcd.oam_writable PpuLcd.speed_change PpuLcd.cpu_write PpuLcd.catch_up
  PpuPort.refresh_ev_next

/-- `UpL`, from the bounds of `update_link_bnd`. -/
theorem upL_bnd (p : Core) (cc : UInt64) (h : Ratboy.Ppu.RunBounds.Bnd p) (ly : p.ly.toNat ≤ 154)
    (c1 : p.now.toNat ≤ cc.toNat) (c2 : cc.toNat - p.now.toNat < 4611686018427387904)
    (c3 : -4611686018427387904 ≤ p.cycles.toInt) (c4 : p.cycles.toInt < 4611686018427387904)
    (m2 : (Ratboy.Ppu.Render.next_m2_time p).toNat < (p.now + Ratboy.Ppu.Render.shl_ds p
        (if p.ds then (cc - p.now).toInt64 >>> 1 else (cc - p.now).toInt64).toUInt64).toNat
        + 9223372036854775808) : UpL p cc :=
  Ratboy.Ppu.RunBounds.update_link_bnd p cc h ly c1 c2 c3 c4 m2

theorem read_link (p : Ratboy.Ppu.Ppu) (addr : UInt16) (hl : p.ly.toNat ≤ 153)
    (u : ReadL p.toCore addr) :
    (absCore (Ratboy.Ppu.Ppu.read p addr).1.toCore, (Ratboy.Ppu.Ppu.read p addr).2.toNat) =
      PpuPortLcd.read (absCore p.toCore) addr.toNat := by
  have h := cpu_read_link p.toCore addr hl u
  unfold PpuPortLcd.read PpuPortLcd.read_done
  try dsimp only
  rw [← h]
  show (absCore (Ratboy.Ppu.Ppu.refresh_ev_next (Lcd.cpu_read p.toCore addr).1), _) = _
  rw [refresh_ev_next_link]
  rfl

/-- `peek` is the value of a `read`, the state dropped. -/
theorem peek_link (p : Ratboy.Ppu.Ppu) (addr : UInt16) (hl : p.ly.toNat ≤ 153)
    (u : ReadL p.toCore addr) :
    (Ratboy.Ppu.Ppu.peek p addr).toNat =
      (PpuPortLcd.read (absCore p.toCore) addr.toNat).2 := by
  rw [← read_link p addr hl u]
  rfl

theorem hdma_period_link (p : Ratboy.Ppu.Ppu) (hl : p.ly.toNat ≤ 153) (u : CatchL p.toCore p.cc)
    (u' : (Lcd.update p.toCore p.cc).next_m0_time ≤ p.cc →
      CatchL (Lcd.update p.toCore p.cc) p.cc) :
    (absCore (Ratboy.Ppu.Ppu.hdma_period p).1.toCore, (Ratboy.Ppu.Ppu.hdma_period p).2) =
      PpuPortLcd.hdma_period (absCore p.toCore) := by
  have h := is_hdma_period_link p.toCore p.cc hl u u'
  have ec : (absCore p.toCore).cc = p.cc.toNat := rfl
  unfold PpuPortLcd.hdma_period PpuPortLcd.refreshed
  try dsimp only
  rw [ec, ← h]
  show (absCore (Ratboy.Ppu.Ppu.refresh_ev_next (Lcd.is_hdma_period p.toCore p.cc).1), _) = _
  rw [refresh_ev_next_link]
  rfl

theorem enable_hdma_link (p : Ratboy.Ppu.Ppu) (hl : p.ly.toNat ≤ 153)
    (u : CatchL p.toCore p.toCore.cc)
    (u' : (Lcd.update p.toCore p.toCore.cc).next_m0_time ≤ p.toCore.cc →
      CatchL (Lcd.update p.toCore p.toCore.cc) p.toCore.cc) :
    absCore (Ratboy.Ppu.Ppu.enable_hdma p).toCore =
      PpuPortLcd.enable_hdma_port (absCore p.toCore) := by
  unfold PpuPortLcd.enable_hdma_port
  try dsimp only
  rw [← LinkLcdOps.enable_hdma_link p.toCore hl u u']
  exact refresh_ev_next_link _

theorem oam_read_blocked_link (p : Ratboy.Ppu.Ppu) (hl : p.ly.toNat ≤ 153)
    (u : M0L p.toCore p.cc) :
    (absCore (Ratboy.Ppu.Ppu.oam_read_blocked p).1.toCore,
        (Ratboy.Ppu.Ppu.oam_read_blocked p).2) =
      PpuPortLcd.oam_read_blocked (absCore p.toCore) := by
  have h := oam_readable_link p.toCore p.cc hl u.1 u.2
  have ec : (absCore p.toCore).cc = p.cc.toNat := rfl
  unfold PpuPortLcd.oam_read_blocked PpuPortLcd.blocked
  try dsimp only
  rw [ec, ← h]
  show (absCore (Ratboy.Ppu.Ppu.refresh_ev_next (Lcd.oam_readable p.toCore p.cc).1), _) = _
  rw [refresh_ev_next_link]
  rfl

theorem oam_write_blocked_link (p : Ratboy.Ppu.Ppu) (hl : p.ly.toNat ≤ 153)
    (u : M0L p.toCore p.cc) :
    (absCore (Ratboy.Ppu.Ppu.oam_write_blocked p).1.toCore,
        (Ratboy.Ppu.Ppu.oam_write_blocked p).2) =
      PpuPortLcd.oam_write_blocked (absCore p.toCore) := by
  have h := oam_writable_link p.toCore p.cc hl u.1 u.2
  have ec : (absCore p.toCore).cc = p.cc.toNat := rfl
  unfold PpuPortLcd.oam_write_blocked PpuPortLcd.blocked
  try dsimp only
  rw [ec, ← h]
  show (absCore (Ratboy.Ppu.Ppu.refresh_ev_next (Lcd.oam_writable p.toCore p.cc).1), _) = _
  rw [refresh_ev_next_link]
  rfl

theorem sync_ahead_link (p : Ratboy.Ppu.Ppu) (ahead : UInt8) (v : Video)
    (u : CatchL p.toCore (p.cc + ahead.toUInt64)) :
    absCore (Ratboy.Ppu.Ppu.sync_ahead p ahead v).1.toCore =
      PpuPort.flush (PpuPortLcd.synced (absCore p.toCore) ahead.toNat) ∧
    absVideo (Ratboy.Ppu.Ppu.sync_ahead p ahead v).2 =
      PpuPort.flush_result (PpuPortLcd.synced (absCore p.toCore) ahead.toNat) (absVideo v) := by
  have s : absCore (Ratboy.Ppu.Ppu.refresh_ev_next
        (Lcd.update p.toCore (p.cc + ahead.toUInt64))) =
      PpuPortLcd.synced (absCore p.toCore) ahead.toNat := by
    have e : (p.cc + ahead.toUInt64).toNat =
        PpuLycnt.w64 ((absCore p.toCore).cc + ahead.toNat) := w64_add _ _
    unfold PpuPortLcd.synced
    try dsimp only
    rw [refresh_ev_next_link, u, e]
  rw [← s]
  exact flush_link _ v

theorem write_link (p : Ratboy.Ppu.Ppu) (addr : UInt16) (v : UInt8) (hl : p.ly.toNat ≤ 153)
    (hcc : p.cc.toNat + 6 < 18446744073709551616) (u : WriteL p.toCore addr v) :
    absCore (Ratboy.Ppu.Ppu.write p addr v).toCore =
      PpuPortLcd.write (absCore p.toCore) addr.toNat v.toNat ∧
    absFifo (Ratboy.Ppu.Ppu.write p addr v).fifo =
      PpuPortLcd.write_fifo (PpuPortLcd.write (absCore p.toCore) addr.toNat v.toNat) p.render
        (absFifo p.fifo) addr.toNat v.toNat ∧
    (Ratboy.Ppu.Ppu.write p addr v).render = p.render := by
  have k : absCore (Ratboy.Ppu.Ppu.refresh_ev_next (Lcd.cpu_write p.toCore addr v)) =
      PpuPortLcd.write (absCore p.toCore) addr.toNat v.toNat := by
    unfold PpuPortLcd.write PpuLcd.write_port
    try dsimp only
    rw [refresh_ev_next_link, cpu_write_link p.toCore addr v hl hcc u]
  let q : Ratboy.Ppu.Ppu :=
    { p with toCore := Ratboy.Ppu.Ppu.refresh_ev_next (Lcd.cpu_write p.toCore addr v) }
  have m : Ratboy.Ppu.Ppu.write p addr v =
      if (decide (addr ≥ 0xFF40) && decide (addr ≤ 0xFF4B)) = true then
        { q with fifo := Fifo.Queue.cpu_write q q.fifo addr v }
      else q := rfl
  have c := u16_range addr 0xFF40 0xFF4B 65344 65355 rfl rfl
  rw [← k]
  rw [m]
  unfold PpuPortLcd.write_fifo
  try dsimp only
  rw [← c]
  cases (decide (addr ≥ 0xFF40) && decide (addr ≤ 0xFF4B))
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, Ratboy.Ppu.LinkFifoA.cpu_write_link q q.fifo addr v, rfl⟩

/-! ## OAM bug -/

theorem oam_writable_ly (p : Core) (cc : UInt64) (h : p.ly.toNat ≤ 153) :
    (Lcd.oam_writable p cc).1.ly.toNat ≤ 153 := by
  have hq := catch_ly p cc h
  with_unfolding_all
    unfold Lcd.oam_writable
  split
  · exact h
  dsimp only
  generalize Lcd.update p cc = q at hq ⊢
  repeat' split
  all_goals first
    | exact hq
    | exact m0_ly q cc hq

/-- `LinkOamBug.trigger_link` with the two LCD questions it asks linked: the runs those make are
the hypotheses. -/
theorem trigger_link_lcd (p : Core) (addr : UInt16) (kind : UInt8) (q : Core)
    (hq : q = { p with accessed_oam_row := Ratboy.Ppu.OamBug.accessed_row p })
    (hl : p.ly.toNat ≤ 153) (w : M0L q q.cc)
    (r : M0L (Lcd.oam_writable q q.cc).1 q.cc) :
    absCore (Ratboy.Ppu.OamBug.trigger p addr kind) =
      PpuOamBug.trigger (absCore p) addr.toNat kind.toNat := by
  have ql : q.ly.toNat ≤ 153 := by rw [hq]; exact hl
  exact Ratboy.Ppu.LinkOamBug.trigger_link p addr kind q hq
    (oam_writable_link q q.cc ql w.1 w.2)
    (oam_readable_link _ q.cc (oam_writable_ly q q.cc ql) r.1 r.2)

theorem oam_bug_link (p : Ratboy.Ppu.Ppu) (addr : UInt16) (kind : UInt8) (q : Core)
    (hq : q = { p.toCore with accessed_oam_row := Ratboy.Ppu.OamBug.accessed_row p.toCore })
    (hl : p.ly.toNat ≤ 153) (w : M0L q q.cc)
    (r : M0L (Lcd.oam_writable q q.cc).1 q.cc) :
    absCore (Ratboy.Ppu.Ppu.oam_bug p addr kind).toCore =
      PpuPortLcd.oam_bug (absCore p.toCore) addr.toNat kind.toNat := by
  unfold PpuPortLcd.oam_bug
  try dsimp only
  rw [← trigger_link_lcd p.toCore addr kind q hq hl w r]
  exact refresh_ev_next_link _

/-! ## DMA, speed, rendering -/

theorem same_bool_eq (a b : Bool) : PpuPortLcd.same_bool a b = (a == b) := by
  cases a <;> cases b <;> rfl

theorem set_oam_dma_link (p : Ratboy.Ppu.Ppu) (active : Bool)
    (u : active ≠ p.oam_dma → CatchL p.toCore p.cc) :
    absCore (Ratboy.Ppu.Ppu.set_oam_dma p active).toCore =
      PpuPortLcd.set_oam_dma (absCore p.toCore) active ∧
    absFifo (Ratboy.Ppu.Ppu.set_oam_dma p active).fifo =
      PpuPortLcd.oam_dma_fifo (absCore p.toCore) (absFifo p.fifo) active ∧
    (Ratboy.Ppu.Ppu.set_oam_dma p active).render = p.render := by
  refine ⟨?_, by cases active <;> rfl, rfl⟩
  have g : (absCore p.toCore).oam_dma = p.oam_dma := rfl
  have ec : (absCore p.toCore).cc = p.cc.toNat := rfl
  unfold PpuPortLcd.set_oam_dma
  try dsimp only
  rw [g, same_bool_eq]
  cases e : active == p.oam_dma
  case true =>
    have m : (Ratboy.Ppu.Ppu.set_oam_dma p active).toCore = p.toCore := by
      show (if (active == p.oam_dma) = true then p.toCore else _) = _
      rw [if_pos e]
    rw [m]
  have ne : active ≠ p.oam_dma := fun k => by rw [k] at e; revert e; cases p.oam_dma <;> decide
  have uu := u ne
  have m : (Ratboy.Ppu.Ppu.set_oam_dma p active).toCore =
      (let c := Sprites.oam_change_source (Lcd.update p.toCore p.cc) active p.cc
       Ratboy.Ppu.Ppu.refresh_ev_next (if (c.lcdc &&& 0x80 != 0) = true then
        Lcd.set_ev c EV_SPRITEMAP (Sprites.schedule c p.cc) else c)) := by
    show (if (active == p.oam_dma) = true then p.toCore else _) = _
    rw [if_neg (Bool.eq_false_iff.mp e)]
  rw [m, ec, ← uu]
  dsimp only
  rw [refresh_ev_next_link]
  unfold PpuPortLcd.oam_dma_scan
  try dsimp only
  have cc' : (absCore (Lcd.update p.toCore p.cc)).cc = p.cc.toNat := by
    have : (Lcd.update p.toCore p.cc).cc = p.cc := by
      have h := catch_cc p.toCore p.cc
      exact h
    show (Lcd.update p.toCore p.cc).cc.toNat = _
    rw [this]
  rw [cc', ← Ratboy.Ppu.LinkSprites.oam_change_source_link]
  generalize Sprites.oam_change_source (Lcd.update p.toCore p.cc) active p.cc = c
  rw [lcd_off_link]
  have b : (c.lcdc &&& 0x80 != 0) = !(c.lcdc &&& 0x80 == 0) := rfl
  rw [b]
  cases c.lcdc &&& 0x80 == 0
  · simp only [Bool.not_false, if_true]
    rw [← Ratboy.Ppu.LinkSprites.schedule_link]
    exact congrArg PpuPort.refresh_ev_next (Ratboy.Ppu.LinkLcdEvents.set_ev_link _ _ _)
  · rfl

theorem set_double_speed_link (p : Ratboy.Ppu.Ppu) (on : Bool)
    (u : on ≠ p.ds → CatchL p.toCore (if p.ds then p.cc else p.cc + 8) ∧
      (speed_vc (Lcd.update p.toCore (if p.ds then p.cc else p.cc + 8))).toNat < 70224) :
    absCore (Ratboy.Ppu.Ppu.set_double_speed p on).toCore =
      PpuPortLcd.set_double_speed (absCore p.toCore) on ∧
    absFifo (Ratboy.Ppu.Ppu.set_double_speed p on).fifo =
      PpuPortLcd.set_double_speed_fifo (absCore p.toCore) on (absFifo p.fifo) ∧
    (Ratboy.Ppu.Ppu.set_double_speed p on).render = p.render := by
  have g : (absCore p.toCore).ds = p.ds := rfl
  unfold PpuPortLcd.set_double_speed_fifo PpuPortLcd.set_double_speed
  try dsimp only
  rw [g, same_bool_eq]
  cases e : on == p.ds
  case true =>
    have m : Ratboy.Ppu.Ppu.set_double_speed p on = p := by
      unfold Ratboy.Ppu.Ppu.set_double_speed; rw [if_pos e]
    rw [m]; exact ⟨rfl, rfl, rfl⟩
  have ne : on ≠ p.ds := fun k => by rw [k] at e; revert e; cases p.ds <;> decide
  obtain ⟨u1, u2⟩ := u ne
  have at_ : (if p.ds then p.cc else p.cc + 8).toNat =
      PpuPortLcd.switch_at (absCore p.toCore) := by
    unfold PpuPortLcd.switch_at
    try dsimp only
    rw [g]
    cases p.ds
    · exact w64_add p.cc 8
    · rfl
  let sc : Core := Ratboy.Ppu.Ppu.refresh_ev_next
    (Lcd.speed_change p.toCore (if p.ds then p.cc else p.cc + 8))
  let q : Ratboy.Ppu.Ppu := { p with toCore := sc }
  have m : Ratboy.Ppu.Ppu.set_double_speed p on = { q with fifo := Fifo.follow q q.fifo } := by
    unfold Ratboy.Ppu.Ppu.set_double_speed; rw [if_neg (Bool.eq_false_iff.mp e)]
  have k : absCore q.toCore = PpuPort.refresh_ev_next
      (PpuLcd.speed_change (absCore p.toCore) (PpuPortLcd.switch_at (absCore p.toCore))) := by
    show absCore (Ratboy.Ppu.Ppu.refresh_ev_next _) = _
    rw [refresh_ev_next_link, speed_change_link p.toCore _ u1 u2, at_]
  rw [m]
  simp only [Bool.false_eq_true, if_false]
  refine ⟨k, ?_, rfl⟩
  rw [← k]
  exact Ratboy.Ppu.LinkFifoB.follow_link q q.fifo

theorem set_render_link (p : Ratboy.Ppu.Ppu) (on : Bool) :
    absCore (Ratboy.Ppu.Ppu.set_render p on).toCore = absCore p.toCore ∧
    absFifo (Ratboy.Ppu.Ppu.set_render p on).fifo =
      PpuPortLcd.set_render_fifo (absCore p.toCore) p.render on (absFifo p.fifo) ∧
    (Ratboy.Ppu.Ppu.set_render p on).render = on := by
  have m : Ratboy.Ppu.Ppu.set_render p on =
      { (if (on && !p.render) = true then { p with fifo := Fifo.follow p p.fifo } else p) with
        render := on } := rfl
  rw [m]
  unfold PpuPortLcd.set_render_fifo
  try dsimp only
  have b : Bool.not p.render = !p.render := rfl
  rw [b]
  cases on && !p.render
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, Ratboy.Ppu.LinkFifoB.follow_link p p.fifo, rfl⟩

/-! ## `dot` -/

/-- The state `dot` runs the LCD from. -/
def clocked (p : Core) : Core :=
  { p with hblank_edge := false, vblank_edge := false, cc := p.cc + (if p.ds then 2 else 1) }

/-- The run `dot` makes: the renderer alone before the next event, the whole catch-up at it. -/
def DotL (p : Core) : Prop :=
  ((clocked p).lcdc &&& 0x80 == 0) = false →
    if (clocked p).cc < (clocked p).ev_next then UpL (clocked p) (clocked p).cc
    else CatchL (clocked p) (clocked p).cc

theorem dot_core_link (p : Core) (v : Video) (u : DotL p) :
    absCore (Ratboy.Ppu.Ppu.dot_core p v).1 = PpuPortLcd.dot_core (absCore p) ∧
    absVideo (Ratboy.Ppu.Ppu.dot_core p v).2 = PpuPortLcd.dot_video (absCore p) (absVideo v) := by
  have g : (absCore p).ds = p.ds := rfl
  have st : (if p.ds then (2 : UInt64) else 1).toNat =
      (match (absCore p).ds with | true => 2 | false => 1) := by
    rw [g]; cases p.ds <;> rfl
  have q : PpuPortLcd.dot_clock (absCore p) = absCore (clocked p) := by
    have e : (clocked p).cc.toNat = PpuLycnt.w64 ((absCore p).cc +
        (match (absCore p).ds with | true => 2 | false => 1)) := by
      rw [← st]; exact w64_add _ _
    unfold PpuPortLcd.dot_clock
    try dsimp only
    exact congrArg (fun x => ({ absCore p with hblank_edge := false, vblank_edge := false, cc := x }
      : PpuState.PpuCore)) e.symm
  have m : Ratboy.Ppu.Ppu.dot_core p v =
      (if ((clocked p).lcdc &&& 0x80 == 0) = true then
        let oc := (clocked p).off_cycles + (if p.ds then 2 else 1)
        let frame := if (clocked p).ds then FRAME_CYCLES * 2 else FRAME_CYCLES
        if oc ≥ frame then ({ clocked p with off_cycles := 0, vblank_edge := true }, v)
        else ({ clocked p with off_cycles := oc }, v)
      else
        Ratboy.Ppu.Ppu.flush (if (clocked p).cc < (clocked p).ev_next then
          Render.update (clocked p) (clocked p).cc
          else Ratboy.Ppu.Ppu.refresh_ev_next (Lcd.update (clocked p) (clocked p).cc)) v) := by
    with_unfolding_all rfl
  unfold PpuPortLcd.dot_core PpuPortLcd.dot_video
  try dsimp only
  rw [q, lcd_off_link, m]
  unfold DotL at u
  cases c : (clocked p).lcdc &&& 0x80 == 0
  case true =>
    simp only [if_true]
    have cd : (clocked p).ds = p.ds := rfl
    have on : PpuPortLcd.off_next (absCore (clocked p)) =
        ((clocked p).off_cycles + (if p.ds then 2 else 1)).toNat := by
      have a : (absCore (clocked p)).ds = p.ds := rfl
      unfold PpuPortLcd.off_next
      try dsimp only
      rw [w64_add, st, a, g]; rfl
    rw [on, cd]
    generalize (clocked p).off_cycles + (if p.ds then 2 else 1) = oc
    have a : (absCore (clocked p)).ds = p.ds := rfl
    unfold PpuPortLcd.dot_off_at
    try dsimp only
    rw [a]
    cases hd : p.ds
    · simp only [Bool.false_eq_true, if_false]
      by_cases h : oc ≥ FRAME_CYCLES
      · have h' : Nat.ble 70224 oc.toNat = true := by
          rw [nble]; exact decide_eq_true (UInt64.le_iff_toNat_le.mp h)
        rw [if_pos h, h']; exact ⟨rfl, rfl⟩
      · have h' : Nat.ble 70224 oc.toNat = false := by
          rw [nble]; exact decide_eq_false (fun x => h (UInt64.le_iff_toNat_le.mpr x))
        rw [if_neg h, h']; exact ⟨rfl, rfl⟩
    · simp only [if_true]
      by_cases h : oc ≥ FRAME_CYCLES * 2
      · have h' : Nat.ble 140448 oc.toNat = true := by
          rw [nble]; exact decide_eq_true (UInt64.le_iff_toNat_le.mp h)
        rw [if_pos h, h']; exact ⟨rfl, rfl⟩
      · have h' : Nat.ble 140448 oc.toNat = false := by
          rw [nble]; exact decide_eq_false (fun x => h (UInt64.le_iff_toNat_le.mpr x))
        rw [if_neg h, h']; exact ⟨rfl, rfl⟩
  simp only [Bool.false_eq_true, if_false]
  have uu := u c
  have r : absCore (if (clocked p).cc < (clocked p).ev_next then
        Render.update (clocked p) (clocked p).cc
        else Ratboy.Ppu.Ppu.refresh_ev_next (Lcd.update (clocked p) (clocked p).cc)) =
      PpuPortLcd.dot_run (absCore (clocked p)) := by
    have b : Nat.blt (absCore (clocked p)).cc (absCore (clocked p)).ev_next =
        decide ((clocked p).cc < (clocked p).ev_next) := by
      rw [nblt]; exact decide_eq_decide.mpr UInt64.lt_iff_toNat_lt.symm
    unfold PpuPortLcd.dot_run
    try dsimp only
    rw [b]
    by_cases h : (clocked p).cc < (clocked p).ev_next
    · rw [if_pos h] at uu ⊢
      rw [decide_eq_true h]; exact uu
    · rw [if_neg h] at uu ⊢
      rw [decide_eq_false h, refresh_ev_next_link, uu]; rfl
  rw [← r]
  exact flush_link _ v

theorem dot_link (p : Ratboy.Ppu.Ppu) (v : Video) (u : DotL p.toCore) :
    absCore (Ratboy.Ppu.Ppu.dot p v).1.toCore = PpuPortLcd.dot_core (absCore p.toCore) ∧
    absFifo (Ratboy.Ppu.Ppu.dot p v).1.fifo =
      PpuPortLcd.dot_fifo (absCore p.toCore) p.render (absFifo p.fifo) (absVideo v) ∧
    absVideo (Ratboy.Ppu.Ppu.dot p v).2 =
      PpuPortLcd.dot_picture (absCore p.toCore) p.render (absFifo p.fifo) (absVideo v) ∧
    (Ratboy.Ppu.Ppu.dot p v).1.render = p.render := by
  obtain ⟨a, b⟩ := dot_core_link p.toCore v u
  show _ ∧ _ = PpuPortLcd.draw_fifo (PpuPortLcd.dot_core (absCore p.toCore)) p.render
      (absFifo p.fifo) (PpuPortLcd.dot_video (absCore p.toCore) (absVideo v)) ∧
    _ = PpuPortLcd.draw_picture (PpuPortLcd.dot_core (absCore p.toCore)) p.render
      (absFifo p.fifo) (PpuPortLcd.dot_video (absCore p.toCore) (absVideo v)) ∧ _
  rw [← a, ← b]
  generalize h : Ratboy.Ppu.Ppu.dot_core p.toCore v = r
  let q : Ratboy.Ppu.Ppu := { p with toCore := r.1 }
  have m : Ratboy.Ppu.Ppu.dot p v =
      if p.render = true then
        ({ q with fifo := (Fifo.run q q.fifo r.2).1 }, (Fifo.run q q.fifo r.2).2)
      else (q, r.2) := by
    unfold Ratboy.Ppu.Ppu.dot
    rw [h]
  rw [m]
  unfold PpuPortLcd.draw_fifo PpuPortLcd.draw_picture
  try dsimp only
  have run := Ratboy.Ppu.LinkFifoB.run_link q q.fifo r.2
  have qr : q.render = p.render := rfl
  cases e : p.render
  · exact ⟨rfl, rfl, rfl, e⟩
  · simp only [if_true]
    have run' : Ratboy.Ppu.LinkFifoB.absDrawn (Fifo.run q q.fifo r.2) =
        PpuFifoB.run (absCore r.1) true (absFifo p.fifo) (absVideo r.2) := by
      rw [run, qr, e]
    rw [← run']
    refine ⟨?_, ?_, ?_, ?_⟩ <;> first | rfl | trivial | exact e

end Ratboy.Ppu.LinkPortLcd
