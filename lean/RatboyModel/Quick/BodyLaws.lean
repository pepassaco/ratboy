/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.BodyWalk
import RatboyModel.Quick.BehindCase
import RatboyModel.Machine.ReachUnit
import RatboyModel.Machine.ReachHalted
import RatboyModel.Ppu.GoodHdma
import RatboyModel.Ppu.GoodOam
/-! # What the body of an M-cycle keeps, for the concrete PPU

The five facts of `BehindCase.BodyLaws` at `Good := GoodPpu.Good`, `good_body` with the premise
`Pre` it needs: a CPU write near power-up and a speed switch are not safe in every state. -/

namespace Ratboy.Quick.BodyLaws

open Ratboy.Gb Ratboy.Ppu Ratboy.Ppu.GoodPpu Ratboy.Machine Ratboy.Machine.Link Ratboy.Quick.BodyWalk
open Ratboy.Cpu (Cpu)

variable {A : Type} [MachineApu A]

/-! ## The halt flag and the serial port -/

private theorem hk_dma_write (p : Ppu) (i v : UInt8) : (Ppu.dma_write p i v).cpu_halted = p.cpu_halted := by
  unfold Ppu.dma_write; split <;> rfl

private theorem hk_set_compat (p : Ppu) (on : Bool) : (Ppu.set_compat p on).cpu_halted = p.cpu_halted := by
  unfold Ppu.set_compat
  have k := Palette.copy_cgb_palettes_to_dmg_hlt p.toCore
  generalize Palette.copy_cgb_palettes_to_dmg p.toCore = q at k ⊢
  split
  · exact k
  · rfl

private theorem hk_write (p : Ppu) (a : UInt16) (v : UInt8) : (Ppu.write p a v).cpu_halted = p.cpu_halted := by
  have k : (Ppu.refresh_ev_next (Lcd.cpu_write p.toCore a v)).cpu_halted = p.cpu_halted := by
    rw [refresh_ev_next_hlt, Lcd.cpu_write_hlt]
  unfold Ppu.write
  dsimp only
  split <;> exact k

private theorem hk_flush (p : Core) (v : Video) : (Ppu.flush p v).1.cpu_halted = p.cpu_halted := by
  have go : ∀ (n i : Nat) (q : Core) (w : Video), (Ppu.flush_go n i q w).1.cpu_halted = q.cpu_halted := by
    intro n
    induction n with
    | zero => intro i q w; rfl
    | succ n ih =>
      intro i q w
      unfold Ppu.flush_go
      split
      · rw [ih]
      · rfl
  show (Ppu.flush_go 256 0 p v).1.cpu_halted = p.cpu_halted
  exact go _ _ _ _

private theorem hk_sync (p : Ppu) (n : UInt8) (v : Video) :
    (Ppu.sync_ahead p n v).1.cpu_halted = p.cpu_halted := by
  show (Ppu.flush (Ppu.refresh_ev_next (Lcd.update p.toCore (p.cc + n.toUInt64))) v).1.cpu_halted = p.cpu_halted
  rw [hk_flush, refresh_ev_next_hlt, Lcd.update_hlt]

private theorem hk_set_oam_dma (p : Ppu) (on : Bool) : (Ppu.set_oam_dma p on).cpu_halted = p.cpu_halted := by
  unfold Ppu.set_oam_dma
  dsimp only
  split
  · rfl
  · rw [refresh_ev_next_hlt]
    split <;> simp

private theorem hk_double (p : Ppu) (on : Bool) : (Ppu.set_double_speed p on).cpu_halted = p.cpu_halted := by
  unfold Ppu.set_double_speed
  split
  · rfl
  · dsimp only
    rw [refresh_ev_next_hlt, Lcd.speed_change_hlt]

private theorem hk_op {u v : Ppu.Unit} (e : Op u v) : v.ppu.cpu_halted = u.ppu.cpu_halted := by
  cases e
  case irq_lines => rfl
  case take_hdma => rfl
  case dma_write i x => exact hk_dma_write u.ppu i x
  case set_compat on => exact hk_set_compat u.ppu on
  case set_stopped on => rfl
  case set_oam v => rfl
  case disable_hdma =>
    show (Ppu.refresh_ev_next (Lcd.set_ev u.ppu.toCore EV_HDMA DISABLED)).cpu_halted = u.ppu.cpu_halted
    rw [refresh_ev_next_hlt, Lcd.set_ev_hlt]
  case enable_hdma =>
    show (Ppu.refresh_ev_next (Lcd.enable_hdma u.ppu.toCore)).cpu_halted = u.ppu.cpu_halted
    rw [refresh_ev_next_hlt, Lcd.enable_hdma_hlt]
  case read a =>
    show (Ppu.refresh_ev_next (Lcd.cpu_read u.ppu.toCore a).1).cpu_halted = u.ppu.cpu_halted
    rw [refresh_ev_next_hlt, Lcd.cpu_read_hlt]
  case oam_bug a k =>
    show (Ppu.refresh_ev_next (OamBug.trigger u.ppu.toCore a k)).cpu_halted = u.ppu.cpu_halted
    rw [refresh_ev_next_hlt, OamBug.trigger_hlt]
  case hdma_period =>
    show (Ppu.refresh_ev_next (Lcd.is_hdma_period u.ppu.toCore u.ppu.cc).1).cpu_halted = u.ppu.cpu_halted
    rw [refresh_ev_next_hlt, Lcd.is_hdma_period_hlt]
  case set_oam_dma on => exact hk_set_oam_dma u.ppu on
  case oam_read_blocked =>
    show (Ppu.refresh_ev_next (Lcd.oam_readable u.ppu.toCore u.ppu.cc).1).cpu_halted = u.ppu.cpu_halted
    rw [refresh_ev_next_hlt, Lcd.oam_readable_hlt]
  case oam_write_blocked =>
    show (Ppu.refresh_ev_next (Lcd.oam_writable u.ppu.toCore u.ppu.cc).1).cpu_halted = u.ppu.cpu_halted
    rw [refresh_ev_next_hlt, Lcd.oam_writable_hlt]

/-- The halt flag stays, and a transfer keeps bits left. -/
def Rf (g g' : Gb Ppu.Unit A) : Prop :=
  g'.ppu.ppu.cpu_halted = g.ppu.ppu.cpu_halted ∧ (Fine g.serial → Fine g'.serial)

private theorem rf_trans {a b c : Gb Ppu.Unit A} (x : Rf a b) (y : Rf b c) : Rf a c :=
  ⟨y.1.trans x.1, fun f => y.2 (x.2 f)⟩

private theorem rf_walk : Walk (Rf (A := A)) where
  trans := rf_trans
  frame g g' p s _ _ _ _ _ _ := ⟨by rw [p], fun f => by rw [s]; exact f⟩
  ppu g p e := ⟨hk_op e, id⟩
  serial g s f := ⟨rfl, f⟩

private theorem rf_writes : Writes (Rf (A := A)) where
  write g a v := ⟨hk_write g.ppu.ppu a v, id⟩
  other g g' p s _ := ⟨by rw [p], fun f => by rw [s]; exact f⟩

private theorem rf_sync : Sync (Rf (A := A)) := fun g n _ => ⟨hk_sync g.ppu.ppu n g.ppu.video, id⟩

private theorem rf_body (g : Gb Ppu.Unit A) (out : Gb.Output) : Rf g (Clock.m_cycle_body g out).1 := by
  rcases w_body rf_walk g out (fun _ _ _ _ => ⟨rf_writes, rf_sync⟩) (.inr rf_sync) with x | ⟨_, h, x, f⟩
  · exact x
  · refine rf_trans x ⟨?_, fun k => by rw [f.2.2.1]; exact k⟩
    rw [f.1]
    exact hk_double h.ppu.ppu _

theorem keep_flag (g : Gb Ppu.Unit A) (out : Gb.Output) :
    DmaPpu.set_halted (Clock.m_cycle_body (Assembly.tail g) out).1.ppu (held g) =
      (Clock.m_cycle_body (Assembly.tail g) out).1.ppu := by
  have k : (Clock.m_cycle_body (Assembly.tail g) out).1.ppu.ppu.cpu_halted = held g :=
    (rf_body (Assembly.tail g) out).1
  generalize (Clock.m_cycle_body (Assembly.tail g) out).1.ppu = u at k ⊢
  generalize held g = b at k ⊢
  subst k
  rfl

theorem serial_body (g : Gb Ppu.Unit A) (out : Gb.Output) (s : Fine g.serial) :
    Fine (Clock.m_cycle_body g out).1.serial := (rf_body g out).2 s

/-! ## The clock -/

theorem cc_body (g : Gb Ppu.Unit A) (out : Gb.Output) :
    DmaPpu.cc (Clock.m_cycle_body g out).1.ppu = DmaPpu.cc g.ppu :=
  (Reach.z_body g out).2 Reach.unit_cc

/-! ## The memory map -/

def Rm (g g' : Gb Ppu.Unit A) : Prop :=
  g'.boot_mapped = g.boot_mapped ∧ g'.cart = g.cart ∧ g'.cgb_mode = g.cgb_mode ∧ g'.svbk = g.svbk ∧
    g'.wram = g.wram

private theorem rm_refl (g : Gb Ppu.Unit A) : Rm g g := ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem rm_trans {a b c : Gb Ppu.Unit A} (x : Rm a b) (y : Rm b c) : Rm a c :=
  ⟨y.1.trans x.1, y.2.1.trans x.2.1, y.2.2.1.trans x.2.2.1, y.2.2.2.1.trans x.2.2.2.1,
    y.2.2.2.2.trans x.2.2.2.2⟩

private theorem rm_walk : Walk (Rm (A := A)) where
  trans := rm_trans
  frame _ _ _ _ b c m v w _ := ⟨b, c, m, v, w⟩
  ppu g _ _ := rm_refl g
  serial g _ _ := rm_refl g

private theorem rm_sync : Sync (Rm (A := A)) := fun g _ _ => rm_refl g

/-- The early wake and the STOP wake do not turn a read or an idle pin into a write. -/
theorem woken_write (g : Gb Ppu.Unit A) (a : UInt16) (v : UInt8) (h : (woken g).next = .write a v) :
    g.cpu.next = .write a v := by
  have p : (Clock.prologue g).cpu.next = .write a v → g.cpu.next = .write a v := by
    have t : ∀ k : Gb Ppu.Unit A, (Gb.Hdma.track_halt k).cpu = k.cpu := fun k => by
      have po : (Gb.Hdma.poll k).cpu = k.cpu := by
        unfold Gb.Hdma.poll Gb.Hdma.take_request
        dsimp only
        split <;> rfl
      have ex : ∀ q : Gb Ppu.Unit A, (Gb.Hdma.halt_exit q).cpu = q.cpu := fun q => by
        unfold Gb.Hdma.halt_exit Gb.Hdma.hdma_period
        dsimp only
        repeat' split
        all_goals rfl
      unfold Gb.Hdma.track_halt
      dsimp only
      generalize Gb.Hdma.poll k = q at po ⊢
      split
      · exact po
      split
      · exact (ex q).trans po
      · exact po
    have sw : ∀ k : Gb Ppu.Unit A, (Gb.Speed.stop_wake k).cpu.next = .write a v → k.cpu.next = .write a v := by
      intro k
      unfold Gb.Speed.stop_wake
      split
      · show (Ratboy.Cpu.leave_stop k.cpu).next = _ → _
        unfold Ratboy.Cpu.leave_stop
        split
        · intro e; simp [Ratboy.Cpu.finish] at e
        · exact id
      · exact id
    intro e
    have q : Clock.prologue g = Gb.Hdma.track_halt (Gb.Speed.stop_wake (joypad_update
        { g with counters := { g.counters with cycles := g.counters.cycles + 1 } })) := rfl
    rw [q, t] at e
    exact sw (joypad_update { g with counters := { g.counters with cycles := g.counters.cycles + 1 } }) e
  apply p
  unfold woken Clock.dmg_early_wake at h
  generalize Clock.prologue g = k at h ⊢
  split at h
  · exact h
  · rename_i hp
    have hp : k.cpu.phase = .halted := by simpa using hp
    have ck : ∀ d i, (Ratboy.Cpu.clock k.cpu d i).next = .write a v → k.cpu.next = .write a v := fun d i => by
      unfold Ratboy.Cpu.clock
      rw [hp]
      show (Ratboy.Cpu.halted_done k.cpu i).next = _ → _
      unfold Ratboy.Cpu.halted_done
      split
      · intro e; simp [Ratboy.Cpu.finish] at e
      · exact id
    dsimp only at h
    repeat' split at h
    all_goals first
      | exact h
      | exact ck _ _ h

private theorem prologue_stall (g : Gb Ppu.Unit A) : (Clock.prologue g).stall = g.stall := by
  have po : ∀ k : Gb Ppu.Unit A, (Gb.Hdma.poll k).stall = k.stall := fun k => by
    unfold Gb.Hdma.poll Gb.Hdma.take_request
    dsimp only
    split <;> rfl
  have ex : ∀ q : Gb Ppu.Unit A, (Gb.Hdma.halt_exit q).stall = q.stall := fun q => by
    unfold Gb.Hdma.halt_exit Gb.Hdma.hdma_period
    dsimp only
    repeat' split
    all_goals rfl
  have t : ∀ k : Gb Ppu.Unit A, (Gb.Hdma.track_halt k).stall = k.stall := fun k => by
    have p := po k
    unfold Gb.Hdma.track_halt
    dsimp only
    generalize Gb.Hdma.poll k = q at p ⊢
    split
    · exact p
    split
    · exact (ex q).trans p
    · exact p
  unfold Clock.prologue joypad_update Gb.Speed.stop_wake
  dsimp only
  rw [t]
  split <;> rfl

theorem map_body (g : Gb Ppu.Unit A) (out : Gb.Output) (w : BehindCase.wrote g = false) :
    Rm g (Clock.m_cycle_body g out).1 := by
  have hw : ¬(Clock.prologue g).stall > 0 → ∀ a v, (woken g).next = .write a v →
      Writes (Rm (A := A)) ∧ Sync (Rm (A := A)) := fun st a v h => by
    have n := woken_write g a v h
    unfold BehindCase.wrote at w
    rw [n] at w
    have s : (Clock.prologue g).stall = g.stall := prologue_stall g
    rw [s] at st
    have e : g.stall = 0 := by
      apply UInt32.toNat_inj.mp
      have : ¬ (0 : UInt32).toNat < g.stall.toNat := fun k => st (UInt32.lt_iff_toNat_lt.mpr k)
      simp only [UInt32.toNat_zero] at this ⊢
      omega
    rw [e] at w
    cases w
  rcases w_body rm_walk g out hw (.inr rm_sync) with x | ⟨_, h, x, f⟩
  · exact x
  · exact rm_trans x ⟨f.2.2.2.1, f.2.2.2.2.1, f.2.2.2.2.2.1, f.2.2.2.2.2.2.1, f.2.2.2.2.2.2.2⟩

/-! ## `Good` -/

/-- What `good_body` needs besides `Good`: `young` and `near` are `Link.Real.Ready`'s. -/
structure Pre (g : Gb Ppu.Unit A) : Prop where
  room : g.ppu.ppu.cc.toNat + 8 < Ratboy.Quick.Behind.ROOM
  ly : GoodLy.G 4 g.ppu
  inv : Reach.Inv g
  young : g.ppu.ppu.cc.toNat < 2 → Link.Flip.Calm (woken g)
  near : (Clock.m_cycle_body g {}).1.double_speed ≠ g.double_speed →
    GoodLy.G 0 g.ppu ∧ 2 ≤ g.ppu.ppu.cc.toNat

/-- `Good`, the LY event within `k`, at clock `c`, the speed kept. -/
def Rg (k c : Nat) (g g' : Gb Ppu.Unit A) : Prop :=
  g'.double_speed = g.double_speed ∧
    (Good g.ppu ∧ GoodLy.G k g.ppu ∧ g.ppu.ppu.cc.toNat = c →
      Good g'.ppu ∧ GoodLy.G k g'.ppu ∧ g'.ppu.ppu.cc.toNat = c)

private theorem op_keeps {k c : Nat} (hc : c + 8 < Ratboy.Quick.Behind.ROOM) {u v : Ppu.Unit} (e : Op u v)
    (h : Good u ∧ GoodLy.G k u ∧ u.ppu.cc.toNat = c) : Good v ∧ GoodLy.G k v ∧ v.ppu.cc.toNat = c := by
  obtain ⟨g, l, cc⟩ := h
  have room : u.ppu.cc.toNat + 8 < Ratboy.Quick.Behind.ROOM := by omega
  have o := Reach.unit_cc
  have fin : ∀ w : Ppu.Unit, Good w → GoodLy.G k w → DmaPpu.cc w = DmaPpu.cc u →
      Good w ∧ GoodLy.G k w ∧ w.ppu.cc.toNat = c := fun w a b e =>
    ⟨a, b, (congrArg UInt64.toNat e).trans cc⟩
  cases e
  case irq_lines => exact fin _ (good_irq_lines _ g) (GoodLy.G_irq_lines _ l) (o.irq_lines _)
  case take_hdma => exact fin _ (good_take_hdma_request _ g) (GoodLy.G_take_hdma_request _ l) (o.take_hdma _)
  case dma_write i x => exact fin _ (good_dma_write _ _ _ g) (GoodLy.G_dma_write _ _ _ l) (o.dma_write _ _ _)
  case set_compat on => exact fin _ (good_set_compat _ _ g) (GoodLy.G_set_compat _ _ l) (o.set_compat _ _)
  case set_stopped on => exact fin _ (good_set_stopped _ _ g) (GoodLy.G_set_stopped _ _ l) (o.set_stopped _ _)
  case set_oam v => exact fin _ (good_set_oam _ _ g) (GoodLy.G_set_oam _ _ l) (o.set_oam _ _)
  case disable_hdma => exact fin _ (good_disable_hdma _ g room) (GoodLy.G_disable_hdma _ l) (o.disable_hdma _)
  case enable_hdma => exact fin _ (good_enable_hdma _ g room) (GoodLy.G_enable_hdma _ g room l) (o.enable_hdma _)
  case read a => exact fin _ (good_read _ _ g room) (GoodLy.G_read _ _ g room l) (o.read _ _)
  case oam_bug a x => exact fin _ (good_oam_bug _ _ _ g room) (GoodLy.G_oam_bug _ _ _ g room l) (o.oam_bug _ _ _)
  case hdma_period => exact fin _ (good_hdma_period _ g room) (GoodLy.G_hdma_period _ g room l) (o.hdma_period _)
  case set_oam_dma on =>
    exact fin _ (good_set_oam_dma _ _ g room) (GoodLy.G_set_oam_dma _ _ g room l) (o.set_oam_dma _ _)
  case oam_read_blocked =>
    exact fin _ (good_oam_read_blocked _ g room) (GoodLy.G_oam_read_blocked _ g room l) (o.oam_read_blocked _)
  case oam_write_blocked =>
    exact fin _ (good_oam_write_blocked _ g room) (GoodLy.G_oam_write_blocked _ g room l)
      (o.oam_write_blocked _)

private theorem rg_walk (k c : Nat) (hc : c + 8 < Ratboy.Quick.Behind.ROOM) : Walk (Rg (A := A) k c) where
  trans x y := ⟨y.1.trans x.1, fun h => y.2 (x.2 h)⟩
  frame g g' p _ _ _ _ _ _ d := ⟨d, fun h => by rw [p]; exact h⟩
  ppu g p e := ⟨rfl, op_keeps hc e⟩
  serial g s _ := ⟨rfl, id⟩

private theorem rg_sync (k c : Nat) (hc : c + 8 < Ratboy.Quick.Behind.ROOM) (two : 2 ≤ k) : Sync (Rg (A := A) k c) :=
  fun g n hn => ⟨rfl, fun ⟨a, l, cc⟩ => by
    have room : g.ppu.ppu.cc.toNat + 8 < Ratboy.Quick.Behind.ROOM := by omega
    refine ⟨good_sync_ahead _ _ a room hn, ?_, (congrArg UInt64.toNat (Reach.unit_cc.sync_ahead _ _)).trans cc⟩
    exact (Nat.max_eq_left two) ▸ GoodLy.G_sync_ahead _ _ a room hn l⟩

private theorem rg_writes (L : Link.Real.Laws) (c : Nat) (hc : c + 8 < Ratboy.Quick.Behind.ROOM) (two : 2 ≤ c) :
    Writes (Rg (A := A) 4 c) where
  write g a v := ⟨rfl, fun ⟨x, l, cc⟩ => by
    have room : g.ppu.ppu.cc.toNat + 8 < Ratboy.Quick.Behind.ROOM := by omega
    refine ⟨L.write _ _ _ x room (by omega) l, ?_, (congrArg UInt64.toNat (Reach.unit_cc.write _ _ _)).trans cc⟩
    exact (Nat.max_eq_left (show 2 ≤ 4 by decide)) ▸ GoodLy.G_write _ _ _ x room l⟩
  other g g' p _ d := ⟨d, fun h => by rw [p]; exact h⟩

private theorem body_ds (g : Gb Ppu.Unit A) (out : Gb.Output) :
    (Clock.m_cycle_body g out).1.double_speed = (Clock.m_cycle_body g {}).1.double_speed := by
  have a := (body_link g out).1
  have b := (body_link g {}).1
  exact congrArg (fun s => s.double_speed) (a.trans b.symm)

theorem good_body (L : Link.Real.Laws) (g : Gb Ppu.Unit A) (out : Gb.Output) (ok : Good g.ppu)
    (pre : Pre g) : Good (Clock.m_cycle_body g out).1.ppu := by
  have hc := pre.room
  have inv : Reach.Inv (Clock.dmg_early_wake (Clock.prologue g)) :=
    Reach.early_keeps _ (Reach.prologue_keeps _ pre.inv)
  have start : ∀ k, GoodLy.G k g.ppu → Good g.ppu ∧ GoodLy.G k g.ppu ∧ g.ppu.ppu.cc.toNat = g.ppu.ppu.cc.toNat :=
    fun _ l => ⟨ok, l, rfl⟩
  by_cases cap : Link.Flip.Capable (woken g)
  · have calm := Link.Flip.capable_calm (woken g) inv.step inv.ack cap
    have nw : ∀ (R : Gb Ppu.Unit A → Gb Ppu.Unit A → Prop), ¬(Clock.prologue g).stall > 0 →
        ∀ a v, (woken g).next = .write a v → Writes R ∧ Sync R := fun _ _ a v h => absurd h (calm.1 a v)
    by_cases ds : (Clock.m_cycle_body g out).1.double_speed = g.double_speed
    · rcases w_body (rg_walk 4 _ hc) g out (nw _) (.inl calm.2) with x | ⟨_, h, x, f⟩
      · exact (x.2 (start 4 pre.ly)).1
      · rw [f.2.1, x.1] at ds
        exact absurd ds (by cases g.double_speed <;> decide)
    · obtain ⟨n, two⟩ := pre.near (body_ds g out ▸ ds)
      rcases w_body (rg_walk 0 _ hc) g out (nw _) (.inl calm.2) with x | ⟨_, h, x, f⟩
      · exact (x.2 (start 0 n)).1
      · have k := x.2 (start 0 n)
        rw [f.1]
        exact L.set_double_speed _ _ k.1 (by have := k.2.2; omega) (by have := k.2.2; omega) k.2.1
  · have S := rg_sync (A := A) 4 _ hc (by decide)
    have hw : ¬(Clock.prologue g).stall > 0 → ∀ a v, (woken g).next = .write a v →
        Writes (Rg (A := A) 4 g.ppu.ppu.cc.toNat) ∧ Sync (Rg (A := A) 4 g.ppu.ppu.cc.toNat) :=
      fun _ a v h => by
        by_cases young : g.ppu.ppu.cc.toNat < 2
        · exact absurd h ((pre.young young).1 a v)
        · exact ⟨rg_writes L _ hc (by omega), S⟩
    have ha : (∀ j d i, (Ratboy.Cpu.clock { woken g with joypad_held := j } d i).irq_ack = none) ∨
        Sync (Rg (A := A) 4 g.ppu.ppu.cc.toNat) := .inr S
    rcases w_body (rg_walk 4 _ hc) g out hw ha with x | ⟨st, _⟩
    · exact (x.2 (start 4 pre.ly)).1
    · exact absurd st cap

#print axioms good_body
#print axioms keep_flag
#print axioms cc_body
#print axioms serial_body
#print axioms map_body

end Ratboy.Quick.BodyLaws
