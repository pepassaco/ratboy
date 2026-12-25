/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.LinkPpuReal
import RatboyModel.Machine.ReachStep
import RatboyModel.Machine.LinkCycle
import RatboyModel.Machine.FlipKeep
/-! A walk of `m_cycle_body` for any preorder `R` on consoles that the body's primitive changes
respect. The shape is `Machine.ReachObs`'s; the write, the catch-up and the speed switch are apart,
so that an `R` needs their laws only where the cycle can use them. -/

namespace Ratboy.Quick.BodyWalk

open Ratboy.Gb Ratboy.Ppu Ratboy.Machine Ratboy.Machine.Link
open Ratboy.Cpu (Cpu)

variable {A : Type} [MachineApu A]

/-- The display unit's operations that the body may call without a write. -/
inductive Op : Ppu.Unit → Ppu.Unit → Prop where
  | irq_lines (u) : Op u (DmaPpu.irq_lines u).1
  | take_hdma (u) : Op u (DmaPpu.take_hdma_request u).1
  | dma_write (u i v) : Op u (DmaPpu.dma_write u i v)
  | set_compat (u on) : Op u (PpuPort.set_compat u on)
  | set_stopped (u on) : Op u (DmaPpu.set_stopped u on)
  | disable_hdma (u) : Op u (DmaPpu.disable_hdma u)
  | enable_hdma (u) : Op u (DmaPpu.enable_hdma u)
  | set_oam (u v) : Op u (PpuPort.set_oam u v)
  | read (u a) : Op u (PpuPort.read u a).1
  | oam_bug (u a k) : Op u (DmaPpu.oam_bug u a k)
  | hdma_period (u) : Op u (DmaPpu.hdma_period u).1
  | set_oam_dma (u on) : Op u (DmaPpu.set_oam_dma u on)
  | oam_read_blocked (u) : Op u (PpuPort.oam_read_blocked u).1
  | oam_write_blocked (u) : Op u (PpuPort.oam_write_blocked u).1

/-- A running serial transfer has bits left. -/
def Fine (s : Serial) : Prop := s.active = true → 0 < s.left.toNat

theorem nz_pos (x : UInt32) (h : x ≠ 0) : 0 < x.toNat :=
  Nat.pos_of_ne_zero fun e => h (UInt32.toNat_inj.mp (by rw [e]; rfl))

theorem shift_keeps (t : UInt8) (n : Nat) (s : Serial) :
    (Serial.shift_to t n s).left = s.left ∧ (Serial.shift_to t n s).active = s.active := by
  induction n generalizing s with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    unfold Serial.shift_to
    split
    · exact ih _
    · exact ⟨rfl, rfl⟩

theorem tick_fine (s : Serial) : Fine s.tick.1 := by
  unfold Serial.tick
  dsimp only
  split
  · rename_i h
    intro a
    rw [a] at h
    exact absurd h (by decide)
  · generalize Serial.shift_to (Serial.cnt_for { s with left := s.left - 1 } (s.left - 1)) 256
      { s with left := s.left - 1 } = q
    split
    · intro a; cases a
    · rename_i h
      intro _
      exact nz_pos _ (by simpa using h)

theorem div_reset_fine (s : Serial) (f : Fine s) : Fine s.div_reset := by
  unfold Serial.div_reset
  split
  · exact f
  · have k : ∀ x : UInt32, 0 < (if x == 0 then (1 : UInt32) else x).toNat := fun x => by
      apply nz_pos
      split
      · decide
      · rename_i h; simpa using h
    intro _
    exact k _

theorem write_sc_fine (s : Serial) (v : UInt8) (cgb : Bool) (c : UInt16) : Fine (s.write_sc v cgb c).1 := by
  unfold Serial.write_sc
  dsimp only
  split
  · intro a; cases a
  · intro _
    dsimp only [Serial.period]
    cases cgb && v &&& 0x02 != 0
    · have h : c.toUInt32 % 0x100 < 0x100 := UInt32.mod_lt _ (by decide)
      have h' : (c.toUInt32 % 0x100).toNat < 256 := UInt32.lt_iff_toNat_lt.mp h
      show 0 < (8 * 512 - c.toUInt32 % 0x100).toNat
      rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by
        show _ ≤ 4096; omega))]
      show 0 < 4096 - _
      omega
    · have h : c.toUInt32 % 8 < 8 := UInt32.mod_lt _ (by decide)
      have h' : (c.toUInt32 % 8).toNat < 8 := UInt32.lt_iff_toNat_lt.mp h
      show 0 < (8 * 16 - c.toUInt32 % 8).toNat
      rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by
        show _ ≤ 128; omega))]
      show 0 < 128 - _
      omega

/-- What every `R` respects. -/
structure Walk (R : Gb Ppu.Unit A → Gb Ppu.Unit A → Prop) : Prop where
  trans : ∀ {a b c}, R a b → R b c → R a c
  frame : ∀ g g' : Gb Ppu.Unit A, g'.ppu = g.ppu → g'.serial = g.serial →
    g'.boot_mapped = g.boot_mapped → g'.cart = g.cart → g'.cgb_mode = g.cgb_mode → g'.svbk = g.svbk →
    g'.wram = g.wram → g'.double_speed = g.double_speed → R g g'
  ppu : ∀ (g : Gb Ppu.Unit A) p, Op g.ppu p → R g { g with ppu := p }
  serial : ∀ (g : Gb Ppu.Unit A) s, (Fine g.serial → Fine s) → R g { g with serial := s }

/-- What a CPU write and the catch-up before it change. -/
structure Writes (R : Gb Ppu.Unit A → Gb Ppu.Unit A → Prop) : Prop where
  write : ∀ (g : Gb Ppu.Unit A) a v, R g { g with ppu := PpuPort.write g.ppu a v }
  other : ∀ g g' : Gb Ppu.Unit A, g'.ppu = g.ppu → g'.serial = g.serial →
    g'.double_speed = g.double_speed → R g g'

/-- The catch-up of an acknowledge and of a write to IF. -/
def Sync (R : Gb Ppu.Unit A → Gb Ppu.Unit A → Prop) : Prop :=
  ∀ (g : Gb Ppu.Unit A) (n : UInt8), n.toNat ≤ 2 → R g { g with ppu := PpuPort.sync_ahead g.ppu n }

/-- `g'` is `h` with the speed switched. -/
def Flip (h g' : Gb Ppu.Unit A) : Prop :=
  g'.ppu = DmaPpu.set_double_speed h.ppu (!h.double_speed) ∧ g'.double_speed = (!h.double_speed) ∧
    g'.serial = h.serial ∧ g'.boot_mapped = h.boot_mapped ∧ g'.cart = h.cart ∧
    g'.cgb_mode = h.cgb_mode ∧ g'.svbk = h.svbk ∧ g'.wram = h.wram

variable {R : Gb Ppu.Unit A → Gb Ppu.Unit A → Prop}
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

macro "fr" W:term : tactic => `(tactic| exact Walk.frame $W _ _ rfl rfl rfl rfl rfl rfl rfl rfl)
macro "frs" W:term : tactic => `(tactic| (all_goals ((repeat' split) <;> fr $W)))

theorem w_refl (W : Walk R) (g : Gb Ppu.Unit A) : R g g := by fr W

theorem w_ite (W : Walk R) {c : Prop} [Decidable c] {g a b : Gb Ppu.Unit A} (x : c → R g a)
    (y : ¬c → R g b) : R g (if c then a else b) := by
  split
  · exact x ‹_›
  · exact y ‹_›

theorem w_take (W : Walk R) (g : Gb Ppu.Unit A) : R g (Clock.take_ppu_irqs g) := by
  have s : R g { g with ppu := (DmaPpu.irq_lines g.ppu).1 } := W.ppu _ _ (.irq_lines _)
  refine W.trans s (W.frame _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
    (unfold Clock.take_ppu_irqs; dsimp only; repeat' split) <;> rfl

theorem w_poll (W : Walk R) (g : Gb Ppu.Unit A) : R g (Gb.Hdma.poll g) := by
  have t : R g { g with ppu := (DmaPpu.take_hdma_request g.ppu).1 } := W.ppu _ _ (.take_hdma _)
  unfold Gb.Hdma.poll Gb.Hdma.take_request
  dsimp only
  split
  · exact W.trans t (by fr W)
  · exact t

theorem w_period (W : Walk R) (g : Gb Ppu.Unit A) : R g (Gb.Hdma.hdma_period g).1 := by
  unfold Gb.Hdma.hdma_period
  exact W.ppu _ _ (.hdma_period _)

theorem w_enabled (W : Walk R) (g : Gb Ppu.Unit A) : R g (Gb.Hdma.enabled_in_period g).1 := by
  unfold Gb.Hdma.enabled_in_period
  split
  · exact w_period W g
  · exact w_refl W _

theorem w_halt_exit (W : Walk R) (g : Gb Ppu.Unit A) : R g (Gb.Hdma.halt_exit g) := by
  unfold Gb.Hdma.halt_exit
  dsimp only
  have k : ∀ c : Bool, R g (if c then (Gb.Hdma.hdma_period g).1 else g) := fun c => by
    split
    · exact w_period W g
    · exact w_refl W _
  generalize (DmaPpu.hdma_enabled g.ppu && g.hdma.halt_state == 0) = ask
  have k := k ask
  generalize (if ask then (Gb.Hdma.hdma_period g).1 else g) = h at k ⊢
  split <;> exact W.trans k (by fr W)

theorem w_track (W : Walk R) (g : Gb Ppu.Unit A) : R g (Gb.Hdma.track_halt g) := by
  have p := w_poll W g
  unfold Gb.Hdma.track_halt
  dsimp only
  generalize Gb.Hdma.poll g = q at p ⊢
  split
  · exact W.trans p (by unfold Gb.Hdma.halt_entry; fr W)
  split
  · exact W.trans p (W.trans (w_halt_exit W q) (by fr W))
  · exact W.trans p (by fr W)

theorem w_check (W : Walk R) (g : Gb Ppu.Unit A) : R g (Gb.Hdma.halt_check g) := by
  unfold Gb.Hdma.halt_check
  split
  · fr W
  · dsimp only
    have p := w_enabled W g
    generalize Gb.Hdma.enabled_in_period g = q at p ⊢
    exact W.trans p (by fr W)

theorem w_read_plain (W : Walk R) (g : Gb Ppu.Unit A) (a : UInt16) : R g (read_plain g a).1 := by
  unfold read_plain
  dsimp only
  split
  · exact w_refl W _
  split
  · exact W.ppu _ _ (.read _ _)
  split
  · split <;> exact W.ppu _ _ (.oam_read_blocked _)
  · exact w_refl W _

theorem w_cpu_read (W : Walk R) (g : Gb Ppu.Unit A) (a : UInt16) :
    R g (cpu_read (Gb.Hdma.hooks) g a).1 := by
  have c : R g (Dma.conflict_read g a).1 := by
    unfold Dma.conflict_read Dma.set_oam_at
    dsimp only
    split
    · exact w_refl W _
    split
    · exact W.ppu _ _ (.set_oam _ _)
    · exact w_refl W _
  have u : cpu_read (Gb.Hdma.hooks) g a =
      (if (g.dma.busy && decide (a ≥ 0xFE00) && decide (a < 0xFF00)) then (g, 0xFF)
      else if (g.dma.busy && Dma.in_conflict_area g.dma.src g.config.is_cgb a) then
        Dma.conflict_read g a else read_plain g a) := rfl
  rw [u]
  split
  · exact w_refl W _
  split
  · exact c
  · exact w_read_plain W g a

theorem w_advance (W : Walk R) (g : Gb Ppu.Unit A) : R g (Dma.advance g) := by
  unfold Dma.advance
  dsimp only
  split
  · exact W.trans (W.ppu g _ (.set_oam_dma _ true)) (by fr W)
  · fr W

theorem w_finish_dma (W : Walk R) (g : Gb Ppu.Unit A) : R g (Dma.finish_dma g) := by
  unfold Dma.finish_dma
  dsimp only
  split
  · exact W.trans (W.ppu g _ (.set_oam_dma _ false)) (by fr W)
  · exact W.ppu g _ (.set_oam_dma _ false)

theorem w_step (W : Walk R) (g : Gb Ppu.Unit A) : R g (Dma.step g) := by
  unfold Dma.step
  dsimp only
  refine W.trans (w_advance W g) ?_
  generalize Dma.advance g = h
  split
  · exact W.ppu _ _ (.dma_write _ _ _)
  split
  · exact w_finish_dma W h
  · exact w_refl W _

theorem w_begin (W : Walk R) (g : Gb Ppu.Unit A) : R g (Dma.«begin» g) := by
  have k : R g { g with dma := { g.dma with halted_before := held g } } := by fr W
  unfold Dma.«begin»
  dsimp only
  split
  · exact k
  · exact W.trans k (w_step W _)

/-! ## Writes -/

theorem w_hdma_write (W : Walk R) (V : Writes R) (g : Gb Ppu.Unit A) (a : UInt16) (v : UInt8) :
    R g (Gb.Hdma.write g a v) := by
  have w5 : ∀ h : Gb Ppu.Unit A, R h (Gb.Hdma.write5 h v) := fun h => by
    unfold Gb.Hdma.write5
    dsimp only
    have b : R h { h with hdma := { h.hdma with ff55 := v &&& 0x7F } } := by fr W
    refine W.trans b ?_
    generalize ({ h with hdma := { h.hdma with ff55 := v &&& 0x7F } } : Gb Ppu.Unit A) = k
    split
    · unfold Gb.Hdma.write5_stop
      split
      · dsimp only
        split
        · refine W.trans (b := { k with hdma := { k.hdma with ff55 := k.hdma.ff55 ||| 0x80, off_active := false } })
            (by fr W) ?_
          exact W.ppu _ _ (.disable_hdma _)
        · fr W
      · exact w_refl W _
    · unfold Gb.Hdma.write5_new
      split
      · split
        · exact W.trans (W.ppu k _ (.enable_hdma _)) (w_poll W _)
        · fr W
      · fr W
  unfold Gb.Hdma.write
  repeat' split
  all_goals first
    | fr W
    | exact w5 g

theorem w_lcd_on (W : Walk R) (g : Gb Ppu.Unit A) : R g (Gb.Hdma.lcd_turned_on g) := by
  unfold Gb.Hdma.lcd_turned_on
  dsimp only
  split
  · refine W.trans (b := { g with hdma := { g.hdma with off_active := false } }) (by fr W) ?_
    exact W.trans (W.ppu { g with hdma := { g.hdma with off_active := false } } _ (.enable_hdma _))
      (w_poll W _)
  · exact w_refl W _

theorem w_write_if (W : Walk R) (S : Sync R) (g : Gb Ppu.Unit A) (v : UInt8) :
    R g (write_if (Gb.Hdma.hooks) g v) := by
  have s : ∀ (h : Gb Ppu.Unit A) (x : UInt32), R h (write_if_serial h x) := fun h x => by
    unfold write_if_serial
    dsimp only
    split
    · exact W.trans (W.serial h _ (fun _ => tick_fine { h.serial with left := 1 })) (by fr W)
    · exact w_refl W _
  have t : ∀ (h : Gb Ppu.Unit A) (x : UInt32), R h (write_if_timer h x) := fun h x => by
    unfold write_if_timer; dsimp only; frs W
  have n : ∀ b : Bool, ((if b then (2 : UInt32) else 1).toUInt8).toNat ≤ 2 := fun b => by
    cases b <;> decide
  let a : UInt32 := if g.double_speed then 2 else 1
  let k := write_if_timer (write_if_serial g a) a
  have x : R g k := W.trans (s g a) (t _ a)
  have y : R g { k with ppu := PpuPort.sync_ahead k.ppu a.toUInt8 } := W.trans x (S k _ (n _))
  show R g { Clock.take_ppu_irqs { k with ppu := PpuPort.sync_ahead k.ppu a.toUInt8 } with
    ppu_irq_hold := 0, iflag := v &&& 0x1F }
  exact W.trans (W.trans y (w_take W _)) (by fr W)

theorem w_joypad_write (W : Walk R) (g : Gb Ppu.Unit A) (v : UInt8) : R g (joypad_write g v) := by
  unfold joypad_write joypad_update
  dsimp only
  fr W

theorem w_write_io (W : Walk R) (V : Writes R) (S : Sync R) (g : Gb Ppu.Unit A) (a : UInt16)
    (v : UInt8) (out : Gb.Output) : R g (write_io (Gb.Hdma.hooks) g a v out).1 := by
  unfold write_io
  split
  · unfold write_io_low
    split
    · exact w_joypad_write W g v
    · exact W.serial g _ (fun f => f)
    · dsimp only
      exact W.serial g _ (fun _ => write_sc_fine _ _ _ _)
    · show R g (write_div g)
      unfold write_div
      dsimp only
      refine W.trans (b := { g with serial := g.serial.div_reset })
        (W.serial g _ (div_reset_fine _)) (by fr W)
    · fr W
    · fr W
    · dsimp only; fr W
    · exact w_write_if W S g v
  · unfold write_io_high
    dsimp only
    split
    · show R g (Dma.write g v)
      unfold Dma.write; fr W
    all_goals (repeat' split)
    all_goals first
      | fr W
      | exact V.other _ _ rfl rfl rfl
      | exact w_hdma_write W V g _ v
      | (unfold write_ff50; (repeat' split) <;>
          first
            | fr W
            | exact W.trans (W.ppu g _ (.set_compat _ (g.config.is_cgb && g.key0 &&& 0x04 != 0)))
                (V.other _ _ rfl rfl rfl))

theorem w_write_plain (W : Walk R) (V : Writes R) (S : Sync R) (g : Gb Ppu.Unit A) (a : UInt16)
    (v : UInt8) (out : Gb.Output) : R g (write_plain (Gb.Hdma.hooks) g a v out).1 := by
  have u : R g (write_unusable g a v) := by
    unfold write_unusable
    dsimp only
    split
    · have b : R g { g with ppu := (PpuPort.oam_write_blocked g.ppu).1 } :=
        W.ppu _ _ (.oam_write_blocked _)
      split
      · exact b
      · exact W.trans b (by fr W)
    · exact w_refl W _
  have w : R g { g with ppu := PpuPort.write g.ppu a v } := V.write _ _ _
  have o : ∀ g' : Gb Ppu.Unit A, g'.ppu = g.ppu → g'.serial = g.serial →
      g'.double_speed = g.double_speed → R g g' := fun g' => V.other g g'
  unfold write_plain
  dsimp only
  by_cases c1 : a < 0x8000
  · rw [if_pos c1]; exact o _ rfl rfl rfl
  rw [if_neg c1]
  by_cases c2 : a < 0xA000
  · rw [if_pos c2]; exact w
  rw [if_neg c2]
  by_cases c3 : a < 0xC000
  · rw [if_pos c3]; exact o _ rfl rfl rfl
  rw [if_neg c3]
  by_cases c4 : a < 0xFE00
  · rw [if_pos c4]; exact o _ rfl rfl rfl
  rw [if_neg c4]
  by_cases c5 : a < 0xFEA0
  · rw [if_pos c5]; exact w
  rw [if_neg c5]
  by_cases c6 : a < 0xFF00
  · rw [if_pos c6]; exact u
  rw [if_neg c6]
  split
  · exact o _ rfl rfl rfl
  split
  · exact o _ rfl rfl rfl
  split
  · exact o _ rfl rfl rfl
  split
  · show R g (if a == 0xFF40 then Gb.Hdma.lcd_turned_on { g with ppu := PpuPort.write g.ppu a v }
        else { g with ppu := PpuPort.write g.ppu a v })
    split
    · exact W.trans w (w_lcd_on W _)
    · exact w
  · exact w_write_io W V S g a v out

theorem w_cpu_write (W : Walk R) (V : Writes R) (S : Sync R) (g : Gb Ppu.Unit A) (a : UInt16)
    (v : UInt8) (out : Gb.Output) : R g (cpu_write (Gb.Hdma.hooks) g a v out).1 := by
  have c : R g (Dma.conflict_write g a v) := by
    unfold Dma.conflict_write Dma.set_oam_at
    dsimp only
    repeat' split
    all_goals first
      | exact W.ppu _ _ (.set_oam _ _)
      | exact V.other _ _ rfl rfl rfl
      | exact w_refl W _
  have u : cpu_write (Gb.Hdma.hooks) g a v out =
      (if (g.dma.busy && decide (a ≥ 0xFE00) && decide (a < 0xFF00)) then (g, out)
      else if (g.dma.busy && Dma.in_conflict_area g.dma.src g.config.is_cgb a) then
        (Dma.conflict_write g a v, out) else write_plain (Gb.Hdma.hooks) g a v out) := rfl
  rw [u]
  split
  · exact w_refl W _
  split
  · exact c
  · exact w_write_plain W V S g a v out

/-! ## The CPU's completion -/

theorem w_reset_counter (W : Walk R) (g : Gb Ppu.Unit A) (s : Bool) :
    R g (Gb.Speed.reset_counter g s) := by
  refine W.trans (b := { g with serial := g.serial.div_reset })
    (W.serial g _ (div_reset_fine _)) (W.frame _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
    (unfold Gb.Speed.reset_counter; dsimp only; repeat' split) <;> rfl

theorem w_keep_prefetch (W : Walk R) (g : Gb Ppu.Unit A) : R g (Gb.Hdma.keep_prefetch g) := by
  unfold Gb.Hdma.keep_prefetch
  dsimp only
  refine W.trans (b := { g with cpu := { g.cpu with pc := g.cpu.pc - 1 } }) (by fr W) ?_
  exact W.trans (w_read_plain W _ _) (by fr W)

theorem w_speed_switch (W : Walk R) (g : Gb Ppu.Unit A) : R g (Gb.Hdma.speed_switch g) := by
  have p : R g (Gb.Hdma.enabled_in_period (Gb.Hdma.poll g)).1 :=
    W.trans (w_poll W g) (w_enabled W _)
  have mid : ∀ (k : Gb Ppu.Unit A) (b : Bool), R g k →
      R g (if b then Gb.Hdma.keep_prefetch k else k) := fun k b h => by
    split
    · exact W.trans h (w_keep_prefetch W k)
    · exact h
  have fin : ∀ (k : Gb Ppu.Unit A) (c : Bool) (x : Ratboy.Gb.Hdma), R g k →
      R g (if c then { k with hdma := x } else k) := fun k c x h => by
    split
    · exact W.trans h (by fr W)
    · exact h
  unfold Gb.Hdma.speed_switch
  exact fin _ _ _ (mid _ _ (W.trans p (by fr W)))

/-- After the CPU's clock: `R`, or `R` and then the speed switch of a stopped CPU. -/
def Done (R : Gb Ppu.Unit A → Gb Ppu.Unit A → Prop) (stopped : Prop) (g g' : Gb Ppu.Unit A) : Prop :=
  R g g' ∨ stopped ∧ ∃ h, R g h ∧ Flip h g'

theorem w_after_clock (W : Walk R) (g : Gb Ppu.Unit A) :
    Done R (g.cpu.phase = .stopped) g (Gb.Speed.after_clock g) := by
  unfold Gb.Speed.after_clock
  split
  · refine .inl ?_
    unfold Gb.Speed.after_running
    split
    · dsimp only
      split
      · refine W.trans (b := { g with switch_pause := g.switch_pause - 1, counter_reset_due := false })
          (by fr W) ?_
        exact w_reset_counter W _ true
      · fr W
    · fr W
  rename_i st
  have st : g.cpu.phase = .stopped := by simpa using st
  split
  · refine .inl ?_
    unfold Gb.Speed.after_paused
    dsimp only
    split <;> fr W
  split
  · exact .inl (w_refl W _)
  split
  · refine .inr ⟨st, Gb.Hdma.speed_switch (Gb.Speed.switch_counter g), ?_, ?_⟩
    · refine W.trans (b := Gb.Speed.switch_counter g) ?_ (w_speed_switch W _)
      unfold Gb.Speed.switch_counter
      split
      · fr W
      · exact w_reset_counter W g true
    · unfold Gb.Speed.switch_speed
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · refine .inl ?_
    unfold Gb.Speed.enter_stop_mode
    refine W.trans (w_reset_counter W g false) ?_
    exact W.trans (W.ppu _ _ (.set_stopped _ true)) (by fr W)

theorem w_ack_irq (W : Walk R) (S : Sync R) (g : Gb Ppu.Unit A) (m : UInt8) :
    R g (Clock.ack_irq g m) := by
  have s : ∀ (h : Gb Ppu.Unit A) (c : UInt32), R h (Clock.ack_serial h c) := fun h c => by
    unfold Clock.ack_serial
    dsimp only
    split
    · exact W.trans (W.serial h _ (fun _ => tick_fine { h.serial with left := 1 })) (by fr W)
    · exact w_refl W _
  have t : ∀ (h : Gb Ppu.Unit A) (c : UInt32), R h (Clock.ack_timer h c) := fun h c => by
    unfold Clock.ack_timer; dsimp only; frs W
  have e : ∀ k : Gb Ppu.Unit A, R k (if k.ppu_irq_hold != 0
      then { k with iflag := k.iflag ||| k.ppu_irq_hold, ppu_irq_hold := 0 } else k) := fun k => by
    split <;> fr W
  have u : ∀ (h k : Gb Ppu.Unit A), R h k →
      R h (Clock.take_ppu_irqs { k with ppu := PpuPort.sync_ahead k.ppu 2 }) := fun h k x =>
    W.trans x (W.trans (S k 2 (by decide)) (w_take W _))
  have v : ∀ h k : Gb Ppu.Unit A, R h k → R h
      { (if k.ppu_irq_hold != 0 then { k with iflag := k.iflag ||| k.ppu_irq_hold, ppu_irq_hold := 0 }
          else k) with
        iflag := (if k.ppu_irq_hold != 0
          then { k with iflag := k.iflag ||| k.ppu_irq_hold, ppu_irq_hold := 0 } else k).iflag &&& ~~~m } :=
    fun h k x => W.trans (W.trans x (e k)) (by fr W)
  unfold Clock.ack_irq
  exact v _ _ (u _ _ (W.trans (s _ _) (t _ _)))

theorem cpu_irq_cpu (g : Gb Ppu.Unit A) : (Clock.cpu_irq g).1.cpu = g.cpu := by
  have h : ∀ k : Gb Ppu.Unit A, (Gb.Hdma.halt_check k).cpu = k.cpu := fun k => by
    have p : (Gb.Hdma.enabled_in_period k).1.cpu = k.cpu := by
      unfold Gb.Hdma.enabled_in_period Gb.Hdma.hdma_period
      split <;> rfl
    unfold Gb.Hdma.halt_check
    split
    · rfl
    · dsimp only
      generalize Gb.Hdma.enabled_in_period k = q at p ⊢
      exact p
  unfold Clock.cpu_irq
  dsimp only
  split
  · exact h _
  · rfl

theorem w_complete (W : Walk R) (g : Gb Ppu.Unit A) (data : UInt8) (cm : Cpu) (j : Bool)
    (e : g.cpu = { cm with joypad_held := j })
    (ha : (∀ j d i, (Cpu.clock { cm with joypad_held := j } d i).irq_ack = none) ∨ Sync R) :
    Done R (Ratboy.Machine.Link.Flip.Capable cm) g (Clock.complete_cpu g data) := by
  have irq : R g (Clock.cpu_irq g).1 := by
    unfold Clock.cpu_irq
    dsimp only
    split
    · exact W.trans (b := { g with hdma := { g.hdma with no_irq := false } }) (by fr W)
        (w_check W _)
    · fr W
  have c : R g (Clock.clock_cpu g data) ∧
      ∃ i, (Clock.clock_cpu g data).cpu.irq_ack = (Cpu.clock g.cpu data i).irq_ack ∧
        (Clock.clock_cpu g data).cpu.phase = (Cpu.clock g.cpu data i).phase := by
    have k := cpu_irq_cpu g
    unfold Clock.clock_cpu
    dsimp only
    generalize Clock.cpu_irq g = q at irq k ⊢
    obtain ⟨h, l⟩ := q
    dsimp only at irq k ⊢
    unfold Clock.halt_prefetched
    split
    · exact ⟨W.trans irq (by fr W), l, by rw [k]; exact ⟨rfl, rfl⟩⟩
    · exact ⟨W.trans irq (by fr W), l, by rw [k]; exact ⟨rfl, rfl⟩⟩
  obtain ⟨c, i, ci, cp⟩ := c
  unfold Clock.complete_cpu
  generalize Clock.clock_cpu g data = h at c ci cp
  have a : R g (Clock.acknowledge h) ∧ (Clock.acknowledge h).cpu.phase = h.cpu.phase := by
    unfold Clock.acknowledge Cpu.ack
    dsimp only
    have base : R g { h with cpu := { h.cpu with irq_ack := none } } := W.trans c (by fr W)
    cases q : h.cpu.irq_ack with
    | none => exact ⟨base, rfl⟩
    | some m =>
      dsimp only
      have S : Sync R := by
        rcases ha with n | S
        · rw [ci, e] at q
          rw [n] at q
          cases q
        · exact S
      refine ⟨W.trans base (w_ack_irq W S _ _), ?_⟩
      have p : ∀ (k : Gb Ppu.Unit A) x, (Clock.ack_irq k x).cpu = k.cpu := fun k x =>
        (Ratboy.Machine.Reach.ack_irq_same k x).1
      rw [p]
  obtain ⟨a, ap⟩ := a
  rcases w_after_clock W (Clock.acknowledge h) with x | ⟨st, y, x, f⟩
  · exact .inl (W.trans a x)
  · refine .inr ⟨?_, y, W.trans a x, f⟩
    rw [ap, cp, e] at st
    exact Ratboy.Cpu.enters_stop { cm with joypad_held := j } _ _ st

/-! ## The CPU's M-cycle -/

theorem w_oam_bug (W : Walk R) (g : Gb Ppu.Unit A) (x : Cpu.Access) : R g (Clock.oam_bug g x) := by
  have b : ∀ (h : Gb Ppu.Unit A) (a : UInt16) (k : UInt8), R h { h with ppu := DmaPpu.oam_bug h.ppu a k } :=
    fun h a k => W.ppu h _ (.oam_bug _ _ _)
  unfold Clock.oam_bug Clock.oam_bug_access
  dsimp only
  repeat' split
  all_goals first
    | exact w_refl W _
    | exact b _ _ _
    | exact W.trans (b _ _ _) (b _ _ _)

theorem w_cpu_access (W : Walk R) (g : Gb Ppu.Unit A) (out : Gb.Output)
    (hw : ∀ a v, g.cpu.next = .write a v → Writes R ∧ Sync R)
    (ha : (∀ j d i, (Cpu.clock { g.cpu with joypad_held := j } d i).irq_ack = none) ∨ Sync R) :
    Done R (Ratboy.Machine.Link.Flip.Capable g.cpu) g (Clock.cpu_access g out).1 := by
  have pk := Ratboy.Machine.FlipKeep.accessed_k g out
  dsimp only at pk
  let h := Dma.«begin» (Clock.count_fetch g)
  let pre := h.hdma.prefetched && Cpu.at_fetch h.cpu
  let h2 := if pre then Clock.take_prefetch h else h
  have a : R g h2 := by
    have c : R g (Clock.count_fetch g) := by unfold Clock.count_fetch; frs W
    have x : R g h := W.trans c (w_begin W _)
    show R g (if pre then Clock.take_prefetch h else h)
    split
    · exact W.trans x (by unfold Clock.take_prefetch; fr W)
    · exact x
  have y : R h2 (Clock.access h2 (Cpu.pins g.cpu) pre out).1 := by
    unfold Clock.access
    cases q : Cpu.pins g.cpu with
    | read x =>
      dsimp only
      split
      · exact w_refl W _
      · exact w_cpu_read W _ _
    | write x v =>
      have k := hw x v q
      exact w_cpu_write W k.1 k.2 _ _ _ _
    | idle => exact w_refl W _
  have o : ∀ k : Gb Ppu.Unit A, R k (if k.config.model == .Dmg then Clock.oam_bug k (Cpu.pins g.cpu) else k) := by
    intro k
    split
    · exact w_oam_bug W _ _
    · exact w_refl W _
  have z := W.trans a (W.trans y (o _))
  have c := w_complete W
    (if (Clock.access h2 (Cpu.pins g.cpu) pre out).1.config.model == .Dmg
      then Clock.oam_bug (Clock.access h2 (Cpu.pins g.cpu) pre out).1 (Cpu.pins g.cpu)
      else (Clock.access h2 (Cpu.pins g.cpu) pre out).1)
    (Clock.access h2 (Cpu.pins g.cpu) pre out).2.1 g.cpu _ pk.1 ha
  show Done R _ g (Clock.complete_cpu
    (if (Clock.access h2 (Cpu.pins g.cpu) pre out).1.config.model == .Dmg
      then Clock.oam_bug (Clock.access h2 (Cpu.pins g.cpu) pre out).1 (Cpu.pins g.cpu)
      else (Clock.access h2 (Cpu.pins g.cpu) pre out).1)
    (Clock.access h2 (Cpu.pins g.cpu) pre out).2.1)
  rcases c with x | ⟨st, y, x, f⟩
  · exact .inl (W.trans z x)
  · exact .inr ⟨st, y, W.trans z x, f⟩

/-! ## The body -/

/-- The CPU as the M-cycle's access finds it. -/
def woken (g : Gb Ppu.Unit A) : Cpu := (Clock.dmg_early_wake (Clock.prologue g)).cpu

theorem w_stop_wake (W : Walk R) (g : Gb Ppu.Unit A) : R g (Gb.Speed.stop_wake g) := by
  unfold Gb.Speed.stop_wake
  split
  · exact W.trans (W.ppu g _ (.set_stopped _ false)) (by fr W)
  · exact w_refl W _

theorem w_prologue (W : Walk R) (g : Gb Ppu.Unit A) : R g (Clock.prologue g) := by
  unfold Clock.prologue joypad_update
  dsimp only
  refine W.trans ?_ (w_track W _)
  refine W.trans ?_ (w_stop_wake W _)
  fr W

theorem w_body (W : Walk R) (g : Gb Ppu.Unit A) (out : Gb.Output)
    (hw : ¬(Clock.prologue g).stall > 0 → ∀ a v, (woken g).next = .write a v → Writes R ∧ Sync R)
    (ha : (∀ j d i, (Cpu.clock { woken g with joypad_held := j } d i).irq_ack = none) ∨ Sync R) :
    Done R (Ratboy.Machine.Link.Flip.Capable (woken g)) g (Clock.m_cycle_body g out).1 := by
  have p := w_prologue W g
  rw [body_unfold]
  unfold woken at hw ha ⊢
  generalize Clock.prologue g = h at p hw ha ⊢
  split
  · exact .inl p
  split
  · exact .inl (W.trans p (W.trans (w_begin W h) (by fr W)))
  rename_i st
  have hw := hw st
  have w : R g (Clock.dmg_early_wake h) :=
    W.trans p (by unfold Clock.dmg_early_wake; dsimp only; frs W)
  generalize Clock.dmg_early_wake h = k at w hw ha ⊢
  split
  · exact .inl w
  rcases w_cpu_access W k out hw ha with x | ⟨st, y, x, f⟩
  · exact .inl (W.trans w x)
  · exact .inr ⟨st, y, W.trans w x, f⟩

end Ratboy.Quick.BodyWalk
