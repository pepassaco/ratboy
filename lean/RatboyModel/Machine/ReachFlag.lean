/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.ReachHalted
import RatboyModel.Machine.ReachBoot
/-! The PPU's copy of the CPU's halt flag matches the console between cycles
(`Quick.Assembly.tail g = g`): every powered M-cycle ends by setting it (`m_cycle_tail`), the
power line leaves what it is computed from alone, and at power-on both are false. -/

namespace Ratboy.Machine.Reach

open Ratboy.Gb Ratboy.Ppu Ratboy.Machine.Link

variable {A : Type} [MachineApu A]

/-- The PPU knows whether the CPU is held. -/
def FlagOk (g : Gb Ppu.Unit A) : Prop := g.ppu.ppu.cpu_halted = held g

theorem m_cycle_flag (g : Gb Ppu.Unit A) (out : Gb.Output) : FlagOk (Clock.m_cycle g out).1 := by
  have t : ∀ k : Gb Ppu.Unit A, FlagOk (Clock.m_cycle_tail k) := fun _ => rfl
  unfold Clock.m_cycle
  generalize Clock.m_cycle_body g out = q
  obtain ⟨h, o, ran⟩ := q
  exact t _

theorem cycle_flag (i : Input) (g : Gb Ppu.Unit A) (out : Gb.Output) (ok : FlagOk g) :
    FlagOk (Gb.cycle Clock.m_cycle g i out).1 := by
  let g0 : Gb Ppu.Unit A := { g with joypad := { g.joypad with buttons := i.buttons } }
  have c : Gb.cycle Clock.m_cycle g i out =
      (if (settle g0 i.power).2 then Clock.m_cycle (settle g0 i.power).1 out
        else (Gb.off_cycle (settle g0 i.power).1, out)) := by
    unfold Gb.cycle
    rfl
  have run : (settle g0 i.power).2 = i.power := by
    unfold settle
    cases g0.powered <;> cases i.power <;> rfl
  have off : ∀ h : Gb Ppu.Unit A, FlagOk h → FlagOk (Gb.off_cycle h) := fun h k => by
    have e : (Gb.off_cycle h).ppu = h.ppu ∧ (Gb.off_cycle h).cpu = h.cpu ∧
        (Gb.off_cycle h).switch_pause = h.switch_pause ∧ (Gb.off_cycle h).stop_mode = h.stop_mode := by
      unfold Gb.off_cycle
      rw [off_ticks_others 8 h]
      dsimp only
      split <;> exact ⟨rfl, rfl, rfl, rfl⟩
    unfold FlagOk held at k ⊢
    rw [e.1, e.2.1, e.2.2.1, e.2.2.2]
    exact k
  rw [c, run]
  cases p : i.power
  · simp only [Bool.false_eq_true, if_false]
    refine off _ ?_
    have s : (settle g0 false).1.ppu = g.ppu ∧ (settle g0 false).1.cpu = g.cpu ∧
        (settle g0 false).1.switch_pause = g.switch_pause ∧ (settle g0 false).1.stop_mode = g.stop_mode := by
      unfold settle
      cases g0.powered <;> exact ⟨rfl, rfl, rfl, rfl⟩
    unfold FlagOk held at ok ⊢
    rw [s.1, s.2.1, s.2.2.1, s.2.2.2]
    exact ok
  · simp only [if_true]
    exact m_cycle_flag _ _

/-! ## Power-on -/

private theorem flush_hlt (p : Core) (v : Video) : (Ppu.flush p v).1.cpu_halted = p.cpu_halted := by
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

private theorem dot_core_hlt (p : Core) (v : Video) : (Ppu.dot_core p v).1.cpu_halted = p.cpu_halted := by
  unfold Ppu.dot_core
  dsimp only
  split
  · split
    all_goals (split <;> rfl)
  · simp only [flush_hlt, apply_ite Core.cpu_halted, Render.update_hlt, refresh_ev_next_hlt,
      Lcd.update_hlt, ite_self]

private theorem h_dots (n : Nat) (p : Ppu) (v : Video) : (Ppu.Unit.dots n p v).cpu_halted = p.cpu_halted := by
  induction n generalizing p v with
  | zero => rfl
  | succ n ih =>
    have d : (Ppu.dot p v).1.cpu_halted = p.cpu_halted := by
      show (Ppu.dot p v).1.toCore.cpu_halted = p.toCore.cpu_halted
      rw [Ppu.dot_toCore, dot_core_hlt]
    show (Ppu.Unit.dots n (Ppu.dot p v).1 (Ppu.dot p v).2).cpu_halted = _
    rw [ih, d]

private theorem h_write (p : Ppu) (a : UInt16) (v : UInt8) : (Ppu.write p a v).cpu_halted = p.cpu_halted := by
  have k : (Ppu.refresh_ev_next (Lcd.cpu_write p.toCore a v)).cpu_halted = p.cpu_halted := by
    rw [refresh_ev_next_hlt, Lcd.cpu_write_hlt]
  unfold Ppu.write
  dsimp only
  split <;> exact k

/-- The halt flag of the concrete PPU's state. -/
private def hl (u : Ppu.Unit) : Bool := u.ppu.cpu_halted

private theorem hl_write (u : Ppu.Unit) (a : UInt16) (v : UInt8) : hl (PpuPort.write u a v) = hl u :=
  h_write u.ppu a v

private theorem hl_refreshed (q : Ppu) (p : Core) (h : q.cpu_halted = p.cpu_halted) :
    (Palette.refresh_palettes q.toCore).cpu_halted = p.cpu_halted := by
  rw [Palette.refresh_palettes_hlt]; exact h

private theorem hl_load_palettes (u : Ppu.Unit) (a b : ByteArray) : hl (PpuPort.load_palettes u a b) = hl u := by
  have go : ∀ (n i : Nat) (p : Ppu), (Ppu.load_palettes_go a b n i p).cpu_halted = p.cpu_halted := by
    intro n
    induction n with
    | zero => intro i p; rfl
    | succ n ih =>
      intro i p
      unfold Ppu.load_palettes_go
      dsimp only
      rw [ih]
      repeat' split
      all_goals rfl
  show (Ppu.load_palettes u.ppu a b).cpu_halted = u.ppu.cpu_halted
  unfold Ppu.load_palettes
  have k := go 64 0 u.ppu
  generalize Ppu.load_palettes_go a b 64 0 u.ppu = q at k ⊢
  exact hl_refreshed q u.ppu.toCore k

private theorem hl_load_extra (u : Ppu.Unit) (b : ByteArray) : hl (PpuPort.load_extra_oam u b) = hl u := by
  have go : ∀ (n i : Nat) (q : Ppu), (Ppu.load_extra_oam_go b n i q).cpu_halted = q.cpu_halted := by
    intro n
    induction n with
    | zero => intro i q; rfl
    | succ n ih =>
      intro i q
      unfold Ppu.load_extra_oam_go
      split
      · exact ih _ _
      · rfl
  show (Ppu.load_extra_oam u.ppu b).cpu_halted = u.ppu.cpu_halted
  unfold Ppu.load_extra_oam
  exact go _ _ _

private theorem hl_set_compat (u : Ppu.Unit) (on : Bool) : hl (PpuPort.set_compat u on) = hl u := by
  show (Ppu.set_compat u.ppu on).cpu_halted = u.ppu.cpu_halted
  unfold Ppu.set_compat
  have k := Palette.copy_cgb_palettes_to_dmg_hlt u.ppu.toCore
  generalize Palette.copy_cgb_palettes_to_dmg u.ppu.toCore = q at k ⊢
  split
  · exact k
  · rfl

private theorem hl_boot_lcd (u : Ppu.Unit) (n : Nat) : hl (PpuPort.boot_lcd u n) = hl u := by
  have sr : ∀ (x : Ppu) (on : Bool), (Ppu.set_render x on).cpu_halted = x.cpu_halted := fun x on => by
    unfold Ppu.set_render
    dsimp only
    split <;> rfl
  let q := Ppu.write (Ppu.set_render u.ppu false) 0xFF40 0x91
  have r : hl (PpuPort.boot_lcd u n) = (Ppu.Unit.dots n q Video.new).cpu_halted := sr _ _
  rw [r, h_dots]
  exact (h_write _ _ _).trans (sr _ _)

private theorem hl_palette (u : Ppu.Unit) (spec : UInt16) (index : UInt8) (colours : List UInt16) :
    hl (write_palette u spec index colours) = hl u := by
  unfold write_palette
  dsimp only
  generalize colours.zipIdx = l
  induction l generalizing u with
  | nil => rfl
  | cons c l ih =>
    rw [List.foldl_cons, ih, hl_write, hl_write, hl_write, hl_write]

private theorem hl_boot_ppu (g : Gb Ppu.Unit A) (c : BootChoice) (dmg : Bool) :
    hl (boot_ppu g c dmg).ppu = hl g.ppu := by
  unfold boot_ppu
  dsimp only
  rw [hl_boot_lcd]
  split
  · rw [hl_write, hl_write, hl_palette, hl_palette, hl_palette, hl_write]
    exact hl_write _ _ _
  · exact hl_write _ _ _

private theorem hl_post_boot (g : Gb Ppu.Unit A) : hl (post_boot g).ppu = hl g.ppu := by
  have s : ∀ (x : Gb Ppu.Unit A) (b : Bool) (c : BootChoice), (boot_start x b c).ppu = x.ppu :=
    fun x b c => by unfold boot_start; dsimp only; repeat' split
                    all_goals rfl
  have cl : ∀ x : Gb Ppu.Unit A, hl (boot_clear x).ppu = hl x.ppu := fun x => by
    unfold boot_clear
    dsimp only
    exact (hl_load_palettes _ _ _).trans rfl
  have m : ∀ (x : Gb Ppu.Unit A) (b : Bool) (t : UInt8), hl (boot_memory x b t).ppu = hl x.ppu :=
    fun x b t => by unfold boot_memory; dsimp only; rfl
  have f : ∀ (x : Gb Ppu.Unit A) (b : Bool) (c : BootChoice), hl (boot_finish x b c).ppu = hl x.ppu := by
    intro x b c
    have k : (boot_finish x b c).ppu =
        PpuPort.set_compat x.ppu (x.config.is_cgb && x.key0 &&& 0x04 != 0) := by
      unfold boot_finish; dsimp only; repeat' split
      all_goals rfl
    rw [k]
    exact hl_set_compat _ _
  unfold post_boot
  dsimp only
  rw [f, hl_boot_ppu, m]
  split
  · rw [cl, s]
  · rw [s]

private theorem hl_apply_io (g : Gb Ppu.Unit A) (init : InitData) : hl (apply_io g init).ppu = hl g.ppu := by
  have f : ∀ (l : List UInt16) (p : Ppu.Unit),
      hl (l.foldl (fun p a => PpuPort.write p a (init.io.get! (a &&& 0xFF).toNat)) p) = hl p := by
    intro l
    induction l with
    | nil => intro p; rfl
    | cons a l ih => intro p; rw [List.foldl_cons, ih, hl_write]
  have io : ∀ h : Gb Ppu.Unit A, hl (apply_io_ppu h init).ppu = hl h.ppu := by
    intro h
    unfold apply_io_ppu
    dsimp only
    split
    · exact (hl_load_palettes _ _ _).trans (f _ _)
    · exact f _ _
  unfold apply_io
  dsimp only
  exact io _

private theorem hl_fresh_ppu (cgb : Bool) (init : InitData) : hl (fresh_ppu cgb init) = false := by
  have z : hl (PpuPort.power_on cgb : Ppu.Unit) = false := by
    show (Ppu.power_on cgb).cpu_halted = false
    unfold Ppu.power_on Ppu.with_chip
    dsimp only
    refine (Palette.power_on_palettes_hlt _).trans ?_
    rfl
  unfold fresh_ppu
  dsimp only
  have o : ∀ (u : Ppu.Unit) (b : ByteArray), hl (PpuPort.set_oam u b) = hl u := fun _ _ => rfl
  have v : ∀ (u : Ppu.Unit) (b : ByteArray), hl (PpuPort.set_vram u b) = hl u := fun _ _ => rfl
  rw [hl_load_extra, o, v]
  exact z

private theorem started_hl (g : Gb Ppu.Unit A) (init : InitData) (has : Bool) (h : hl g.ppu = false) :
    hl (if !has then post_boot (apply_io g init) else apply_io g init).ppu = false := by
  cases has
  · exact (hl_post_boot _).trans ((hl_apply_io _ _).trans h)
  · exact (hl_apply_io _ _).trans h

private theorem post_boot_phase (g : Gb Ppu.Unit A) : (post_boot g).cpu.phase = .fetch := by
  have s : ∀ (x : Gb Ppu.Unit A) (b : Bool) (c : BootChoice), (boot_start x b c).cpu.phase = .fetch :=
    fun x b c => by unfold boot_start; rfl
  have cl : ∀ x : Gb Ppu.Unit A, (boot_clear x).cpu = x.cpu := fun x => by unfold boot_clear; dsimp only
  have m : ∀ (x : Gb Ppu.Unit A) (b : Bool) (t : UInt8), (boot_memory x b t).cpu = x.cpu :=
    fun x b t => by unfold boot_memory; dsimp only
  have v : ∀ (x : Gb Ppu.Unit A) (c : BootChoice) (b : Bool), (boot_ppu x c b).cpu = x.cpu :=
    fun x c b => by unfold boot_ppu; dsimp only
  have f : ∀ (x : Gb Ppu.Unit A) (b : Bool) (c : BootChoice), (boot_finish x b c).cpu = x.cpu :=
    fun x b c => by unfold boot_finish; dsimp only; repeat' split
                    all_goals rfl
  unfold post_boot
  dsimp only
  rw [f, v, m]
  split
  · rw [cl]; exact s _ _ _
  · exact s _ _ _

private theorem started_phase (g : Gb Ppu.Unit A) (init : InitData) (has : Bool)
    (h : g.cpu.phase = .fetch) :
    (if !has then post_boot (apply_io g init) else apply_io g init).cpu.phase = .fetch := by
  cases has
  · exact post_boot_phase _
  · have e : (apply_io g init).cpu = g.cpu := by unfold apply_io apply_io_ppu; rfl
    show (apply_io g init).cpu.phase = .fetch
    rw [e]; exact h

set_option maxRecDepth 100000 in
private theorem fresh_phase (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn)
    (counters : Counters) :
    (fresh cart boot init config counters : Gb Ppu.Unit A).cpu.phase = .fetch := by
  unfold fresh
  dsimp only
  refine started_phase _ init _ ?_
  rfl

private theorem held_of_fetch (g : Gb Ppu.Unit A) (h : g.cpu.phase = .fetch) : held g = false := by
  unfold held
  rw [h]
  rfl

set_option maxRecDepth 100000 in
theorem fresh_flag (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn)
    (counters : Counters) : FlagOk (fresh cart boot init config counters : Gb Ppu.Unit A) := by
  unfold FlagOk
  rw [held_of_fetch _ (fresh_phase cart boot init config counters)]
  show hl (fresh cart boot init config counters : Gb Ppu.Unit A).ppu = false
  unfold fresh
  dsimp only
  refine started_hl _ init _ ?_
  have k := hl_fresh_ppu config.is_cgb init
  generalize (fresh_ppu config.is_cgb init : Ppu.Unit) = p0 at k ⊢
  exact k

theorem power_on_flag (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn) :
    FlagOk (Gb.power_on cart boot init config : Gb Ppu.Unit A) :=
  fresh_flag _ _ _ _ _

#print axioms cycle_flag
#print axioms power_on_flag

end Ratboy.Machine.Reach
