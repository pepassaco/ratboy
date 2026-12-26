/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.LinkRealApu
import RatboyModel.Machine.LinkCycle
import RatboyModel.Machine.Frame
/-! # An invariant of the sound unit is an invariant of the machine

`ApuClosed W`: `W` holds of the sound unit as power comes up and is kept by every operation the
console applies to it. Then `Gb::cycle` keeps `W g.apu` (`cycle_apu`, with any output so far) and
`W` holds at power-on (`power_on_apu`). The powered M-cycle is taken through its specification
(`m_cycle_link`) and the chip-change theorem (`Nat.GbCycle_m_cycle`) with the sound unit's states
restricted to `W` (`Sub W`). -/

namespace Ratboy.Machine.Reach

open Ratboy.Gb Ratboy.Machine.Link RatboyModel.Spec

variable {P A : Type} [MachinePpu P] [MachineApu A]

/-- `W` holds as power comes up and every operation the console applies keeps it. -/
structure ApuClosed (W : A → Prop) : Prop where
  power_on : ∀ config wave, W (ApuPort.power_on config wave)
  handover : ∀ a e c, W a → W (ApuPort.boot_handover_after a e c)
  write : ∀ a addr v, W a → W (ApuPort.write a addr v)
  div_reset : ∀ a, W a → W (ApuPort.div_reset a)
  tick : ∀ a, W a → W (ClockApu.tick a)
  speed : ∀ a b, W a → W (ClockApu.set_double_speed a b)

/-- The sound unit's states where `W` holds. -/
abbrev Sub (W : A → Prop) := { a : A // W a }

/-- The console's operations on them. -/
def subOps {W : A → Prop} (C : ApuClosed W) : GbMachine.GbApuOps (Sub W) :=
  { tick := fun a => ⟨ClockApu.tick a.1, C.tick _ a.2⟩
    read := fun a addr => (apuOf A).read a.1 addr
    write := fun a addr v => ⟨(apuOf A).write a.1 addr v, C.write _ _ _ a.2⟩
    div_reset := fun a => ⟨ApuPort.div_reset a.1, C.div_reset _ a.2⟩
    set_double_speed := fun a on => ⟨ClockApu.set_double_speed a.1 on, C.speed _ _ a.2⟩
    pcm12 := fun a => (apuOf A).pcm12 a.1
    pcm34 := fun a => (apuOf A).pcm34 a.1 }

theorem subAgrees {W : A → Prop} (C : ApuClosed W) :
    Nat.Agrees (Subtype.val : Sub W → A) (subOps C) (apuOf A) :=
  { tick := fun _ => rfl, read := fun _ _ => rfl, write := fun _ _ _ => rfl, div_reset := fun _ => rfl,
    set_double_speed := fun _ _ => rfl, pcm12 := fun _ => rfl, pcm34 := fun _ => rfl }

/-- **The powered M-cycle keeps `W`**, with any output so far. -/
theorem m_cycle_apu {W : A → Prop} (C : ApuClosed W) (g : Gb P A) (out : Gb.Output)
    (b : SerialBound g.serial) (h : W g.apu) : W (Clock.m_cycle g out).1.apu := by
  haveI := subAgrees C
  have k := m_cycle_link g out b
  let s : GbMachine.GbCore P (Sub W) := Nat.mapC id (fun _ => (⟨g.apu, h⟩ : Sub W)) (absG g)
  have e : absG g = Nat.mapC id Subtype.val s := rfl
  have m := Nat.GbCycle_m_cycle (f := (id : P → P)) (h := (Subtype.val : Sub W → A))
    (xA := portOf P) (xB := portOf P) (cA := coreOf P) (cB := coreOf P) (oA := subOps C) (oB := apuOf A) s
  rw [← e] at m
  have a : (Clock.m_cycle g out).1.apu = (absG (Clock.m_cycle g out).1).apu := rfl
  rw [a, k, m]
  exact (GbCycle.m_cycle (portOf P) (coreOf P) (subOps C) s).apu.2

/-- **The M-cycle body keeps `W`**, with any output so far. -/
theorem body_apu {W : A → Prop} (C : ApuClosed W) (g : Gb P A) (out : Gb.Output) (h : W g.apu) :
    W (Clock.m_cycle_body g out).1.apu := by
  haveI := subAgrees C
  have k := (body_link g out).1
  let s : GbMachine.GbCore P (Sub W) := Nat.mapC id (fun _ => (⟨g.apu, h⟩ : Sub W)) (absG g)
  have e : absG g = Nat.mapC id Subtype.val s := rfl
  have m := Nat.GbCycle_body_after (f := (id : P → P)) (h := (Subtype.val : Sub W → A))
    (xA := portOf P) (xB := portOf P) (cA := coreOf P) (cB := coreOf P) (oA := subOps C) (oB := apuOf A) s
  rw [← e] at m
  have a : (Clock.m_cycle_body g out).1.apu = (absG (Clock.m_cycle_body g out).1).apu := rfl
  rw [a, k, m]
  exact (GbCycle.body_after (portOf P) (coreOf P) (subOps C) s).apu.2

theorem off_ticks_apu (n : Nat) (g : Gb P A) : (off_ticks n g).apu = g.apu := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih => exact ih (off_tick g)

theorem off_cycle_apu (g : Gb P A) : (off_cycle g).apu = g.apu := by
  rw [← off_ticks_apu 8 g]
  unfold off_cycle
  generalize off_ticks 8 g = x
  dsimp only
  split <;> rfl

/-- `W` as power comes up. -/
theorem fresh_apu {W : A → Prop} (C : ApuClosed W) (cart : Cart.Cart) (boot : ByteArray)
    (init : InitData) (config : PowerOn) (c : Counters) : W (fresh cart boot init config c : Gb P A).apu := by
  have io : ∀ (x : Gb P A) (i : InitData), (apply_io x i).apu = x.apu :=
    fun x i => by unfold apply_io apply_io_ppu; rfl
  have pb : ∀ x : Gb P A, W x.apu → W (post_boot x).apu := by
    intro x hx
    have s : ∀ (y : Gb P A) (b : Bool) (c : BootChoice), (boot_start y b c).apu = y.apu :=
      fun y b c => by unfold boot_start; dsimp only; repeat' split
                      all_goals rfl
    have cl : ∀ y : Gb P A, (boot_clear y).apu = y.apu := fun y => by
      unfold boot_clear; dsimp only
    have m : ∀ (y : Gb P A) (b : Bool) (t : UInt8), (boot_memory y b t).apu = y.apu :=
      fun y b t => by unfold boot_memory; dsimp only; repeat' split
                      all_goals rfl
    have v : ∀ (y : Gb P A) (c : BootChoice) (b : Bool), (boot_ppu y c b).apu = y.apu :=
      fun y c b => by unfold boot_ppu; dsimp only; repeat' split
                      all_goals rfl
    have f : ∀ (y : Gb P A) (b : Bool) (c : BootChoice),
        (boot_finish y b c).apu = ApuPort.boot_handover_after y.apu (c.extra_t + agb_t y.config.is_agb)
          (c.chime_t + agb_t y.config.is_agb) :=
      fun y b c => by unfold boot_finish; dsimp only; repeat' split
                      all_goals rfl
    unfold post_boot
    dsimp only
    rw [f, v, m]
    refine C.handover _ _ _ ?_
    split
    · rw [cl, s]; exact hx
    · rw [s]; exact hx
  unfold fresh
  dsimp only
  split
  · exact pb _ (by rw [io]; exact C.power_on _ _)
  · rw [io]; exact C.power_on _ _

theorem power_up_apu {W : A → Prop} (C : ApuClosed W) (g : Gb P A) : W (power_up g).apu := by
  unfold power_up
  exact fresh_apu C _ _ _ _ _

/-- **`W` at power-on.** -/
theorem power_on_apu {W : A → Prop} (C : ApuClosed W) (cart : Cart.Cart) (boot : ByteArray)
    (init : InitData) (config : PowerOn) : W (Gb.power_on cart boot init config : Gb P A).apu :=
  fresh_apu C _ _ _ _ _

/-- **`Gb::cycle` keeps `W`**, with any output so far. -/
theorem cycle_apu {W : A → Prop} (C : ApuClosed W) (g : Gb P A) (i : Input) (out : Gb.Output)
    (b : SerialBound g.serial) (h : W g.apu) : W (Gb.cycle Clock.m_cycle g i out).1.apu := by
  let y : Gb P A := { g with joypad := { g.joypad with buttons := i.buttons } }
  have hs : W (settle y i.power).1.apu ∧ SerialBound (settle y i.power).1.serial := by
    unfold settle
    split
    · split
      · exact ⟨h, b⟩
      · exact ⟨h, b⟩
    · split
      · exact ⟨h, b⟩
      · exact ⟨power_up_apu C y, Link.power_up_bounded y⟩
  unfold Ratboy.Gb.cycle
  dsimp only
  show W (match settle y i.power with
    | (gb, run) => if run = true then Clock.m_cycle gb out else (off_cycle gb, out)).1.apu
  generalize settle y i.power = q at hs ⊢
  obtain ⟨k, run⟩ := q
  dsimp only at hs ⊢
  split
  · exact m_cycle_apu C k out hs.2 hs.1
  · show W (off_cycle k).apu
    rw [off_cycle_apu]; exact hs.1


end Ratboy.Machine.Reach
