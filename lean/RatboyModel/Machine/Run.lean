/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine
import RatboyModel.Gb.ConsoleTheorems
/-! # Whole-machine runs: determinism and hard reset

Theorems about `Machine.cycle` iterated over inputs, for every PPU and APU.

- **Determinism** (`steps_congr`, `outputs_congr`, `run_append`): the state after `n` M-cycles,
  and the outputs on the way, are a function of the starting state and the first `n` inputs.
- **Hard reset by the power line** (`power_cycle_eq`, `power_cycle_forgets`,
  `power_cycle_keeps_battery_ram`): a run with the power line low for `n + 1` M-cycles and then
  high is, at its first powered M-cycle, a fresh console (`power::fresh`, as `Gb::power_on` builds
  it) on the same cartridge, power-cycled, whose crystal ran through the off time; only the tick
  phase, `blank_lcd` (which decides only the picture) and the host counters carry over. So two
  consoles with the same files and the same cartridge battery RAM and RTC are identical after it,
  whatever their volatile state was. The cartridge's battery RAM survives it. -/

namespace Ratboy.Machine

open Ratboy.Gb Ratboy.Cart

variable {P A : Type} [MachinePpu P] [MachineApu A]
set_option linter.unusedSectionVars false

/-! ## Determinism -/

/-- The outputs of `n` M-cycles of `steps`. -/
def trace (inputs : Nat → Input) : Nat → Gb P A → List Output
  | 0, _ => []
  | n + 1, gb => (cycle gb (inputs 0)).2 :: trace (fun k => inputs (k + 1)) n (cycle gb (inputs 0)).1

/-- **Determinism.** The state after `n` M-cycles depends only on the starting state and the first
`n` inputs. -/
theorem steps_congr (f g : Nat → Input) (n : Nat) (h : ∀ k, k < n → f k = g k) (s : Gb P A) :
    steps f n s = steps g n s := by
  induction n generalizing f g s with
  | zero => rfl
  | succ n ih =>
    simp only [steps]
    rw [h 0 (Nat.zero_lt_succ n)]
    exact ih _ _ (fun k hk => h (k + 1) (Nat.succ_lt_succ hk)) _

/-- The outputs of the first `n` M-cycles depend only on the starting state and the first `n`
inputs. -/
theorem outputs_congr (f g : Nat → Input) (n : Nat) (h : ∀ k, k < n → f k = g k) (s : Gb P A) :
    trace f n s = trace g n s := by
  induction n generalizing f g s with
  | zero => rfl
  | succ n ih =>
    simp only [trace]
    rw [h 0 (Nat.zero_lt_succ n)]
    rw [ih _ _ (fun k hk => h (k + 1) (Nat.succ_lt_succ hk))]

theorem steps_add (f : Nat → Input) (m n : Nat) (s : Gb P A) :
    steps f (m + n) s = steps (fun k => f (k + m)) n (steps f m s) := by
  induction m generalizing f s with
  | zero => simp [steps]
  | succ m ih =>
    rw [Nat.add_right_comm]
    simp only [steps]
    rw [ih]
    simp only [Nat.add_right_comm _ m 1, Nat.add_assoc, Nat.add_comm 1 m]

theorem run_append (s : Gb P A) (is js : List Input) : run s (is ++ js) = run (run s is) js := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih => exact ih _

/-- A movie is `steps` with its inputs. -/
theorem run_eq_steps (s : Gb P A) (is : List Input) :
    run s is = steps (fun k => is.getD k {}) is.length s := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih => simp only [run, steps, List.length_cons, List.getD_cons_zero]; rw [ih]; rfl

/-- The state after a prefix of a movie does not depend on the rest of it. -/
theorem run_take (s : Gb P A) (is js : List Input) (n : Nat) (h : is.take n = js.take n) :
    run s (is.take n) = run s (js.take n) := by rw [h]

/-! ## The power line -/

theorem cycle_fst (gb : Gb P A) (i : Input) :
    (cycle gb i).1 = (Ratboy.Gb.cycle Clock.m_cycle gb i {}).1 := rfl

/-- `Machine.run` with the power line low is lean-console's `run_off`. -/
theorem run_off_eq (b : UInt8) (n : Nat) (gb : Gb P A) :
    run gb (List.replicate n { buttons := b, power := false }) = run_off Clock.m_cycle b n gb := by
  induction n generalizing gb with
  | zero => rfl
  | succ n ih => exact ih _

/-- What the off time and `power_up` read. -/
structure OffView (P A : Type) where
  cart : Cart
  boot : ByteArray
  init : InitData
  config : PowerOn
  counters : Counters
  tick_phase : UInt8
  blank_lcd : Bool
  lcd_off_dots : UInt32
  powered : Bool

def offView (gb : Gb P A) : OffView P A :=
  ⟨gb.cart, gb.boot, gb.init, gb.config, gb.counters, gb.tick_phase, gb.blank_lcd,
    gb.lcd_off_dots, gb.powered⟩

theorem offView_off_tick {g1 g2 : Gb P A} (h : offView g1 = offView g2) :
    offView (off_tick g1) = offView (off_tick g2) := by
  simp only [offView, OffView.mk.injEq] at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  simp only [off_tick, h1, h2, h3, h4, h5, h6, h7, h8, h9, and_self]

theorem offView_off_ticks (n : Nat) {g1 g2 : Gb P A} (h : offView g1 = offView g2) :
    offView (off_ticks n g1) = offView (off_ticks n g2) := by
  induction n generalizing g1 g2 with
  | zero => exact h
  | succ n ih => exact ih (offView_off_tick h)

theorem offView_off_cycle {g1 g2 : Gb P A} (h : offView g1 = offView g2) :
    offView (off_cycle g1) = offView (off_cycle g2) := by
  have k := offView_off_ticks 8 h
  unfold off_cycle
  generalize off_ticks 8 g1 = a at k
  generalize off_ticks 8 g2 = b at k
  simp only [offView, OffView.mk.injEq] at k ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := k
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9]
  split <;> simp_all

theorem offView_run_off (b : UInt8) (n : Nat) {g1 g2 : Gb P A} (h : offView g1 = offView g2)
    (hp : g1.powered = false) : offView (run_off Clock.m_cycle b n g1) =
      offView (run_off Clock.m_cycle b n g2) := by
  induction n generalizing g1 g2 with
  | zero => exact h
  | succ n ih =>
    have hp2 : g2.powered = false := by
      have := congrArg OffView.powered h; simp only [offView] at this; rw [← this, hp]
    have e : ∀ g : Gb P A, g.powered = false →
        (Ratboy.Gb.cycle Clock.m_cycle g { buttons := b, power := false } {}).1 =
          off_cycle { g with joypad := { g.joypad with buttons := b } } := by
      intro g hg; simp [Ratboy.Gb.cycle, settle, hg]
    show offView (run_off Clock.m_cycle b n _) = offView (run_off Clock.m_cycle b n _)
    rw [e g1 hp, e g2 hp2]
    refine ih (offView_off_cycle ?_) ?_
    · simpa [offView] using h
    · have := (off_cycle_off ({ g1 with joypad := { g1.joypad with buttons := b } } : Gb P A)).powered
      rw [this]; exact hp

/-- The console as the power line goes low (`power::settle`). -/
def cutState (b : UInt8) (gb : Gb P A) : Gb P A :=
  { gb with joypad := { gb.joypad with buttons := b }, powered := false, cart := gb.cart.power_cycle,
            lcd_off_dots := 0 }

/-- The M-cycle in which the power line goes low, from a powered console. -/
theorem cut_eq (b : UInt8) (gb : Gb P A) (hp : gb.powered = true) :
    (cycle gb { buttons := b, power := false }).1 = off_cycle (cutState b gb) := by
  simp [cycle, Ratboy.Gb.cycle, settle, hp, cutState]

/-- At the end of an off time of `n + 1` M-cycles: the power is off, the cartridge was
power-cycled and then only ticked, and the files and configuration are the same. -/
theorem off_time (b : UInt8) (n : Nat) (gb : Gb P A) (hp : gb.powered = true) :
    (run_off Clock.m_cycle b (n + 1) gb).powered = false ∧
      CartTicked gb.cart.power_cycle (run_off Clock.m_cycle b (n + 1) gb).cart ∧
      (run_off Clock.m_cycle b (n + 1) gb).boot = gb.boot ∧
      (run_off Clock.m_cycle b (n + 1) gb).init = gb.init ∧
      (run_off Clock.m_cycle b (n + 1) gb).config = gb.config := by
  have k := off_cycle_off (cutState b gb)
  have r := run_off_off Clock.m_cycle b n (off_cycle (cutState b gb)) k.powered
  have gdef : run_off Clock.m_cycle b (n + 1) gb =
      run_off Clock.m_cycle b n (off_cycle (cutState b gb)) := by
    show run_off Clock.m_cycle b n (Ratboy.Gb.cycle Clock.m_cycle gb _ {}).1 = _
    rw [← cycle_fst, cut_eq b gb hp]
  rw [gdef]
  exact ⟨r.powered.trans k.powered, k.cart.trans r.cart, r.boot.trans k.boot,
    r.init.trans k.init, r.config.trans k.config⟩

/-- The power-off M-cycles leave the PPU as it was. -/
theorem run_off_ppu (b : UInt8) (n : Nat) (gb : Gb P A) (hp : gb.powered = true) :
    (run_off Clock.m_cycle b (n + 1) gb).ppu = gb.ppu := by
  have k := off_cycle_off (cutState b gb)
  have r := run_off_off Clock.m_cycle b n (off_cycle (cutState b gb)) (k.powered.trans rfl)
  show (run_off Clock.m_cycle b n (Ratboy.Gb.cycle Clock.m_cycle gb _ {}).1).ppu = _
  rw [← cycle_fst, cut_eq b gb hp]
  exact r.ppu.trans k.ppu

/-- The state when the power line is high again after `n + 1` M-cycles low, before the M-cycle
runs (`off_and_on`), is `power_up` of the console at the end of the off time. -/
theorem off_and_on_eq (b : UInt8) (n : Nat) (gb : Gb P A) (hp : gb.powered = true) :
    off_and_on Clock.m_cycle b n gb = power_up (run_off Clock.m_cycle b (n + 1) gb) := by
  have off := (off_time b n gb hp).1
  unfold off_and_on
  generalize run_off Clock.m_cycle b (n + 1) gb = g at off
  simp [settle, off]

/-- **Hard reset by the power line, end to end.** A powered console; the power line is low for
`n + 1` M-cycles (any buttons) and high again. The M-cycle that follows starts from `fresh` (what
`Gb::power_on` builds) on the cartridge power-cycled after its crystal ran through the off time
(`CartTicked`), with the same files and configuration; only the tick phase, `blank_lcd`, the
picture (`carry_output` of the PPU before the cut) and the host counters carry over. -/
theorem power_cycle_eq (b b' : UInt8) (n : Nat) (gb : Gb P A) (hp : gb.powered = true) :
    ∃ (c : Cart) (cn : Counters) (tp : UInt8) (bl : Bool),
      CartTicked gb.cart.power_cycle c ∧
      run gb (List.replicate (n + 1) { buttons := b, power := false } ++
          [{ buttons := b', power := true }]) =
        (Clock.m_cycle { (fresh c.power_cycle gb.boot gb.init gb.config cn : Gb P A) with
            tick_phase := tp, blank_lcd := bl,
            ppu := PpuPort.carry_output
              (fresh c.power_cycle gb.boot gb.init gb.config cn : Gb P A).ppu gb.ppu } {}).1 := by
  obtain ⟨off, t, eb, ei, ec⟩ := off_time b n gb hp
  have ep := run_off_ppu b n gb hp
  generalize hg : run_off Clock.m_cycle b (n + 1) gb = g at off t eb ei ec ep
  refine ⟨g.cart, { g.counters with resets := g.counters.resets + 1 }, g.tick_phase, g.blank_lcd,
    t, ?_⟩
  rw [run_append, run_off_eq, hg]
  show (cycle g { buttons := b', power := true }).1 = _
  rw [cycle_fst]
  simp only [Ratboy.Gb.cycle, settle, off, Bool.false_eq_true, if_false, Bool.not_true, power_up,
    eb, ei, ec, ep, if_true]

/-- **Two consoles that differ only in volatile state are identical after a power cycle by the
power line**: same files, configuration, host counters, tick phase, `blank_lcd` and picture (`hv`:
the PPUs agree on what `carry_output` keeps), and the same cartridge once power-cycled (battery
RAM, RTC, mapper reset). -/
theorem power_cycle_forgets (b b' : UInt8) (n : Nat) (g1 g2 : Gb P A)
    (hp1 : g1.powered = true) (hp2 : g2.powered = true)
    (hc : g1.cart.power_cycle = g2.cart.power_cycle) (hb : g1.boot = g2.boot)
    (hi : g1.init = g2.init) (hg : g1.config = g2.config) (hn : g1.counters = g2.counters)
    (ht : g1.tick_phase = g2.tick_phase) (hl : g1.blank_lcd = g2.blank_lcd)
    (hv : ∀ p : P, PpuPort.carry_output p g1.ppu = PpuPort.carry_output p g2.ppu) :
    run g1 (List.replicate (n + 1) { buttons := b, power := false } ++
        [{ buttons := b', power := true }]) =
      run g2 (List.replicate (n + 1) { buttons := b, power := false } ++
        [{ buttons := b', power := true }]) := by
  have v : offView (run_off Clock.m_cycle b (n + 1) g1) =
      offView (run_off Clock.m_cycle b (n + 1) g2) := by
    show offView (run_off Clock.m_cycle b n (Ratboy.Gb.cycle Clock.m_cycle g1 _ {}).1) =
      offView (run_off Clock.m_cycle b n (Ratboy.Gb.cycle Clock.m_cycle g2 _ {}).1)
    rw [← cycle_fst, ← cycle_fst, cut_eq b g1 hp1, cut_eq b g2 hp2]
    refine offView_run_off b n (offView_off_cycle ?_) (off_cycle_off _).powered
    simp [offView, cutState, hc, hb, hi, hg, hn, ht, hl]
  have off1 := (off_time b n g1 hp1).1
  have off2 := (off_time b n g2 hp2).1
  have p1 := run_off_ppu b n g1 hp1
  have p2 := run_off_ppu b n g2 hp2
  rw [run_append, run_append, run_off_eq, run_off_eq]
  show (cycle _ _).1 = (cycle _ _).1
  rw [cycle_fst, cycle_fst]
  generalize run_off Clock.m_cycle b (n + 1) g1 = a at v off1 p1
  generalize run_off Clock.m_cycle b (n + 1) g2 = c at v off2 p2
  simp only [offView, OffView.mk.injEq] at v
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, -, -⟩ := v
  simp only [Ratboy.Gb.cycle, settle, off1, off2, Bool.false_eq_true, if_false, Bool.not_true,
    power_up, v1, v2, v3, v4, v5, v6, v7, p1, p2, hv, if_true]

/-- The cartridge's battery RAM survives a power cycle by the power line, end to end. -/
theorem power_cycle_keeps_battery_ram (b : UInt8) (n : Nat) (gb : Gb P A) (hp : gb.powered = true)
    (hb : gb.cart.battery = true) : (off_and_on Clock.m_cycle b n gb).cart.ram = gb.cart.ram :=
  off_and_on_ram Clock.m_cycle b n gb hp hb

end Ratboy.Machine
