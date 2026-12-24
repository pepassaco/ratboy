/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Cpu.Run
import RatboyModel.Cpu.KernelRfl
/-! Interrupt dispatch, the EI delay and HALT (https://gbdev.io/pandocs/Interrupts.html,
https://gbdev.io/pandocs/halt.html; mooneye intr_timing, ei_timing, halt_ime0_ei). -/

namespace Ratboy.Cpu

/-- An interrupt request that IE lets through. -/
def Irq.any (i : Irq) : Prop := i.pending &&& 0x1F ≠ 0

/-- A fetch cycle with IME set and a request pending starts the dispatch. -/
theorem fetch_dispatches (c : Cpu) (d : UInt8) (i : Irq) (h : c.phase = .fetch)
    (hi : c.ime = true) (hp : i.any) : clock c d i = int_begin c := by
  have hp' : (i.pending &&& 0x1F != 0) = true := by simpa [Irq.any] using hp
  simp [clock, h, fetch_done, fetch_with, hi, hp']

/-- A fetch cycle without both starts the instruction in the byte read. -/
theorem fetch_executes (c : Cpu) (d : UInt8) (i : Irq) (h : c.phase = .fetch)
    (hn : (c.ime && i.pending &&& 0x1F != 0) = false) :
    clock c d i = exec (start_instr c d) d i := by
  simp only [clock, h, fetch_done, fetch_with, hn, Bool.false_eq_true, ↓reduceIte, exec]

/-- The address dispatch pushes: PC, or the HALT itself after the HALT bug. -/
def returnAddress (c : Cpu) : UInt16 := if c.halt_bug then c.pc - 1 else c.pc

/-- **Interrupt dispatch takes five M-cycles**: the discarded fetch, two internal cycles, and the
two pushes of the return address. IME is off from the first; the fetch at the vector follows the
fifth, with SP two lower. The vector itself is chosen by `acknowledge` in the last cycle. -/
theorem dispatch_five_cycles (c : Cpu) (ds : Nat → UInt8) (irqs : Nat → Irq)
    (h : c.phase = .fetch) (hi : c.ime = true) (hp : (irqs 0).any) :
    let s := run c ds irqs
    (s 1).phase = .interrupt ∧ (s 2).phase = .interrupt ∧ (s 3).phase = .interrupt ∧
    (s 4).phase = .interrupt ∧ (s 5).phase = .fetch ∧
    pins (s 1) = .idle ∧ pins (s 2) = .idle ∧
    pins (s 3) = .write (c.sp - 1) (hi8 (returnAddress c)) ∧
    pins (s 4) = .write (c.sp - 1 - 1) (lo8 (returnAddress c)) ∧
    pins (s 5) = .read (s 5).pc ∧ (s 5).sp = c.sp - 1 - 1 ∧ (s 5).ime = false ∧
    (s 1).ime = false := by
  have e1 : run c ds irqs 1 = int_begin c := by
    simp only [run]
    exact fetch_dispatches c _ _ h hi hp
  have e2 : run c ds irqs 2 = clock (int_begin c) (ds 1) (irqs 1) := by
    show clock (run c ds irqs 1) _ _ = _; rw [e1]
  have e3 : run c ds irqs 3 = clock (clock (int_begin c) (ds 1) (irqs 1)) (ds 2) (irqs 2) := by
    show clock (run c ds irqs 2) _ _ = _; rw [e2]
  have e4 : run c ds irqs 4 =
      clock (clock (clock (int_begin c) (ds 1) (irqs 1)) (ds 2) (irqs 2)) (ds 3) (irqs 3) := by
    show clock (run c ds irqs 3) _ _ = _; rw [e3]
  have e5 : run c ds irqs 5 = finish (acknowledge (run c ds irqs 4) (irqs 4)) := by
    show clock (run c ds irqs 4) _ _ = _
    rw [e4]
    unfold int_begin
    cases c.halt_bug <;> kernel_rfl
  have keep : ∀ (x : Cpu) (i : Irq), (acknowledge x i).sp = x.sp ∧ (acknowledge x i).ime = x.ime := by
    intro x i
    unfold acknowledge
    dsimp only
    split <;> exact ⟨rfl, rfl⟩
  have sp4 : (run c ds irqs 4).sp = c.sp - 1 - 1 := by
    rw [e4]; unfold int_begin; cases c.halt_bug <;> kernel_rfl
  have ime4 : (run c ds irqs 4).ime = false := by
    rw [e4]; unfold int_begin; cases c.halt_bug <;> kernel_rfl
  intro s
  show (run c ds irqs 1).phase = _ ∧ (run c ds irqs 2).phase = _ ∧ (run c ds irqs 3).phase = _ ∧
    (run c ds irqs 4).phase = _ ∧ (run c ds irqs 5).phase = _ ∧
    pins (run c ds irqs 1) = _ ∧ pins (run c ds irqs 2) = _ ∧ pins (run c ds irqs 3) = _ ∧
    pins (run c ds irqs 4) = _ ∧ pins (run c ds irqs 5) = _ ∧ (run c ds irqs 5).sp = _ ∧
    (run c ds irqs 5).ime = _ ∧ (run c ds irqs 1).ime = _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e1]; unfold int_begin; cases c.halt_bug <;> kernel_rfl
  · rw [e2]; unfold int_begin; cases c.halt_bug <;> kernel_rfl
  · rw [e3]; unfold int_begin; cases c.halt_bug <;> kernel_rfl
  · rw [e4]; unfold int_begin; cases c.halt_bug <;> kernel_rfl
  · rw [e5]; rfl
  · rw [e1]; unfold int_begin; cases c.halt_bug <;> kernel_rfl
  · rw [e2]; unfold int_begin; cases c.halt_bug <;> kernel_rfl
  · rw [e3]; unfold int_begin returnAddress; cases c.halt_bug <;> kernel_rfl
  · rw [e4]; unfold int_begin returnAddress; cases c.halt_bug <;> kernel_rfl
  · show _ = Access.read (run c ds irqs 5).pc
    rw [e5]; rfl
  · rw [e5]; exact (keep _ _).1.trans sp4
  · rw [e5]; exact (keep _ _).2.trans ime4
  · rw [e1]; unfold int_begin; cases c.halt_bug <;> kernel_rfl

/-! ## EI -/

/-- EI (`$FB`) with IME clear (and no EI just before) does not set IME: it only schedules it. -/
theorem ei_schedules (c : Cpu) (i : Irq) (h : c.phase = .fetch) (hi : c.ime = false)
    (hs : c.ime_scheduled = false) :
    let c' := clock c 0xFB i
    c'.phase = .fetch ∧ c'.ime = false ∧ c'.ime_scheduled = true := by
  have e : clock c 0xFB i = exec (start_instr c 0xFB) 0xFB i :=
    fetch_executes c _ i h (by simp [hi])
  have ex : exec (start_instr c 0xFB) 0xFB i =
      finish { start_instr c 0xFB with
        ime_scheduled := !(start_instr c 0xFB).ime || (start_instr c 0xFB).ime_scheduled } := by
    kernel_rfl
  have h1 : (start_instr c 0xFB).ime = false := by
    cases hb : c.halt_bug <;> simp [start_instr, hs, hi, hb]
  intro c'
  simp only [c', e, ex, h1, Bool.not_false, Bool.true_or]
  exact ⟨rfl, rfl, rfl⟩

/-- After EI, the next fetch is executed whatever is pending, and IME is set while it runs. -/
theorem instruction_after_ei (c : Cpu) (d : UInt8) (i : Irq) (h : c.phase = .fetch)
    (hi : c.ime = false) (hs : c.ime_scheduled = true) :
    clock c d i = exec (start_instr c d) d i ∧ (start_instr c d).ime = true ∧
      (start_instr c d).ime_scheduled = false := by
  refine ⟨fetch_executes c d i h (by simp [hi]), ?_, ?_⟩ <;>
    (unfold start_instr; cases hb : c.halt_bug <;> simp [hs])

/-- The delay is one instruction: EI, NOP, and only then is a request that was pending all along
taken. -/
theorem ei_delays_one_instruction (c : Cpu) (irqs : Nat → Irq) (ds : Nat → UInt8)
    (h : c.phase = .fetch) (hi : c.ime = false) (hs : c.ime_scheduled = true) (h0 : ds 0 = 0x00)
    (hp : (irqs 1).any) :
    (run c ds irqs 1).phase = .fetch ∧ (run c ds irqs 1).ime = true ∧
      (run c ds irqs 2).phase = .interrupt := by
  have e1 : run c ds irqs 1 = finish (start_instr c 0x00) := by
    simp only [run, h0]
    rw [(instruction_after_ei c 0x00 (irqs 0) h hi hs).1]
    kernel_rfl
  have hime : (finish (start_instr c 0x00)).ime = true :=
    (instruction_after_ei c 0x00 (irqs 0) h hi hs).2.1
  refine ⟨by rw [e1]; rfl, by rw [e1]; exact hime, ?_⟩
  show (clock (run c ds irqs 1) (ds 1) (irqs 1)).phase = _
  rw [e1, fetch_dispatches _ _ _ rfl hime hp]
  rfl

/-! ## HALT -/

/-- A halted CPU with nothing pending stays as it is, however long. -/
theorem halted_stays (c : Cpu) (ds : Nat → UInt8) (irqs : Nat → Irq) (n : Nat)
    (h : c.phase = .halted) (hp : ∀ k < n, (irqs k).pending &&& 0x1F = 0) :
    run c ds irqs n = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e := ih (fun k hk => hp k (by omega))
    have hn := hp n (by omega)
    simp [run, e, clock, h, halted_done, hn]

/-- It leaves HALT in the cycle that shows a request, to fetch at PC. -/
theorem halted_wakes (c : Cpu) (d : UInt8) (i : Irq) (h : c.phase = .halted) (hp : i.any) :
    clock c d i = finish c := by
  have hp' : (i.pending &&& 0x1F != 0) = true := by simpa [Irq.any] using hp
  simp [clock, h, halted_done, hp']

/-- The fetch after the HALT bug does not advance PC, so the byte is read twice. -/
theorem halt_bug_keeps_pc (c : Cpu) (d : UInt8) (h : c.halt_bug = true) :
    (start_instr c d).pc = c.pc ∧ (start_instr c d).halt_bug = false := by
  unfold start_instr
  cases c.ime_scheduled <;> simp [h]

end Ratboy.Cpu
