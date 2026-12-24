/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Cpu.Core
/-! First facts about the CPU model. Totality needs no theorem: every definition in
`RatboyModel` is accepted by Lean's termination checker and none is `partial`. -/

namespace Ratboy.Cpu

/-- A locked CPU never leaves that state, whatever the bus and the interrupt lines do. -/
theorem clock_locked (cpu : Cpu) (data : UInt8) (irq : Irq) (h : cpu.phase = .locked) :
    clock cpu data irq = cpu := by
  simp [clock, h]

/-- In STOP mode only `leave_stop` acts. -/
theorem clock_stopped (cpu : Cpu) (data : UInt8) (irq : Irq) (h : cpu.phase = .stopped) :
    clock cpu data irq = cpu := by
  simp [clock, h]

/-- A halted CPU with no pending interrupt stays exactly as it is. -/
theorem clock_halted_idle (cpu : Cpu) (data : UInt8) (irq : Irq) (h : cpu.phase = .halted)
    (hp : irq.pending &&& 0x1F = 0) : clock cpu data irq = cpu := by
  simp [clock, h, halted_done, hp]

/-- With IME set and a request pending, the fetched byte is not executed. -/
theorem fetch_interrupt_ignores_data (cpu : Cpu) (d₁ d₂ : UInt8) (irq : Irq)
    (h : cpu.phase = .fetch) (hi : cpu.ime = true) (hp : irq.pending &&& 0x1F ≠ 0) :
    clock cpu d₁ irq = clock cpu d₂ irq := by
  simp [clock, h, fetch_done, fetch_with, hi, hp]

end Ratboy.Cpu
