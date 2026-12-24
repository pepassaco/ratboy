# CPU semantics (`crates/cpu`)

One `clock` is one M-cycle. `pins()` names the access (read, write or none); `clock(data, irq)`
finishes it. The opcode fetch is its own M-cycle and execution follows; hardware overlaps the fetch
with the previous instruction's last cycle, which is the same sequence on the bus.

Sources: [gbctr] = https://gekkio.fi/files/gb-docs/gbctr.pdf, [PD] = https://gbdev.io/pandocs/,
[SST] = https://github.com/SingleStepTests/sm83, [SB] = SameBoy `Core/sm83_cpu.c`,
[MTS] = mooneye-test-suite `acceptance/`.

## Tests

- **trace**: `tests/test_cpu.py`, `SingleStepTests`: every legal opcode and CB opcode, registers,
  flags, memory and each M-cycle's address, data and direction. 500 files, 1000 cases each
  (all of them with `RATBOY_CPU_CASES=all`; 100 per opcode by default). All pass.
- **scen**: `tests/test_cpu.py`, `InterruptTests`: hand-written cycle sequences. These pin the model
  against itself and the sources; they are not hardware evidence.
- **MTS**: named mooneye ROMs; they need the whole console and are run by `tests/test_mooneye.py`.

## Instructions

| Behaviour | Source | Test |
|---|---|---|
| Access order of every instruction, internal cycles | [gbctr], [SST] | trace |
| PUSH/CALL/RST/dispatch: internal cycle, then high byte, then low byte | [gbctr] | trace; MTS push_timing, call_timing, rst_timing |
| POP AF clears F bits 0-3 | [PD] CPU Registers and Flags | trace |
| DAA, half carry, ADD SP,e and LD HL,SP+e flags from the low byte | [gbctr] | trace |
| RETI raises IME at once | [PD] Interrupts | scen; MTS reti_intr_timing |
| $D3 $DB $DD $E3 $E4 $EB $EC $ED $F4 $FC $FD hang the CPU, interrupts included | [PD] CPU Instruction Set | scen |

## Interrupts

`irq.pending` is `IE & IF & 0x1F` as the console sampled it in the M-cycle being finished.

| Behaviour | Source | Test |
|---|---|---|
| The choice to dispatch is made with the sample of the opcode fetch cycle | [SB] `GB_cpu_run` | scen; MTS ei_timing, intr_timing |
| Dispatch: discarded fetch, two internal cycles, push high, push low; then the handler's fetch | [SB], [gbctr], [PD] | scen; MTS intr_timing |
| IE counts as it is after the high-byte push; nothing left means PC = $0000 | [SB]; MTS interrupts/ie_push | scen |
| A low byte pushed to IE is too late to cancel | MTS interrupts/ie_push | scen |
| IF counts as it is at the low-byte push; priority is bit 0 first; only that IF bit is acknowledged | [SB], [PD] | scen (priority) |
| EI raises IME after the next fetch's check; DI is immediate and cancels a pending EI | [PD] Interrupts; MTS ei_sequence, rapid_di_ei, di_timing | scen |
| EI with IME already set does nothing | [SB] `ei` | UNPINNED (not observable) |

The CPU sees only `IE & IF`, so "IE at the high push, IF at the low push" is computed as: use the
low-push sample, unless the low byte went to $FFFF, in which case the high-push sample. These differ
from separate sampling only if IF also changes in that one cycle. UNPINNED.

## HALT

| Behaviour | Source | Test |
|---|---|---|
| HALT takes one more cycle, then tests for pending interrupts | [SB] `halt`, [SST] | trace; MTS halt_ime0_nointr_timing |
| Halted until `IE & IF != 0`, whatever IME; the next cycle is a fetch (dispatch if IME) | [PD] halt, [SB] | scen; MTS halt_ime1_timing |
| IME = 0 with one pending: no halt, the next fetch does not advance PC (HALT bug) | [PD] halt | scen |
| IME = 1 with one pending at that test (EI; HALT): dispatch returns to the HALT | [SB] `halt`; MTS halt_ime0_ei | scen |

The extra cycle is internal here, as in [SST]; [SB] reads PC in it. UNPINNED (visible only as an
open-bus or OAM-bug effect).

## STOP

[PD] "Using the STOP Instruction" and [SB] `stop`. After the opcode, one internal cycle, then:

| JOYP button held | pending | Effect |
|---|---|---|
| no | no | 2 bytes, `stopped()` |
| no | yes | 1 byte, `stopped()` |
| yes | no | 2 bytes, `halted()` |
| yes | yes | 1 byte, nothing |

"Held" is `set_joypad_held`. The console chooses between STOP mode and a speed switch, resets DIV,
times the switch and calls `leave_stop()`. A speed switch with an interrupt pending and IME set
glitches non-deterministically on hardware; ratboy switches and dispatches. Only the 1-byte,
not-held case is in the traces; the rest is UNPINNED, as is the cycle in which [SB] reads PC.

## Start and the OAM bug

`power_on()` is all registers zero at PC $0000 (what a boot ROM starts from; real hardware leaves
most of them undefined and the boot ROM sets what it uses). UNPINNED. `with_regs` is the hand-off
without a boot ROM.

`oam_bug_addr()` gives the value on the 16-bit increment/decrement unit for PC and SP steps,
INC/DEC rr, LD (HL±) and LD SP,HL, in the cycle [gbctr] puts it. Which of these corrupt OAM, and in
which cycle, is UNPINNED (blargg oam_bug is the test).
