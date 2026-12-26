# ratboy

**A Game Boy emulator built so that, one day, we can *prove* how fast a game can be beaten.**

ratboy is a Game Boy and Game Boy Color emulator with one goal: behave exactly like the real hardware,
including what happens when you switch the console off and on again. It emulates one console per model:
the Game Boy Color with CPU revision C, the original Game Boy revision B, and the Game Boy Advance family
running Game Boy Color software (GBA, GBA SP and the Game Boy Player, `--model agb`).
On the GBA family the boot handover runs one M-cycle later, so values a game derives from timing can
differ from a Game Boy Color. Gambatte r717's Game Boy Player reset delay is a convention of
that emulator rather than measured hardware, and ratboy offers it as a labelled option
([docs/semantics-power.md](docs/semantics-power.md)).
It is written in [Rattle](https://github.com/anthropics/rattle), a Rust-like language from Anthropic
designed for programs that can be mathematically verified.

The first milestone is in: running a commercial game for 10,535 frames, including a save interrupted
by a hard reset (cutting the power and switching back on), ratboy matched the reference emulator
bit for bit.

The emulator is formally verified: its code is proved equal to a Lean model of the whole console, and
its fast engine is proved to behave exactly like the cycle-by-cycle reference
([Formal verification](#formal-verification)). There is no window to play in yet: today it is a
command-line tool that runs a game and reports what happened.

<p>
  <img src="docs/media/cgb-acid2.png" width="320" alt="The cgb-acid2 picture test, a smiling face in colour, rendered by ratboy">
  <img src="docs/media/dmg-acid2.png" width="320" alt="The dmg-acid2 picture test, a smiling face in grey shades, rendered by ratboy">
</p>

*Real ratboy output: [cgb-acid2](https://github.com/mattcurrie/cgb-acid2) and
[dmg-acid2](https://github.com/mattcurrie/dmg-acid2) by Matt Currie, two tests of the Game Boy's
graphics hardware. Both match their reference pictures pixel for pixel.*

## Why another emulator?

A recorded speedrun shows that a time is *possible*. It can never show that nothing faster exists.
To prove that, the console itself has to be something you can reason about mathematically: every
state and every step written down exactly, with nothing hidden or left to chance.

## Goals

1. **Accuracy.** Behave like the real hardware, as pinned by hardware test programs, hard resets
   included. One emulator, one behaviour: no presets or compatibility modes.
2. **A formal model.** Describe the Game Boy in [Lean](https://lean-lang.org), a language for writing
   machine-checked proofs.
3. **Provable speedrun bounds.** Search for the best possible inputs (TAS, or "tool-assisted
   speedrun") and prove how good a result can get.

For that search, ratboy also takes scripted input with exact timing and runs without a screen, and
it is meant to become very fast at it.

## Where it stands

| Test set (runs that apply to the emulated consoles) | Passing |
| --- | ---: |
| Processor tests (SingleStepTests) | 500,000 / 500,000 (100%) ✅ |
| Gambatte hardware tests | 5,225 / 5,225 (100%) ✅ |
| Mooneye | 182 / 182 (100%) ✅ |
| SameSuite | 28 / 28 (100%) ✅ |
| blargg | 79 / 79 (100%) ✅ |
| GBMicrotest | 480 / 480 (100%) ✅ |
| AGE | 47 / 47 (100%) ✅ |
| mealybug-tearoom | 49 / 49 (100%) ✅ |
| acid2 family | 4 / 4 (100%) ✅ |
| Other picture tests | 9 / 9 (100%) ✅ |
| **All test ROM runs** | **6,103 / 6,103 (100%)** ✅ |
| Documented-hardware tests ([below](#hardware-accuracy-beyond-the-test-roms)) | 59 / 59 (100%) ✅ |

Some runs in these test sets are written for other hardware revisions or give no verdict, and are not
counted. [Project status](docs/status.md) gives the full numbers, says which runs are excluded and why.

## Formal verification

ratboy is specified, not only tested. Its machine is a single transition function,

```
cycle : Gb × Input → Gb × Output
```

and the [Lean](https://lean-lang.org) development in [`lean/`](lean) models that same function, composed from
models of every component (`Ratboy.Machine.cycle`). Each component is related to the Rattle code that runs in
three increasingly strong ways:

1. **Differential testing.** Random programs and operation sequences run through the Rattle code and the
   Lean model side by side; every observable value must agree.
2. **Formal link.** The Rattle function is proved, inside Rattle, to compute a written specification
   (`ensures`); the specification is exported to Lean; Lean proves the model equal to it. Theorems about the
   model are then theorems about the code.
3. **Totality.** The Rattle crate is proved `#![total]`: for every input it terminates without panicking,
   overflowing or indexing out of bounds.

All Lean proofs use only the standard axioms `propext` and `Quot.sound`, checked by the audit files in
`lean/RatboyCheck/Axioms*.lean`.

| Component | Lean model | Differential test | Formal link | Total |
| --- | :---: | --- | :---: | :---: |
| Processor (SM83) | ✅ | 500,000 SingleStepTests cases | ✅ | ✅ |
| Cartridge chips (MBC1/2/3/5, HuC1/3, MMM01, RTC) | ✅ | 3,000 sequences | ✅ | ✅ |
| Timer, interrupt flags | ✅ | 3,000 programs, 1.8 M cycles | ✅ | ✅ |
| DMA, HDMA, HALT, STOP, speed switch | ✅ | 3,000 programs, 4.46 M cycles | ✅ | ✅ |
| Sound unit | ✅ | 20,000 operation streams | ✅ | ✅ |
| Console: bus, serial, joypad, boot ROM, power | ✅ | 3,000 programs (7,000 at release) | ✅ | ✅ |
| Display unit (timing core and pixel FIFO) | ✅ | 3,000 operation streams, 15 test-ROM traces | ✅ | ✅ |
| Whole machine (`Machine.cycle`) | ✅ composed | test ROMs and a 10,540-frame game movie, compared at every half frame | ✅ state, serial, sound and picture; drawing and headless | ✅ |
| Fast engine equals reference (`quick = cycle`) | ✅ | all 6,197 suite ROMs, bit-identical | ✅ proved, and the engine's run loop is linked | ✅ |

✅ done

**Theorems proved** (statements paraphrased; the Lean names are in [Lean model](docs/lean.md)):

- *Processor.* Every opcode takes exactly its tabulated number of M-cycles for every state and input;
  interrupt dispatch takes 5 M-cycles and pushes `PC` high byte first; `EI` enables interrupts after exactly
  one further instruction; `DAA` yields the correct BCD result and carry for all inputs; the state after
  *n* steps depends only on the first *n* inputs.
- *Cartridge.* No bus write, clock tick, power cycle or save load changes the ROM; battery-backed RAM and
  the real-time clock survive power loss on every board; in any run of writes and ticks cut by a power loss
  after *k* operations, a write is present in battery RAM if and only if it precedes the cut.
- *Timer.* With no register write, an overflow requests its interrupt on the fourth T-cycle after the
  overflowing one; a `DIV` write in that window requests it immediately and a `TIMA` write cancels it.
- *Sound unit.* Every operation keeps the unit well formed, and on a well-formed unit running *n* cycles
  at once equals *n* single ticks.
- *Console.* A hard reset gives a fresh console on a power-cycled cartridge and keeps battery RAM; for the
  whole machine, a save write is in battery RAM after a power cut if and only if it was made before the cut.
- *Display unit.* With the LCD on, each dot advances the frame position by one modulo 70,224 and VBlank
  starts exactly once per frame.
- *Whole machine.* From power-on, for every cartridge the emulator accepts and every input sequence, the
  code's run equals the specification's run with the real processor, cartridge, display and sound unit:
  console state, serial output, sound samples and picture. Headless runs differ from drawing runs only in
  the picture.
- *Fast engine.* From power-on, with the picture on or off and with or without sound, the default fast
  engine returns exactly what the cycle-by-cycle reference returns, for runs up to 2^58 clock ticks
  (about 2,000 years of emulated time); the same holds from any state satisfying the reachable-state
  invariant, and so from every loaded save state. The code of the engine's run loop is linked to this
  theorem.
- *Save states.* Loading checks that the state satisfies the reachable-state invariant and refuses it
  otherwise; that check is proved to be exactly the invariant, every state a run reaches passes it, and
  the fast-engine and whole-machine theorems hold from every state that loads.
- *Display invariant.* The display unit's internal invariant holds at power-on and is kept by every
  operation: every register write including both LCD edges, both DMA starts and the speed switch.

**Release criterion, met in v0.1.0.** Every row above is complete: the whole machine modelled as one
system, every component formally linked and total, and the system-level theorems (determinism, hard reset,
save survival across power loss, frame structure, state-key soundness and `quick = cycle`) proved.
Since then, loading a save state is inside the theorems too: a state loads only if it satisfies the
reachable-state invariant, which every state ratboy saves does.

Why it matters: a recorded speedrun shows that a time is possible; a proof about the machine can show that
nothing faster exists. See [Lean model](docs/lean.md) for the details and how to check the proofs yourself.

## Try it

You need x86-64 Linux, or Windows with [WSL](https://learn.microsoft.com/windows/wsl/install), and
your own game files. Follow [Getting started](docs/getting-started.md) to build ratboy and run a game.
Linux executables, when a version has been published, are on the repository's Releases page.

**No games or boot ROMs are included**, here or in any download. You need copies you have legally
dumped yourself.

## Hardware accuracy beyond the test ROMs

Passing every test ROM is not the end of the job: test ROMs only check what their authors thought to check.
ratboy's first rule is **documented hardware behaviour**. Where hardware research documents a behaviour, ratboy
implements it, even when no test ROM checks it and even when Gambatte, the long-standing reference for
accuracy, does something else. An audit of the whole console against the documentation found the cases
below. Each one is pinned by a directed test in this repository (`tests/test_hw_core.py`,
`tests/test_hw_apu.py`, `tests/test_apulength.py`, `tests/test_apu_handover.py`, `tests/test_boot_state.py`,
and for the Game Boy Advance family `tests/test_agb.py`, `tests/test_hw_agb.py`, `tests/test_gbchw.py`).

### Display, timing and memory

| Behaviour | Documented hardware | Before | Status |
| --- | --- | --- | --- |
| An object at X=0 while SCX&7 ≠ 0 | Lengthens mode 3, measured on CPU CGB-C [AGE] | Lengthens mode 3 (Gambatte does not) | ✅ Done |
| STOP instruction | Resets DIV, stops the system counter, wakes on a joypad edge, performs the CGB speed switch [PD-STOP] | As documented (Gambatte freezes the CPU) | ✅ Done |
| Palette index auto-increment (BCPS/OCPS) in DMG-compatibility mode | Disabled [PD-PAL] | Incremented | ✅ Done |
| HDMA source $E000–$FFFF | Reads cartridge RAM $A000–$BFFF [TCAGBD] | Read echo RAM, then $FF | ✅ Done |
| MBC3 clock latch | Latches only on a $00 write followed by $01 [PD-MBC3] [TCAGBD] | Latched on any write | ✅ Done |

### Serial and sound

| Behaviour | Documented hardware | Before | Status |
| --- | --- | --- | --- |
| Serial fast clock in DMG-compatibility mode | 8192 Hz only [PD-SIO] | 262 kHz | ✅ Done |
| Sound registers PCM12/PCM34 ($FF76/$FF77) | Live channel outputs [PD-AR] | Live outputs (Gambatte: a constant) | ✅ Done |
| DMG: length counters across a sound power-off (NR52) | Kept, and writable while off [PD-AR] [WIKI] | Refilled to the maximum | ✅ Done |
| CGB: length counters after a sound power-on (NR52) | Always zero [WIKI] | Refilled to the maximum | ✅ Done |
| Sound in STOP mode | DIV does not tick in STOP [PD-TIM], and DIV clocks the sound sequencer [PD-AD], so sound timing freezes | Kept running | ✅ Done |
| Noise register (NR43) writes | Reach only the register; the noise shift register is clocked by a free-running counter, so a write clocks it only on a rising edge of the selected bit [DMG-SIM] | Every write clocked it and restarted the period | ✅ Done |

### State at boot handover without a boot ROM

Without a boot ROM, ratboy starts in the state the real boot ROM leaves at handover [PD-PWR]. The state was
checked by running the real boot ROMs and comparing; the boot ROMs themselves are not part of this project.

| Behaviour | Documented hardware | Before | Status |
| --- | --- | --- | --- |
| Sound channel 1 | Silent at handover | Replayed the start-up chime | ✅ Done |
| DMG register F when the header checksum is $00 | $80 [PD-PWR] | $B0 | ✅ Done |
| CGB in DMG-compatibility mode, register B and HL | B = sum of the title bytes for licensee $01, HL = $991A when B is $43 or $58 [PD-PWR] | B = 0, HL = $007C | ✅ Done |
| DMG-compatibility palettes | Chosen from the title checksum [PD-PWR] | Always the first palette | ✅ Done |
| VRAM | The header logo unpacked into tiles, plus the tile map [PD-PWR] | Left at the power-on fill | ✅ Done |
| $FF46 (DMA) on CGB | $00 [PD-PWR] | $FF | ✅ Done |
| $FF00 (joypad) in DMG-compatibility mode | $FF [MOONEYE] | $CF | ✅ Done |
| $FF02 (serial control) in DMG-compatibility mode | $7E [MOONEYE] [PD-PWR] | $7F | ✅ Done |

Two parts of the handover state are the boot ROM's own data and are deliberately not reproduced: the
registered-mark tile in VRAM and the CGB boot ROM's work area in WRAM bank 2. Run with `--boot` for an
exact handover.

### Game Boy Advance family

With `--model agb`, ratboy models a GBA, GBA SP or Game Boy Player running Game Boy Color software. These
are the documented ways that hardware differs from a Game Boy Color, each pinned by tests
(`tests/test_agb.py`, `tests/test_hw_agb.py`, `tests/test_gbchw.py`).

| Behaviour | Documented hardware | Before | Status |
| --- | --- | --- | --- |
| Boot handover | One M-cycle later than a CGB (`inc b` in the boot ROM tail), B+1 and F from `inc b`; system counter $1EA4/$2680 at $0100 [PD-PWR] [TCAGBD] [MOONEYE boot_regs-A, boot_div-A] | Not modelled (r717 patches the boot ROM the same way in Game Boy Player mode) | ✅ Done |
| TAC write that enables the timer | Ticks TIMA once more when the old select's counter bit is 1 and the new one's 0 (from select 01 to 10: unless the new bit and bit 9 are both 1), whether or not the timer was on; an ordinary increment (overflow reloads, requests IF). Fitted to real GBA dumps: 0 of 32,768 cells unexplained, 0 of 7,168, and 2 of 7,168 (an overflow corner, not yet pinned); r717's rule leaves 1,664 / 616 / 54. Measured on one GBA unit; a GBA SP ticks on fewer select pairs; no Game Boy Player dump exists [HWT] | Not modelled (r717: +1 on every enabling write with old bit 1 and new bit 0, +2 when the timer was on, never overflowing) | ✅ Done |
| $FEA0–$FEFF | Reads the high nibble of the address's low byte twice; writes ignored [PD-MEM] [HWT] | Not modelled (r717 keeps RAM there) | ✅ Done |
| Wave RAM while channel 3 plays | Reads $FF, writes ignored [PD-AR] | Not modelled (r717: the CGB behaviour) | ✅ Done (no GBA measurement available) |

### Where the documentation is contradicted by hardware tests

Here hardware test ROMs measured on the target revisions disagree with the documentation, and ratboy follows
the measurements.

| Documentation says | Measured behaviour (ratboy) | Evidence |
| --- | --- | --- |
| A CGB does not tick TIMA while the timer is disabled [PD-TIM] [TCAGBD] | It ticks, as on DMG | 14 Gambatte `tima/*stop*` CGB tests and mooneye `timer/rapid_toggle` |
| DIV does not tick during the speed-switch pause [PD-TIM] | It ticks | 11 Gambatte `speedchange` tests and 1 `dma` test |
| The speed-switch pause lasts 2050 M-cycles [PD-TIM] | 32768 M-cycles (TCAGBD measures about 32749) | Gambatte `speedchange` tests |

References:
[AGE] AGE test ROMs, https://github.com/c-sp/age-test-roms ·
[MOONEYE] mooneye test suite, `misc/boot_hwio-C`, https://github.com/Gekkio/mooneye-test-suite ·
[PD-AR] Pan Docs, Audio Registers, https://gbdev.io/pandocs/Audio_Registers.html ·
[PD-AD] Pan Docs, Audio Details, https://gbdev.io/pandocs/Audio_details.html ·
[PD-MBC3] Pan Docs, MBC3, https://gbdev.io/pandocs/MBC3.html ·
[PD-PAL] Pan Docs, Palettes, https://gbdev.io/pandocs/Palettes.html ·
[PD-PWR] Pan Docs, Power Up Sequence, https://gbdev.io/pandocs/Power_Up_Sequence.html ·
[PD-SIO] Pan Docs, Serial Data Transfer, https://gbdev.io/pandocs/Serial_Data_Transfer_(Link_Cable).html ·
[PD-STOP] Pan Docs, Reducing Power Consumption, https://gbdev.io/pandocs/Reducing_Power_Consumption.html ·
[PD-TIM] Pan Docs, Timer and Divider Registers, https://gbdev.io/pandocs/Timer_and_Divider_Registers.html ·
[TCAGBD] The Cycle-Accurate Game Boy Docs, https://github.com/AntonioND/giibiiadvance/blob/master/docs/TCAGBD.pdf ·
[WIKI] gbdev wiki, Gameboy sound hardware (blargg's research), https://gbdev.gg8.se/wiki/articles/Gameboy_sound_hardware ·
[DMG-SIM] DMG-CPU B gate-level netlist, https://github.com/msinger/dmg-sim ·
[HWT] AntonioND, gbc-hw-tests (real GBA and GBA SP measurements; commit 631e600), https://github.com/AntonioND/gbc-hw-tests ·
[PD-MEM] Pan Docs, Memory Map, https://gbdev.io/pandocs/Memory_Map.html

Every known difference from Gambatte is listed, with its source, in the
[oracle notes](docs/oracle.md#known-expected-differences).

## Learn more

- [Getting started](docs/getting-started.md): install and run
- [Project status](docs/status.md): test results and what is missing
- [How it works](docs/how-it-works.md): the pieces of the emulator and how they are checked
- [FAQ](docs/faq.md)

## For contributors / technical reference

- [AGENTS.md](AGENTS.md): working rules and how to build and test
- [Design](docs/design.md) · [Crate interfaces](docs/interfaces.md) · [Timing](docs/timing.md)
- Behaviour: [CPU](docs/semantics-cpu.md) · [Graphics](docs/semantics-ppu.md) ·
  [Sound](docs/semantics-apu.md) · [Console](docs/semantics-gb.md) ·
  [Cartridges](docs/semantics-cart.md) · [Power and reset](docs/semantics-power.md)
- [Settings for hardware differences](docs/nondeterminism.md) · [Comparing with the reference emulator](docs/oracle.md)
- [Test ROMs](docs/test-roms.md) · [Input movie format](docs/movie-format.md) · [Lean model](docs/lean.md)

## Licence

GPL-2.0-only; parts are derived from Gambatte-Speedrun r717 (Copyright (C) 2007 sinamas and
contributors); see [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).
