# ratboy

**A Game Boy emulator built so that, one day, we can *prove* how fast a game can be beaten.**

ratboy is a Game Boy and Game Boy Color emulator with one goal: behave exactly like the real hardware,
including what happens when you switch the console off and on again. It emulates one console per model,
the Game Boy Color with CPU revision C and the original Game Boy revision B, where the most hardware
measurements exist. It is written in [Rattle](https://github.com/anthropics/rattle), a Rust-like language from
Anthropic designed for programs that can be mathematically verified.

The first milestone is in: running a commercial game for 10,535 frames, including a save interrupted
by a hard reset (cutting the power and switching back on), ratboy matched the reference emulator
bit for bit.

It is early. No proofs about ratboy's emulator exist yet, and there is no window to play in: today it
is a command-line tool that runs a game and reports what happened.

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
| Timer, interrupt flags | ✅ | 3,000 programs, 1.8 M cycles | ✅ timer · 🔄 flags | 🔄 |
| DMA, HDMA, HALT, STOP, speed switch | ✅ | 3,000 programs, 4.46 M cycles | 🔄 (pure functions linked) | 🔄 |
| Sound unit | 🔄 | 🔄 | — | ✅ |
| Console: bus, serial, joypad, boot ROM, power | 🔄 | 🔄 | — | 🔄 |
| Display unit (timing core and pixel FIFO) | 🔄 | 🔄 | — | 🔄 |
| Whole machine (`Machine.cycle`) | ✅ composed | 🔄 test ROMs and movies | — | — |
| Fast engine equals reference (`quick = cycle`) | 🔄 | all 6,197 suite ROMs, bit-identical | 🔄 proof in progress | 🔄 |

✅ done · 🔄 in progress · — not started

**Theorems proved so far** (statements paraphrased; the Lean names are in [Lean model](docs/lean.md)):

- *Processor.* Every opcode takes exactly its tabulated number of M-cycles for every state and input;
  interrupt dispatch takes 5 M-cycles and pushes `PC` high byte first; `EI` enables interrupts after exactly
  one further instruction; `DAA` yields the correct BCD result and carry for all inputs; the state after
  *n* steps depends only on the first *n* inputs.
- *Cartridge.* No bus write, clock tick, power cycle or save load changes the ROM; battery-backed RAM and
  the real-time clock survive power loss on every board; in any run of writes and ticks cut by a power loss
  after *k* operations, a write is present in battery RAM if and only if it precedes the cut.
- *Timer.* With no register write, an overflow requests its interrupt on the fourth T-cycle after the
  overflowing one; a `DIV` write in that window requests it immediately and a `TIMA` write cancels it.

**Release criterion.** The first release is published when every row above is complete: the whole machine
modelled as one system, every component formally linked and total, and the system-level theorems
(determinism, hard reset, save survival across power loss, frame structure, state-key soundness and
`quick = cycle`) proved.

Why it matters: a recorded speedrun shows that a time is possible; a proof about the machine can show that
nothing faster exists. See [Lean model](docs/lean.md) for the details and how to check the proofs yourself.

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

Some runs in these test sets are written for other hardware revisions or give no verdict, and are not
counted; [Project status](docs/status.md) says which and why.

| Also | Today |
| --- | --- |
| Proofs about the emulator | First theorems proved (processor timing, cartridges, save memory); see below |
| Lean model | Processor (formally linked to the code), timer, interrupt flags and all cartridge chips; sound, DMA and console in progress |
| Speed | About level with Gambatte's core headless at low load (about 1.3x slower by CPU cycles); work in progress |

Full numbers and what they mean: [Project status](docs/status.md).

## Try it

You need x86-64 Linux, or Windows with [WSL](https://learn.microsoft.com/windows/wsl/install), and
your own game files. Follow [Getting started](docs/getting-started.md) to build ratboy and run a game.
Linux executables, when a version has been published, are on the repository's Releases page.

**No games or boot ROMs are included**, here or in any download. You need copies you have legally
dumped yourself.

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
