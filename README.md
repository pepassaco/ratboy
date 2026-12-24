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

## Proofs, not just tests

Most emulators are checked by running test programs. ratboy is also being described, piece by piece, as
mathematics in [Lean](https://lean-lang.org), a language whose proofs a computer checks. The Lean model lives
in [`lean/`](lean) and builds with one command (`lake build`). What it covers today:

| Part | Lean model | Checked against the emulator | Proved |
| --- | --- | --- | --- |
| Processor (SM83) | Every instruction, cycle by cycle | All 500,000 SingleStepTests cases pass on the Lean model too | Exact cycle count of every instruction; interrupt entry takes 5 cycles; `EI` takes effect one instruction late; HALT rules; `DAA` is correct for every input |
| Timer and interrupt flags | Complete | 3,000 random programs, 1.8 million cycles, identical | When a timer overflow raises its interrupt, and how writes in that window change it |
| Cartridge chips (MBC1/2/3/5, HuC1/3, MMM01, real-time clock) | Complete | 3,000 random operation sequences, identical | The ROM can never be changed; battery-backed save memory and the clock survive power loss; a save write survives a power cut exactly when it finished before the cut |

**From tested to proved.** For the processor the link is now formal end to end: the emulator's own
processor code (`Cpu::clock`: every instruction, interrupt entry and both HALT variants) is proved inside
Rattle to compute a written specification, the specification is exported to Lean, and Lean proves its
model equal to it. So the processor theorems above are theorems about the code that actually runs, and the
processor crate is also proved total: it cannot crash or hang for any input. The same chain is being
extended to the cartridge chips and the timer, then the rest of the console. Every proof relies only on
Lean's two standard axioms, and an audit file checks that.

Why it matters: a recorded speedrun shows that a time is possible; a proof about the machine can show that
nothing faster exists. See [Lean model](docs/lean.md) for the details and how to check the proofs yourself.

## Where it stands

| Test set (runs that apply to the emulated consoles) | ratboy | Gambatte-Speedrun r717 |
| --- | ---: | ---: |
| Processor tests (SingleStepTests) | 500,000 / 500,000 (100%) | not run |
| Gambatte hardware tests | 5,211 / 5,225 (99.7%) | 5,225 / 5,225 (100%) |
| Mooneye | 182 / 182 (100%) | 159 / 182 (87.4%) |
| SameSuite | 28 / 28 (100%) | 12 / 28 (42.9%) |
| blargg | 79 / 79 (100%) | 74 / 79 (93.7%) |
| GBMicrotest | 480 / 480 (100%) | 462 / 480 (96.2%) |
| AGE | 45 / 49 (91.8%) | 34 / 49 (69.4%) |
| mealybug-tearoom | 22 / 29 (75.9%) | 10 / 29 (34.5%) |
| acid2 family | 4 / 4 (100%) | 2 / 4 (50.0%) |
| Other picture tests | 7 / 9 (77.8%) | 5 / 9 (55.6%) |
| **All test ROM runs** | **6,058 / 6,085 (99.6%)** | **5,983 / 6,085 (98.3%)** |

Some runs in these test sets are written for other hardware revisions or give no verdict, and are not
counted; [Project status](docs/status.md) says which and why.

| Also | Today |
| --- | --- |
| Proofs about the emulator | First theorems proved (processor timing, cartridges, save memory); see below |
| Lean model | Processor (formally linked to the code), timer, interrupt flags and all cartridge chips; sound, DMA and console in progress |
| Speed | About 9x faster than a real Game Boy; still about 2.7x slower than Gambatte's core headless (work in progress) |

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
