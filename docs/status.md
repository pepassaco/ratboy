# Project status

ratboy is at an early stage. This page says what works, how well, and what does not exist yet.

## Summary

- A commercial MBC5 game ran for **10,535 frames**, including a save interrupted by a hard reset,
  **bit-identical** to Gambatte-Speedrun r717. (MBC5 is a kind of cartridge; a hard reset is
  switching the console off and on.) That is one recorded run, not a guarantee for every game.
- Most hardware test programs pass. Some areas, mainly fine details of the graphics chip, do not.
- **Nothing is formally proved yet.** The emulator is built with proof checking turned off.

## Test results

A *test ROM* is a small program that checks one behaviour of the hardware and reports pass or fail.
These counts were measured on 24 December 2026. A test can run once per console model, and each
such run counts as one. The Gambatte hardware tests are run with the console boot ROMs supplied.

| Test set | Passing | What it checks |
| --- | ---: | --- |
| SingleStepTests (sm83) | 500,000 / 500,000 (100%) | The processor, one instruction at a time |
| Gambatte hardware tests | 4,955 / 5,225 (94.8%) | Timing of graphics, memory copies, timers, sound |
| Mooneye | 171 / 182 (94.0%) | Processor, timers, interrupts, cartridges |
| SameSuite | 67 / 75 (89.3%) | Sound and memory-copy details |
| blargg | 74 / 80 (92.5%) | Processor and sound |
| GBMicrotest | 464 / 513 (90.4%) | Very small timing facts |
| AGE | 29 / 58 (50.0%) | Video memory timing |
| mealybug-tearoom | 12 / 51 (23.5%) | Changing graphics settings while a line is being drawn |
| acid2 family | 2 / 4 (50.0%) | Picture rendering rules |
| Other picture tests | 6 / 9 (66.7%) | Assorted graphics and cartridge behaviour |

Where the tests come from and how each is judged: [Test ROMs](test-roms.md).

## Why some "failures" are expected

The Game Boy was made in several hardware revisions that behave slightly differently, and the test
sets were written against different ones. No single emulator setting can satisfy all of them.

ratboy's target is to behave like Gambatte-Speedrun r717. Where a test expects something else from a
particular chip, ratboy may fail it on purpose. This does not explain every failure: some are simply
bugs or missing work.

## What is not done

- **Proofs.** None for the emulator yet.
- **Lean model.** Started. It covers the processor and one cartridge type; the rest of the console is
  still to do, and it is not yet formally connected to the emulator's code. See [Lean model](lean.md).
- **Fast mode.** Search needs to try enormous numbers of inputs. ratboy currently runs only a few
  times faster than a real Game Boy, and the planned fast mode has not been written.
- **Speedrun search.** Not started.
- **Playing interactively.** There is no window, sound output or controller support.

## One behaviour: the real hardware

ratboy has a single behaviour, the most hardware-accurate one; there are no presets or compatibility
modes. It emulates one console per model: the Game Boy Color with CPU revision C and the original Game Boy
revision B, where the most hardware measurements exist. Test programs written for other revisions do not
apply to it.

How do we know what the hardware does? From hardware test programs, small programs whose expected
results were measured on real consoles (Gambatte's own test set, mooneye, blargg, SameSuite, mealybug,
AGE), and from published reverse engineering of the chips (Pan Docs, Gekkio's technical reference). One
example: for the MBC1 and MBC2 cartridge chips, ratboy passes all 56 of mooneye's cartridge tests while
Gambatte-Speedrun fails 20. Those particular tests are hard to run on a real console and are usually
checked only in emulators, so there "more accurate" means "agrees with the published reverse
engineering", not "measured by us on a real Game Boy".

Gambatte-Speedrun is used as an outside comparison where it agrees with the hardware, and as the best
available reference where the hardware behaviour is unknown.
