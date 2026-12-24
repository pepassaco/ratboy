# Project status

ratboy is at an early stage. This page says what works, how well, and what does not exist yet.

## Summary

- A commercial MBC5 game ran for **10,535 frames**, including a save interrupted by a hard reset,
  **bit-identical** to Gambatte-Speedrun r717. (MBC5 is a kind of cartridge; a hard reset is
  switching the console off and on.) That is one recorded run, not a guarantee for every game.
- Most hardware test programs pass. Some areas, mainly fine details of the graphics chip, do not.
- **Only the first parts are formally proved so far.** The emulator is built with proof checking turned off.

## Test results

A *test ROM* is a small program that checks one behaviour of the hardware and reports pass or fail.
A test can run once per console model, and each such run counts as one. **Applicable** runs are those
whose expected result was written for the two consoles ratboy emulates (see below). The last column is
Gambatte-Speedrun r717 on the same applicable runs. Counts were measured on 24 December 2026, with
the console boot ROMs supplied.

| Test set | Runs | Applicable | ratboy passes | Gambatte-Speedrun r717 passes | What it checks |
| --- | ---: | ---: | ---: | ---: | --- |
| SingleStepTests (sm83) | 500,000 | 500,000 | 500,000 (100%) | not run | The processor, one instruction at a time |
| Gambatte hardware tests | 5,225 | 5,225 | 5,211 (99.7%) | 5,225 (100%) | Timing of graphics, memory copies, timers, sound |
| Mooneye | 194 | 182 | 182 (100%) | 159 (87.4%) | Processor, timers, interrupts, cartridges |
| SameSuite | 80 | 28 | 28 (100%) | 12 (42.9%) | Sound and memory-copy details |
| blargg | 80 | 79 | 79 (100%) | 74 (93.7%) | Processor and sound |
| GBMicrotest | 513 | 480 | 480 (100%) | 462 (96.2%) | Very small timing facts |
| AGE | 58 | 49 | 45 (91.8%) | 34 (69.4%) | Video memory timing |
| mealybug-tearoom | 51 | 29 | 22 (75.9%) | 10 (34.5%) | Changing graphics settings while a line is being drawn |
| acid2 family | 4 | 4 | 4 (100%) | 2 (50.0%) | Picture rendering rules |
| Other picture tests | 9 | 9 | 7 (77.8%) | 5 (55.6%) | Assorted graphics and cartridge behaviour |

Where the tests come from and how each is judged: [Test ROMs](test-roms.md).

## What is not counted, and why

ratboy emulates a Game Boy Color with CPU revision C and an original Game Boy revision B. Whether a run
applies is decided from the test's name and its suite's own documentation, never from the result;
[`tests/applicability.txt`](../tests/applicability.txt) holds the rules, each with its reason.

| Excluded | Runs | Reason |
| --- | ---: | --- |
| SameSuite, sound channels 1, 2 and 4 | 43 | No documented result for CPU CGB C: the suite says most of them fail on it, and their expected values come from later revisions. **Some may well be right for CGB C; nobody has published which.** |
| SameSuite, other | 9 | Written for other revisions, for Game Boy Advance or for Super Game Boy |
| GBMicrotest, no verdict | 31 | The ROM never writes a pass or fail result |
| GBMicrotest, impossible | 2 | The expected value cannot occur on any console, the way the test is written |
| mealybug-tearoom, DMG | 22 | The only reference picture is from a different DMG chip ("blob"), which differs from revision B in mid-line write timing |
| mooneye | 12 | Written for other consoles or revisions |
| AGE | 9 | Verified on CPU CGB E only |
| blargg `oam_bug` test 7, standalone | 1 | Its text log outgrows cartridge RAM and it crashes; the same test passes inside the combined `oam_bug` ROM |

Also not run, and in no count above: tests that need button presses or a human eye (rtc3test, Telling
LYs, scribbltests), the wilbertpol fork of mooneye, mooneye's `madness` and `utils`, and mealybug's
`dma` and `mbc` ROMs.

Two choices affect the results. GBMicrotest and AGE on DMG start with sprite memory zeroed, because
power-on memory differs between real consoles and the default data disturbs those tests. One reference
picture (`mbc3-tester`, Game Boy Color) has a colour the boot ROM cannot produce and is compared with
the colour its own documentation names. Both are described in [Test ROMs](test-roms.md).
The reference emulator was run with its own power-on memory, so its GBMicrotest and AGE figures may
be lower than its timing deserves.

Applicable runs that fail are bugs or missing work.

## What is not done

- **Proofs.** First theorems are proved in Lean (processor timing, interrupt entry, `EI` delay, `DAA`, cartridge save memory and power loss); seven processor functions are formally linked to the code. The rest of the console is still to do.
- **Lean model.** Processor, timer, interrupt flags and all cartridge chips are modelled and checked against the emulator; graphics, sound and DMA are next. See [Lean model](lean.md).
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
