# What runs, for the optimizer

`ratboy.txt` says which calls and blocks of the emulator ran often when it was last measured.
`tools/build.sh fast` gives it to the compiler with `--profile`. O3 then inlines the hot calls, places
spills, and orders blocks and functions by it. The file reaches only those choices: what the program does
is the same, and a wrong or old profile costs only speed. `PROFILE= bash tools/build.sh fast` builds
without it.

This tool is ratnes's `tools/profile`, with ratboy's own workload.

## Remaking it

```sh
RATBOY_OUT=<name> bash tools/build.sh profile
```

It builds what it needs, measures, and overwrites `tools/profile/ratboy.txt`. It takes a few minutes, and
needs the games, boot ROMs and power-on files in `/games` and the test ROMs in `/roms`, but no network.
`remake.sh` takes these steps:

1. `build.py` copies the pinned compiler's sources, applies `counting.patch`, puts `compiler/` in place of
   the command's own front end, and has the prebuilt compiler build that. In the result O3 marks each
   block, and the linker turns the marks into counters.
2. That compiler builds ratboy, `train.py` runs it, and `counts.py` writes the calls that ran most. This
   goes on, with the calls so far as the profile, until a round finds no new one, or for ten rounds.
3. It builds ratboy once more with those calls, and the same runs give how often each block ran. The order
   matters: once the hot calls are inlined, the functions have other blocks.
4. The file is the lines of the calls, followed by those of the functions.

Never use the counting compiler for anything else: its programs carry counters.

| File | What it is |
|---|---|
| `counting.patch` | The compiler's own patch from its `tools/profile`, changed so that every program is counted |
| `compiler/` | A front end that only does `rattle build`, cut down from the compiler's |
| `routines.py` | Takes the routines that antt would print for the linker out of an executable instead |
| `counts.py` | Runs a counting program, reads its counters as it exits, and writes the profile's lines |
| `train.py` | The runs that are measured |

The first two are under the compiler's licence (`LICENSE-RATTLE`), and name the files that they are taken
from. See `THIRD_PARTY_NOTICES.md`. With another version of the compiler the patch may no longer apply;
then start again from the patch in that version's `tools/profile`.

## What is measured

The target game, played through its boot ROM by movies with pseudo-random buttons (long enough to get
past the introduction), by the power-cycle movie, and once on a DMG; most runs are headless. A sample of
test ROMs gives the rarer paths some counts. These are not the runs that speed is measured with.

## When to remake it

A function that has changed finds most of its counts again by its blocks' marks, so an old profile still
helps. New functions get nothing from it. So remake it after larger changes to `crates/quick` or
`crates/ppu`, not after each.
