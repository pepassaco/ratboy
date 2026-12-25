# Working on ratboy

ratboy is a hardware-accurate Game Boy / Game Boy Color emulator written in Rattle, modelled on
ratnes (a reference checkout is at `D:\PKM\ref\ratnes`; read its code to see working Rattle in
this style). Read [docs/design.md](docs/design.md) before changing anything: it fixes how the
machine is modelled, and the code has to keep to it.

## Rattle is not Rust

Rattle looks like Rust and most Rust you write will compile, but it is its own language with its
own standard library. Its docs and library are at `D:\PKM\ref\rattle` (`rattle/docs/GUIDE.md`,
`rattle/tests/dialect/README.md`, `rattle/library/{core,alloc,std}/src`, and `skills/`). If a
method you expect is missing, grep the library before working around it.

- Source files end in `.rt`. A crate root starts with `#![dialect(Rust)]` and
  `#![targets("x86_64-linux")]`; other files start with `#![dialect(Rust)]`.
- `+ - * << >>`, indexing and slicing **abort** on overflow or a bad index. Registers wrap on the
  hardware, so write `wrapping_add`, `wrapping_sub` and masks wherever a value can wrap. `as`
  truncates.
- No `static mut`, `union`, `include_bytes!`, procedural macros or `unsafe`. Constant tables are
  arrays of plain integers, never of tuples or structs.
- `format!`, `Vec`, `String`, `Option`, `Result`, `std::fs::read`, `std::env::args` exist.
  Buffered writers do not: build a `String`/`Vec<u8>` and write once.

## How the code must be shaped (so it can be proved later)

- State is plain data: structs, fixed arrays, `Vec<u8>`, integers, bools, enums. No references
  between parts, no `Rc`, `RefCell`, `Box<dyn>`, callbacks, globals or statics.
- No IO and no host state in `crates/`. Only `src/` and `tools/` do IO.
- Enums, not traits, for variants (MBCs, opcodes groups, PPU modes). No `dyn`.
- Small functions: bodies under ~60 lines, each `match` under ~40 arms (split a 256-opcode
  dispatch into groups).
- Plain control flow: `for`, `while`, `if`, `match` with plain arms; no match guards, no closures
  capturing `&mut`, no iterator chains in machine logic.
- No hidden hardware constants: anything consoles differ on is a `PowerOn` field.
- Keep the public interfaces in each crate's `lib.rt` as docs/design.md describes them; if you need
  a change, write it in your report.

## Hardware facts need a source and a test

You remember Game Boy behaviour imperfectly. Treat memory as a guess.

**One behaviour.** ratboy is a single emulator with a single behaviour: the most hardware-accurate one.
No presets, no compatibility modes, no switches that change behaviour. It emulates one console per model:
**CGB = CPU CGB-C, DMG = DMG-B** (where the most hardware measurements exist). Test ROMs written for other
revisions do not apply. Genuine hardware nondeterminism (power-on RAM contents and similar) is an explicit
input with one documented default, not a mode.
1. **Documented hardware behaviour is rule number one.** ratboy aims for a hardware-accurate design, so
   hardware evidence decides: hardware test ROMs (Gambatte's hwtests measured on CGB-C/DMG-B, mooneye,
   blargg, SameSuite, mealybug, acid2, AGE), documented hardware research and reverse engineering (Pan Docs
   https://gbdev.io/pandocs/, Gekkio's gbctr https://gekkio.fi/files/gb-docs/gbctr.pdf, blargg's and
   others' published hardware findings, the gbdev wiki). When hardware behaviour is documented, implement
   it, even where no test ROM on disk checks it and even where Gambatte differs: write a directed test that
   pins the documented behaviour, cite the source, and list the difference from r717 in `docs/oracle.md`.
2. **Gambatte-Speedrun r717 is the reference only where hardware behaviour is unknown** (source at
   `F:\ratboy-ref\gsr-r717`), and an outside comparison tool (the oracle) where it agrees with hardware.
   ratboy is GPL-2.0-only, so porting r717 code is allowed: every file that derives from it starts with a
   comment `// Derived from Gambatte-Speedrun r717 libgambatte/src/FILE (GPL-2.0-only), Copyright (C) 2007
   sinamas and contributors.` and `THIRD_PARTY_NOTICES.md` lists it.
3. If two hardware sources disagree, prefer a test measured on the target revision (CGB-C, DMG-B), then
   the more specific and more recent research; record the disagreement in a comment.
4. **Other emulators (SameBoy etc.) are not hardware evidence.** Use them only as hints; the optional
   hardware sound core (crates/apu src/hw*) came from SameBoy and is judged by hardware tests.
   If you port logic from SameBoy (MIT), say so in a comment and make sure `THIRD_PARTY_NOTICES.md`
   covers that file.

Cite the source of each behaviour in a comment. A behaviour counts as right only when a test pins it.
Mark untested timing constants `UNPINNED`.

## Building and testing

The pinned Rattle compiler runs in WSL inside ratnes's no-network sandbox. From Git Bash, in
`D:\PKM\ratboy`:

```sh
bash tools/build.sh check CRATE   # compile one crate (cart cpu ppu apu movie gb) and its dependencies; ~seconds
bash tools/build.sh dev           # compile the ratboy program -> WSL ~/rb/work/build/ratboy
bash tools/build.sh cpucheck      # compile tools/cpucheck
bash tools/build.sh test [ARGS]   # dev + cpucheck, then the Python suite (tests/) inside the sandbox
bash tools/build.sh run CMD ARG.. # run a command in the sandbox: tree at /ratnes (read-only),
                                  # executables in /work/build, test ROMs in /roms
```

**Always set `RATBOY_OUT=<your agent name>`** (e.g. `RATBOY_OUT=fifo bash tools/build.sh fast`): outputs then go to
`/work/build/<name>/`, so other agents' builds never overwrite the executable you are testing. Point
`RATBOY=/work/build/<name>/ratboy-fast` at your own copy.

These builds check no proof. Compile often: it takes seconds. Other agents share the machine, so do
not run more than one build at a time from your own work, and never in a tight loop. Crate list and
dependencies: `tools/crates.txt` (orchestrator-owned).

Tests are Python `unittest` files `tests/test_*.py` that drive the built executables (env `RATBOY`,
`CPUCHECK`, `RATBOY_ROMS=/roms`); `tests/harness.py` builds synthetic ROMs. Test ROM suites live in
`F:\ratboy-roms` (`/roms` in the sandbox), fetched by `tools/fetch-test-roms.sh`. Never add a ROM, boot
ROM or save file to the repository: it would be illegal to distribute. Games and boot ROMs live in WSL
`~/rb/games` (`/games` in the sandbox), test ROMs in `F:\ratboy-roms`; a pre-commit hook
(`tools/check-no-roms.py`) refuses binaries, ROM/save extensions and anything containing the Nintendo logo.

## Working in the shared tree

Many agents build the same tree at once, so one broken file blocks everyone.

- Never leave an imported file broken. A new Lean module is imported from `lean/RatboyModel.lean` or
  `lean/RatboyCheck.lean`, and a new spec module gets its `pub mod` line in `specs/Lib.antt`, only once it
  builds and passes; keep work in progress in a file nothing imports, or in a private copy.
- Lean: no global `macro`, `notation` or `syntax` (use `local`), and build structures with named fields
  (`{ a := .., b := .. }`), not `⟨..⟩`, so a new field elsewhere does not break your proof.
- Proofs use only the axioms `propext` and `Quot.sound`; CI rejects `Classical.choice` and `sorry`.
  `beq_self_eq_true` on `UInt*` and `simp` on `if` conditions or `Bool` goals can pull in `Classical.choice`.
- Full test suites (test_quick with RATBOY_QUICK_ALL, the unfiltered test_gambatte/test_screens/test_mooneye) are run
  only by the `suite-runner` agent, continuously on a snapshot of the shared tree (latest results in
  F:\ratboy-ref\runner\latest.md; ask it for a run after a landing). Other agents run filtered subsets
  (RATBOY_FILTER) covering their change, plus ppucheck/quickcheck at moderate size.
- In `proofs/Invariants.antt`, every `from` line goes in the header block at the top (AnTT requires it), not next to
  your new records; method invariants are named `impl-<Type>-<method>-given`.
- Edit shared files (`lib.rt`, `Lib.antt`, `export.py`, `RatboyModel.lean`, docs) with targeted edits after
  re-reading them, never by copying a whole file over the tree; merge private work back as a patch.

## Public wording

This repository is public. In code, comments, docs and commit-ready text, never name commercial games
(write "a commercial MBC5 game", "the target game"), speedrun websites or leaderboards. Game-specific
analysis lives outside the repository. Gambatte-Speedrun is named only as the reference emulator and in
licence attributions.

## Boundaries

- Change only the files your brief lists. Report needed changes elsewhere.
- Do not run git commands that change anything (no commit, push, checkout, reset, stash). The
  orchestrator commits.
- Do not weaken or delete a test to make it pass.
- Never kill processes by name; only PIDs you started.

## Your report

End with: what you built, tests written and their status, every hardware behaviour implemented but
not pinned by a test (with its source), and anything unfinished.
