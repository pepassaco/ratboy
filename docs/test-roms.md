# Hardware test ROMs

`tools/fetch-test-roms.sh [DEST]` puts them in `F:\ratboy-roms` (`/mnt/f/ratboy-roms`), never in the
repository:

| What | Pinned as |
| --- | --- |
| `game-boy-test-roms/`: [c-sp/game-boy-test-roms](https://github.com/c-sp/game-boy-test-roms) v7.0, prebuilt ROMs and reference screenshots of all the suites below except SM83 | release zip, SHA-256 `b9a9d7a1075aa35a3d07c07c34974048672d8520dca9e07a50178f5860c3832c` |
| `gbc-hw-tests/`: [AntonioND/gbc-hw-tests](https://github.com/AntonioND/gbc-hw-tests) (MIT), prebuilt ROMs with cartridge RAM dumps from real DMG, Game Boy Pocket, CGB (CPU CGB D), Game Boy Advance and Game Boy Advance SP units; `tests/test_gbchw.py` runs the Game Boy Advance family cases | commit `631e60000c885154a8526df0b148847f9c34ce42` |
| `sm83/v1/`: [SingleStepTests/sm83](https://github.com/SingleStepTests/sm83), 500 JSON files, 1000 cases each | commit `f9c30210245dd691661db39f5ace022c465ecc2f`; SHA-256 of the sorted `sha256  name` list `c887224dde706565ea03f8990993ebec81c9ad4a14d6e5f30ac07a265cade1b4` |

Each suite's own `game-boy-test-roms-howto.md` inside the collection gives its exit condition and
verdict; the runners follow those.

## Suites

Case counts are ROM × console model, as the runners list them, applicable or not.

| Suite (runner, `tests/expected/` name) | Cases | Covers | Verdict | DMG / CGB |
| --- | ---: | --- | --- | --- |
| blargg (`test_blargg.py`, `blargg`) | 80 | CPU instructions, instruction and memory access timing, interrupt timing, HALT bug, OAM bug, DMG and CGB sound | In order: `$A001-3` = `DE B0 61` with `$A000` ≠ `$80`, then `$A000` = 0 passes; else serial text `Passed`/`Failed`; else the screenshot. Runs the how-to's emulated time. | `dmg_sound`, `oam_bug` DMG only; `cgb_sound`, `interrupt_time` CGB only; the rest both |
| mooneye (`test_mooneye.py`, `mooneye`) | 194 | CPU/timer/interrupt/DMA/PPU/serial timing, boot state, MBC1/2/5 | `LD B,B` with B,C,D,E,H,L = 3,5,8,13,21,34. `manual-only/sprite_priority`: screenshot | By name suffix: `-GS`, `-dmg*`, `-mgb`, `-sgb*`, `-S` DMG; `-C` (the CGB and AGB family, not revision C), `-cgb*`, `-A` CGB; none both. `madness`, `utils` not run |
| SameSuite (`test_mooneye.py`, `samesuite`) | 80 | APU internals (via PCM12/34), HDMA/GDMA, PPU palette blocking | As mooneye | CGB, and two APU tests on DMG too. Most channel 1, 2 and 4 APU tests have no documented CGB-C result |
| Gambatte hwtests (`test_gambatte.py`, `gambatte`) | 5225 | The speedrun emulator's own hardware measurements: STAT/LY/mode timing, window, sprites, OAM DMA, HDMA, speed switch, timer, serial, sound | See below; 16 frames | Per file name (`dmg08`, `cgb04c` = CGB-C) |
| acid2, cgb-acid-hell (`test_screens.py`, `acid2`) | 4 | PPU rendering rules | Screenshot at `LD B,B` | dmg-acid2 on both; cgb-acid2 CGB |
| mealybug-tearoom (`test_screens.py`, `mealybug`) | 51 | Register writes during mode 3 | Screenshot at `LD B,B` | DMG against `_dmg_b` (cases with only `_dmg_blob` do not apply); CGB against `_cgb_c`. Only `ppu/`; `dma/` and `mbc/` have no runner yet |
| AGE (`test_screens.py`, `age`) | 58 | STAT/LY/VRAM/OAM access timing, HALT, speed switch, mode-3 writes | Fibonacci registers, or screenshot where one exists (on CGB, one of a revision C) | By name (`dmgC`, `cgbBCE`, `ncm…` = CGB in DMG mode) |
| GBMicrotest (`test_screens.py`, `gbmicrotest`) | 513 | Single-fact DMG timing probes | `$FF82` = `01` after 2 frames | DMG |
| bully, strikethrough, mbc3-tester, firstwhite, turtle (`test_screens.py`, `screens-misc`) | 9 | Assorted | Screenshot after a fixed time | As the table in the file |
| SM83 (`test_cpu.py`) | 500 opcodes | The CPU core alone: state and bus trace per M-cycle | `tools/cpucheck`; `RATBOY_CPU_CASES` cases per opcode (default 100, `all`) | |

In the collection but not run: the wilbertpol fork of mooneye (ends on opcode `$ED`), rtc3test and
tellinglys (need button input), scribbltests (interactive or informal).

## Gambatte's naming convention

From `test/testrunner.cpp` (gambatte-core, and gambatte-speedrun r717 at `F:\ratboy-ref\gsr-r717`,
whose `test/hwtests` has the `.asm` sources of the same 3524 ROMs, no built ones). Described here,
not copied.

- `dmg08_cgb04c_out<X>`: both consoles expect `<X>`. Otherwise `dmg08_out<X>` is the DMG's, and a
  `cgb04c_out<Y>` after it the CGB's. Otherwise any `_out<Y>` is the CGB's alone. `xout` marks no
  expectation.
- `<X>` = `audio0` / `audio1`: the last frame is silent (all samples equal) / is not.
- `<X>` = hex digits: the top row of the screen shows them as 8×8 glyphs from x = 0, black on white
  (each channel compared on its top 5 bits).
- `<name>_dmg08_cgb04c.png`, `<name>_cgb04c.png`, `<name>_dmg08.png`: the frame must equal it, CGB
  colours being `R=(13r+2g+b)/2, G=(3g+b)*2, B=(3r+2g+11b)/2`. The runner converts our picture.

Gambatte runs 15 frames after the boot ROM; so do we, or 16 from the post-boot state.

## Screenshot colours

`--png` writes CGB channels as `(c << 3) | (c >> 2)` and DMG shades as `$FF $AA $55 $00`, which is
what the collection's references use. Comparison ignores the low 3 bits of each channel. A DMG ROM
on a CGB must get the boot ROM's compatibility palettes.

## Applicability and expected results

ratboy has one behaviour, so there is one run per case. Frame counts start when the boot ROM hands
over.

`tests/applicability.txt` says which cases apply to the two consoles ratboy emulates, a DMG-B and a
CPU CGB-C, as glob rules on the case ids with a reason; a case no rule matches applies. Only
applicable cases are run, and each suite reports "X of Y applicable". A rule is justified by the
test's name or its suite's documentation, never by what ratboy passes.

`tests/expected/<suite>.txt` is the ratchet: the applicable cases that pass. A run fails if a listed
case fails or disappears, and if an unlisted case passes, so progress gets recorded.
`RATBOY_UPDATE=1` adds the new passes and `RATBOY_UPDATE=force` rewrites the lists. The lists in
`tests/expected/r717/` are historical ([test-consistency.md](test-consistency.md)).

Power-on RAM is nondeterministic on real consoles. The runs use the reference emulator's power-on
data, except GBMicrotest and AGE on DMG, which start through the boot ROM with OAM and RAM zeroed:
that data leaves visible junk sprites in OAM, and ROMs that set only a few entries then see them
(their authors' consoles evidently showed none).

One reference picture is corrected: `mbc3-tester-cgb.png` has a green, `#7BFF4A`, that the CGB boot
ROM's palettes do not contain (the suite's how-to says `#7BFF31`); the runner compares it as
`#7BFF31`.

`RATBOY_GAMES` (default `/games`) names the directory with `cgb_boot.bin`, `dmg_boot.bin` and
`poweron-r717-{cgb,dmg}.bin`. None of these is part of the repository. Every run also writes what
passed to `$RATBOY_RESULTS` (default `/work/results` inside `tools/build.sh test`, which is
`~/rb/work/results/` in WSL).

## Running

```
bash tools/build.sh test                      # everything
bash tools/build.sh test -p 'test_mooneye.py' # one file
```

`RATBOY`, `CPUCHECK` and `RATBOY_ROMS` say where things are; `RATBOY_FILTER=text` limits suites to
ids containing `text`; `RATBOY_JOBS` sets emulators per suite; `RATBOY_REQUIRE_ROMS=1` turns skips
for missing files into failures. `tests/test_cli.py` and `tests/test_harness.py` need no downloaded
ROM: `tests/harness.py` assembles SM83 and builds images itself.
