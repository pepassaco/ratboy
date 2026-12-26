# Comparing ratboy with the r717 oracle

The oracle is a headless build of Gambatte-Speedrun r717's core. It is a comparison tool, not a
reference for ratboy's own behaviour. It is GPL, so it lives outside this repository, in
`F:\ratboy-ref\gsr-harness` (its `README.md` has the build and every option). Nothing from it may be
copied here. The boot ROMs and game ROMs stay where they are; never add them or a .sav.

A comparison is valid where r717 agrees with hardware. Where they differ, the difference is expected
and listed under "Known expected differences" below. It is not a ratboy bug. Where hardware behaviour
is unknown, r717 is the best available reference (docs/nondeterminism.md).

The output format both sides write is specified in docs/interfaces.md, "Oracle dump format".

## Running it

To compare, run ratboy normally and the oracle in its plain CGB mode (`--gbc`). There are no presets.

> **Always pass `--gbc` for a CGB comparison.** Without it the oracle's `cgb` model is r717's Game Boy
> Player platform (CGB mode plus r717's GBA flag), a different console from ratboy's CPU CGB-C. A run
> compared without `--gbc` diverges at the boot ROM handover, and every timing-derived value after it
> (DIV reads, anything seeded from them) can differ. That is the console, not a ratboy bug.
>
> What the GBA flag changes in r717 (libgambatte `memory.h` and `tima.cpp`):
> - **Boot handover.** Boot ROM bytes $F3-$FF are replaced by the GBA-family tail: the final
>   `call $05D0` sits one byte earlier and an `inc b` follows the `$FF70` write. The game therefore
>   starts one M-cycle later relative to DIV and the PPU, with B = $01 instead of $00 (Pan Docs, "Power
>   Up Sequence", CPU registers: B bit 0 is set on a GBA). The call's return address left in HRAM
>   ($FFFC) differs by one as well, which is usually the first differing byte in a dump.
> - **Timer quirk.** On a TAC write that enables the timer, r717 increments TIMA when the old
>   frequency's DIV bit is 1 and the new one's is 0, even if the timer was off before.
>
> These are the Game Boy Advance family's console, ratboy's `--model agb` (docs/semantics-power.md).

To compare with r717's Game Boy Player platform, run the oracle without `--gbc` and ratboy with
`--model agb` (same boot ROM and power-on data); add `--reset-stall gbp` to ratboy when the movie
has a hard reset (docs/semantics-power.md, "How long the power is off"):

```sh
$O run "$ROM" --bios $BIOS --movie run.rbm --out $W/oracle.txt
ratboy run "$ROM" --boot $BIOS --model agb --reset-stall gbp --movie run.rbm --dump $W/ratboy.txt
```

The expected differences are those of the CGB comparison plus the Game Boy Advance family list under
"Known expected differences". The boot hand-over itself is the same instruction edit on both sides.

In WSL (from Git Bash set `MSYS_NO_PATHCONV=1` and use `wsl -e bash -c '...'`):

```sh
source /mnt/f/ratboy-ref/gsr-harness/env.sh        # $O $ROM $BIOS $DMG $W
$O run "$ROM" --gbc --bios $BIOS --movie run.rbm --out $W/oracle.txt
ratboy run "$ROM" --boot $BIOS --model cgb --movie run.rbm --dump $W/ratboy.txt
python3 -I /mnt/f/ratboy-ref/gsr-harness/tests/compare.py $W/oracle.txt $W/ratboy.txt
```

For a DMG cartridge, use `--model dmg` in ratboy and `--model dmg --bios $DMG` in the oracle. `--dump` is the dump option of `ratboy run`. ratboy also needs r717's power-on data
(`--poweron`) to match: without it WRAM, OAM, IO and the palettes differ from the first sample.
`tools/extract-poweron.py` builds that file from r717's fixed dumps. It is never stored in the repo.

## Narrowing a difference

1. `compare.py` names the first differing sample and the fields that differ.
2. Run both again with `--dump-at <k-1>,<k> --dump-dir DIR` (one directory each) and `cmp -l` the
   region's `f<k>.<region>.bin` files.
3. Run both again with a small `--every` (`--dump-every` in ratboy) to close in; `8` samples every
   instruction. Limit the run with `--ticks`.

## What must match

- **Ticks.** Tick 0 is power-on, with the system counter reading 8 at the first opcode fetch.
- **Power-on data.** Match with `--poweron` (see above); otherwise memory differs from the start.
- **Buttons.** The oracle applies an event at the first instruction boundary at or after its tick;
  ratboy applies it per M-cycle. A joypad read in the same instruction can therefore differ.

## Known expected differences

These differ by design. A mismatch in one of them is not a ratboy bug.

- **Game Boy Advance family (`--model agb`) against r717's Game Boy Player mode** (the oracle
  without `--gbc`):
  - *TAC writes.* r717 adds a bare `tima_++` on every write that enables the timer when the old
    frequency's bit is 1 and the new one's 0, also when the timer was on already (then TIMA moves
    twice), and never overflows through it (no TMA reload, no interrupt). ratboy follows the Game Boy
    Advance dump of gbc-hw-tests (docs/semantics-gb.md, Timer): one tick in total, an ordinary
    increment, and from select 01 to 10 also when both bits are 1 and counter bit 9 is 0.
  - *$FEA0-$FEFF.* ratboy reads the high nibble twice and ignores writes (Pan Docs; gbc-hw-tests
    Game Boy Advance dumps); r717 keeps its RAM there.
  - *Wave RAM while channel 3 plays.* ratboy reads $FF and ignores writes (Pan Docs); r717 uses
    the CGB behaviour.
  - RP ($FF56) reads bit 1 as 1 on both, as on the hardware (no infrared port).

- **An object at X=0 with SCX&7 ≠ 0** lengthens mode 3 (pinned on CPU CGB C by AGE `stat-mode-sprites-*`);
  r717 does not model this. On a commercial MBC5 game this moves one STAT interrupt by one M-cycle around
  frame 976, after which the stack contents briefly differ. Expected; not a bug.
- **DMG length counters across NR52 power-off.** On a DMG ratboy keeps the four length counters
  when NR52 turns the APU off; r717 refills them to the maximum (it writes 0 to NR10-NR51 and counts
  NRx1 = 0 as a load). Pan Docs, "Audio Registers", NR52 (the length timers on monochrome models are
  not cleared); gbdev wiki, "Gameboy sound hardware", Power Control (DMG-03/05/06, MGB-01:
  "Preserved and can be written while off"). No test ROM decides it (tests/test_apulength.py).
  Visible in DMG mode as a channel that stops earlier in ratboy after a power cycle. CGB is the same
  in both.
- **CGB length counters across NR52 power-off.** On a CGB ratboy leaves the four length counters at 0;
  r717 refills them to the maximum. gbdev wiki, "Gameboy sound hardware", "Differences" (CGB-02/04/05:
  "Always zero at power on"). Visible only under the extra length clock of an NRx4 write
  (tests/test_hw_apu.py, `LengthZeroOnCgbPowerOn`).
- **Noise channel and NR43.** ratboy clocks the noise register from a free-running 14-bit ripple counter
  that only APU power resets: a prescaler loaded from NR43 bits 0-2 steps it, and the register shifts
  when the bit NR43 bits 4-7 select rises (the DMG-CPU B netlist, https://github.com/msinger/dmg-sim,
  dmg_cpu_b.sv). A trigger reloads the prescaler, not the counter. r717 instead restarts the period and
  clocks the register at every NR43 write. On a CGB the same model is used; LIJI reports extra clocks on
  CGB-C when the upper NR43 bits change, varying between consoles (SameBoy issue 397). Those are not
  modelled (UNPINNED). Visible as different noise samples and PCM34 values after NR43 writes or
  retriggers.
- **$FF76 and $FF77 (PCM12 / PCM34).** On hardware these are live registers that show the channel
  outputs. r717 reads a constant there. ratboy returns the live outputs.
- **Power cut.** r717 cuts at an instruction boundary; ratboy cuts at the next M-cycle
  (docs/semantics-power.md).
- **Hard reset.** r717 holds the CPU for a 6 619 136 T stall after reset; ratboy has no stall. Compare
  state before a reset, or allow for the stall when comparing after one (below). Ctrl+R's fade is
  the oracle's frontend; ratboy has no equivalent.
  To compare after a reset, power ratboy on at r717's reset instruction boundary (the first at or after
  the reset tick) plus 13 238 272 ticks (the stall). Every state field then matches sample for sample,
  apart from the picture just after power-on: r717 may emit its first LCD-off picture earlier after a
  reset than after a fresh power-on (once measured: within 244 720 ticks of resuming instead of
  280 896). With the LCD off nothing is displayed, so this is a picture-emission convention, not
  console behaviour. Compare `frame` hashes from the first LCD-on frame after a reset.
  The interrupt flag register can also differ for one sample right after the reset: r717 keeps
  taking the movie's button presses during its stall and latches the joypad interrupt (IF bit 4),
  while ratboy is powered off then. This is a consequence of the stall convention, not console
  behaviour; the flag is equal again at the next sample.
- **FF50.** r717 unmaps the boot ROM on a write of any value; ratboy requires bit 0.
- **STOP.** r717 freezes the CPU; ratboy follows the hardware (DIV reset, system counter stops,
  joypad wake, KEY1 speed switch).
- **Mappers.** ratboy follows hardware mapper behaviour (docs/semantics-cart.md); r717 has its own
  quirks there.
- **Serial fast clock in DMG compatibility mode.** On a CGB running a DMG cartridge, SC = $83
  selects no fast clock: the internal clock is 8192 Hz only (Pan Docs, "Serial Data Transfer",
  "Internal Clock"). r717 runs the transfer at the fast rate there.
- **BCPS/OCPS auto-increment in DMG compatibility mode.** A BGPD/OBPD write does not advance the
  index there (Pan Docs, "Palettes", FF69). r717 advances it.
- **VRAM DMA from $E000-$FFFF.** ratboy reads cartridge RAM $A000-$BFFF (TCAGBD, "The Cycle-Accurate
  Game Boy Docs", 9.6.3). r717 reads echo WRAM below $FE00 and $FF from $FE00 up.
- **MBC3 clock latch.** Only a $00 write to $6000-$7FFF followed by $01 latches (Pan Docs, "MBC3";
  TCAGBD, MBC3). r717 also latches on a first $01 with no $00 before it.
- **Starting without a boot ROM.** r717 has no such start: it always runs a boot ROM, so compare with a
  boot ROM on both sides. Without `--boot`, ratboy starts in the state the DMG-B or CGB boot ROM leaves
  at $0100 (Pan Docs, "Power Up Sequence"; compared with a run of each boot ROM by
  tests/test_boot_state.py). Two parts are the boot ROM's own data, which this repository does not hold,
  and differ from a run with the boot ROM:
  - VRAM tile $19 ($8190-$819F), the registered mark;
  - on a CGB, the boot ROM's work data in WRAM bank 2 ($D000-$DCFC, zero without a boot ROM).

The rest of sound, and HALT, are not on this list: ratboy's sound core is derived from r717, and its HALT follows
the Gambatte hardware tests, so they should agree.

## Test ROMs

`$O run ROM --bios $BIOS --frames N --png shot.png` (`--model dmg --bios $DMG` for DMG, `--gbc` for
CGB). The last output line has the registers: a mooneye pass is `bc 0305 de 080d hl 1522`.

r717 passes all 5225 checks of the Gambatte hwtests (3352 CGB, 1873 DMG); per-ROM verdicts are in
`F:\ratboy-ref\gsr-harness\tests\hwtest-verdicts.tsv`. Any hwtest ratboy fails is a ratboy bug.
