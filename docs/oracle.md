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

- **An object at X=0 with SCX&7 ≠ 0** lengthens mode 3 (pinned on CPU CGB C by AGE `stat-mode-sprites-*`);
  r717 does not model this. On a commercial MBC5 game this moves one STAT interrupt by one M-cycle around
  frame 976, after which the stack contents briefly differ. Expected; not a bug.
These differ by design. A mismatch in one of them is not a ratboy bug.

- **$FF76 and $FF77 (PCM12 / PCM34).** On hardware these are live registers that show the channel
  outputs. r717 reads a constant there. ratboy returns the live outputs.
- **Power cut.** r717 cuts at an instruction boundary; ratboy cuts at the next M-cycle
  (docs/semantics-power.md).
- **Hard reset.** r717 holds the CPU for a 6 619 136 T stall after reset; ratboy has no stall. Compare
  state before a reset, or allow for the stall when comparing after one. A reset is not comparable
  sample for sample. Ctrl+R's fade is the oracle's frontend; ratboy has no equivalent.
- **FF50.** r717 unmaps the boot ROM on a write of any value; ratboy requires bit 0.
- **STOP.** r717 freezes the CPU; ratboy follows the hardware (DIV reset, system counter stops,
  joypad wake, KEY1 speed switch).
- **Mappers.** ratboy follows hardware mapper behaviour (docs/semantics-cart.md); r717 has its own
  quirks there.

Sound and HALT are not on this list: ratboy's sound core is derived from r717, and its HALT follows
the Gambatte hardware tests, so they should agree.

## Test ROMs

`$O run ROM --bios $BIOS --frames N --png shot.png` (`--model dmg --bios $DMG` for DMG, `--gbc` for
CGB). The last output line has the registers: a mooneye pass is `bc 0305 de 080d hl 1522`.

r717 passes all 5225 checks of the Gambatte hwtests (3352 CGB, 1873 DMG); per-ROM verdicts are in
`F:\ratboy-ref\gsr-harness\tests\hwtest-verdicts.tsv`. Any hwtest ratboy fails is a ratboy bug.
