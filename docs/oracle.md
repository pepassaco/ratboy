# Comparing ratboy with the r717 oracle

The oracle is a headless build of Gambatte-Speedrun r717's core. It is GPL, so it lives outside this
repository, in `F:\ratboy-ref\gsr-harness` (its `README.md` has the build and every option). Nothing
from it may be copied here. The boot ROMs and game ROMs stay where they are; never add them or a .sav.

The output format both sides write is specified in docs/interfaces.md, "Oracle dump format".

## Running it

In WSL (from Git Bash set `MSYS_NO_PATHCONV=1` and use `wsl -e bash -c '...'`):

```sh
source /mnt/f/ratboy-ref/gsr-harness/env.sh        # $O $ROM $BIOS $DMG $W
$O run "$ROM" --bios $BIOS --movie run.rbm --out $W/oracle.txt
ratboy run "$ROM" --boot $BIOS --preset r717 --movie run.rbm --dump $W/ratboy.txt
python3 -I /mnt/f/ratboy-ref/gsr-harness/tests/compare.py $W/oracle.txt $W/ratboy.txt
```

`--dump` does not exist until `src/` implements the format. ratboy also needs r717's power-on data
(`--poweron`): without it WRAM, OAM, IO and the palettes differ from the first sample.

## Narrowing a difference

1. `compare.py` names the first differing sample and the fields that differ.
2. Run both again with `--dump-at <k-1>,<k> --dump-dir DIR` (one directory each) and `cmp -l` the
   region's `f<k>.<region>.bin` files.
3. Run both again with a small `--every` (`--dump-every` in ratboy) to close in; `8` samples every
   instruction. Limit the run with `--ticks`.

## What must match up

- Ticks: tick 0 is power-on, with the system counter reading 8 at the first opcode fetch.
- Buttons: the oracle applies an event at the first instruction boundary at or after its tick;
  ratboy applies it per M-cycle. A joypad read in the same instruction can therefore differ.
- Hard reset: `p 0` at t0 and `p 1` at t1 means: run to the first boundary at or after t0, stay
  frozen until t1 (rounded up to a whole M-cycle), reinitialise everything but cartridge RAM, then
  stall 6619136 T. With t0 = t1 this is r717's own reset. The oracle's `--reset-at TICK` is that.
- r717's Ctrl+R (fade of 1234567 + r samples, then reset) is the oracle's `--press TICK:r`. To
  replay it in ratboy, take the `reset at tick` line the oracle prints and put `p 0` and `p 1` at
  that tick.

## Test ROMs

`$O run ROM --bios $BIOS --frames N --png shot.png` (`--model dmg --bios $DMG` for DMG, `--gbc` for a
CGB without the GBA flag). The last output line has the registers: a mooneye pass is
`bc 0305 de 080d hl 1522`.

r717 passes all 5225 checks of the Gambatte hwtests (3352 CGB, 1873 DMG); per-ROM verdicts are in
`F:\ratboy-ref\gsr-harness\tests\hwtest-verdicts.tsv`. Any hwtest ratboy fails is a ratboy bug.
