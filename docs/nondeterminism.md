# Everything unknown is a parameter

## One behaviour

ratboy is one emulator with one behaviour: the most hardware-accurate it can be. There are no
presets and no behaviour switches. What is left open is only:

1. **Which console** (`PowerOn::model` and `PowerOn::agb`, `--model dmg|cgb|agb`): a CGB is a CPU
   CGB-C, a DMG is a DMG-B, and `agb` is the Game Boy Advance family (GBA, GBA SP, Game Boy Player)
   running Game Boy software: a CGB CPU with the Game Boy Advance boot hand-over
   (docs/semantics-power.md, "Game Boy Advance family"). These are the revisions with the most hardware measurements: Gambatte's hardware tests
   (`cgb04c`, `dmg08`), mealybug-tearoom (`cgb_c`, `dmg_b`), AGE (`cgbBC`). Test ROMs written for
   other revisions do not apply. `PowerOn::revision()` returns the fixed revision.
2. **The boot ROM file**, if one is given (the real boot ROM then runs; otherwise the machine starts
   in the state a boot ROM leaves, from Pan Docs).
3. **Genuine hardware nondeterminism**, as explicit inputs with one documented default (below).

Where the hardware evidence for these revisions decides, ratboy follows it. Where nothing measured
decides, Gambatte-Speedrun r717 (which passes Gambatte's 5225 hardware measurements) is the best
available reference. Choices made on that basis:

| Area | ratboy | Evidence |
|---|---|---|
| Mappers (crates/cart) | hardware behaviour | mooneye MBC1/MBC2/MBC5 tests (all pass); Pan Docs, gbctr |
| Sound unit (crates/apu) | r717-derived core | Gambatte's CGB-C sound measurements (300/300). SameSuite's APU tests target later revisions |
| PCM12/PCM34 ($FF76/$FF77) | channel outputs | Pan Docs, SameSuite |
| HALT | the second cycle reads the next opcode, which a pending interrupt uses as the fetch; DMG wakes early when the interrupt came ≥ 2 T-cycles before the check | Gambatte hwtests halt/* (158/158) |
| STOP | DIV reset, the system counter stops, a selected joypad line wakes the CPU; with KEY1 armed the speed switch | Pan Docs "Reducing Power Consumption", "CGB Registers" |
| Speed-switch pause | 0x8000 M-cycles, interrupts end it | r717 (no hardware measurement found); Pan Docs says 2050 M-cycles |
| $FF50 | a write with bit 0 set unmaps the boot ROM | Pan Docs, mooneye boot tests |
| Power off | takes effect at the next M-cycle; a write completes at its write point | design.md; no stall after power-on (a real console has none) |
| Boot ROM | the CGB boot ROM as given (no Game Boy Player patch) | a plain CGB-C |

## Nondeterminism inputs

| Input | Default | Notes |
|---|---|---|
| WRAM, VRAM, OAM, $FEA0–$FEFF, HRAM, IO bytes, palettes at power-on (`InitData`, `--poweron FILE`) | the documented pattern of `InitData::builtin` (below) | random and model-dependent on hardware. `tools/extract-poweron.py` builds a file with r717's fixed dumps (for oracle comparisons); never stored in the repo |
| System counter at the first access (`PowerOn::counter`) | 8 | the CPU/divider phase at power-on; hardware value unmeasured, 8 is r717's |
| Cartridge RAM without a save file | all $FF | r717 and common practice |
| RTC | advances only through `cycle` (32768 Hz) | `.rtc` files exchanged with Gambatte are stamped with the host clock by `src/` (`Cart::rtc_stamp`); nothing in `crates/` reads a clock |
| When the power goes down and up | an input (`Input::power`, movie `p` events) | |

`InitData::builtin` (crates/gb/src/init.rt): CGB WRAM in 4 KiB banks, in bank 0 rows of 16 bytes
are 8 × $FF then 8 × $00 in $000–$7FF and the reverse in $800–$FFF, with byte 2 of each row $FF and
byte 10 $00 in $E00–$FFF; banks 1 and 3–7 copy bank 0, bank 2 is zero. DMG WRAM: 256-byte stripes of
$00/$FF, inverted in the second 2 KiB, bank 1 a copy. VRAM, OAM, HRAM zero; BG palettes $7FFF; IO
registers at their documented power-on values.

## Comparing with Gambatte-Speedrun r717

The r717 oracle (docs/oracle.md) stays an outside comparison tool, used where r717 equals hardware.
r717 differs from ratboy by design in: Game Boy Player mode (its boot ROM patch, B = 1, its timer
quirk), its reset stall and frontend fade, power cuts at instruction boundaries, STOP freezing the
CPU, mapper quirks (docs/semantics-cart.md), and $FF76/$FF77 reading a constant.
