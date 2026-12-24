# Cartridge semantics (`crates/cart`)

## Sources

- Pan Docs: https://gbdev.io/pandocs/MBCs.html (MBC1, MBC2, MBC3, MBC5, HuC1, HuC3, MMM01 pages)
  and https://gbdev.io/pandocs/The_Cartridge_Header.html
- Gekkio, Game Boy: Complete Technical Reference, chapters "MBC1/2/3/30/5 mapper chip":
  https://gekkio.fi/files/gb-docs/gbctr.pdf
- mooneye-test-suite `emulator-only/{mbc1,mbc2,mbc5}`: https://github.com/Gekkio/mooneye-test-suite
- rtc3test: https://github.com/aaaaaa123456789/rtc3test
- SameBoy `Core/memory.c`, `mbc.c`, `timing.c` (MIT), as a hint only
- Gambatte-Speedrun r717 and current gambatte-core `libgambatte/src/mem` (GPL; read for
  behaviour and file layout, no code copied)

## One behaviour: the hardware

ratboy's boards behave as the hardware documentation and test ROMs say (docs/nondeterminism.md:
one behaviour, no switches). Gambatte-Speedrun r717 differs on several boards; the differences are
listed here for comparisons with the r717 oracle only. They are not selectable. (The r717 code paths
still in `r717.rt` and `rtc_r717.rt` are unreachable and will be removed.)

| | ratboy (hardware) | r717 differs |
|---|---|---|
| ROM+RAM boards ($08, $09) | RAM always enabled | answers only after $0A at $0000-$1FFF |
| MBC1 bank writes | registers are independent; MODE applies BANK2 to $0000 and RAM | a BANK1 write in mode 1 clears the upper ROM bits; BANK2 goes to the RAM bank or the ROM bank when written; $0000-$3FFF always bank 0 |
| MBC1 multicart wiring | detected (header with the same logo at bank $10) | never |
| MBC2 register decoding | A8 below $4000 | address & $6100 |
| MBC2 bank 0 | becomes 1 | stays 0 |
| MBC2 RAM | 512 nibbles, mirrored, upper nibble reads 1 | an ordinary 8 KiB |
| MBC3 ROM bank | 0 becomes 1; MBC30 has 8 bits | 7 bits, no MBC30 |
| MBC3 RAM selects beyond the RAM | open (clock boards) | mirror |
| MBC3 latch | any write | 1 written after 0 |
| MBC5 RAM enable | the whole byte $0A | low nibble $A |
| MBC5 rumble | bit 3 is the motor, not a bank bit | RAMB keeps 4 bits |
| HuC1 | RAM never disabled, $0E maps infrared | like MBC1 |
| HuC3 | mailbox and semaphore command set | its own command set |
| Reset | unbacked RAM is refilled with $FF | all cartridge RAM stays |

r717 refuses MMM01 ($0B-$0D); ratboy runs it.

## Common rules

- ROMs are padded with $FF to whole banks, a power of two, at least 32 KiB; bank numbers are
  taken modulo that. The size byte $0148 is not trusted.
- RAM size comes from $0149 (0, 1→1, 2→1, 3→4, 4→16, 5→8 banks, else 4), as in r717.
- A cartridge without save data has RAM full of $FF.
- Disabled or absent RAM drives nothing. `Cart::read` answers $FF (as r717 does);
  `Cart::read_driven` answers `None`, for a console that models the open bus value.
- A RAM write is complete when `Cart::write` returns.
- Power cycle: every mapper register returns to power-on (ROM bank 1, RAM bank 0, RAM
  disabled). Battery RAM and the clock's count stay. See docs/semantics-power.md.

## Boards

| $0147 | Board |
|---|---|
| 00, 08, 09 | none |
| 01-03 | MBC1 |
| 05, 06 | MBC2 |
| 0B-0D | MMM01 (menu in the last 32 KiB; a menu-first dump is rotated) |
| 0F-13 | MBC3 (MBC30 if >2 MiB ROM or >32 KiB RAM) |
| 19-1E | MBC5, rumble from 1C |
| FE | HuC3 (no tone) |
| FF | HuC1 |

Not modelled (refused with `UnknownMbc`): MBC6, MBC7, camera, TAMA5. M161 and Wisdom Tree are
not detected.

## Clock

`Cart::tick` is one period of the 32768 Hz crystal (the console calls it every 256 ticks);
`Cart::advance(n)` equals n calls.

- S, M 6 bits, H 5 bits, 9-bit day, halt, sticky carry. Out-of-range values count
  up and wrap without carrying. Writing seconds clears the sub-second count; halting keeps it.
  Reads come from the latch, unused bits 0; writes go to the running registers only.
- (r717 keeps one count of seconds instead and differs in latching, halting and register
  writes; `rtc_r717.rt`, unreachable.)

## Save files

- `.sav` (`sram`, `load_sram`): the raw RAM; empty without a battery; a short file leaves the
  rest. MBC2's file is 8 KiB (the 512 cells repeated, high nibble set), as Gambatte's.
- `rtc_r717(now)`: r717's 8-byte form, big-endian seconds and microseconds of the time at which
  the clock read zero, taken against `rtc_stamp` (for exchanging files with r717).
- `.rtc`, `rtc()` (`rtc_full()`): current gambatte-core's form: 8-byte
  stamp, DH DL H M S, 4-byte sub-second in 2^-22 s, latched DH DL H M S (HuC3: stamp,
  sub-minute, 256 nibbles).
- `load_rtc` takes either. No host time is read: `rtc_stamp` is "now".

## Tests

`cart::selftest::run()` returns 0 when the built-in checks on synthetic images pass, else the
number of the first failure. mooneye `emulator-only/mbc1`, `mbc2`, `mbc5` (both models): all 56
cases pass (r717 fails 20 of them: docs/test-consistency.md).

## UNPINNED

No hardware test in the repository pins these:

- MBC5 behaviour beyond mooneye's ROM banking tests: the 8-bit RAMG, RAM banking, rumble.
- MBC3 latching on any write, and open RAM bank selects beyond the RAM.
- HuC3 infrared and the `.rtc` sub-second field.
- Clock power-on value (all 0); sub-second phase is rounded to the console's 256-tick call.
- MBC2 upper nibble (open bus, usually 1).
- All of MMM01, HuC1 and HuC3.
- Unbacked RAM after a power cycle.
