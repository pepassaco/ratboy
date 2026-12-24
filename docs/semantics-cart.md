# Cartridge semantics (`crates/cart`)

## Sources

- Pan Docs: https://gbdev.io/pandocs/MBCs.html (MBC1, MBC2, MBC3, MBC5, HuC1, HuC3, MMM01 pages)
  and https://gbdev.io/pandocs/The_Cartridge_Header.html
- Gekkio, Game Boy: Complete Technical Reference, chapters "MBC1/2/3/30/5 mapper chip":
  https://gekkio.fi/files/gb-docs/gbctr.pdf
- mooneye-test-suite `emulator-only/{mbc1,mbc2,mbc5}`: https://github.com/Gekkio/mooneye-test-suite
- rtc3test: https://github.com/aaaaaa123456789/rtc3test
- SameBoy `Core/memory.c`, `mbc.c`, `timing.c` (MIT): https://github.com/LIJI32/SameBoy
- Gambatte-Speedrun r717 and current gambatte-core `libgambatte/src/mem` (GPL; read for
  behaviour and file layout, no code copied)

## Common rules

- ROMs are padded with $FF to whole banks, a power of two, at least 32 KiB; bank numbers are
  taken modulo that. The size byte $0148 is not trusted.
- RAM size comes from $0149 as Gambatte sizes it (0, 1→1, 2→1, 3→4, 4→16, 5→8 banks, else 4).
  A smaller RAM ignores the upper bank bits.
- A cartridge without save data has RAM full of $FF (Gambatte's default).
- Disabled or absent RAM drives nothing. `Cart::read` answers $FF; `Cart::read_driven`
  answers `None`, for a console that models the open bus value.
- A RAM write is complete when `Cart::write` returns.
- Power cycle: every mapper register returns to power-on (ROM bank 1, RAM bank 0, RAM
  disabled). Battery RAM and the clock (running and latched registers, sub-second) stay.
  Unbacked RAM is refilled with $FF. See docs/semantics-power.md.

## Boards

| $0147 | Board | Notes |
|---|---|---|
| 00, 08, 09 | none | RAM, if any, is always enabled (Gambatte requires $0A first; no cartridge or test settles it) |
| 01-03 | MBC1 | RAMG low nibble $A; BANK1 = 0 becomes 1, decided on 5 bits; BANK2; MODE. MBC1M when ≥32 banks and bank $10 has a valid header with the same logo (Gambatte's rule): BANK2 moves to bit 4 and BANK1 bit 4 is unwired |
| 05, 06 | MBC2 | A8 selects RAMG/ROMB below $4000; 512 nibbles mirrored; upper nibble reads 1 |
| 0B-0D | MMM01 | Pan Docs register set; menu in the last 32 KiB (a menu-first dump is rotated) |
| 0F-13 | MBC3 / MBC30 | 7-bit bank (8 on MBC30), 0→1; MBC30 if >2 MiB ROM or >32 KiB RAM |
| 19-1E | MBC5 | RAMG is all 8 bits: only $0A; 9-bit bank, 0 is bank 0; rumble boards use RAMB bit 3 for the motor |
| FE | HuC3 | mailbox commands, clock; no tone, commands finish at once |
| FF | HuC1 | RAM never disabled; $0E at $0000 maps the IR port, which reads $C0 |

Not modelled (refused with `UnknownMbc`): MBC6, MBC7, camera, TAMA5. M161 and Wisdom Tree are
not detected.

## A commercial MBC5 game (the main target)

$0147 = $1B (MBC5+RAM+BATTERY), 64 ROM banks, 32 KiB RAM, no clock.

## Clock (MBC3)

`Cart::tick` is one period of the 32768 Hz crystal (the console calls it every 256 ticks);
`Cart::advance(n)` equals n calls. Registers: S, M 6 bits, H 5 bits, 9-bit day, halt, sticky
carry. Out-of-range values count up and wrap without carrying. Writing seconds clears the
sub-second count; halting keeps it. Reads come from the latch, unused bits 0; writes go to the
running registers only.

## Save files

- `.sav` (`sram`, `load_sram`): the raw RAM. MBC2: 8 KiB, the 512 cells repeated, high nibble
  set. Empty without a battery. A short file leaves the rest $FF.
- `.rtc` of r717 (`rtc_r717(now)`, `load_rtc_r717(data, now)`): 4 bytes of seconds and 4 of
  microseconds, big-endian: the time at which the clock read zero.
- `.rtc` of current gambatte-core (`rtc`, `load_rtc`): 8-byte stamp, DH DL H M S, 4-byte
  sub-second in 2^-22 s, then latched DH DL H M S (22 bytes). HuC3: stamp, 4-byte sub-minute,
  256 nibbles. No host time is read; `rtc_stamp` carries the stamp through.

## Differences from r717

- r717 enables MBC5 RAM on any value with low nibble $A. ratboy follows the hardware
  documentation (gbctr, SameBoy): only $0A. The target game writes $0A and $00, where both agree.
- r717 detects MBC1 multicarts only with a compatibility switch; ratboy uses the logo rule.

## Tests

`cart::selftest::run()` returns 0 when the built-in checks on synthetic images pass, else the
number of the first failure (MBC1, MBC1M, MBC2, MBC3 clock and `.rtc`, MBC5, MMM01, HuC1,
HuC3, `.sav`). The hardware tests are mooneye `emulator-only/mbc1`, `mbc2`, `mbc5` and
rtc3test, run through the built program.

## UNPINNED

No hardware test in the repository pins these:

- MBC5 behaviour beyond mooneye's ROM banking tests: the 8-bit RAMG, RAM banking, rumble.
- MBC3: any write to $6000-$7FFF latches (Gambatte, SameBoy; Pan Docs describes 0 then 1).
  RAM bank selects beyond the RAM on clock boards read open (Gambatte).
- Clock power-on value (all 0); sub-second phase is rounded to the console's 256-tick call.
- MBC2 upper nibble (open bus, usually 1).
- All of MMM01, HuC1 and HuC3.
- Unbacked RAM after a power cycle.
