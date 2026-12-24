# Everything unknown is a parameter

Defaults make ratboy match Gambatte-Speedrun r717 in Game Boy Player mode (the leaderboard setup).
Sources and tags as in [semantics-power.md](semantics-power.md).

**Gambatte models no power-on randomness.** All memory starts from fixed data. The only random number
in the reset path is the frontend's fade length.

## `PowerOn` fields

| Field | Default | Source |
|---|---|---|
| model | CGB in AGB/GBP mode (boot ROM AGB patch) | `psrdata.h:77` |
| revision | CPU CGB C behaviour ¹ | hwtests names `cgb04c` |
| boot ROM | user's CGB boot ROM, 0x900 bytes | `psrdata.h:36` |
| WRAM (32 KiB) | r717 CGB pattern, below | `initstate.cpp:32-708` |
| VRAM (16 KiB) | zero, plus logo tiles, below | `initstate.cpp:983-1029` |
| OAM $FE00–$FE9F | all $00 | `initstate.cpp:1031-1084` |
| $FEA0–$FEFF | fixed 96-byte dump ($FEA0–$FEBF, $FEC0–$FEDF, $FEE0–$FEFF blocks repeating every 8 bytes within each block) | same |
| HRAM, IO bytes | fixed 256-byte dump for $FF00–$FFFF, then DIV = 0, LCDC = 0, LY = 0 | same, and `:1201-1203` |
| wave RAM | bytes $FF30–$FF3F of that dump ($00,$FF alternating) | same |
| CGB BG palettes | all $7FFF | `initstate.cpp:1153-` |
| CGB OBJ palettes | fixed 64-byte dump | same (`cgbObjpDump`) |
| CPU/DIV/PPU phase | system counter 8 at first fetch, PPU video cycle 0, LCD off | `initstate.cpp:1175-1276` |
| cartridge RAM with no save file | all $FF | `initstate.cpp:1371` |
| reset stall | 6 619 136 T (GBP) | `psrdata.h:81` |
| reset fade | 1 234 567 + r samples, r ∈ [0, 35111] | `psrdata.h:41,80` |

¹ Gambatte has one CGB behaviour set, verified by its authors against `cgb04c` (CPU CGB C) hardware
tests; its test names are the only source found for this. The AGB flag in r717 changes only the boot
ROM. So "r717 GBP" is CGB-C behaviour plus B = 1, not real AGB behaviour.

r and the press time are **inputs**, not power-on state: the machine takes "power goes down at cycle
T"; a movie or search chooses T. r is uniform, so a runner can aim T only to within about a frame.

## The data, and how to get it without copying it into the repo

The dumps are long tables inside GPL source. Do not paste them into ratboy. `PowerOn` should take
them as byte arrays; a tool can extract them from the reference checkout into a file outside the repo
(for example `F:\ratboy-ref\poweron-r717.bin`), or ratboy can be given a dump taken from r717.

WRAM pattern (CGB, r717), as an algorithm:
1. Banks are 4 KiB. In $0000–$07FF of bank 0, each 16-byte row is 8 × $FF then 8 × $00.
2. In $0800–$0FFF each row is 8 × $00 then 8 × $FF.
3. In $0E00–$0FFF additionally byte 2 of each row = $FF and byte 10 = $00.
4. Banks 1 and 3–7 are copies of bank 0; bank 2 is all $00.
5. Then a list of several hundred single-byte overrides over the 32 KiB (`cgbWramDumpDiff`,
   `initstate.cpp:33-683`) is applied. These cannot be derived; they must be extracted.

VRAM: all $00; then bytes at even offsets from $8010 to $819E receive a 200-byte logo-tile table;
odd offsets stay $00. DMG only: tile map bytes $9904–$9910 and $9924–$992F are also set. The CGB boot
ROM rewrites VRAM, so this matters only before the boot ROM does.

DMG WRAM (`initstate.cpp:711-981`): 256-byte stripes of $00/$FF, inverted in the second 2 KiB, bank 1
a copy of bank 0, then overrides.

Pokémon Yellow is expected to clear work RAM early in its start-up code (not checked here), and the
boot ROM sets the IO it needs, so most of these bytes should not affect the route. Bit-exact
differential tests and `Gb::key` comparisons against r717 do need them.

## Other choices

| Choice | r717 (default) | GSE | Hardware / SameBoy |
|---|---|---|---|
| RAM at power-on | fixed dumps | fixed dumps (AGB set in GBP) | random, model-dependent (SB `gb.c:1454-`) |
| WRAM/VRAM across hard reset | reinitialised | kept | depends on whether power is lost; unverified |
| Reset cut point | instruction boundary | instruction boundary (`cpu.cpp:535`) | unverified |
| RTC base | host clock at load | cycle based in the core | real time |

RTC is irrelevant for Yellow (MBC5, no RTC). For MBC3 games the RTC must be a parameter too, never
the host clock inside `crates/`.
