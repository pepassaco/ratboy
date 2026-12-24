# Power, hard reset and boot

Target: what the Pokémon Yellow Any% leaderboard runs. Gambatte is GPL: this file describes
behaviour only. Copy neither code nor data tables from it.

## Sources

| Tag | What | Where |
|---|---|---|
| r717 | Gambatte-Speedrun r717 (release tag, commit 98ef6ad), the version in the user's `gambatte_speedrun.exe` | `F:\ratboy-ref\gsr-r717` (git worktree of `F:\ratboy-ref\gambatte-speedrun`) |
| GSE | GSE, the successor (master 1695137, gambatte-core 5a41a68) | `F:\ratboy-ref\GSE` |
| SB | SameBoy `Core/gb.c` | https://github.com/LIJI32/SameBoy |
| Rules | pkmnyellow game rules, updated 2026-10-21 | https://www.speedrun.com/api/v2/GetGameRules?gameId=76r33v68 |

Paths below are relative to `libgambatte/src/` unless they start with `gambatte_qt/` or `GSE.`.

**Do not use the `gambatte-speedrun` HEAD checkout or its `gambatte_core` submodule (6e475f7) as the
reference.** r717 has its own `libgambatte/` in-tree and differs a lot from that submodule.

## What the leaderboard requires (Rules)

- Allowed emulators: the latest GSE **in GBP mode**, or Gambatte-Speedrun r717, with a GBC BIOS.
- Any% (ENG): hard reset during the run is allowed. Timing is RTA.
- Runners prove the emulator with a Ctrl+R hard reset (menu reset also counts) before or during the
  first 10 minutes, or by capturing the whole emulator window.
- No save file at the start. No save states, no speed-up.

## Platform: "GBC BIOS" means Game Boy Player mode

r717's PSR build offers only the Game Boy Player platform, and its releases say runs on other
platforms are rejected. GBP = `CGB_MODE | GBA_FLAG`, CGB BIOS (0x900 bytes, CRC-32 0x31672598
with byte 0xFD zeroed), reset fade 1234567 samples, reset stall 101 × 32768 samples
(`gambatte_qt/src/psrdata.h:36,77-82`).

A *sample* is 1/2097152 s: 2 T-cycles at single speed (`gambatte.cpp`, `runFor(samples * 2)`).

## Boot ROM

- Mapped at $0000–$00FF and $0200–$08FF while `biosMode` is set (`memory.h:94-95`).
- **AGB patch** (GBA_FLAG). r717 adds a 13-byte offset table to reads of $F3–$FF (`memory.h:22,82-85`);
  GSE patches the buffer instead (`GSE.Emu/Cores/GambatteCore.cs:116`). Both give the same bytes for
  the known CGB boot ROM (checked). Effect: the code before the $FF50 write is rearranged and ends
  with `inc b`, so the game starts with B = 1 (GBA detected). ratboy must apply this patch in GBP mode.
  Algorithm on the original image b: `b[F3] ^= 3`; `b[F5..FA] = b[F6..FB]` (old values); `b[FB] ^= 0x74`.
- r717: any write to $FF50 unmaps the boot ROM; if `FF4C & 4` (DMG cart) it also latches DMG
  compatibility mode and copies the CGB palettes to the DMG colours (`memory.cpp:1062-1071`,
  `video.cpp:213`). GSE requires bit 0 of the written value (`memory.cpp:1228-1232`).

### Pokémon Yellow is not a DMG-compatibility game

The English ROM has $143 = $80 (CGB compatible), $147 = $1B (MBC5+RAM+battery), $149 = $03 (32 KiB);
checked on the user's ROM, and pret/pokeyellow builds with `rgbfix -c`. It runs in **CGB mode**.
The boot ROM's title-checksum palette choice does not apply to it. For real DMG carts, ratboy gets
that behaviour by executing the real boot ROM; no table is needed (Pan Docs, "Power-Up Sequence",
https://gbdev.io/pandocs/Power_Up_Sequence.html).

## Hard reset in r717

### Frontend timing

1. Ctrl+R / menu (`gambatte_qt/src/gambattemenuhandler.cpp:407`) only sets a flag
   (`gambattesource.cpp:388`).
2. The flag is read at the start of the next `update()` call (`gambattesource.cpp:399-406`). A call
   runs at most 35112 samples (`gambattemenuhandler.cpp:528`) and ends early when a video frame
   completes (`gambattesource.cpp:324`). So the press is quantised to these boundaries, about once
   per frame. Joypad state is also sampled once per call (`gambattesource.cpp:290`).
3. Fade: the game **keeps running** for `1234567 + r` samples, r uniform in [0, 35111] from a
   `random_device`-seeded mt19937 (`gambattesource.cpp:166,405`, `gambattesource.h:187`). Audio and
   picture are faded in the output only.
4. Calls are clamped to the remaining fade, then `GB::reset(101 * 32768)` runs
   (`gambattesource.cpp:412-428`).

So, with C the T-cycle of the boundary at which the press was seen, the reset target is
T = C + 2 × (1234567 + r), within 1 T of sample rounding. About 0.59–0.61 s after the press.

### The cut is at an instruction boundary

The CPU loop starts an instruction only while `cycle < next event` (`cpu.cpp:529`); the end of the
requested run is such an event (`memory.cpp:158`). An instruction that **starts before T completes in
full**, including writes whose M-cycle lies after T. An instruction starting at or after T never runs.
Writes to cartridge RAM go straight into the RAM array (`memory.h`, `write`), so:

> a cartridge RAM write survives the reset iff the instruction making it started before T.

(Interrupt dispatch due at the same point may still push PC; that goes to WRAM/HRAM in this game.)

This is Gambatte's behaviour, not necessarily hardware's: real hardware can cut between the two
byte writes of one instruction. To match Gambatte, ratboy must apply `power = false` only at
instruction boundaries in Gambatte mode (first boundary at or after T). The `cycle` function itself
can stay per M-cycle; the rule belongs in whoever drives `Input::power`.

### What `GB::reset` does (`gambatte.cpp:89-106`)

1. Writes `.sav` (and `.rtc`) to disk from the RAM as it is now (`mem/cartridge.cpp:882`). This has
   no effect on the machine.
2. Re-initialises everything with `setInitState` (`initstate.cpp:1153`): CPU, WRAM, VRAM, OAM, HRAM,
   IO, PPU, palettes, APU, timer, interrupts, DMA, MBC registers. `setInitStateCart` is **not** called.
3. Stalls the CPU (halted) for 101 × 65536 T = 6 619 136 T ≈ 1.578 s (`memory.cpp:479`).
4. The boot ROM then runs from $0000.

**Survives:** cartridge RAM, RTC time base. **Everything else is the power-on value**, so an r717 hard
reset equals a fresh load apart from cartridge RAM and the stall. (A fresh load has no stall in r717.)

**Reinitialised cartridge state:** ROM bank 1, RAM bank 0, RAM disabled.

**The stall is a multiple of 65536 T**, so the DIV phase and the APU frame-sequencer phase when the
boot ROM starts are the same as at power-on. The LCD is off. Its visible effects are RTA time and
where the frontend's frame/input boundaries fall.

### Mapping onto `Input::power`

r717 = at the first instruction boundary at or after T, replace the state with
`power_on(rom, sram)` and then hold the CPU for 6 619 136 T. `power = false` for any length followed
by `true` must give `power_on` plus surviving SRAM; the 6 619 136 T is a `PowerOn` or movie parameter.

## GSE differs from r717

| | r717 | GSE |
|---|---|---|
| WRAM and VRAM on hard reset | reinitialised | **survive** (only set on load: `initstate.cpp:404`, `gambatte.cpp:63-79`) |
| OAM/IO initial data, GBP mode | CGB dumps | separate AGB dumps (IO/OAM and WRAM) |
| First load, GBP mode | no stall | 485808 samples stall (`gambatte.cpp:231`) |
| $FF50 | any value | bit 0 must be set |
| Fade, stall | 1234567 + [0,35111]; 101×32768 | same (`GambatteCore.cs:79,300`) |

The two cores also differ widely elsewhere (PPU, memory, cartridge bus). Both are legal. ratboy
should default to r717 and keep the differences above selectable.

## Power-on phase and post-boot state

At load and after reset (r717 `initstate.cpp:1175-1276`): PC = SP = 0, all registers and F zero,
IME off, not halted, cycle counter = 8 with DIV's origin at 0 (so the 16-bit system counter reads 8
at the first opcode fetch), LCDC = 0, LY = 0, PPU video cycle 0, DIV = 0, APU off with its counter =
cycle counter / 2, channel 4 LFSR = $FF, serial and OAM DMA idle, HDMA off.

With a boot ROM (the required setup), post-boot values are whatever the boot ROM leaves. r717
**requires** a boot ROM. GSE has a `NO_BIOS` path (`setPostBiosState`, GSE `initstate.cpp:434`):

| | CGB | AGB/GBP | DMG |
|---|---|---|---|
| A F B C | 11 B0 00 13 | 11 B0 01 13 | 01 B0 00 13 |
| D E H L, SP, PC | 00 D8 01 4D, FFFE, 0100 | same | same |
| cycle counter | 0x102A0 | 0x102A4 | 0x18FCC |
| system counter (cycle counter + 0x1C00, low 16 bits) | 0x1EA0 | 0x1EA4 | 0xABCC |
| PPU video cycle (line × 456 + dot) | 144×456+164 | 144×456+168 | 153×456+396 |

LCDC = $91, NR50 = $77, NR51 = $F3, NR52 = $F1. Real hardware's post-boot registers differ in places
(Pan Docs lists F and register values per model); use this only to match GSE without a boot ROM.

## Real hardware and SameBoy

- Initial RAM on hardware is semi-random and model-dependent. SB models this with random patterns
  (`reset_ram`, `gb.c:1454`); Gambatte uses fixed dumps (see nondeterminism.md).
- A real Game Boy Player reset is done by the GameCube software; Gambatte's fade and stall constants
  are its model of that. Not verified here against a hardware measurement.
- What a real cartridge does with a write in flight when the console resets or loses power is not
  established by any source read here. Treat Gambatte's instruction-boundary rule as the speedrun
  definition, not as hardware fact.

## Tests to write

1. Two SRAM writes by one `LD (a16),SP`, with T between them: both survive (Gambatte mode).
2. T exactly at an instruction's start: that instruction's write is lost.
3. After reset: SRAM kept; WRAM/HRAM/VRAM equal power-on; MBC RAM disabled, ROM bank 1.
4. DIV read by the boot ROM/first code is identical after load and after reset.
5. GBP boot: B = 1, A = $11 at $0100.
6. Differential against r717 (its `cinterface.cpp` exposes `gambatte_reset`; a shared library builds
   with `scripts/build_shlib.sh`): same reset sample, same SRAM bytes.

None of these exist yet.
