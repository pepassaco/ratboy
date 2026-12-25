# Power, hard reset and boot

This page says how ratboy powers on, powers off and hard-resets the emulated console. ratboy has one
behaviour (docs/nondeterminism.md, "One behaviour"): a CGB is a CPU CGB-C, a DMG is a DMG-B. There are
no presets and no switches for these details.

## Sources

| Tag | What | Where |
|---|---|---|
| Pan Docs | Power-up sequence, post-boot registers, STOP, FF50 | https://gbdev.io/pandocs/ |
| gbctr | Hardware reference | https://gekkio.fi/files/gb-docs/gbctr.pdf |
| r717 | Gambatte-Speedrun r717, used only for comparison (see the last section) | `F:\ratboy-ref\gsr-r717` |

## Power-on

- **Console.** `PowerOn::model` (`--model dmg|cgb`; by default taken from the cartridge header). The
  revision is fixed: CGB-C or DMG-B.
- **Volatile contents.** WRAM, VRAM, OAM, HRAM, IO bytes and palettes start from `InitData`. Real
  hardware leaves these semi-random and model-dependent, so they are an input: `--poweron FILE`
  supplies a dump, otherwise the documented pattern in docs/nondeterminism.md is used.
- **System counter.** `PowerOn::counter` (default 8) is the value the 16-bit system counter reads at
  the first opcode fetch. Its hardware value is unmeasured.
- **With a boot ROM** (`--boot FILE`), the real boot ROM runs from $0000 and does all the setup. It is
  never stored in the repository.
- **Without a boot ROM**, the machine starts in the state the boot ROM leaves at $0100 (Pan Docs,
  "Power Up Sequence"), which depends on the header: the CPU registers, the system counter, the PPU's
  and the sound unit's internal state, VRAM, OAM, HRAM and on a CGB the compatibility palettes are
  compared with a run of the boot ROM (`tests/test_boot_state.py`).
  Two parts are the boot ROM's own data and are left out: VRAM tile $19 ($8190-$819F) and, on a CGB,
  WRAM bank 2 $D000-$DCFC (zero here). Use `--boot` for an exact handover.

## FF50 (boot ROM unmapping)

A write with bit 0 set unmaps the boot ROM. A write without bit 0 does nothing. Once unmapped, the boot
ROM is not mapped again until the next power-on.

## Power off and on (hard reset)

`Input::power = false` holds the console off. While it is off the CPU does nothing, and all volatile
state decays to its power-on value. Only two things survive:

- **Battery-backed cartridge RAM.** It is kept in memory and written to the `.sav` file by `src/`.
- **The RTC** (where the cartridge has one). Its time base advances only through `cycle`
  (32768 Hz), and `.rtc` files are stamped by `src/`.

Nothing else survives: WRAM, VRAM, OAM, HRAM, IO registers, the CPU, the PPU, the APU and the timer all
return to their power-on values. Cartridge bank registers return to their reset values (ROM bank 1,
RAM disabled).

### When the cut takes effect

The power cut takes effect at the next M-cycle. A write to cartridge RAM survives exactly when it
completed (its M-cycle's write point) before the power went down. An instruction that is in progress
when the power goes down stops at its M-cycle boundary; its later writes do not happen.

### Power on again

Power comes back with no stall. The machine starts from its power-on state at once, as a real console
does, and the boot ROM (if one was given) runs from $0000.

### How long the power is off

The length of the power-off interval is an input, not a constant: `Input::power` for any length, or a
movie `p` event. A hard reset is `p 0` at one tick and `p 1` at a later tick. The off interval is
whatever the input says; ratboy adds no fixed reset time.

## STOP

STOP follows the hardware (Pan Docs, "Reducing Power Consumption" and "CGB Registers"):

- DIV is reset, and the 16-bit system counter stops.
- A joypad line that is selected can wake the CPU.
- With KEY1 armed, STOP performs the CGB speed switch.

## How Gambatte-Speedrun r717 differs

This section is for people comparing ratboy with the r717 oracle (docs/oracle.md). These are r717's
choices, not ratboy options. ratboy does not do any of them.

- **Power cut at instruction boundaries.** r717 cuts the power at the first instruction boundary at or
  after the requested point. An instruction that started before the cut finishes in full, so a
  cartridge RAM write in it survives. ratboy cuts at the next M-cycle. r717's note on this is that it
  is Gambatte's behaviour, not necessarily hardware's.
- **Reset stall.** After it restores the power-on state, r717 holds the CPU for 101 × 65536 T
  (6 619 136 T, about 1.58 s) before the boot ROM starts. ratboy has no stall. A fresh load in r717 has
  no stall either; the stall belongs to r717's reset path only.
- **Ctrl+R frontend timing.** r717's reset key sets a flag that is read at the next frontend update. The
  game then keeps running for 1 234 567 + r samples (r is random in [0, 35111]) while the picture fades,
  and the reset follows. That is frontend timing, not console behaviour.
- **Game Boy Player mode.** r717 offers only this platform: the CGB boot ROM with the GBA flag set and
  a boot ROM patch that leaves B = 1. ratboy emulates a plain CGB-C.
- **$FF50.** r717 unmaps the boot ROM on a write of any value. ratboy requires bit 0.
- **STOP.** r717 freezes the CPU. ratboy follows the hardware behaviour above.
- **Reset contents.** r717's power-on contents of WRAM, VRAM, OAM and IO are its own fixed dumps, and
  the oracle uses them. ratboy's defaults are the documented pattern, unless `--poweron` is given.
