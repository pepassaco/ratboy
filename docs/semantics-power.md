# Power, hard reset and boot

This page says how ratboy powers on, powers off and hard-resets the emulated console. ratboy has one
behaviour (docs/nondeterminism.md, "One behaviour"): a CGB is a CPU CGB-C, a DMG is a DMG-B, and the
Game Boy Advance family is a third console (below). There are no presets and no switches for these
details.

## Sources

| Tag | What | Where |
|---|---|---|
| Pan Docs | Power-up sequence, post-boot registers, STOP, FF50 | https://gbdev.io/pandocs/ |
| gbctr | Hardware reference | https://gekkio.fi/files/gb-docs/gbctr.pdf |
| r717 | Gambatte-Speedrun r717, used only for comparison (see the last section) | `F:\ratboy-ref\gsr-r717` |
| gb-bootroms | Disassembly of the boot ROMs, `src/cgb.asm` with its `agb` variant | https://codeberg.org/ISSOtm/gb-bootroms |
| TCAGBD | The Cycle-Accurate Game Boy Docs, section 5.1 (system counter at $0100) | https://github.com/AntonioND/giibiiadvance/blob/master/docs/TCAGBD.pdf |
| mooneye | `misc/boot_regs-A`, `misc/boot_div-A` (pass: AGB, AGS), `misc/boot_hwio-C` (pass: CGB, AGB, AGS) | https://github.com/Gekkio/mooneye-test-suite |

## Power-on

- **Console.** `PowerOn::model` (`--model dmg|cgb|agb`; by default taken from the cartridge header,
  `cgb` or `dmg`). The revision is fixed: CGB-C or DMG-B. `--model agb` is a CGB with `PowerOn::agb`
  set: a Game Boy Advance-family console (below).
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

## Game Boy Advance family (`--model agb`)

A Game Boy Advance, Game Boy Advance SP or Game Boy Player runs Game Boy software on a CGB CPU
(`PowerOn { model: Cgb, agb: true }`, `PowerOn::is_agb`). Its boot ROM is the CGB's with a different
ending (gb-bootroms `src/cgb.asm`, `agb` variant). The CGB boot ROM ends

    jr +2 ; nop ; nop ; call $05D0 ; xor a ; ldh [$70],a ; ld a,$11 ; ldh [$50],a

and the Game Boy Advance one

    jr +1 ; nop ; call $05D0 ; xor a ; ldh [$70],a ; inc b ; ld a,$11 ; ldh [$50],a

(the real one has three `nop`s where this has `jr +1 ; nop`: the jump skips the `nop`, so both take three
M-cycles to reach the `call`). So the cartridge
starts one M-cycle (4 T-cycles) later, with B one more and the flags of that `inc b`.

- **With a boot ROM.** ratboy runs the image given. With `--model agb`, an image whose bytes $F2-$FF
  are the CGB ending above gets the Game Boy Advance ending (the instructions are edited, not copied:
  `crates/gb/src/power.rt` `prepare_boot`). Any other image, such as a dump of the Game Boy Advance's
  own, runs unchanged.
- **Without a boot ROM.** The state a run of the CGB boot ROM with the Game Boy Advance ending leaves
  at $0100, compared field by field with such a run (`tests/test_boot_state.py`, `test_agb_*`):
  - the system counter 4 more: $1EA4 for a CGB cartridge and $2680 for a DMG one (CGB: $1EA0, $267C;
    TCAGBD 5.1, mooneye `misc/boot_div-A`), and the display and sound units 4 T-cycles further on;
  - B = the CGB value + 1, F = the flags of `inc b`: Z when B wraps to $00, H when its low nibble was
    $F, N and C clear (Pan Docs "Power Up Sequence"; mooneye `misc/boot_regs-A`: A=$11 F=$00 B=$01
    for a DMG cartridge without Nintendo's licensee code). With Nintendo's licensee code B starts from
    the title sum, so a sum of $xF gives H and $FF gives B=$00 with Z and H (`tests/test_agb.py`);
  - HRAM $FFFC, the low byte of the return address the last `call` leaves on the boot stack, is $F8
    (the CGB's is $F9).
- **Everything else** is the CPU CGB-C's. Input and output differences of the Game Boy Advance
  family that need no other console state are not modelled here; the documented differences in
  timer, I/O and sound behaviour are listed in docs/oracle.md as they are added.

The Game Boy Player's reset fade and the stall emulators add after it are not console behaviour: see
"How long the power is off" above and the r717 section below.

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

**`--reset-stall gbp|TICKS` (a movie convention, not console behaviour).** For movies made with an
emulator that holds the console after a reset, `ratboy run` can add that time: a hard reset in the
movie (a power-off and a power-on due at the same instruction boundary) then keeps the power off for
TICKS ticks from that boundary, and the console starts again at boundary + TICKS. `gbp` is
Gambatte-Speedrun r717's Game Boy Player reset fade/stall convention, 101 × 65536 T-cycles =
13 238 272 ticks (a 1580 ms timer from 2017, rounded; no hardware measurement exists). r717 starts
it at the first instruction boundary at or after the reset tick, as ratboy applies movie events, so
with it ratboy powers on at the tick r717's CPU resumes. The default is no stall. Nothing in
`crates/` knows about it: it only decides when `src/` raises the power line.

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
  (6 619 136 T, about 1.58 s) before the boot ROM starts. ratboy has no stall; `--reset-stall gbp`
  reproduces r717's for a movie (above). A fresh load in r717 has no stall either; the stall belongs
  to r717's reset path only.
- **Ctrl+R frontend timing.** r717's reset key sets a flag that is read at the next frontend update. The
  game then keeps running for 1 234 567 + r samples (r is random in [0, 35111]) while the picture fades,
  and the reset follows. That is frontend timing, not console behaviour.
- **Game Boy Player mode.** r717's default CGB platform is the Game Boy Player: the CGB boot ROM with
  the GBA flag set, which patches the boot ROM tail into the GBA-family one (an extra `inc b`, so the
  game starts one M-cycle later and with B = 1) and enables a TAC-write timer quirk (docs/oracle.md).
  It corresponds to ratboy's `--model agb` (above), not to `--model cgb`. r717's patch of the boot ROM
  image is the same instruction edit as ratboy's.
- **$FF50.** r717 unmaps the boot ROM on a write of any value. ratboy requires bit 0.
- **STOP.** r717 freezes the CPU. ratboy follows the hardware behaviour above.
- **Reset contents.** r717's power-on contents of WRAM, VRAM, OAM and IO are its own fixed dumps, and
  the oracle uses them. ratboy's defaults are the documented pattern, unless `--poweron` is given.
