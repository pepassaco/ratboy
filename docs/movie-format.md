# ratboy movie format (`.rbm`), version 1

A movie is the input a run was recorded with: the power line and the eight buttons, each change
stamped with the exact tick at which it happens. It starts from power-on. It does not contain the
ROM, boot ROM or any save data; it names the ROM it needs by SHA-256.

Parser and writer: `crates/movie/src/rbm.rt` (`parse(&[u8])`, `write(&Movie)`). Time
arithmetic: `crates/movie/src/time.rt`. Converter from BizHawk: `tools/movie/bk2_to_rbm.py`.

## Time

- The tick is 1/2^23 s (8.388608 MHz, the CGB crystal). See docs/design.md, "Time".
- A PPU dot is 2 ticks; a frame is 70224 dots, so **one frame is 140448 ticks = 4389/262144 s**.
- Exact seconds for `t` ticks: `t / 2^23` seconds, with the remainder reduced:
  `seconds = t div 2^23`, `rem = (t mod 2^23) / 2^23` in lowest terms. No floating point.
- Frame `n` starts at tick `140448 * n`. A tick `t` lies in frame `t div 140448` at offset
  `t mod 140448`.

## File layout

Plain ASCII, `\n` line ends, no blank lines, no trailing spaces. The first line is `rbm 1`.

Header lines, each exactly once and all before the first event:

```
rbm 1
model dmg|cgb|agb              Game Boy, Game Boy Color, or Game Boy Advance family (GBA, GBA SP,
                               Game Boy Player) running Game Boy software
boot_rom yes|no                whether the recording used the boot ROM (the file is not stored)
rom_sha256 <64 hex digits>     SHA-256 of the cartridge file (lowercase on write, either case read)
start power-on                 the only start state in version 1
length <ticks>                 end of the run; every event tick is strictly below it
```

Event lines, after the header, in non-decreasing tick order (equal ticks are allowed and apply in
file order):

```
i <tick> <2 hex digits>        the eight buttons from <tick> on (bit set = pressed)
p <tick> 0|1                   the power line from <tick> on (1 = on)
```

Button byte (the movie's own encoding; `crates/movie/src/lib.rt`, `BTN_*`):

| bit | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| button | A | B | Select | Start | Right | Left | Up | Down |

Example:

```
rbm 1
model cgb
boot_rom yes
rom_sha256 <64 hex>
start power-on
length 1403680
i 0 00
i 140448 01
p 280896 0
p 281896 1
i 421344 00
```

The player (`ratboy run --movie`) uses the header's `model` unless `--model` is given; a
`--model` that differs wins and prints a warning naming both.

## Semantics

- At tick 0 the console is powered on with no buttons held. Each event then changes one part of
  the input state for the rest of the run, until the next event of the same kind.
- A button event sets all eight buttons at once. Its tick is when the input is sampled; how the
  emulator samples within a frame is its own concern (see the timing notes for converted movies).
- A power event with `0` turns the console off; with `1` it powers it on again. What happens to
  state during the off interval is defined by the emulator (docs/design.md, "Power and hard reset").
- Nothing else is in a version-1 movie: no soft reset, no savestate start, no per-frame
  alignment. Any of these needs a new version.

## Parsing rules (what the parser refuses)

Unknown key, repeated header key, missing header key, header line after an event, a model or
boolean not spelled exactly as above, a SHA-256 that is not 64 hex digits, a tick that does not
fit in `u64`, an event out of order, an event at or after `length`, an event button value that is
not two hex digits, a blank line, and any non-ASCII byte. Errors carry the 1-based line number.

Writing `write(parse(f))` gives the canonical layout above (header order fixed, lowercase hex),
so a canonical file round-trips byte for byte.

## From BizHawk (`tools/movie/bk2_to_rbm.py`)

The converter reads a `.bk2` (a zip with `Header.txt` and `Input Log.txt`) recorded with the
Gambatte core, and the cartridge file (for the SHA-256). Its assumptions about per-frame timing:

1. **Frame n is row n** of the input log, and frame n starts at tick `140448 * n`.
2. **A row's buttons apply at the start of its frame** and hold for the whole frame. Only changes
   are written, so the start state (no buttons) is implicit.
3. **A button is pressed** when its column cell is neither `.` nor blank. Columns are matched by
   name after removing a leading `#` and a `P1 ` prefix. The names used are Up, Down, Left, Right,
   A, B, Select, Start.
4. **`#Power` is a hard reset.** Each rising edge (a row pressing Power after one that did not)
   writes `p <start> 0` and `p <start + N> 1`. **N is not pinned by any recording**, so it has to
   be given with `--power-off-ticks`; it must be below one frame. Until a test pins the hard
   reset interval, the value is UNPINNED. Holding Power across several rows is one reset.
5. **`#Reset` (soft reset) is refused** if any row presses it; it cannot be encoded in version 1.
6. **Savestate starts are refused**, and a `SHA1` in the bk2 header must match the ROM given.
7. **Platform** `GB` gives `dmg`, `GBC` gives `cgb`; `--model` overrides (`--model agb` for a
   recording made in Game Boy Advance mode). Other values need `--model`.
   The converter does not detect a Game Boy Advance or Game Boy Player mode: it goes by the Platform line only. A movie
   recorded in Gambatte-Speedrun r717's Game Boy Player mode (or any
   other Advance mode) needs `--model agb`, at conversion (so the header says it) or at playback.
8. **`length`** is `frames * 140448`, extended to one past the last event if a power-on event
   falls after the last frame.

The converter also does not check whether the bk2 was recorded with the boot ROM; that is given
with `--boot-rom yes|no`, required, because the .rbm header must say it.

## Open items

- The converter's timing (points 1 and 2) follows the frame loop of a frame-based emulator. Whether
  Gambatte-Speedrun samples the buttons at the same tick needs a check against a recording that
  depends on input timing; until then this is an assumption, not a pinned fact.
- `--power-off-ticks` (point 4) is UNPINNED.
