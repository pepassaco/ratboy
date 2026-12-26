#!/usr/bin/env python3
"""Convert a BizHawk .bk2 movie (Gambatte core, Game Boy / Game Boy Color) to a ratboy .rbm.

Usage:
    python tools/movie/bk2_to_rbm.py INPUT.bk2 --rom GAME.gb --boot-rom yes|no \
        [--power-off-ticks N] [--model dmg|cgb] -o OUTPUT.rbm

Assumptions about per-frame input timing (see docs/movie-format.md, "From BizHawk"):
- Row n of "Input Log.txt" is frame n. Frame n starts at tick n * 140448 (70224 dots x 2 ticks),
  the frame boundary used by the console's frame loop.
- A row's buttons are applied at the start of its frame and held for the whole frame. Only
  changes are written, so the initial state (no buttons, power on) is implicit.
- A button is pressed when its column is not '.' or blank. Column names are matched after
  stripping a leading '#' and a 'P1 ' prefix: Up, Down, Left, Right, A, B, Select, Start.
- '#Power' is a hard reset: the power line goes low at the start of the first frame of a
  rising edge and high again `--power-off-ticks` later. That length is NOT pinned by any
  recording here, so it must be given explicitly whenever the movie has a power press.
  It must be below one frame (140448 ticks) so the events stay in order.
- '#Reset' (soft reset) has no encoding in .rbm and is refused.
- The bk2 header's 'SHA1' of the ROM, when present, must match the ROM file given with --rom.
- Movies that start from a savestate are refused: .rbm starts at power-on.
- Length is the end of the last frame, extended if a power-on event lands after it.

Only standard library modules are used.
"""

import argparse
import hashlib
import sys
import zipfile

TICKS_PER_FRAME = 140448  # 70224 dots x 2 ticks; matches crates/movie/src/time.rt

# Movie button bit per BizHawk column name (crates/movie/src/lib.rt, BTN_*).
BUTTON_BITS = {
    "A": 0x01,
    "B": 0x02,
    "Select": 0x04,
    "Start": 0x08,
    "Right": 0x10,
    "Left": 0x20,
    "Up": 0x40,
    "Down": 0x80,
}

PLATFORM_MODELS = {"GB": "dmg", "GBC": "cgb"}


class ConvertError(Exception):
    """A movie this converter cannot represent faithfully."""


def read_members(bk2_path):
    """Returns (header_lines, input_log_lines) from a .bk2 archive."""
    with zipfile.ZipFile(bk2_path) as archive:
        names = archive.namelist()
        header_name = find_member(names, "Header.txt")
        log_name = find_member(names, "Input Log.txt")
        header = archive.read(header_name).decode("utf-8", "replace").splitlines()
        log = archive.read(log_name).decode("utf-8", "replace").splitlines()
    return header, log


def find_member(names, suffix):
    """Returns the archive member ending in `suffix`, or raises."""
    for name in names:
        if name == suffix or name.endswith("/" + suffix):
            return name
    raise ConvertError("bk2 archive has no member " + suffix)


def parse_header(lines):
    """Parses 'Key Value' header lines (split on the first run of whitespace) into a dict."""
    fields = {}
    for line in lines:
        parts = line.strip().split(None, 1)
        if len(parts) == 2:
            fields[parts[0]] = parts[1].strip()
    return fields


def column_name(raw):
    """Maps a log column such as '#Power' or 'P1 Up' to its bare name."""
    name = raw.strip()
    if name.startswith("#"):
        name = name[1:]
    if name.startswith("P1 "):
        name = name[3:]
    return name


def split_cells(body):
    """Splits a '|a|b||c|' body into its cells, dropping one leading and one trailing '|'."""
    text = body.strip()
    if text.startswith("|"):
        text = text[1:]
    if text.endswith("|"):
        text = text[:-1]
    return text.split("|")


def parse_log(lines):
    """Returns (column_names, rows). Each row is a list of raw cell strings aligned with the
    columns; empty column names are group separators and become None."""
    names = None
    rows = []
    for line in lines:
        if line.startswith("LogKey:"):
            cells = split_cells(line[len("LogKey:"):])
            names = [column_name(c) if c.strip() else None for c in cells]
        elif line.startswith("|") and names is not None:
            cells = split_cells(line)
            if len(cells) != len(names):
                raise ConvertError("row " + str(len(rows)) + " has " + str(len(cells)) +
                                   " columns, LogKey has " + str(len(names)))
            rows.append(cells)
    if names is None:
        raise ConvertError("Input Log.txt has no LogKey line")
    return names, rows


def is_pressed(cell):
    """BizHawk writes the button's letter when pressed and '.' or a blank when not."""
    return cell.strip() not in ("", ".")


def frame_buttons(names, cells):
    """The 8-bit button byte for one frame row."""
    bits = 0
    for name, cell in zip(names, cells):
        if name in BUTTON_BITS and is_pressed(cell):
            bits |= BUTTON_BITS[name]
    return bits


def column_pressed(names, cells, wanted):
    """Whether the named boolean column is pressed in this row (False if absent)."""
    for name, cell in zip(names, cells):
        if name == wanted and is_pressed(cell):
            return True
    return False


def check_unknown_columns(names):
    """Refuses columns this converter cannot encode, so nothing is dropped silently."""
    known = set(BUTTON_BITS) | {"Power", "Reset", None}
    for name in names:
        if name not in known:
            raise ConvertError("unsupported input column: " + str(name))


def check_header(fields, rom_sha1):
    """Refuses savestate starts and checks the ROM hash when the archive records one."""
    if fields.get("StartsFromSavestate", "False").lower() == "true":
        raise ConvertError("movie starts from a savestate; .rbm starts at power-on")
    recorded = fields.get("SHA1")
    if recorded is not None and recorded.lower() != rom_sha1:
        raise ConvertError("ROM SHA-1 " + rom_sha1 + " does not match the bk2's " + recorded)


def choose_model(fields, override):
    """The model: the --model override, else the bk2's Platform."""
    if override is not None:
        return override
    platform = fields.get("Platform", "")
    if platform not in PLATFORM_MODELS:
        raise ConvertError("unknown Platform '" + platform + "'; pass --model dmg|cgb|agb")
    return PLATFORM_MODELS[platform]


def build_events(names, rows, power_off_ticks):
    """Returns (events, length). events are (tick, kind, value) with kind 'i' (buttons) or
    'p' (power, value 0 or 1)."""
    events = []
    prev_buttons = 0
    prev_power_pressed = False
    for index, cells in enumerate(rows):
        start = index * TICKS_PER_FRAME
        buttons = frame_buttons(names, cells)
        if buttons != prev_buttons:
            events.append((start, "i", buttons))
            prev_buttons = buttons
        power_pressed = column_pressed(names, cells, "Power")
        if power_pressed and not prev_power_pressed:
            events.extend(power_cycle(start, power_off_ticks))
        prev_power_pressed = power_pressed
    return events, length_for(rows, events)


def power_cycle(start, power_off_ticks):
    """Two power events for one hard reset starting at `start`."""
    return [(start, "p", 0), (start + power_off_ticks, "p", 1)]


def length_for(rows, events):
    """End of the frames, extended past a power-on event that lands after the last frame."""
    length = len(rows) * TICKS_PER_FRAME
    for tick, _kind, _value in events:
        if tick + 1 > length:
            length = tick + 1
    return length


def has_press(names, rows, wanted):
    """Whether any row presses the named boolean column."""
    for cells in rows:
        if column_pressed(names, cells, wanted):
            return True
    return False


def check_power_off(power_off_ticks):
    """The off interval must be a whole, non-negative tick count below one frame."""
    if power_off_ticks is None:
        raise ConvertError("movie has a power press: pass --power-off-ticks N (0 <= N < 140448)")
    if power_off_ticks < 0 or power_off_ticks >= TICKS_PER_FRAME:
        raise ConvertError("--power-off-ticks must be in 0..140447")


def format_rbm(model, boot_rom, rom_sha256_hex, events, length):
    """The .rbm text for the given header and events (same layout as rbm::write)."""
    lines = [
        "rbm 1",
        "model " + model,
        "boot_rom " + ("yes" if boot_rom else "no"),
        "rom_sha256 " + rom_sha256_hex,
        "start power-on",
        "length " + str(length),
    ]
    for tick, kind, value in events:
        if kind == "i":
            lines.append("i " + str(tick) + " " + format(value, "02x"))
        else:
            lines.append("p " + str(tick) + " " + str(value))
    return "\n".join(lines) + "\n"


def convert(bk2_path, rom_path, boot_rom, power_off_ticks, model_override):
    """Returns the .rbm text for the bk2 at `bk2_path`, cartridge `rom_path`."""
    with open(rom_path, "rb") as handle:
        rom = handle.read()
    rom_sha1 = hashlib.sha1(rom).hexdigest()
    rom_sha256 = hashlib.sha256(rom).hexdigest()
    header_lines, log_lines = read_members(bk2_path)
    fields = parse_header(header_lines)
    check_header(fields, rom_sha1)
    names, rows = parse_log(log_lines)
    check_unknown_columns(names)
    if has_press(names, rows, "Reset"):
        raise ConvertError("movie presses '#Reset'; soft reset cannot be encoded in .rbm")
    if has_press(names, rows, "Power"):
        check_power_off(power_off_ticks)
    else:
        power_off_ticks = 0
    model = choose_model(fields, model_override)
    events, length = build_events(names, rows, power_off_ticks)
    return format_rbm(model, boot_rom, rom_sha256, events, length)


def parse_args(argv):
    parser = argparse.ArgumentParser(description="Convert a BizHawk .bk2 (Gambatte) to .rbm.")
    parser.add_argument("bk2")
    parser.add_argument("--rom", required=True, help="cartridge file the movie was recorded on")
    parser.add_argument("--boot-rom", required=True, choices=["yes", "no"],
                        help="whether the recording used the boot ROM")
    parser.add_argument("--power-off-ticks", type=int, default=None,
                        help="ticks the power line stays low per '#Power' press (UNPINNED)")
    parser.add_argument("--model", choices=["dmg", "cgb", "agb"], default=None,
                        help="override the bk2 Platform (agb: a Game Boy Advance-family console)")
    parser.add_argument("-o", "--output", required=True)
    return parser.parse_args(argv)


def main(argv):
    args = parse_args(argv)
    try:
        text = convert(args.bk2, args.rom, args.boot_rom == "yes",
                       args.power_off_ticks, args.model)
    except ConvertError as err:
        print("error: " + str(err), file=sys.stderr)
        return 1
    with open(args.output, "w", encoding="ascii", newline="\n") as handle:
        handle.write(text)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
