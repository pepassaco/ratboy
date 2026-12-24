"""Runs the training workload on a counting build of the emulator, and writes lines of a profile.

    python3 -B tools/profile/train.py calls|functions COUNTING_RATBOY OUTPUT

Derived from ratnes tools/profile/train.py (MIT), Copyright (c) 2026 Mikola Lysenko.

Most of the work is the target game, played by movies with pseudo-random buttons (and once by the
power-cycle movie), mostly headless; a sample of test ROMs gives the rarer paths some counts. The
movies, the lengths and the runs are not those that speed is measured with, so that a measurement isn't
made on what the profile was made from.

The games, boot ROMs and test ROMs are not part of the repository: RATBOY_GAMES (default /games) and
RATBOY_ROMS (default /roms) name their folders. The target game is RATBOY_TARGET, or else the only
.gb or .gbc file in the games folder.
"""
import argparse
import concurrent.futures
import os
import random
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import counts  # noqa: E402

GAMES = Path(os.environ.get("RATBOY_GAMES", "/games"))
COLLECTION = Path(os.environ.get("RATBOY_ROMS", "/roms")) / "game-boy-test-roms"

TICKS_PER_FRAME = 140448

# The target game: model, frames, the seed of the buttons, and what else to ask for.
PLAYS = [
    ("cgb", 12000, 1, []),
    ("cgb", 8200, 2, []),
    ("cgb", 2800, 3, ["--hash"]),
    ("cgb", 1700, 4, ["--audio-silence"]),
    ("dmg", 2300, 5, []),
]

# One ROM in so many of each folder of test ROMs, for so many frames.
SAMPLES = [("blargg", 4), ("mooneye-test-suite", 5), ("gambatte", 80), ("gbmicrotest", 25),
           ("mealybug-tearoom-tests", 4), ("same-suite", 6)]
ROM_FRAMES = 60

# As many of the calls as make up this share of all may be inlined, but at most so many.
HOT_CALLS = 0.97
MOST_CALLS = 1500

# The bits of a button byte (crates/movie): A, B, Select, Start, Right, Left, Up, Down.
PRESSES = [0x01] * 8 + [0x02] * 3 + [0x08] * 2 + [0x10, 0x20, 0x40, 0x80] * 2 + [0x04]

PROGRAM = None


def start(path):
    global PROGRAM
    PROGRAM = counts.Program(path)


def movie(model, frames, seed):
    """An rbm movie that presses and releases buttons at pseudo-random times."""
    rng = random.Random(seed)
    lines = ["rbm 1", f"model {model}", "boot_rom yes", "rom_sha256 " + "0" * 64, "start power-on",
             f"length {frames * TICKS_PER_FRAME}"]
    frame = 300
    while frame < frames:
        button = rng.choice(PRESSES)
        # Directions are held longer, to walk.
        held = rng.randint(16, 90) if button >= 0x10 else rng.randint(3, 10)
        lines.append(f"i {frame * TICKS_PER_FRAME} {button:02x}")
        frame += held
        if frame >= frames:
            break
        lines.append(f"i {frame * TICKS_PER_FRAME} 00")
        frame += rng.randint(2, 24)
    return "\n".join(lines) + "\n"


def console(model):
    return ["--model", model, "--boot", str(GAMES / f"{model}_boot.bin"),
            "--poweron", str(GAMES / f"poweron-r717-{model}.bin")]


def play(job):
    """One run: (what it is, arguments of `ratboy run`, movie text or None, may it fail)."""
    what, words, text, optional = job
    with tempfile.NamedTemporaryFile("w", suffix=".rbm") as file:
        if text is not None:
            file.write(text)
            file.flush()
            words = [*words, "--movie", file.name]
        try:
            return PROGRAM.run(words)
        except RuntimeError as error:
            if not optional:
                raise
            print(f"left out {what}: {error}", flush=True)
            return None


def target():
    """The path of the target game."""
    named = os.environ.get("RATBOY_TARGET")
    if named:
        return named
    found = sorted(p for p in GAMES.iterdir() if p.suffix in (".gb", ".gbc"))
    if len(found) != 1:
        sys.exit(f"{GAMES} has {len(found)} games: name the target game with RATBOY_TARGET")
    return str(found[0])


def jobs():
    game = target()
    found = [("power-cycle movie", ["run", game, *console("cgb"), "--movie", str(GAMES / "sr.rbm")], None, False)]
    for model, frames, seed, more in PLAYS:
        words = ["run", game, *console(model), *more]
        found.append((f"play {seed}", words, movie(model, frames, seed), False))
    for folder, every in SAMPLES:
        roms = sorted(p for p in (COLLECTION / folder).rglob("*") if p.suffix in (".gb", ".gbc"))
        if not roms:
            sys.exit(f"no test ROMs in {COLLECTION / folder}")
        for i, rom in enumerate(roms[every // 2::every]):
            words = ["run", str(rom), "--model", "cgb", "--frames", str(ROM_FRAMES)]
            if i % 2:
                words.append("--hash")
            found.append((str(rom), words, None, True))
    return found


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("lines", choices=["calls", "functions"])
    parser.add_argument("exe")
    parser.add_argument("output", type=Path)
    parser.add_argument("--jobs", type=int, default=3)
    args = parser.parse_args()
    start(args.exe)
    total = [0] * PROGRAM.blocks
    work, ran = jobs(), 0
    with concurrent.futures.ProcessPoolExecutor(args.jobs, initializer=start, initargs=(args.exe,)) as pool:
        for done in pool.map(play, work):
            if done is not None:
                total = [a + b for a, b in zip(total, done)]
                ran += 1
    if args.lines == "calls":
        lines = PROGRAM.call_lines(total, HOT_CALLS, MOST_CALLS)
    else:
        lines = PROGRAM.function_lines(total)
    args.output.write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"{ran} runs: {len(lines)} lines of {args.lines}, {args.output.stat().st_size} bytes", flush=True)


if __name__ == "__main__":
    main()
