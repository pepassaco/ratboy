# Getting started

This page takes you from nothing to a running emulator.

## What you need

- A 64-bit Intel or AMD computer whose processor supports AVX2 (most made since about 2015).
- Linux. On Windows, install [WSL](https://learn.microsoft.com/windows/wsl/install) (Windows
  Subsystem for Linux) and type the commands below in the Linux terminal it gives you. The Rattle
  compiler does not run directly on Windows or macOS.
- `git`, `curl`, `tar`, `sha256sum` and `python3`. On Ubuntu:

  ```sh
  sudo apt update && sudo apt install git curl python3
  ```

- A game file that you dumped yourself from a cartridge you own. ratboy does not include any games.

## 1. Get the source

```sh
git clone https://github.com/pepassaco/ratboy
cd ratboy
chmod +x tools/*.sh tools/ci/*.sh
```

## 2. Get the Rattle compiler

```sh
bash tools/ci/preview-toolchain.sh ../toolchain
```

This downloads one fixed version of Rattle into a new folder next to `ratboy` and checks the
downloads against known fingerprints (hashes).

> **Be careful:** the compiler is an unaudited preview, built by a third party. A virtual machine or
> a throwaway WSL installation is a sensible place to run it and the programs it builds.

## 3. Build

Paste this whole block from inside the `ratboy` folder:

```sh
R=$(cd ../toolchain/rattle && pwd); L=$R/library
mkdir -p build
"$R/build/rattle" build --unproved -O3 --whole-program \
  --library-crates core,os,access,heap,global,alloc,std --crate-name ratboy --output build/ratboy \
  core=$L/core/src/lib.rt os=$L/os/src/lib.rt,core access=$L/access/src/lib.rt,core,os \
  heap=$L/heap/src/lib.rt,core,access,os global=$L/global/src/lib.rt,core \
  alloc=$L/alloc/src/lib.rt,core,global std=$L/std/src/lib.rt,core,access,alloc,global,heap,os \
  $(grep -v '^#' tools/crates.txt) "ratboy=src/main.rt,core,std,cart,cpu,ppu,apu,gb,movie"
```

The compiler notes that "this build checks no proof". That is expected: see
[Project status](status.md).

Check that it works:

```sh
./build/ratboy selftest
```

## 4. Run a game

ratboy has no window and plays no sound. It runs the game for as long as you ask, then tells you what
happened and can save the final picture.

```sh
./build/ratboy run path/to/game.gbc --frames 600 --png screen.png
```

600 frames is about ten seconds of game time. Open `screen.png` to see the screen at that moment.
(In WSL, `explorer.exe .` opens the current folder in Windows.)

Common options:

| Option | What it does |
| --- | --- |
| `--frames N` | Run N frames (60 frames are about one second) |
| `--png FILE` | Save the last picture |
| `--model dmg` or `cgb` | Original Game Boy or Game Boy Color; by default the game file decides |
| `--boot FILE` | Start through the console's boot ROM |
| `--sram FILE` | Load a save file |
| `--save-sram FILE` | Write the save file when the run ends |
| `--movie FILE` | Play back recorded button presses |
| `--preset r717` | Behave like Gambatte-Speedrun r717 (also: `gse`, `plain`; default `plain`) |
| `--hash` | Print a fingerprint of the final picture |

Running `./build/ratboy` with no arguments lists every option. To measure speed:

```sh
./build/ratboy bench path/to/game.gbc --frames 600
```

### Boot ROMs

A boot ROM is the small program inside the console that shows the start-up logo before the game
begins. ratboy can start a game without one. To use it, dump it from your own console and pass it
with `--boot`. ratboy does not include boot ROMs.

## 5. Script the buttons

A *movie* is a text file that says which buttons are held, and when. Times are counted in ticks:
there are 140,448 ticks in one frame. This example lasts 120 frames (about two seconds), and holds
Start for a moment halfway through. Save it as `run.rbm`:

```
rbm 1
model cgb
boot_rom no
rom_sha256 0000000000000000000000000000000000000000000000000000000000000000
start power-on
length 16853760
i 8426880 08
i 9550464 00
```

Replace the zeros with your game's SHA-256 (`sha256sum path/to/game.gbc`).

Here `i` sets the buttons (`08` is Start). `p <tick> 0` and `p <tick> 1` switch the power off and on.
Run it with:

```sh
./build/ratboy run path/to/game.gbc --movie run.rbm --png screen.png
```

The [movie format](movie-format.md) page has the details, including how to convert recordings from
the BizHawk emulator.

## Matching the reference emulator exactly

For a bit-for-bit comparison with Gambatte-Speedrun r717 you need its boot ROM setup and its
start-up memory contents. With a copy of the r717 source code on your computer:

```sh
python3 -I tools/extract-poweron.py path/to/r717-source cgb ../poweron-cgb.bin
./build/ratboy run game.gbc --preset r717 --boot cgb_boot.bin --poweron ../poweron-cgb.bin --frames 600
```

## Running the tests

The tests use freely available test programs, downloaded separately:

```sh
bash tools/fetch-test-roms.sh ../test-roms
```

Running them needs a second small program. The exact build and test commands used on GitHub are in
[`.github/workflows/test.yml`](../.github/workflows/test.yml), and the details of each test set are
in [Test ROMs](test-roms.md).
