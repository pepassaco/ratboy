# ratboy

A hardware-accurate, formally specified Game Boy / Game Boy Color emulator written in
[Rattle](https://github.com/anthropics/rattle), modelled on
[ratnes](https://github.com/mikolalysenko/ratnes).

Goals, in order:
1. An emulator at least as accurate as Gambatte, including hard resets (power cycling with
   battery-backed RAM), pinned by hardware test ROMs.
2. A Lean formalization of the machine.
3. Speedrun research (first target: PokÃ©mon Yellow Any%) with provable bounds.

Status: early scaffolding. See [docs/design.md](docs/design.md) and [AGENTS.md](AGENTS.md).

No ROM, boot ROM or save file is ever stored in this repository.

## Releases

Pushing a version tag (`git tag -a v0.1.0 -m "ratboy 0.1.0" && git push origin v0.1.0`) makes GitHub
Actions build the optimised Linux x86-64 executables and publish them as a GitHub Release with
checksums (`.github/workflows/release.yml`). Releases never contain ROMs, boot ROMs or saves.

## License

ratboy is licensed under the GNU General Public License, version 2 only (see `LICENSE`). Parts of it
are derived from [Gambatte-Speedrun](https://github.com/pokemon-speedrunning/gambatte-speedrun) r717
(GPLv2, Copyright (C) 2007 sinamas and contributors), the emulator the Pokémon speedrun leaderboards
require; see `THIRD_PARTY_NOTICES.md`.
