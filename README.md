# ratboy

A hardware-accurate, formally specified Game Boy / Game Boy Color emulator written in
[Rattle](https://github.com/anthropics/rattle), modelled on
[ratnes](https://github.com/mikolalysenko/ratnes).

Goals, in order:
1. An emulator at least as accurate as Gambatte, including hard resets (power cycling with
   battery-backed RAM), pinned by hardware test ROMs.
2. A Lean formalization of the machine.
3. Speedrun research (first target: Pokémon Yellow Any%) with provable bounds.

Status: early scaffolding. See [docs/design.md](docs/design.md) and [AGENTS.md](AGENTS.md).

No ROM, boot ROM or save file is ever stored in this repository.
