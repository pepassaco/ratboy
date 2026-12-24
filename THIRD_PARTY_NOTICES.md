# Third-party notices

## Gambatte-Speedrun r717 (GPL-2.0-only)

Parts of ratboy, notably `crates/ppu`, parts of `crates/gb` (bus, clock, OAM DMA, HDMA/GDMA, serial,
timer, speed switch, joypad, power and initial state), the HALT logic in `crates/cpu`, the default sound core in `crates/apu` (`src/gsr.rt`, `src/gsr/`), the Lean models derived from that code (`lean/RatboyModel/Timer.lean`,
`lean/RatboyModel/Gb/Irq.lean`, `lean/RatboyModel/Cart/Rtc.lean`), and the r717
cartridge behaviour in `crates/cart` (`r717.rt`, `rtc_r717.rt`, and the `.rtc` layout in `save.rt`), are derived from Gambatte-Speedrun r717's libgambatte
(https://github.com/pokemon-speedrunning/gambatte-speedrun), Copyright (C) 2007 sinamas
<sinamas at users.sourceforge.net> and the Gambatte/Gambatte-Speedrun contributors, licensed under the
GNU General Public License version 2 (see `LICENSE`). Each derived file says so in its header.

## SameBoy (Expat/MIT, GPL-compatible)


`crates/ppu/src/oam_bug.rt` (from SameBoy's OAM
corruption code) and the pixel pipeline `crates/ppu/src/fifo.rt`, `crates/ppu/src/fifo/*.rt`
(from SameBoy's `Core/display.c` fetcher, pixel FIFOs and mode-3 loop, and the register access
conflict table of `Core/sm83_cpu.c`, with ratboy's own timing adjustments) are ported from SameBoy
(https://github.com/LIJI32/SameBoy), under the following license:

```
  All files and directories in this repository, except for the iOS and HexFiend
  directories, are licensed under the Expat License:
  
Expat License

Copyright (c) 2015-2026 Lior Halphon

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
  
  The files contained under the iOS directory in this repository are subject to
  this addition condition:
  
  A written permission from Lior Halphon is required to distribute copies or
  substantial portions of the Software in a digital marketplace, such as
  Apple's App Store.```

## ratnes (MIT) and the Rattle compiler (Apache-2.0): tools/profile

The profile-guided optimisation tool in `tools/profile/` is taken from ratnes (`tools/profile`); it is a
build tool and none of it is part of the emulator. `counting.patch` and `compiler/` are taken from the
Rattle compiler, Copyright 2026 Anthropic PBC, licensed under the Apache License, Version 2.0 (see
`tools/profile/LICENSE-RATTLE`); each names the files it is taken from. `counts.py` chooses the lines of
a profile as a file of that compiler does. The other scripts there are ratnes's, unchanged or changed for
ratboy, under its license:

```
MIT License

Copyright (c) 2026 Mikola Lysenko

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
```

## Rattle (Apache-2.0) — build tooling only

`tools/profile/` (the profile-guided-optimisation helper: `counting.patch`, `compiler/`, and the scripts
derived from ratnes's equivalent) is adapted from the Rattle compiler (https://github.com/anthropics/rattle),
Copyright 2026 Anthropic PBC, licensed under the Apache License 2.0 (`tools/profile/LICENSE-RATTLE`). It is a
separate build-time program: it is never compiled into or linked with the ratboy emulator, it only produces a
list of frequently executed functions (`tools/profile/ratboy.txt`) that guides the optimiser. It is
distributed alongside ratboy as a separate work under its own licence; it is not covered by ratboy's GPL.
