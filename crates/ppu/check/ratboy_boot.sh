#!/bin/bash
# Test-only wrapper (not used by the default suites): runs ratboy with the boot ROM and the r717
# power-on data, as Gambatte runs its hwtests. Test ROMs carry no valid logo, so a copy of the ROM
# gets the logo of the sandbox's /games/yellow.gb and a fixed header checksum (in /tmp only).
# Usage: RATBOY=/ratnes/crates/ppu/check/ratboy_boot.sh
args=("$@")
model=cgb
for ((i=0; i<${#args[@]}; i++)); do
  if [[ "${args[i]}" == "--model" ]]; then model="${args[i+1]}"; fi
done
if [[ "${args[0]}" == "run" ]]; then
  tmp=$(mktemp -d /tmp/rbboot.XXXXXX)
  python3 -I - "${args[1]}" "$tmp/rom.gb" <<'PY'
import sys
rom = bytearray(open(sys.argv[1], "rb").read())
logo = open("/games/yellow.gb", "rb").read()[0x104:0x134]
rom[0x104:0x134] = logo
x = 0
for b in rom[0x134:0x14D]:
    x = (x - b - 1) & 0xFF
rom[0x14D] = x
open(sys.argv[2], "wb").write(rom)
PY
  args[1]="$tmp/rom.gb"
  /work/build/ratboy "${args[@]}" --boot /games/${model}_boot.bin --preset r717 --poweron /games/poweron-r717-${model}.bin
  rc=$?
  rm -rf "$tmp"
  exit $rc
fi
exec /work/build/ratboy "${args[@]}"
