#!/bin/bash
# Compiles tools/quickcheck to $1. Run inside the sandbox:
#   bash tools/build.sh run bash /ratnes/tools/quickcheck/build.sh /work/build/$RATBOY_OUT/quickcheck
set -e
out=${1:?output}
specs=$(grep -v '^#' /ratnes/tools/crates.txt | grep -v '^$')
env RB_FLAGS="${RB_FLAGS:--O3}" bash /ratnes/tools/rb-build.sh "$out" quickcheck $specs \
    "quickcheck=tools/quickcheck/src/main.rt,core,std,cart,cpu,ppu,apu,gb,quick"
