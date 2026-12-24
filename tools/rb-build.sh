#!/bin/bash
# usage: rb-build.sh OUTPUT CRATENAME ROOT DEPS... (inside sandbox; tree at /ratnes)
set -e
R=/rattle/rattle
libs=$R/library
LIB="core=$libs/core/src/lib.rt os=$libs/os/src/lib.rt,core access=$libs/access/src/lib.rt,core,os heap=$libs/heap/src/lib.rt,core,access,os global=$libs/global/src/lib.rt,core alloc=$libs/alloc/src/lib.rt,core,global std=$libs/std/src/lib.rt,core,access,alloc,global,heap,os"
out=$1; name=$2; shift 2
mkdir -p "$(dirname $out)"
${RB_RATTLE:-$R/build/rattle} build --unproved ${RB_FLAGS:-} --library-crates core,os,access,heap,global,alloc,std --crate-name $name --output $out $LIB "$@"
