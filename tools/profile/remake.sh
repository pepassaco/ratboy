#!/usr/bin/env bash
# Derived from ratnes tools/profile/remake.sh (MIT), Copyright (c) 2026 Mikola Lysenko.
# Measures what the emulator runs and writes OUT/profile/ratboy.txt, which guides O3 when it builds
# `tools/build.sh fast`. It runs inside the sandbox; start it with `tools/build.sh profile`.
#
#   remake.sh OUT CRATE-SPECS...
#
# OUT is the build folder and CRATE-SPECS what rb-build.sh takes to build the program. The counting
# compiler is kept in OUT/profile (but build.sh's fresh copy of the tree dates its sources anew, so it is
# rebuilt each time, which is quick).
set -euo pipefail
cd "$(dirname "$0")/../.."
out=$1; shift
rattle=/rattle/rattle
work=$out/profile
mkdir -p "$work"

if [[ ! -x $work/counting ]] || find tools/profile/{build.py,routines.py,counting.patch,compiler} -newer "$work/counting" | grep -q .; then
    python3 -B tools/profile/build.py --rattle "$rattle" --work "$work"
fi

# measure LINES PROFILE SPECS...: builds the emulator with counters, guided by that profile, and trains.
measure() {
    local lines=$1 profile=$2; shift 2
    RB_RATTLE="$work/counting" RB_FLAGS="-O3 --whole-program --profile $profile" \
        bash tools/rb-build.sh "$work/ratboy-counting" ratboy "$@" > "$work/build.log" 2>&1 ||
        { cat "$work/build.log" >&2; exit 1; }
    python3 -B tools/profile/train.py "$lines" "$work/ratboy-counting" "$work/$lines.txt"
}

# The hot calls come first: once they are inlined, the functions have other blocks to count. That also
# brings out calls that had hidden among the rest, so this goes on until a round finds none.
: > "$work/hot.txt"
for round in 1 2 3 4 5 6 7 8 9 10; do
    echo "calls, round $round ($(date +%T))"
    measure calls "$work/hot.txt" "$@"
    grep -vxF -f "$work/hot.txt" "$work/calls.txt" > "$work/new.txt" || break
    cat "$work/new.txt" >> "$work/hot.txt"
done
echo "functions ($(date +%T))"
measure functions "$work/hot.txt" "$@"
cat "$work/hot.txt" "$work/functions.txt" > "$work/ratboy.txt"
wc "$work/ratboy.txt"
echo "done ($(date +%T))"
