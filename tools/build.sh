#!/usr/bin/env bash
# Build and test ratboy with the pinned Rattle compiler, inside ratnes's no-network sandbox, in WSL.
# Works from Git Bash on Windows (it re-runs itself in WSL) or from WSL directly.
#
#   tools/build.sh check CRATE     compile one crate (cart cpu ppu apu movie gb) on its own
#   tools/build.sh dev             compile the ratboy program (all crates) -> ~/rb/work/build/ratboy
#   tools/build.sh fast            the same, optimised (-O3, whole program, guided by tools/profile/ratboy.txt)
#                                  -> ~/rb/work/build/ratboy-fast; PROFILE= builds without the profile
#   tools/build.sh profile         remake tools/profile/ratboy.txt (tools/profile/README.md)
#   tools/build.sh cpucheck        compile tools/cpucheck -> ~/rb/work/build/cpucheck
#   tools/build.sh timercheck      compile tools/timercheck -> ~/rb/work/build/timercheck
#   tools/build.sh cartcheck       compile tools/cartcheck -> ~/rb/work/build/cartcheck
#   tools/build.sh dmacheck        compile tools/dmacheck -> ~/rb/work/build/dmacheck
#   tools/build.sh consolecheck    compile tools/consolecheck -> ~/rb/work/build/consolecheck
#   tools/build.sh apucheck        compile tools/apucheck -> ~/rb/work/build/apucheck
#   tools/build.sh ppucheck        compile tools/ppucheck -> ~/rb/work/build/ppucheck
#   tools/build.sh ppucapture      compile tools/ppucheck's capture tool -> ~/rb/work/build/ppucapture
#   tools/build.sh test [ARGS]     dev + cpucheck, then run the Python suite (tests/) in the sandbox
#   tools/build.sh run CMD ARG..   run any command in the sandbox (tree at /ratnes, output under /work)
#
# Outputs go to /work/build/$RATBOY_OUT/ (WSL ~/rb/work/build/$RATBOY_OUT/) when RATBOY_OUT is set, so agents
# building at the same time never overwrite each other's executables; otherwise to /work/build/.
#
# Setup (done once): ~/rb/upstream = pinned Rattle (ratnes tools/preview-toolchain.sh),
# ~/rb/tools/sandbox.sh = ratnes's sandbox, ~/rb/roms -> test ROMs (F:\ratboy-roms).
# Inside the sandbox: tree /ratnes (read-only), test ROMs /roms, writable /work, executables /work/build.
set -euo pipefail
if [[ ! -e /proc/version ]] || ! grep -qi microsoft /proc/version 2>/dev/null; then
    if command -v wsl >/dev/null 2>&1; then
        here=$(cd -- "$(dirname -- "$0")/.." && pwd -W 2>/dev/null || pwd)   # this checkout, e.g. D:/PKM/ratboy
        drive=$(printf %s "${here:0:1}" | tr A-Z a-z); wpath="/mnt/$drive${here:2}"
        exec wsl -e bash -lc "cd $(printf %q "$wpath") && RATBOY_OUT=$(printf '%q' "${RATBOY_OUT:-}") ${PROFILE+PROFILE=$(printf '%q' "${PROFILE:-}")} bash tools/build.sh $(printf '%q ' "$@")"
    fi
fi
src=$(cd -- "$(dirname -- "$0")/.." && pwd -P)
rb=$HOME/rb
tree=$rb/trees/tree-$$
mkdir -p "$rb/trees"
trap 'rm -rf "$tree" "$tree.new"' EXIT
out=/work/build${RATBOY_OUT:+/$RATBOY_OUT}
mkdir -p "$rb/work/build${RATBOY_OUT:+/$RATBOY_OUT}"
# Copy the working tree (without .git) with Unix line endings.
rm -rf "$tree.new"; mkdir -p "$tree.new"
# Other agents may be writing files meanwhile: a file that changes during the copy is not an error (tar exit 1).
(cd "$src" && { tar --exclude=.git --exclude=lean/.lake --exclude=.lake --warning=no-file-changed -cf - . || [ $? -eq 1 ]; }) | (cd "$tree.new" && tar -xf -)
find "$tree.new" -type f \( -name '*.rt' -o -name '*.antt' -o -name '*.sh' -o -name '*.py' -o -name '*.txt' \) -print0 \
    | xargs -0 -r sed -i 's/\r$//'
rm -rf "$tree"; mv "$tree.new" "$tree"
sb() { RATNES_BUILDER=$rb RATNES_PROJECT=$tree RATNES_WORK=$rb/work RATNES_MEMORY=${RATBOY_MEMORY:-8G} \
       "$rb/tools/sandbox.sh" "$@"; }
crates() { grep -v '^#' "$tree/tools/crates.txt" | grep -v '^$'; }
build() { # OUTPUT NAME CRATE-SPECS...
    sb env RB_FLAGS="${RB_FLAGS:-}" bash /ratnes/tools/rb-build.sh "$@"; }
deps_of() { # the specs of crate $1 and every machine crate it depends on, dependencies first
    python3 - "$tree/tools/crates.txt" "$1" <<'PY'
import sys
spec = {}
for line in open(sys.argv[1]):
    line = line.strip()
    if line and not line.startswith('#'):
        name, rest = line.split('=', 1); spec[name] = rest
out = []
def visit(n):
    if n in out or n not in spec: return
    for d in spec[n].split(',')[1:]: visit(d)
    out.append(n)
visit(sys.argv[2])
print(' '.join('%s=%s' % (n, spec[n]) for n in out))
PY
}
case ${1:-} in
check)  c=${2:?crate}; build $out/check-$c check $(deps_of $c) "check=tools/check/src/main.rt,core,std,$c" ;;
dev)    build $out/ratboy ratboy $(crates) "ratboy=src/main.rt,core,std,cart,cpu,ppu,apu,gb,movie,quick" ;;
fast)   profile=${PROFILE-tools/profile/ratboy.txt}   # relative to the tree
        flags="-O3 --whole-program"
        if [[ -n $profile && -f $tree/$profile ]]; then flags+=" --profile /ratnes/$profile"; fi
        RB_FLAGS=$flags build $out/ratboy-fast ratboy $(crates) "ratboy=src/main.rt,core,std,cart,cpu,ppu,apu,gb,movie,quick" ;;
profile) sb bash /ratnes/tools/profile/remake.sh $out $(crates) "ratboy=src/main.rt,core,std,cart,cpu,ppu,apu,gb,movie,quick"
        cp "$rb/work/build${RATBOY_OUT:+/$RATBOY_OUT}/profile/ratboy.txt" "$src/tools/profile/ratboy.txt" ;;
cpucheck) build $out/cpucheck cpucheck $(deps_of cpu) "cpucheck=tools/cpucheck/src/main.rt,core,std,cpu" ;;
timercheck) build $out/timercheck timercheck $(deps_of gb) "timercheck=tools/timercheck/src/main.rt,core,std,cart,cpu,gb" ;;
cartcheck) build $out/cartcheck cartcheck $(deps_of cart) "cartcheck=tools/cartcheck/src/main.rt,core,std,cart" ;;
dmacheck) build $out/dmacheck dmacheck $(deps_of gb) "dmacheck=tools/dmacheck/src/main.rt,core,std,cart,cpu,gb" ;;
consolecheck) build $out/consolecheck consolecheck $(deps_of gb) "consolecheck=tools/consolecheck/src/main.rt,core,std,cart,cpu,ppu,apu,gb" ;;
apucheck) build $out/apucheck apucheck $(deps_of apu) "apucheck=tools/apucheck/src/main.rt,core,std,apu" ;;
ppucheck) build $out/ppucheck ppucheck $(deps_of ppu) "ppucheck=tools/ppucheck/src/main.rt,core,std,ppu" ;;
ppucapture) build $out/ppucapture ppucapture $(deps_of gb) "ppucapture=tools/ppucheck/src/capture.rt,core,std,cart,cpu,ppu,apu,gb" ;;
test)   shift; "$0" dev; "$0" cpucheck
        sb env RATBOY=$out/ratboy CPUCHECK=$out/cpucheck RATBOY_ROMS=/roms \
            python3 -B tools/test_parallel.py "$@" ;;
run)    shift; sb "$@" ;;
*)      sed -n '2,20p' "$0"; exit 2 ;;
esac
