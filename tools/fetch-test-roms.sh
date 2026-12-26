#!/usr/bin/env bash
# Fetch the public Game Boy test suites, pinned, into DEST.
#
#   tools/fetch-test-roms.sh [DEST]
#
# DEST defaults to /mnt/f/ratboy-roms (F:\ratboy-roms) and must lie outside the
# repository: no ROM is ever committed. Needs bash, curl, git, python3 (or
# python) and sha256sum. About 4 MB (ROMs) + the SingleStepTests JSON.
#
#   DEST/game-boy-test-roms/  c-sp/game-boy-test-roms v7.0: prebuilt blargg,
#                             mooneye (+wilbertpol), Gambatte hwtests, SameSuite,
#                             mealybug-tearoom, dmg/cgb-acid2, AGE, and more,
#                             with reference screenshots. Each suite keeps its
#                             own license (see the files inside).
#   DEST/sm83/v1/             SingleStepTests/sm83 (MIT): per-opcode bus traces
set -euo pipefail

if [[ $# -gt 0 ]]; then
    dest=$1
elif [[ -d /mnt/f ]]; then
    dest=/mnt/f/ratboy-roms
elif [[ -d /f ]]; then
    dest=/f/ratboy-roms
else
    echo "usage: $0 DEST" >&2
    exit 2
fi

repo=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
mkdir -p "$dest"
case $(cd "$dest" && pwd)/ in
    "$repo"/*) echo "DEST must be outside the repository" >&2; exit 2 ;;
esac

python=$(command -v python3 || true)
# Windows' "python3" may be the Store stub, which only prints a message.
if [[ -z $python ]] || ! "$python" -c pass >/dev/null 2>&1; then
    python=$(command -v python)
fi

GBTR_URL=https://github.com/c-sp/game-boy-test-roms/releases/download/v7.0/game-boy-test-roms-v7.0.zip
GBTR_SHA=b9a9d7a1075aa35a3d07c07c34974048672d8520dca9e07a50178f5860c3832c
SM83_URL=https://github.com/SingleStepTests/sm83
SM83_COMMIT=f9c30210245dd691661db39f5ace022c465ecc2f
GBCHW_URL=https://github.com/AntonioND/gbc-hw-tests
GBCHW_COMMIT=631e60000c885154a8526df0b148847f9c34ce42
# sha256 of the "sha256  name" list of v1/*.json, names sorted bytewise.
SM83_SHA=c887224dde706565ea03f8990993ebec81c9ad4a14d6e5f30ac07a265cade1b4

fetch_zip() { # NAME URL SHA256
    local name=$1 url=$2 want=$3
    local dir=$dest/$name
    if [[ -f $dir/.sha256 && $(cat "$dir/.sha256") == "$want" ]]; then
        echo "$name: already at $want"
        return
    fi
    mkdir -p "$dest/.dl"
    local arc=$dest/.dl/$name.zip
    curl -fsSL --retry 8 --retry-delay 5 --retry-all-errors "$url" -o "$arc"
    local got
    got=$(sha256sum "$arc" | awk '{print $1}')
    if [[ $got != "$want" ]]; then
        rm -f "$arc"
        echo "$name: SHA-256 mismatch: got $got, want $want" >&2
        exit 1
    fi
    rm -rf "$dir"
    mkdir -p "$dir"
    # Extraction to a Windows drive from WSL sometimes fails with ENOMEM: retry.
    local try
    for try in 1 2 3; do
        "$python" -I -c 'import sys, zipfile; zipfile.ZipFile(sys.argv[1]).extractall(sys.argv[2])' "$arc" "$dir" && break
        [[ $try != 3 ]] || exit 1
        sleep 2
    done
    rm -f "$arc"
    rmdir "$dest/.dl" 2>/dev/null || true
    printf '%s\n' "$want" > "$dir/.sha256"
    echo "$name: fetched $want"
}

manifest_sha() { # DIR: one hash over the names and contents of its *.json
    "$python" -I - "$1" <<'PY'
import hashlib, os, sys
top = sys.argv[1]
whole = hashlib.sha256()
for name in sorted(n for n in os.listdir(top) if n.endswith(".json")):
    with open(os.path.join(top, name), "rb") as f:
        whole.update(("%s  %s\n" % (hashlib.sha256(f.read()).hexdigest(), name)).encode())
print(whole.hexdigest())
PY
}

fetch_sm83() {
    local dir=$dest/sm83
    if [[ ! -d $dir/.git || $(git -C "$dir" rev-parse HEAD 2>/dev/null) != "$SM83_COMMIT" ]]; then
        rm -rf "$dir"
        git init -q "$dir"
        git -C "$dir" config core.autocrlf false
        git -C "$dir" remote add origin "$SM83_URL"
        git -C "$dir" fetch -q --depth 1 origin "$SM83_COMMIT"
        git -C "$dir" -c advice.detachedHead=false checkout -q FETCH_HEAD
    fi
    local got
    got=$(manifest_sha "$dir/v1" | tr -d '\r')
    if [[ $got != "$SM83_SHA" ]]; then
        echo "sm83: SHA-256 mismatch: got $got, want $SM83_SHA" >&2
        exit 1
    fi
    echo "sm83: verified $SM83_COMMIT"
}

fetch_gbchw() { # AntonioND/gbc-hw-tests (MIT): ROMs and real-hardware cartridge RAM dumps
    local dir=$dest/gbc-hw-tests
    if [[ -d $dir/.git ]]; then
        if [[ $(git -C "$dir" rev-parse HEAD 2>/dev/null) == "$GBCHW_COMMIT" ]]; then
            echo "gbc-hw-tests: verified $GBCHW_COMMIT"
            return
        fi
    elif [[ -f $dir/SOURCE.txt ]] && grep -q "$GBCHW_COMMIT" "$dir/SOURCE.txt"; then
        echo "gbc-hw-tests: present ($GBCHW_COMMIT, from SOURCE.txt)"
        return
    elif [[ ! -e $dir ]]; then
        git init -q "$dir"
        git -C "$dir" config core.autocrlf false
        git -C "$dir" remote add origin "$GBCHW_URL"
        git -C "$dir" fetch -q --depth 1 origin "$GBCHW_COMMIT"
        git -C "$dir" -c advice.detachedHead=false checkout -q FETCH_HEAD
        echo "gbc-hw-tests: fetched $GBCHW_COMMIT"
        return
    fi
    echo "gbc-hw-tests: $dir is not commit $GBCHW_COMMIT; move it away and run again" >&2
    exit 1
}

fetch_zip game-boy-test-roms "$GBTR_URL" "$GBTR_SHA"
fetch_sm83
fetch_gbchw
echo "done: $dest"
