#!/usr/bin/env bash
# Copied from ratnes (MIT License, Copyright (c) 2026 Mikola Lysenko), tools/preview-toolchain.sh.
# Used under the MIT License, which is compatible with ratboy's GPL-2.0-only license.
# The MIT License text:
#
#   Permission is hereby granted, free of charge, to any person obtaining a copy
#   of this software and associated documentation files (the "Software"), to deal
#   in the Software without restriction, including without limitation the rights
#   to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
#   copies of the Software, and to permit persons to whom the Software is
#   furnished to do so, subject to the following conditions:
#
#   The above copyright notice and this permission notice shall be included in all
#   copies or substantial portions of the Software.
#
#   THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
#   IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
#   FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
#   AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
#   LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
#   OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
#   SOFTWARE.
# Fetch the pinned Rattle source and a prebuilt compiler for it.
# Only for a disposable x86-64 Linux builder. The compiler binary is a
# third-party build of an unaudited preview, so run it and everything it
# produces inside a sandbox (tools/sandbox.sh).
set -euo pipefail
dest=${1:?pass a new directory for the Rattle checkout}
"$(dirname -- "$0")/rattle-source.sh" "$dest"
cd "$dest"
curl -fsSL --connect-timeout 15 --max-time 300 --retry 3 \
  https://github.com/aarondcarr/rattle-automata/releases/download/build-3237c1496/rattle-3237c1496-x86_64-linux.tar.gz -o binary.tar.gz
echo 'b789cff3596df023e9e2111917d9581af5771f19610c300db3619bec0fd88441  binary.tar.gz' | sha256sum -c -
mkdir -p rattle/build
tar xzf binary.tar.gz -C rattle/build rattle notices
rm binary.tar.gz
echo 'f33002fbf311d44a0c1d4df229dbcbed5bdb06e401a992fb12f615fdc35747e0  rattle/build/rattle' | sha256sum -c -
