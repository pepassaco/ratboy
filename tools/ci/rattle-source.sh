#!/usr/bin/env bash
# Copied from ratnes (MIT License, Copyright (c) 2026 Mikola Lysenko), tools/rattle-source.sh.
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
# Fetch the pinned Rattle source, checked by hash, without running any of it.
# The compiler itself only runs on x86-64 Linux; on other hosts this is still
# useful for reading the language docs and the library's source.
set -euo pipefail
dest=${1:?pass a new directory for the Rattle checkout}
ref=3237c1496bb7566637d2bacf51c67d8c984d4e56
sum=4e5d430bc3da0ac290af65d97899923e08cb2941e95258d198666c8b752446f0
check() { if command -v sha256sum >/dev/null; then sha256sum -c -; else shasum -a 256 -c -; fi; }
mkdir "$dest"
cd "$dest"
curl -fsSL --connect-timeout 15 --max-time 300 --retry 3 \
  "https://codeload.github.com/anthropics/rattle/tar.gz/$ref" -o source.tar.gz
echo "$sum  source.tar.gz" | check
tar xzf source.tar.gz --strip-components=1
rm source.tar.gz
