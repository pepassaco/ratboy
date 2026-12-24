#!/usr/bin/env python3
"""Refuse to commit ROMs, boot ROMs, saves or other binaries.

Run by .git/hooks/pre-commit (install: `python tools/check-no-roms.py --install`), or by hand on any
files. A file is refused if it has a ROM/save/archive extension, is binary (contains a NUL byte), is
over 400 kB (pictures in docs/media/ are allowed to be binary), or contains the Nintendo logo bitmap that every Game Boy cartridge header and boot ROM
carries (so a renamed ROM is caught too)."""
import os, subprocess, sys

BAD_EXT = {'.gb', '.gbc', '.sgb', '.bin', '.rom', '.sav', '.srm', '.rtc', '.zip', '.7z', '.gz', '.xz',
           '.bk2', '.gbm', '.vbm', '.state', '.ss1'}
# First 16 bytes of the Nintendo logo at $0104 in every cartridge header (also in the boot ROMs).
LOGO = bytes.fromhex('CEED6666CC0D000B03730083000C000D')
MAX = 400 * 1024
# Pictures for the documentation may be binary, but only under docs/media/ and never ROM-like.
IMAGE_EXT = {'.png', '.jpg', '.jpeg', '.gif', '.webp', '.svg'}

def problems(path):
    out = []
    ext = os.path.splitext(path)[1].lower()
    if ext in BAD_EXT:
        out.append('ROM/save/archive extension ' + ext)
    try:
        data = open(path, 'rb').read()
    except OSError:
        return out
    if len(data) > MAX:
        out.append('larger than 400 kB')
    is_image = ext in IMAGE_EXT and path.replace('\\', '/').split('/')[-3:-1] == ['docs', 'media']
    if b'\0' in data and not is_image:
        out.append('binary file (pictures belong in docs/media/)')
    if LOGO in data:
        out.append('contains the Nintendo logo (a ROM or boot ROM)')
    return out

def staged():
    r = subprocess.run(['git', 'diff', '--cached', '--name-only', '--diff-filter=ACMR', '-z'],
                       capture_output=True, check=True)
    return [p for p in r.stdout.decode().split('\0') if p]

def main():
    if sys.argv[1:] == ['--install']:
        hook = os.path.join(subprocess.check_output(['git', 'rev-parse', '--git-dir']).decode().strip(),
                            'hooks', 'pre-commit')
        open(hook, 'w', newline='\n').write('#!/bin/sh\nexec python tools/check-no-roms.py\n')
        os.chmod(hook, 0o755)
        print('installed', hook)
        return 0
    files = sys.argv[1:] or staged()
    bad = [(f, p) for f in files for p in problems(f)]
    for f, p in bad:
        print('refused: %s: %s' % (f, p), file=sys.stderr)
    return 1 if bad else 0

if __name__ == '__main__':
    sys.exit(main())
