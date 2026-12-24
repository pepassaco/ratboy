#!/usr/bin/env python3
"""Run tests/test_*.py in several processes, one per file, the slow ones first.

    python3 -B tools/test_parallel.py [-j N] [-p PATTERN] [unittest options ..]

A run fails if a test fails, a process crashes, or a file has no test. The suite
files themselves run RATBOY_JOBS emulators at a time (tests/suite.py).
"""
import argparse
import glob
import os
import re
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor, as_completed

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
# Only the start order depends on these.
SLOW = ["test_gambatte", "test_screens", "test_mooneye", "test_blargg", "test_cpu"]


def run(name, options, jobs):
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
    env.setdefault("RATBOY_JOBS", str(max(1, (os.cpu_count() or 1) // jobs)))
    env["PYTHONPATH"] = os.pathsep.join(filter(None, [os.path.join(ROOT, "tests"), env.get("PYTHONPATH")]))
    start = time.monotonic()
    res = subprocess.run([sys.executable, "-m", "unittest", name, *options], cwd=ROOT, env=env,
                         capture_output=True, text=True, errors="replace")
    return name, res, time.monotonic() - start


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("-j", "--jobs", type=int, default=min(4, os.cpu_count() or 1))
    parser.add_argument("-p", "--pattern", default="test_*.py")
    args, options = parser.parse_known_args()
    names = [os.path.basename(p)[:-3] for p in glob.glob(os.path.join(ROOT, "tests", args.pattern))]
    names.sort(key=lambda n: (SLOW.index(n) if n in SLOW else len(SLOW), n))
    if not names:
        print("no test file")
        return 1
    failed, total, skipped = [], 0, 0
    with ThreadPoolExecutor(max(1, args.jobs)) as pool:
        for done in as_completed([pool.submit(run, n, options, max(1, args.jobs)) for n in names]):
            name, res, took = done.result()
            ran = re.search(r"^Ran (\d+) tests?", res.stderr, re.M)
            count = int(ran[1]) if ran else 0
            skip = re.search(r"skipped=(\d+)", res.stderr)
            total, skipped = total + count, skipped + (int(skip[1]) if skip else 0)
            bad = res.returncode != 0 or count == 0
            print("%s: %d tests in %.1f s%s" % (name, count, took, ", FAILED" if bad else ""), flush=True)
            summaries = [line for line in res.stdout.splitlines() if line.endswith(" pass")]
            if summaries:
                print("  " + "\n  ".join(summaries))
            if bad:
                failed.append((name, res.stdout + res.stderr))
    for name, text in failed:
        print("\n===== %s =====\n%s" % (name, text.rstrip()))
    print("\n%s: %d tests in %d files, %d skipped%s" % (
        "FAILED" if failed else "OK", total, len(names), skipped,
        ", %d files failed" % len(failed) if failed else ""))
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
