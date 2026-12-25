"""Random programs run by `quick::run` (cut at random M-cycle counts) against `Gb::cycle`, through
tools/quickcheck: after every run the two consoles must have the same savestate key, counters,
serial output and frame.

    QUICKCHECK             the tool (default: quickcheck beside the ratboy executable)
    RATBOY_DIFF_CASES      cases (default 3000)

Build it with
    bash tools/build.sh run bash /ratnes/tools/quickcheck/build.sh /work/build/$RATBOY_OUT/quickcheck
"""
import os
import subprocess
import unittest

from harness import RATBOY, missing

CASES = int(os.environ.get("RATBOY_DIFF_CASES") or 3000)
JOBS = min(int(os.environ.get("RATBOY_JOBS") or 6), os.cpu_count() or 1)
TOOL = os.environ.get("QUICKCHECK") or os.path.join(os.path.dirname(os.path.abspath(RATBOY)), "quickcheck")


class QuickCheck(unittest.TestCase):
    def test_random_programs(self):
        if not os.path.isfile(TOOL):
            missing(self, "no quickcheck at " + TOOL + " (set QUICKCHECK)")
        per = max(1, CASES // JOBS)
        procs = [subprocess.Popen([TOOL, str(1 + k * per), str(per)], stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, text=True) for k in range(JOBS)]
        results = [(p.communicate(timeout=3600)[0], p.returncode) for p in procs]
        for out, code in results:
            self.assertEqual(code, 0, out[-2000:])
            self.assertIn("ok:", out)


if __name__ == "__main__":
    unittest.main()
