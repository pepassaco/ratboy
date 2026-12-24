"""The generated Lean specifications match crates/cpu/specs (tools/lean/export.py --check).

The exporter needs only Python, so this runs without a Lean toolchain; it is skipped in a tree
that has no Lean project.
"""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


@unittest.skipUnless((ROOT / "lean" / "lakefile.toml").is_file(), "no Lean project in this tree")
class LeanExportTests(unittest.TestCase):
    def test_generated_files_are_current(self):
        done = subprocess.run([sys.executable, "-I", "-B", str(ROOT / "tools" / "lean" / "export.py"), "--check"],
                              capture_output=True, text=True)
        self.assertEqual(done.returncode, 0, done.stdout + done.stderr)


if __name__ == "__main__":
    unittest.main()
