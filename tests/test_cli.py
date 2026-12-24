"""End-to-end checks of both CLI entry points and failure handling."""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from demo import ROOT
from python_formal.__main__ import main


class CliTests(unittest.TestCase):
    def test_return_codes_and_messages(self):
        for path, code, status in [
            ("examples/fixed.py", 0, "OK"),
            ("examples/loose.py", 1, "AMBIGUOUS"),
            ("examples/broken.py", 1, "VIOLATION"),
            ("examples/failures/empty.py", 1, "EMPTY"),
            ("pf.py", 2, "UNSUPPORTED"),
            ("missing.py", 2, "INCONCLUSIVE"),
        ]:
            with self.subTest(path=path):
                run = subprocess.run(
                    [sys.executable, "-m", "python_formal", path],
                    cwd=ROOT,
                    text=True,
                    capture_output=True,
                    timeout=20,
                )
                self.assertEqual(run.returncode, code, run.stderr)
                self.assertTrue((run.stderr if code == 2 else run.stdout).startswith(status))

    def test_failing_input_writes_no_proof(self):
        with tempfile.TemporaryDirectory() as folder:
            target = Path(folder) / "ShouldNotExist.lean"
            run = subprocess.run(
                [sys.executable, ROOT / "pf.py", ROOT / "examples/loose.py", "--lean", target],
                cwd=folder,
                capture_output=True,
                text=True,
                timeout=20,
            )
            self.assertEqual(run.returncode, 1)
            self.assertIn("AMBIGUOUS", run.stdout)
            self.assertFalse(target.exists())

    def test_missing_lean_fails_closed(self):
        with tempfile.TemporaryDirectory() as folder:
            target = Path(folder) / "NoLean.lean"
            with patch("subprocess.run", side_effect=FileNotFoundError("lean")):
                with patch("sys.stderr") as stderr:
                    code = main([str(ROOT / "examples/fixed.py"), "--lean", str(target)])
            self.assertEqual(code, 2)
            self.assertIn("INCONCLUSIVE", str(stderr.write.call_args_list))
            self.assertFalse(target.exists())
