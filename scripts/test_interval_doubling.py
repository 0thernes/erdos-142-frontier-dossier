"""Adversarial controls for the interval study validator, using temporary copies."""
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

import check_interval_doubling as checks


class InventoryTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.directory = Path(tmp.name) / "shift_pair"
        shutil.copytree(checks.LAB / "shift_pair", self.directory)
        self.manifest = self.directory / "SHA256SUMS"
        self.required = {"ShiftPair.lean", "paper.pdf", "checks.json", "verify.py"}

    def verify(self):
        return checks.validate(self.directory, self.required)

    def test_original(self):
        self.assertTrue(self.required <= self.verify())

    def test_altered_lean_source(self):
        with (self.directory / "ShiftPair.lean").open("ab") as out:
            out.write(b"\n-- test mutation\n")
        with self.assertRaisesRegex(RuntimeError, "Hash mismatch"):
            self.verify()

    def test_lost_paper_and_row(self):
        (self.directory / "paper.pdf").unlink()
        rows = self.manifest.read_bytes().splitlines(keepends=True)
        self.manifest.write_bytes(b"".join(r for r in rows if not r.endswith(b"  paper.pdf\n")))
        with self.assertRaisesRegex(RuntimeError, "Missing required payload"):
            self.verify()

    def check_removed_input(self, filename):
        (self.directory / filename).unlink()
        rows = self.manifest.read_text(encoding="utf-8").splitlines()
        kept = [r for r in rows if not r.endswith("  " + filename)]
        self.assertEqual(len(kept) + 1, len(rows))
        self.manifest.write_text("\n".join(kept) + "\n", encoding="utf-8")
        with patch.object(checks, "LAB", self.directory.parent):
            with self.assertRaisesRegex(RuntimeError, "Missing required payload"):
                checks.replay("shift_pair", "finite")

    def test_lost_statement_check_and_row(self):
        self.check_removed_input("Statements.lean")

    def test_lost_proof_and_row(self):
        self.check_removed_input("ShiftPair.lean")

    def test_duplicate(self):
        row = self.manifest.read_bytes().splitlines()[0]
        with self.manifest.open("ab") as stream:
            stream.write(row + b"\n")
        with self.assertRaisesRegex(RuntimeError, "Invalid manifest entry"):
            self.verify()

    def test_outside_directory(self):
        with self.manifest.open("ab") as stream:
            stream.write(b"0" * 64 + b"  ../unrelated\n")
        with self.assertRaisesRegex(RuntimeError, "Invalid manifest entry"):
            self.verify()

    def test_additional_source(self):
        (self.directory / "Ghost.lean").write_bytes(b"import Std\n")
        with self.assertRaisesRegex(RuntimeError, "Incomplete inventory"):
            self.verify()

    def test_untrusted_compiled_dependency(self):
        (self.directory / "Triangle.olean").write_bytes(b"not an olean")
        self.assertNotIn("Triangle.olean", self.verify())


if __name__ == "__main__":
    unittest.main()
