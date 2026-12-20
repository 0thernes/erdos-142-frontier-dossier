# SPDX-License-Identifier: Apache-2.0
"""Mutation controls for the triple-study evidence checker."""
from pathlib import Path
import shutil
import tempfile
import unittest

from replay_triple_studies import LAB, MODULES, digest, inspect


class TestStudyEvidence(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(prefix="study-controls-")
        self.addCleanup(tmp.cleanup)
        self.lab = Path(tmp.name).resolve()
        for name in MODULES:
            folder = self.lab / name
            folder.mkdir()
            for src in (LAB / name).iterdir():
                if src.is_file():
                    shutil.copyfile(src, folder / src.name)
        inspect(self.lab)

    def alter(self, name, before, after, update=False):
        src = self.lab / name
        value = digest(src)
        b = src.read_bytes().replace(b"\r\n", b"\n")
        self.assertIn(before, b)
        src.write_bytes(b.replace(before, after, 1))
        if update:
            manifest = src.parent / "SHA256SUMS"
            manifest.write_bytes(manifest.read_bytes().replace(value.encode(), digest(src).encode()))

    def test_changed_source(self):
        self.alter("triple_cutoff/TripleCutoff.lean", b"341/100", b"342/100")
        with self.assertRaisesRegex(ValueError, "Hash or duplicate"):
            inspect(self.lab)

    def test_different_pdf(self):
        self.alter("triple_nearby/Nearby.pdf", b"%PDF", b"%BAD")
        with self.assertRaisesRegex(ValueError, "Hash or duplicate"):
            inspect(self.lab)

    def test_absent_dependency(self):
        self.alter("triple_bands/inputs.sha256", b"EndFinite.lean", b"EndFinitz.lean", True)
        with self.assertRaisesRegex(ValueError, "Invalid path|Hash or duplicate"):
            inspect(self.lab)

    def test_resealed_axiom_report(self):
        self.alter("triple_endpoint/replay.txt", b"propext", b"sorryAx", True)
        with self.assertRaisesRegex(ValueError, "Unexpected report"):
            inspect(self.lab)

    def test_resealed_incomplete_inputs(self):
        src = self.lab / "triple_nearby/inputs.sha256"
        self.alter("triple_nearby/inputs.sha256", src.read_bytes().splitlines()[-1] + b"\n", b"", True)
        with self.assertRaisesRegex(ValueError, "Missing or extra inputs"):
            inspect(self.lab)

    def test_full_manifest_coverage(self):
        (self.lab / "triple_bands/Other.lean").write_text("-- unexpected\n", encoding="utf8")
        with self.assertRaisesRegex(ValueError, "Incomplete inventory"):
            inspect(self.lab)


if __name__ == "__main__":
    unittest.main()
