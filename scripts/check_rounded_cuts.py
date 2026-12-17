"""Reject altered certificates before starting the Rounded Cuts Lean build.

Run with Python 3.10 or newer. The study's verify.py contains the proof checker.
The examples below change one entry at a time and require the intended diagnostic.
"""
from copy import deepcopy
import importlib.util
import json
from pathlib import Path
import unittest

STUDY = Path(__file__).resolve().parents[1] / "lab" / "rounded_cuts"
spec = importlib.util.spec_from_file_location("rounded_verifier", STUDY / "verify.py")
if spec is None or spec.loader is None:
    raise ImportError("cannot load the study verifier")
verifier = importlib.util.module_from_spec(spec)
spec.loader.exec_module(verifier)
ORIGINAL = json.loads((STUDY / "cover43.json").read_text(encoding="utf-8"))


class RoundedCuts(unittest.TestCase):
    def setUp(self):
        self.cells = deepcopy(ORIGINAL)

    def reject(self, reason):
        with self.assertRaises(ValueError) as error:
            verifier.verify(self.cells)
        self.assertEqual(str(error.exception), reason)

    def test_original(self):
        verifier.verify(self.cells)

    def test_gap(self):
        self.cells.pop(2)
        self.reject("uncovered ratio")

    def test_endpoint(self):
        self.cells.pop()
        self.reject("missing balanced cuts")

    def test_negative_multiplier(self):
        self.cells[0][4][0][4] = "-1/2"
        self.reject("weight")

    def test_insufficient_weight(self):
        self.cells[0][4][0][4] = "1/14"
        self.reject("uncancelled terms")

    def test_float_index(self):
        self.cells[0][4][0][1] = 1.0
        self.reject("indices")

    def test_wrong_target(self):
        self.cells[0][4][0][3] = 26
        self.reject("invalid cut")

    def test_invalid_gluing(self):
        self.cells[0][4][-1][2] = 5
        self.reject("invalid gluing")

    def test_unsupported_factor(self):
        self.cells[0][3] = "3/2"
        self.reject("incorrect bound")

    def test_excess_factor(self):
        self.cells[0][3] = "7/4"
        self.reject("incorrect bound")


if __name__ == "__main__":
    unittest.main(verbosity=2)
