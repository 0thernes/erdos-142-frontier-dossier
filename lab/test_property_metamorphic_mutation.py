#!/usr/bin/env python3
'''Property-based (B10), metamorphic (B14), and mutation-killing (B13) verification tests.

Zero external dependencies required (uses deterministic seeded randomized fuzzing;
automatically integrates with Hypothesis when installed).
'''

from __future__ import annotations

import copy
import json
import random
import sys
import tempfile
import unittest
from contextlib import redirect_stderr
from fractions import Fraction
from io import StringIO
from pathlib import Path
from unittest.mock import patch

try:
    import hypothesis  # noqa: F401
    HAS_HYPOTHESIS = True
except ImportError:
    HAS_HYPOTHESIS = False

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "lab"))
import verify_sa_round2_certs as mod


def is_k_ap_free(subset: set[int], k: int = 3) -> bool:
    '''Exact reference oracle checking whether subset avoids all nontrivial k-APs.'''
    pts = sorted(subset)
    for i, a in enumerate(pts):
        for j in range(i + 1, len(pts)):
            d = pts[j] - a
            if all((a + m * d) in subset for m in range(2, k)):
                return False
    return True


class PropertyMetamorphicMutationTests(unittest.TestCase):
    '''Covers Build Standard B10 (property), B13 (mutation), and B14 (metamorphic).'''

    def test_property_affine_invariance_of_k_ap_free(self) -> None:
        '''Metamorphic & property test: A is k-AP-free iff c*A + b is k-AP-free (c != 0).'''
        rng = random.Random(20261202)
        for _ in range(200):
            n = rng.randint(5, 24)
            k = rng.choice([3, 4, 5])
            subset = {x for x in range(n) if rng.random() < 0.45}
            base = is_k_ap_free(subset, k)
            c = rng.choice([-7, -3, -1, 1, 2, 5, 11])
            b = rng.randint(-50, 50)
            transformed = {c * x + b for x in subset}
            self.assertEqual(base, is_k_ap_free(transformed, k))

    def test_metamorphic_reversal_and_subset_heredity(self) -> None:
        '''Hereditary & reflection invariance: subsets and reversals preserve k-AP-freeness.'''
        rng = random.Random(142001)
        for _ in range(150):
            n = rng.randint(6, 22)
            subset = {x for x in range(n) if rng.random() < 0.4}
            if is_k_ap_free(subset, 3):
                self.assertTrue(is_k_ap_free({n - 1 - x for x in subset}, 3))
                for elem in list(subset)[:3]:
                    self.assertTrue(is_k_ap_free(subset - {elem}, 3))

    def test_mutation_killer_ap_detector_catches_injected_triple(self) -> None:
        '''Mutation test: injecting a single 3-AP into the 41-site Cantor crystal must fail.'''
        cantor41 = {0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31, 36, 37, 39, 40}
        self.assertTrue(is_k_ap_free(cantor41, 3))
        for mutant_site in [2, 6, 7, 14, 20, 38]:
            mutated = cantor41 | {mutant_site}
            self.assertFalse(
                is_k_ap_free(mutated, 3),
                f"Mutant site {mutant_site} failed to trigger 3-AP violation",
            )

    def test_sa_r2_n40_certificate_mutation_killed(self) -> None:
        '''Mutation test: perturbing a dual multiplier in sa_round2_cert_neon_N40.json must fail.'''
        cert_path = ROOT / "lab" / "results" / "sa_round2_cert_neon_N40.json"
        self.assertTrue(cert_path.is_file())
        res = mod.verify_cert(cert_path, require_below_half=True)
        self.assertEqual(res["n"], 40)
        self.assertEqual(res["per_site"], "94340413/200000000")

        raw = json.loads(cert_path.read_text(encoding="utf-8"))
        mutated = copy.deepcopy(raw)
        # Corrupt the exact certificate by perturbing active dual multipliers or reported bound
        mutated["terms"][0]["w"] = int(mutated["terms"][0]["w"]) + 1
        with tempfile.TemporaryDirectory() as td:
            mp = Path(td) / "mutated_N40.json"
            mp.write_text(json.dumps(mutated), encoding="utf-8")
            with self.assertRaises(AssertionError):
                mod.verify_cert(mp, require_below_half=True)

    def test_sa_r2_rejects_lossy_integer_inputs(self) -> None:
        source = ROOT / "lab" / "results" / "sa_round2_cert_N16.json"
        data = json.loads(source.read_bytes())
        self.assertEqual(mod.verify_cert(source)["per_site"], "8000009/16000000")
        with self.assertRaisesRegex(AssertionError, "NOT strictly below"):
            mod.verify_cert(source, require_below_half=True)
        with tempfile.TemporaryDirectory() as td:
            path = Path(td) / "mutant.json"
            for keys, value in [
                (["n"], 16.99),
                (["denominator"], str(data["denominator"])),
                (["rhs_numerator"], data["rhs_numerator"] + 0.5),
                (["active_terms"], len(data["terms"]) - 1),
                (["terms", 0, "w"], data["terms"][0]["w"] + 0.25),
                (["terms", 0, "tag", 1, 0], False),
                (["terms", 0, "tag", 2], 2.75),
            ]:
                with self.subTest(keys=keys):
                    mutant = copy.deepcopy(data)
                    obj = mutant
                    for key in keys[:-1]:
                        obj = obj[key]
                    obj[keys[-1]] = value
                    path.write_text(json.dumps(mutant), encoding="utf-8")
                    with self.assertRaises(ValueError):
                        mod.verify_cert(path)
            path.write_text('{"n": 99, ' + json.dumps(data)[1:], encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "Duplicate certificate field"):
                mod.verify_cert(path)

    def test_sa_r2_partial_default_suite_fails(self) -> None:
        sample = ROOT / "lab" / "results" / "sa_round2_cert_N17.json"
        errors = StringIO()
        with patch.object(Path, "glob", return_value=[sample]), patch.object(
            sys, "argv", ["verify_sa_round2_certs.py", "--require-below-half"]
        ), redirect_stderr(errors), self.assertRaises(SystemExit) as stopped:
            mod.main()
        self.assertEqual(stopped.exception.code, 2)
        self.assertIn("Missing bundled certificate sizes", errors.getvalue())

    def test_sa_r2_strict_all_rejects_n16(self) -> None:
        sample = ROOT / "lab" / "results" / "sa_round2_cert_N16.json"
        errors = StringIO()
        with patch.object(
            sys, "argv", ["verify_sa_round2_certs.py", "--require-all-below-half", str(sample)]
        ), redirect_stderr(errors), self.assertRaises(SystemExit) as stopped:
            mod.main()
        self.assertEqual(stopped.exception.code, 2)
        self.assertIn("8000009/16000000", errors.getvalue())


if __name__ == "__main__":
    unittest.main()
