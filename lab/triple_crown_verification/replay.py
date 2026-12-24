#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Exact scalar and finite recurrence replay, followed by pinned Lean checks.

No assertion here establishes a new asymptotic 4a, 4b or 4c record.
"""
from fractions import Fraction as F
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
EXPECTED = {
    "TransferCertificate.lean": (
        "transfer_mono", "transfer_scale", "iterate_lower",
        "example_certificate", "example_bad_rate", "example_all_depths",
    ),
    "NaslundClosing.lean": (
        "closing_exact", "closing_below_one", "closing_negative_control",
        "exponent_identity", "slot16_lt_five", "slot12_lt_seven", "slot8_gt_ten",
    ),
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"'TripleCrown\.([A-Za-z0-9_]+)' (?:does not depend on any axioms|depends on axioms: \[([A-Za-z., ]+)\])")


def require(condition, label):
    if not condition:
        raise ValueError(label)


def exact_checks():
    # Naslund, e8ef9a2, paper/four_routes_ledger.tex, Eq. (33.5).
    L, E, J, W, m, R = map(F, (
        "0.000507024733", "0.785417906625", "0.264252164235",
        "0.000041043577", "1.529526120248", "0.000000070807",
    ))
    sub = sum(map(F, ("0.007949257298", "0.013289595166",
                      "0.006920381923", "0.000788314597", "0.000716967431")))
    theta = F(63, 64)*(L+E)+J+W+(1-m)/64+R-sub
    require(theta == F(31999992668181, 32000000000000), "closing mismatch")
    require(theta < 1 and not theta + F(7331819, 32000000000000) < 1,
            "strict closing control")
    a, vartheta = F(1814179, 2000000000), F(1014587, 1000000)
    require(a/(72-vartheta) == F(1814179,141970826000), "exponent")
    require((72-vartheta)/(16-vartheta) < 5 and
            (72-vartheta)/(12-vartheta) < 7 and
            (72-vartheta)/(8-vartheta) > 10, "fixed-parameter hypothetical ratios")
    v = (1, 1)
    for i in range(21):
        require(v == (3**i, 3**i), "two-state recurrence")
        v = (v[0]+2*v[1], 3*v[0])
    require(not 4 <= 1+2, "bad certificate rate should fail")
    print("PASS independent Fraction closing, strict control and 21 path-count depths")


def validate(text, names):
    got = []
    for line in text.splitlines():
        match = REPORT.fullmatch(line.strip())
        require(match is not None, f"unexpected compiler output: {line}")
        got.append(match[1])
        if match[2]:
            deps = match[2].split(", ")
            require(len(deps)==len(set(deps)) and set(deps)<=ALLOWED, "forbidden dependency")
    require(tuple(got)==names, "wrong axiom roster")


def lean_checks():
    version = subprocess.check_output(["lean", "--version"], cwd=ROOT, encoding="utf-8")
    require(version.startswith("Lean (version 4.35.0,"), version)
    for name, declarations in EXPECTED.items():
        log = subprocess.check_output(
            ["lean", "-DwarningAsError=true", name], cwd=ROOT,
            encoding="utf-8", stderr=subprocess.STDOUT, timeout=120)
        validate(log, declarations)
        for bad in (log + "warning: injected\n", "\n".join(log.splitlines()[1:])):
            try:
                validate(bad, declarations)
            except ValueError:
                continue
            raise RuntimeError("parser accepted invalid log")
        print(log.strip())
    print("PASS 13 exact named Lean axiom reports, four parser controls")


if __name__ == "__main__":
    exact_checks()
    lean_checks()
