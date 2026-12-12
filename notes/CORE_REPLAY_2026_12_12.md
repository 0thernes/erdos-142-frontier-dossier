# Frontier Dossier core reproduction · 12 December 2026

This local replay covers the [public Dossier at revision 5ef928d](https://github.com/0thernes/erdos-142-frontier-dossier/tree/5ef928d03102b32ad7afb5081fbebd8106317ca0). All checks in its core replication protocol passed. An additional run regenerated the full set of SAT proofs. The results concern this revision's formal statements and finite certificates. Later lab additions, mathematical priority and the asymptotic question in Erdős #142 fall outside the audit.

The run used Windows x86-64, Lean 4.35.0 (commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), Python 3.12.10, Rust 1.94.1 and CaDiCaL 2.1.2. The Lean build resumed after interruption in the same checkout. The tracked source files remained unchanged.

## What passed

| Check | Observed result |
| --- | --- |
| Lean | `lake build --wfail` reported 27 successful jobs. `leanchecker Neon4Erdos142` exited 0. |
| Axioms | All 132 distinct names in `VerifyAxioms.lean` matched the output. Two used no axioms. Among the remaining declarations, 130 used `propext`, 124 used `Quot.sound` and 81 used `Classical.choice`. The counts overlap. No other dependencies appeared. |
| Negative proof | `NegativeTamperTest.lean` exited 1 at line 12. The tactic `decide` proved false the assertion that the size-16 interval certificate also works on the size-17 interval. |
| Rust | Both checkers compiled with warnings denied. The period-19 witness passed for k = 3, D = 14 at 6/19. The k = 4, D = 7 test at 1/2 produced the expected rejection after 300 iterations. This checks rejection behavior only. |
| D-flow | The k = 3, D = 52 certificate at 14/65 passed with 208,619,811 recursive visits, 166 checkpoints and 227 leaves. The verifier increments its counter on each call to the traversal routine. |
| Python | All three differential probes and four property, metamorphic and mutation tests passed. All 14 exact rational round-two Sherali–Adams certificates verified. Thirteen bounds were strictly below 1/2 per site. The exception was N = 16 with 8000009/16000000. |
| SAT | All ten unit tests passed, including six corruption tests. The separate full run verified the 110 LRAT refutations and checked their matching SAT witnesses. |
| Integrity | SHA-256 matched all 165 data entries and all 592 distinct repository entries. The latter covered every tracked file except `CHECKSUMS.sha256` itself. The two inventories overlap. |

## Why the SAT counts differ

The [test suite](https://github.com/0thernes/erdos-142-frontier-dossier/blob/5ef928d03102b32ad7afb5081fbebd8106317ca0/sat/test_sat_lrat.py#L40-L78) reads **110 receipt rows**. It checks verdict and witness flags on all rows and replays the **45 saved CNF and LRAT pairs**. The other 65 rows carry digests and metadata. The full regeneration below used copies of the generator and checker in a separate directory. It ran CaDiCaL and the Python proof checker for every case. All 110 pairs of SHA-256 digests and every field except `solve_sec` and `verify_sec` matched the pinned receipts. The summary file matched byte for byte.

| Family | Rows |
| --- | ---: |
| Two encodings of 32 interval extremal cases | 64 |
| Saturation | 17 |
| Cyclic capacities | 14 |
| Bounded differences | 9 |
| Group and cap-set cases | 4 |
| Van der Waerden numbers | 2 |
| **Total** | **110** |

## Reproduction

These Bash commands reproduce the checks from a fresh checkout with the pinned Lean toolchain, Rust, Python 3.12 and `sha256sum` available. The Windows run used Python's `hashlib.sha256` for the two manifest comparisons. Run the following blocks in one shell.

```bash
set -eu
git clone -c core.autocrlf=false --no-checkout https://github.com/0thernes/erdos-142-frontier-dossier.git dossier-replay
cd dossier-replay
git checkout --detach 5ef928d03102b32ad7afb5081fbebd8106317ca0
sha256sum -c data/MANIFEST.sha256
sha256sum -c CHECKSUMS.sha256
out=$(mktemp -d)
export LEAN_NUM_THREADS=2
(
  cd lean
  lake build --wfail
  lake env lean VerifyAxioms.lean > "$out/axioms.txt"
  cat "$out/axioms.txt"
  lake env leanchecker Neon4Erdos142
  if lake env lean NegativeTamperTest.lean > "$out/tamper.txt" 2>&1
  then
    echo "Unexpected acceptance of tampered proof"
    exit 1
  fi
  cat "$out/tamper.txt"
  grep -F 'checkSatCertBool 17' "$out/tamper.txt"
  grep -F 'is false' "$out/tamper.txt"
)
rustc --edition=2021 -C opt-level=3 -D warnings rust/verify_beta_independent.rs -o "$out/beta"
rustc --edition=2021 -C opt-level=3 -D warnings rust/verify_dflow_cert.rs -o "$out/dflow"
"$out/beta" 3 14 6 19 0000000101001100101
"$out/beta" 4 7 1 2 NONE --expect-fail
"$out/dflow" tsotchke-bridge/results/cutoff52_k3_14_65.ap3
python3 -B lab/verify_all_probes.py
python3 -B lab/verify_sa_round2_certs.py --require-below-half
python3 -B -m unittest lab/test_property_metamorphic_mutation.py -v
python3 -B -m unittest discover -s sat -p 'test_*.py' -v
```

For full regeneration, set `CADICAL_BIN` to the absolute path of the CaDiCaL executable. A different executable may generate different valid proof bytes. The comparison deliberately requires the recorded digests.

```bash
export CADICAL_BIN
test -x "$CADICAL_BIN"
"$CADICAL_BIN" --version
sha256sum "$CADICAL_BIN"
cp sat/lrat_certify.py sat/lrat_checker.py "$out/"
python3 -B "$out/lrat_certify.py"
python3 -B - "$out" <<'PY'
import json
import sys
from pathlib import Path

original = Path("sat/results")
regenerated = Path(sys.argv[1]) / "results"

def rows(folder):
    data = (folder / "lrat_certificates.jsonl").read_text(encoding="utf-8")
    records = [json.loads(line) for line in data.splitlines() if line.strip()]
    for record in records:
        del record["solve_sec"], record["verify_sec"]
    return records

before, after = rows(original), rows(regenerated)
if len(after) != 110 or before != after:
    raise SystemExit("Certificate receipt mismatch")
if (original / "summary.json").read_bytes() != (regenerated / "summary.json").read_bytes():
    raise SystemExit("Solver or summary mismatch")
if not all(r["verdict"] == "VERIFIED UNSAT" and r["witness_verified"] for r in after):
    raise SystemExit("Incomplete proof or witness checks")
print("110 matching proof and witness receipts")
PY
```

## SHA-256 identifiers

The CaDiCaL executable used for this run had SHA-256 `4ad2c6d5baa2eb8dfdf46601063a45345a3cd0c29559252bb7bd3dfc23df4e82`. The following hashes identify files at the pinned revision.

```text
faf8a48042b37a6ecfef8f4902e72f0671bfe682b50c5859eb23fdb2d357b206  CHECKSUMS.sha256
7d5445a94a1b0a176fbd414a3d4a5bd29d0db60af60702ef4d70b9e39bcde3fe  data/MANIFEST.sha256
036ff82819068ef1ab14311b196ecfad2e49aed341375afc7d6515617f4c4e29  lean/VerifyAxioms.lean
5d42022506a45031654a553bbbac1f7506bdd1f7b883f7cf4dd45a93d1ad04d9  lean/NegativeTamperTest.lean
c162d1094e85732327d31a113fd9bf11cbad8cf7a2fa958be1afc2db5d80500e  sat/lrat_certify.py
66b34a3de36cf9befb526b986cdc36113e0e16ba3adfc98b81ac2b0e1c439dad  sat/lrat_checker.py
fd4e68a4056d421b59047367e14d77d2c61aaf49845d746fde0ff8225484e999  sat/results/lrat_certificates.jsonl
1719c8668a52aa36f3896717518df2e629c7a2df132e6c139d02c96da103f1ef  sat/results/summary.json
9d1ec7032f199b4d311cb7822335fe4e29f7892a6028751e6b8546c9aa2f292e  tsotchke-bridge/results/cutoff52_k3_14_65.ap3
```
