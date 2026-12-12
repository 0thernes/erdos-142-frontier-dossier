# Clean-Machine Replication Protocol

Every machine-checked theorem, SAT/LRAT refutation, exact rational certificate, binary D-flow certificate, and SHA-256 digest in `0thernes/erdos-142-frontier-dossier` can be independently reproduced offline from a fresh clone.

See the [core replay](notes/CORE_REPLAY_2026_12_12.md) for the additional 110-proof regeneration using CaDiCaL. The [exact cardinality package](lab/exact_cardinality/README.md) uses its own Lean 4.35.0 and Mathlib replay. The core commands below do not build the separate Mathlib packages.

## Interval splits and dyadic sampling

The [study instructions](lab/dyadic_splits/README.md#replay) pin the exact Mathlib revision. For the independent finite tests, run the first command from the repository root. For the full rebuild, replace the path in the second command with a prepared Mathlib checkout.

~~~sh
python -B lab/dyadic_splits/Finite.py
python -B lab/dyadic_splits/verify.py --mathlib /path/to/mathlib4
~~~

Compare the [recorded run](lab/dyadic_splits/replay.txt) and [source hashes](lab/dyadic_splits/IDENTIFIERS.md). The 13 modules are separate from the zero-Mathlib core below.

## Prerequisites
- **Lean 4.35.0** via `elan` (pinned automatically by `lean/lean-toolchain`)
- **Rust** (`rustc` $\ge 1.75$, zero external crates)
- **Python 3.12+** (standard library for all verifiers; `markdown` + Chrome optional only for HTML/PDF paper rendering)
- **Tectonic** (optional, only to compile `paper/NEON4_ERDOS142_WHITE_PAPER.tex`)

## Step-by-Step Clean-Clone Reproduction

```bash
git clone https://github.com/0thernes/erdos-142-frontier-dossier.git
cd erdos-142-frontier-dossier

# 1. Verify all 132 sovereign zero-Mathlib Lean 4.35.0 theorems + leanchecker + negative tamper test
(cd lean && lake build --wfail && lake env lean VerifyAxioms.lean && lake env leanchecker Neon4Erdos142)
(cd lean && ! lake env lean NegativeTamperTest.lean)

# 2. Compile & run zero-unsafe Rust verifiers (including cutoff52 208.6M-transition binary cert)
rustc --edition=2021 -C opt-level=3 rust/verify_beta_independent.rs -o rust/verify_beta_independent
rustc --edition=2021 -C opt-level=3 rust/verify_dflow_cert.rs -o rust/verify_dflow_cert
./rust/verify_beta_independent 3 14 6 19 0000000101001100101
./rust/verify_beta_independent 4 7 1 2 NONE --expect-fail
./rust/verify_dflow_cert tsotchke-bridge/results/cutoff52_k3_14_65.ap3

# 3. Check 14 SA certificates, 110 SAT records, 45 stored proofs, 6 tamper tests and properties
python3 -B lab/verify_all_probes.py
python3 -B lab/verify_sa_round2_certs.py --require-below-half
python3 -B -m unittest discover -s sat -p "test_*.py" -v
python3 -B -m unittest lab/test_property_metamorphic_mutation.py -v

# 4. Verify cryptographic integrity manifests
sha256sum -c data/MANIFEST.sha256
sha256sum -c CHECKSUMS.sha256
```

Or run `just reproduce` if [`just`](https://github.com/casey/just) is installed.

## Independent Replication Ledger (`B44`)

| Date (UTC) | Replicator / Environment | Scope Verified | Commit / Tag | Outcome |
|---|---|---|---|---|
| 2026-12-02 | GitHub Actions `ubuntu-latest` (Run `46989652273`) | Clean-clone Lean 4.35.0 (`132/132` + `leanchecker` + tamper), Safe Rust (`cutoff52`), Python (`14` `SA_R2`, `10/10` SAT LRAT, `274/274` SHA-256) | `v1.9.0` (`9ca95f7`) | PASS |
| 2026-12-03 | GitHub Actions `ubuntu-latest` (Run `47024705274`) | Clean-clone Lean 4.35.0 (`132/132` + `leanchecker` + tamper), Safe Rust, Python, `274/274` SHA-256 | `v1.9.1` (`fbbd737`) | PASS |
| 2026-12-03 | Local Windows 11 + `ubuntu-latest` + `windows-latest` CI | Clean-clone `v2.1.0` full Lean, Safe Rust, Python, property/mutation suite, Tectonic AMS-LaTeX, and SHA-256 manifests | `v2.1.0` | Verified locally; CI on push |

*External independent replications are welcomed via the Replication Report issue template and will be appended verbatim above.*
