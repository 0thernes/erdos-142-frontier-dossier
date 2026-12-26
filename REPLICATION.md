# Clean-Machine Replication Protocol

For the [interval doubling studies](docs/INTERVAL_DOUBLING.md), run `python -B scripts/check_interval_doubling.py --mode finite` from the repository root. Use `--mode std` for the two Lean Std studies or `--mode all` with the pinned Mathlib build for all four. Each mode reports the number of new declarations it actually checked.

For a specific paper, use the [study index](docs/STUDY_INDEX.md) to locate its own replay instructions. The core commands below cover a separate set of declarations and certificates.

The independent Mathlib packages provide separate replay commands for [prime thresholds](lab/prime_thresholds/README.md) and [local curvature](lab/local_curvature/README.md). Their declaration counts are separate from the core build below.

The uniform prefix study has a separate standard-library Lean 4.35.0 replay. From this repository run `python -B lab/uniform_prefix/replay.py`. The [arithmetic review](lab/issue6_review/README.md) gives the independent C++ and Python commands for the external certificate.

For individual studies in the [current source version](VERSION), see the [research guide and replay commands](docs/RESEARCH_GUIDE.md). The original core has its own verification procedure below.

The commands below cover the standalone Lean core and repository verification suite. Install the toolchains and fetch required dependencies first. Individual studies in the lab have their own builds.

For the ten Lean files and three C++ programs in the torus study, use the [separate replay guide](docs/TORUS_REPLAY.md). The core build does not verify the torus area theorem.

See the [core replay](notes/CORE_REPLAY_2026_12_12.md) for the additional 110-proof regeneration using CaDiCaL. The [exact cardinality package](lab/exact_cardinality/README.md) uses its own Lean 4.35.0 and Mathlib replay. The core commands below do not build the separate Mathlib packages.

## Interval splits and dyadic sampling

The [study instructions](lab/dyadic_splits/README.md#replay) pin the exact Mathlib revision. For the independent finite tests, run the first command from the repository root. For the full rebuild, replace the path in the second command with a prepared Mathlib checkout.

~~~sh
python -B lab/dyadic_splits/Finite.py
python -B lab/dyadic_splits/verify.py --mathlib /path/to/mathlib4
~~~

Compare the [recorded run](lab/dyadic_splits/replay.txt) and [source hashes](lab/dyadic_splits/IDENTIFIERS.md). The 13 modules are separate from the zero-Mathlib core below.

The [fixed-witness replay](lab/strip6/README.md) supplies a separate exact-endpoint checker, a witness hash, a pinned generator and a two-lemma dependency report. Follow those commands for the tower comparison.

The 14 round-two certificates include 13 upper bounds strictly below $1/2$ per site. At $N=16$ the certified upper bound per site is $8000009/16000000$. The flag `--require-below-half` enforces the strict inequality for $N\ge 17$.

## Prerequisites
- **Lean 4.35.0** via `elan` (pinned automatically by `lean/lean-toolchain`)
- **Rust** (`rustc` $\ge 1.75$, zero external crates)
- **Python 3.12+** (standard library for all verifiers; `markdown` + Chrome optional only for HTML/PDF paper rendering)
- **Tectonic** (optional, only to compile `paper/NEON4_ERDOS142_WHITE_PAPER.tex`)

## Scope of the Lean core check

The [core replay](scripts/check_lean_core.py) checks the Lean 4.35.0 toolchain file, the running compiler revision (`lake env lean --githash` must report `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), empty package list and 24 direct module imports. It runs `lake build --wfail` and compares each of the 132 queries in [VerifyAxioms.lean](lean/VerifyAxioms.lean) to the [published axiom reports](CLAIMS.md). Only `propext`, `Quot.sound` and `Classical.choice` are allowed. Exactly 51 of the named declarations avoid choice. The script runs `leanchecker Neon4Erdos142` and requires exit 1 with the specific `decide` diagnostic for the [false 17-site assertion](lean/NegativeTamperTest.lean). A missing import, syntax error or different rejected proposition fails this check.

These reports concern the listed declarations. They do not establish the interpretation of a statement, the absence of unused assumptions in arbitrary source files, or the validity of the separate lab studies. Each new toolchain, changed dependency or edited negative test requires a fresh review of its expected output.

## Step-by-Step Clean-Clone Reproduction

```bash
git clone https://github.com/0thernes/erdos-142-frontier-dossier.git
cd erdos-142-frontier-dossier

# 1. Run negative controls and then the full Lean core replay
python3 -B -m unittest scripts/test_check_lean_core.py
python3 -B scripts/check_lean_core.py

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

# 4. Verify the study index, tracked file coverage and cryptographic integrity
python3 -B scripts/study_index.py --check
python3 -B scripts/checksum_inventory.py --check
sha256sum -c data/MANIFEST.sha256
sha256sum -c CHECKSUMS.sha256
```

The two Python coverage checks require a Git checkout. For a release archive, run both `sha256sum` commands. When maintaining the repository, stage any new files first. Review the working files before refreshing the index with `python3 scripts/study_index.py --write` and then the checksums with `python3 scripts/checksum_inventory.py --write`. Both commands use the tracked path list and current working files.

Or run `just reproduce` if [`just`](https://github.com/casey/just) is installed.

## Two-power studies

Use Python 3.10 or later, Lean 4.35.0 and a clean, built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) with its Lake dependencies. Set MATHLIB to its absolute path. Keep both study directories in the same clone. Run from the repository root.

    python lab/power_residual/replay.py --mathlib "$MATHLIB"
    python lab/order_criterion/replay.py --mathlib "$MATHLIB"
    python lab/order_criterion/stress.py
    python -B scripts/check_orbit_transfer.py
    python -B lab/orbit_transfer/replay.py --mathlib "$MATHLIB"
    python -B lab/square_increment/replay.py "$MATHLIB"

The [orbit and packing replay](lab/orbit_transfer/README.md) checks 30 modules and 69 dependency reports. The [sliding replay](lab/square_increment/README.md) checks two modules and four reports, including the shared Interval module. The quick check runs the finite controls and rejects a modified source and a fabricated dependency. It does not run Lean. Neither replay verifies the proposed Fourier extension in [the working paper](lab/square_increment/Square.pdf).

The [first replay](lab/power_residual/README.md) checks the square-root test. The [second replay](lab/order_criterion/README.md) compiles 19 modules in a fresh directory and compares 34 reports with [axioms.txt](lab/order_criterion/axioms.txt). It reads six sources from the sibling power_residual directory. The finite stress tests exercise constructions and examples. The two signed limits remain open.

## Reading the round-two certificates

The [rational checker](lab/verify_sa_round2_certs.py) requires the 14 bundled sizes when run without file arguments. Those sizes are 16–19, 26–30, 32, 34, 36, 38 and 40. It rejects duplicate JSON keys and noninteger proof fields. Decimal summaries play no role in the inequalities.

The standard `--require-below-half` check enforces a strict upper bound per site at the 13 sizes from 17 onward. At 16 the stored bound is $8000009/16000000$, slightly above one half. This certificate alone leaves the exact optimum at 16 undetermined.

For a strict check on every selected file, use `--require-all-below-half`. The first example should pass. The second should exit with status 2 and display the bound above.

```bash
python3 -B lab/verify_sa_round2_certs.py --require-all-below-half lab/results/sa_round2_cert_N17.json
python3 -B lab/verify_sa_round2_certs.py --require-all-below-half lab/results/sa_round2_cert_N16.json
```

## Independent Replication Ledger (`B44`)

| Date (UTC) | Replicator / Environment | Scope Verified | Commit / Tag | Outcome |
|---|---|---|---|---|
| 2026-12-02 | GitHub Actions `ubuntu-latest` (Run `46989652273`) | Clean-clone Lean 4.35.0 (`132/132` + `leanchecker` + tamper), Safe Rust (`cutoff52`), Python (`14` `SA_R2`, `10/10` SAT LRAT, `274/274` SHA-256) | `v1.9.0` (`9ca95f7`) | PASS |
| 2026-12-03 | GitHub Actions `ubuntu-latest` (Run `47024705274`) | Clean-clone Lean 4.35.0 (`132/132` + `leanchecker` + tamper), Safe Rust, Python, `274/274` SHA-256 | `v1.9.1` (`fbbd737`) | PASS |
| 2026-12-03 | Local Windows 11 + `ubuntu-latest` + `windows-latest` CI | Clean-clone `v2.1.0` full Lean, Safe Rust, Python, property/mutation suite, Tectonic AMS-LaTeX, and SHA-256 manifests | `v2.1.0` | Verified locally; CI on push |

*External independent replications are welcomed via the Replication Report issue template and will be appended verbatim above.*

## Exact sizes and Bernoulli layers

Run `python3 -I -B scripts/check_exact_size.py` from the repository root with Python 3.10 or later and Git. This checks the three inventories, replays the exact arithmetic and tests ten corrupted or incomplete transcripts. Add `--papers` with pdfLaTeX, Latin Modern and Poppler installed to compile the papers twice, reject unresolved references and check for major changes to the prose. This comparison ignores equations and cannot certify the mathematics.

The [separate workflow](.github/workflows/exact-size.yml) pins Mathlib and the six external Atlas sources. Its Lean job builds the [Fourier estimate](lab/fourier_direct/README.md) with 15 dependency reports, the [Boolean transfer](lab/boolean_extension/README.md) with 12 and the [Bernoulli calculation](lab/bernoulli_layers/README.md) with five. For the Boolean run, omit the optional compiled cache to replay all 15 imports. The full interval theorem and alternating-vector sharpness argument still have written steps. Read the run at the commit you use. The core jobs have different coverage.
