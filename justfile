# One-word task runner for erdos-142-frontier-dossier (Build Standard v1.2.0 A31 & B01).
set shell := ["bash", "-euo", "pipefail", "-c"]

default:
    @just --list

# Clean-clone end-to-end reproduction of every kernel, Rust, SAT/LRAT, Python, and SHA-256 check
reproduce: lean rust sat python checksums

# Alias for reproduce
verify: reproduce

# Build and audit all 132 sovereign zero-Mathlib Lean 4.35.0 theorems + leanchecker + tamper rejection
lean:
    cd lean && lake build --wfail && lake env lean VerifyAxioms.lean && lake env leanchecker Neon4Erdos142
    cd lean && if lake env lean NegativeTamperTest.lean; then echo "ERROR: tamper accepted"; exit 1; else echo "PASS: NegativeTamperTest rejected"; fi

# Replay joint defect profiles and least future gaps separately from the core (notes/PROFILE_REPLAY.md)
profiles:
    python3 -B lab/power_profiles/replay.py
    python3 -B lab/profile_supplement/replay.py

# Compile and run zero-unsafe Rust verifiers and binary D-flow replay
rust:
    rustc --edition=2021 -C opt-level=3 -D warnings rust/verify_beta_independent.rs -o rust/verify_beta_independent
    rustc --edition=2021 -C opt-level=3 -D warnings rust/verify_dflow_cert.rs -o rust/verify_dflow_cert
    ./rust/verify_beta_independent 3 14 6 19 0000000101001100101
    ./rust/verify_beta_independent 4 7 1 2 NONE --expect-fail
    ./rust/verify_dflow_cert tsotchke-bridge/results/cutoff52_k3_14_65.ap3

# Check 110 SAT records, replay 45 stored proof pairs and run six tamper controls
sat:
    python3 -B -m unittest discover -s sat -p "test_*.py" -v

# Run Python differential verifiers, 14/14 SA_R2 exact rational certs, and property/metamorphic/mutation tests
python:
    python3 -B lab/verify_all_probes.py
    python3 -B lab/verify_sa_round2_certs.py --require-below-half
    python3 -B -m unittest lab/test_property_metamorphic_mutation.py -v

# Verify dataset and repository SHA-256 manifests
checksums:
    sha256sum -c data/MANIFEST.sha256
    sha256sum -c CHECKSUMS.sha256

# Render HTML/PDF white paper and check Tectonic LaTeX compilation
paper:
    python3 paper/render_paper.py
    tectonic --outdir /tmp/erdos142_tex paper/NEON4_ERDOS142_WHITE_PAPER.tex

# Run static checks and Build Standard v1.2.0 self-audit
lint:
    python3 -m py_compile lab/*.py sat/*.py paper/render_paper.py scripts/audit_build_standard.py scripts/check_release_metadata.py scripts/test_check_release_metadata.py
    python3 scripts/audit_build_standard.py
    python3 -B scripts/check_release_metadata.py
    python3 -B -m unittest scripts/test_check_release_metadata.py
