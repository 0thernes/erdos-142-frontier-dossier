# Threat Model & Verification Trust Boundary (`B36`)

## Assets Protected
1. Logical soundness of the `132` Lean 4.35.0 theorems (`lean/`).
2. Integrity of the `110` Verified-LRAT SAT proofs (`sat/`), `14` exact rational `SA_R2` dual certificates (`lab/results/`), and `4` compressed binary D-flow certificates (`tsotchke-bridge/results/`).
3. Cryptographic provenance linking manuscript claims (`paper/`, `CLAIMS.md`) to exact artifact digests (`CHECKSUMS.sha256`, `data/MANIFEST.sha256`).

## Threat Vectors & Mitigations

| Threat Vector | Failure Mode | Active Mitigation |
|---|---|---|
| Hidden Lean axioms / `sorry` / `native_decide` | Unproved statement passes compilation | `lake build --wfail`, `VerifyAxioms.lean` (`132/132`), `leanchecker Neon4Erdos142`, and `NegativeTamperTest.lean` (must exit non-zero). |
| Formal specification vacuity | Proving a trivialized version of a theorem | `FormalAudit.lean`, `PatchedGrammarRefutation.lean`, non-vacuity witness lemmas, and explicit statement-fidelity audit. |
| Corrupted SAT/LRAT proofs or buggy encoder | False UNSAT acceptance | Pure-Python `lrat_checker.py` + `6/6` `SB38` tamper controls + dual CNF encoder agreement + Lean `LratSoundness.lean`. |
| Floating-point rounding errors in LP/SDP bounds | False inequality near $1/2$ threshold | Zero-float exact `fractions.Fraction` dual verification in `verify_sa_round2_certs.py` (`14/14` certs). |
| Memory-safety UB or endianness bug in binary cert parser | Silent misread of `.ap3`/`.ap3w`/`.ap4` files | `#![forbid(unsafe_code)]` Rust verifier (`verify_dflow_cert.rs`) cross-checked bit-for-bit against Zig `ReleaseSafe` and C++20/OpenMP/ASM + peak-tamper rejection. |
| Line-ending or silent artifact drift | Hash mismatch between Windows and Linux | `.gitattributes` binary rules + LF normalization + CI `sha256sum -c CHECKSUMS.sha256` + RFC 3161 TSA + Software Heritage SWHID. |
| Overclaiming / unattributed AI output | Academic integrity violation | Explicit `OPEN` / non-peer-reviewed notices, CRediT & AI disclosure, `LIMITATIONS.md`, `ERRATA.md`, and 10-pass review log. |
