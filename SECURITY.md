# Security & Verification Integrity Policy

## Scope

`erdos-142-frontier-dossier` is an offline mathematical research and formal-verification repository containing Lean 4 proofs, zero-`unsafe` Rust verifiers, Python certificate checkers, SAT/LRAT proofs, and static white-paper sources. It collects no user data, exposes no network services, and requires no credentials or API keys.

## Integrity & Supply-Chain Reporting

Please report any of the following privately to `0_0@0thernes.art`:

- Lean kernel soundness bypasses, hidden axioms, or statement-vacuity exploits in `lean/`.
- SAT/LRAT verifier bugs or certificate-parser vulnerabilities (e.g., malformed binary `.ap3`/`.ap3w`/`.ap4` handling in `rust/verify_dflow_cert.rs` or `tsotchke-bridge/`).
- Accidental credential leakage or compromised CI workflow actions.

## Verification Defenses

- Every Lean proof is checked by `lake build --wfail`, `#print axioms` (`VerifyAxioms.lean`), independent `leanchecker`, and `NegativeTamperTest.lean`.
- Rust verifiers enforce `#![forbid(unsafe_code)]`.
- Every tracked artifact is hashed in `CHECKSUMS.sha256`, dataset/certificate inputs are hashed in `data/MANIFEST.sha256`, and frozen releases are sealed in `0thernes-research-archive` with DigiCert RFC 3161 timestamps and Software Heritage SWHIDs.
