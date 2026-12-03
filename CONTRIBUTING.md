# Contributing to `erdos-142-frontier-dossier`

Thank you for auditing, replicating, or extending this Erdős Problem #142 research repository.

## Core Scientific & Engineering Rules

1. **Zero fabrication and honest epistemic boundaries.** Erdős Problem #142 remains **OPEN**. Tag every claim strictly as `proof-checked`, `verified`, `derived`, `paper-only`, `reported`, `numerical_approximation`, `conjecture`, or `unverified`.
2. **Lean 4.35.0 trust boundary.** All sovereign formalizations under `lean/Neon4Erdos142/` must compile cleanly with zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms, passing `lake build --wfail`, `VerifyAxioms.lean`, `leanchecker Neon4Erdos142`, and `NegativeTamperTest.lean` (expected rejection).
3. **Exact arithmetic separation.** Any exact combinatorial certificate (D-flow, `SA_R2`, saturation, SAT/LRAT, top-tail log-concavity) must use zero-float integer or exact rational arithmetic. Floating-point analyses (ED, SVD, QGTL, Eshkol AD, RCT statistics) must be explicitly labeled `numerical_approximation`.
4. **Prior-art attribution.** Attribute OEIS sequences (`A003002`–`A003005`, `A051013`, `A262347`, `A304884`, `A334187`) under `CC BY-SA 4.0`, and cite Raff–Zeilberger (2009), Csajbók–Nagy (2024/2025), and sibling seats in `0thernes/erdos-142-atlas`.
5. **Reproducible checks.** Before proposing a change, run `just verify` (or the equivalent commands in `REPLICATION.md`), update `CLAIMS.md`, `ERRATA.md` (if correcting a prior release), `CHANGELOG.md`, `data/MANIFEST.sha256`, and `CHECKSUMS.sha256`.

## Reporting Errors or Falsifications

If you find a mathematical error, stale citation, weakened Lean specification, or counterexample, please open an issue using the **Erratum / Claim Falsification** template in `.github/ISSUE_TEMPLATE/` or contact `0_0@0thernes.art`.
