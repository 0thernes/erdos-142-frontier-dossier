# ADR-0001: Zero-Mathlib Lean 4.35.0 Kernel Trust Boundary

- **Status:** Accepted
- **Date:** 2026-11-30 (reaffirmed 2026-12-02 `v2.0.0`)

## Context
Formal proofs of combinatorial bounds around Erdős Problem #142 need fast, clean-clone CI replay and minimal trusted computing base (TCB). Importing Mathlib pulls thousands of modules, introduces heavy cache/version churn, and complicates independent multi-kernel replay (`leanchecker`, `con-leche`, `con-ron`, `nanoda`).

## Decision
Keep `lean/Neon4Erdos142` 100% zero-Mathlib (`Std`-only / pure Lean 4.35.0 core), enforce `lake build --wfail`, forbid `sorry`/`admit`/`native_decide`/custom axioms, audit every headline theorem in `VerifyAxioms.lean`, replay via `leanchecker Neon4Erdos142`, and include `NegativeTamperTest.lean` in CI.

## Consequences
- Clean builds complete in minutes on standard GitHub Actions runners with zero external package downloads.
- `51/132` theorems compile without even `Classical.choice`, and `0/132` rely on `Lean.ofReduceBool` or `Lean.trustCompiler`.
