# Falsifiability & Independent Refutation Protocol (`erdos-142-frontier-dossier`)

**Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`, ORCID `0009-0006-8168-9648`)
**Scope Boundary:** The grand Erdős #142 asymptotic conjecture remains **OPEN**. Zero value-placeholder definitions are used anywhere in this repository (explicitly avoiding the soft-max tautology class of failure). Every claim below is individually falsifiable by concrete computational or proof-theoretic refutation.

## 1. Machine-Checked Lean 4.35.0 Falsification Criteria
Every proof module in `lean/` builds under `autoImplicit = false`, zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms (`#print axioms` strictly within `[propext, Classical.choice, Quot.sound]`).

- **How to falsify a formal theorem:**
  1. Exhibit any `#print axioms` output outside `[propext, Classical.choice, Quot.sound]` via `cd lean && lake env lean VerifyAxioms.lean`.
  2. Exhibit any divergence between `PalomarChallenge.lean` and `PalomarSolution.lean` via `lake comparator --config comparator.json --paranoid`.
  3. Exhibit any finite counterexample violating a concrete bound (e.g., a 3-AP-free subset of Heisenberg $H_5$ of size $> 42$, a 3-AP-free subset violating the $\mathbb{Z}_4^n$ dichotomy, or an invalid LRAT step accepted by the Lean LRAT checker).
  4. Exhibit a failed negative tamper test (injecting `sorry`, flipping a bound from `42` to `43`, or corrupting an LRAT clause must cause `lake build` and independent verifiers to fail with non-zero exit code).

## 2. Independent Polyglot Cross-Checks
- Run the independent Rust & Python test suites (`pytest`, `cargo test --release`) and verify SHA-256 digests against the committed manifest.
- Any discrepancy between Lean 4.35.0, Rust, and Python oracles on exact combinatorial values or LRAT proofs falsifies the corresponding claim.
