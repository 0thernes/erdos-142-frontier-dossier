# ADR-0002: Strict Separation of Exact Integer/Rational Certificates from `float64` Explorations

- **Status:** Accepted
- **Date:** 2026-12-01 (reaffirmed 2026-12-02 `v2.0.0`)

## Context
Floating-point LP/SDP solvers and numerical simulations can hide rounding violations near tight combinatorial thresholds (e.g., $\mathrm{SA}_{R2}(N)/N < 1/2$ or top-tail log-concavity ratios near $1$).

## Decision
Every mathematical inequality claim (`SA_R2` duals, bounded-difference automaton potentials, saturation bounds, SAT UNSAT proofs, top-tail counts) must be certified strictly in exact arbitrary-precision integer or rational arithmetic (`fractions.Fraction`, `u128`/`i64` integer potential checking, LRAT RUP/RAT). All floating-point computations (Lee–Yang zeros, Moonlab ED/QGTL, Eshkol AD, SpinNN RBM, RCT statistics) are explicitly tagged `numerical_approximation`.

## Consequences
- Zero floating-point tolerances exist anywhere in the proof or certificate verification chain.
- Outward rounding is applied whenever exact fractions are summarized in decimal prose (`E29`/`LA-N4`).
