# ADR-0003: Multi-Language Independent Verifiers & Mandatory Negative Tamper Controls

- **Status:** Accepted
- **Date:** 2026-12-02 (`v2.0.0`)

## Context
Single-implementation solvers can share encoding bugs, off-by-one indexing errors, or silent no-op verification paths.

## Decision
Pair every major computational pipeline with (a) at least two independent implementations in distinct languages or traversal orders (e.g., descending RTL C++20/OpenMP vs. ascending LTR Zig `ReleaseSafe` for $N=104$; C++20/BMI2 ASM vs. `#![forbid(unsafe_code)]` Rust vs. Zig `ReleaseSafe` for D-flow `.ap3`/`.ap3w`/`.ap4` certs; CaDiCaL vs. pure-Python LRAT + kernel `LratSoundness.lean`), and (b) live negative tamper controls that must fail with non-zero exit code (`NegativeTamperTest.lean`, `SB38` `6/6` SAT tamper tests, `--expect-fail` Rust D-flow test, peak-decremented `.ap3` controls, and mutation tests).

## Consequences
- Catches silent pass bugs and encoder mismatches immediately in CI.
