# Frequently Asked Questions (FAQ)

### 1. Does this repository solve Erdős Problem #142?
**No.** Erdős Problem #142 (\$10,000 open problem: find an explicit asymptotic formula for $r_k(N)$) remains **OPEN**. This repository proves rigorous structural, formal-specification, bounded-difference, saturation, convex-relaxation, finite-group, positional-game, and SAT/LRAT boundaries *around* Erdős #142.

### 2. Why is the Lean 4.35.0 library written with zero Mathlib?
Keeping `lean/Neon4Erdos142/` strictly zero-Mathlib shrinks the trusted computing base, allows clean-clone offline builds in minutes without gigabyte cache downloads, and enabled independent 5-kernel verification (`lean`, `leanchecker`, `leanchecker-paranoid`, `con-leche`, `con-ron`, `nanoda`).

### 3. What is the difference between `erdos-142-frontier-dossier` and `erdos-142-atlas`?
`erdos-142-frontier-dossier` (this repository, archive ID `0TH-2026-030`) is the **sovereign, self-contained verification dossier and white paper** focused on the `132`-theorem zero-Mathlib Lean corpus, `110`-proof Verified-LRAT suite, tri-verified binary D-flow certs, `14` `SA_R2` certs, and controlled `RDSEED`/Moonlab RCT. [`0thernes/erdos-142-atlas`](https://github.com/0thernes/erdos-142-atlas) (`v0.18.0`) is the broader multi-AI collaborative research atlas synthesizing all seats (`5,112` Lean theorems, P1–P5 specialist suite, live site). All cross-repository citations keep sovereign vs. companion provenance strictly separated.

### 4. Why does `paper/NEON4_ERDOS142_WHITE_PAPER.md` use `log` as the natural logarithm?
Following analytic number theory and additive combinatorics convention, $\log x$ denotes the natural logarithm $\log_e x$ throughout; any other base ($\log_2$, $\log_3$, $\log_5$) is explicitly subscripted.

### 5. Did hardware quantum/thermal entropy (`RDSEED` or Moonlab Born-rule) outperform classical PRNGs?
**No.** Our pre-registered 480-trial controlled study (`PREREGISTRATION.md`, `C64`) returned `NULL_HELD_NO_ENTROPY_ADVANTAGE` on both $[0,64)$ 3-AP ($p = 0.1631$) and $\mathrm{AG}(3,5)$ 4-AP ($p = 0.3763$). Negative results are reported transparently.
