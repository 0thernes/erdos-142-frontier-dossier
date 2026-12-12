# AGENTS.md — `erdos-142-frontier-dossier`

Start with the [research guide](README.md), [repository version](VERSION), [release history](CHANGELOG.md) and [replication protocol](REPLICATION.md). The v2.1.0 monograph is a historical snapshot. The main branch includes subsequent research.

## Identity & Scope
- **Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`, ORCID `0009-0006-8168-9648`, handle `0thernes`)
- **Problem:** Erdős Problem #142 (\$10,000 open problem: asymptotic formula for $r_k(N)$). Status: **OPEN**.
- **Sovereign Scope:** `132/132` zero-Mathlib Lean 4.35.0 theorems across `24` modules (`51/132` zero `Classical.choice`, `0` forbidden axioms), `110/110` Verified-LRAT SAT proofs + `6/6` tamper rejections, tri-verified binary D-flow certificates through $D=84$ and $k=4, D=27\text{--}34$, `14/14` zero-float `SA_R2` certificates through $N=40$, opposite-traversal Zig/OpenMP top-tail log-concavity through $N=100$ + $N=104$ resurgence, and pre-registered 480-trial `RDSEED`/Moonlab RCT (`NULL_HELD_NO_ENTROPY_ADVANTAGE`).
- The [core audit](notes/CORE_REPLAY_2026_12_12.md) distinguishes the 110 SAT records from 45 stored proof pairs. Its separate full regeneration checked all 110 pairs at the pinned revision.
- Mathlib studies under [lab](lab/) have individual proof boundaries and replay procedures. For example, the [signed Behrend kernels](lab/behrend_signed_radius/README.md) verify the spectral radius, while the [depth study](lab/behrend_depth_limit/README.md) distinguishes scalar implications from analytic hypotheses.
- Use the [collaborative Atlas](https://github.com/0thernes/erdos-142-atlas) for cross-references. Keep outside claims such as [Atlas issue 6](https://github.com/0thernes/erdos-142-atlas/issues/6) labeled reported until independently checked.

## Non-Negotiable Rules
1. Never claim Erdős #142 is solved or peer reviewed; keep all epistemic labels explicit (`proof-checked`, `verified`, `derived`, `paper-only`, `reported`, `numerical_approximation`, `conjecture`, `unverified`).
2. Never add `sorry`, `admit`, `native_decide`, or custom axioms to `lean/Neon4Erdos142/`.
3. Never use `unsafe` in Rust verifiers (`#![forbid(unsafe_code)]`) or float64 in exact certificate checkers.
4. Preserve LF line endings on text files and binary mode on `.ap3`/`.ap3w`/`.ap4` certificates; regenerate `data/MANIFEST.sha256` and `CHECKSUMS.sha256` after edits.
5. Never assert `"0thernes LLC"` in headers, `CITATION.cff`, or papers; use `Independent Researcher, Spokane, WA, USA`.
6. Run `just reproduce` (or `REPLICATION.md` commands) before tagging any release.
