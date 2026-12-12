# Repository Architecture

`erdos-142-frontier-dossier` is organized into six strictly separated verification layers so that formal proofs, exact combinatorial certificates, floating-point numerical explorations, and publication manuscripts cannot contaminate one another.

```text
erdos-142-frontier-dossier/
├── lean/                Layer 1: Zero-Mathlib Lean 4.35.0 kernel corpus (24 modules, 132 theorems)
├── sat/                 Layer 2: 110 SAT records, 45 saved LRAT pairs and six tamper tests
├── rust/                Layer 3: Zero-unsafe (#![forbid(unsafe_code)]) independent verifiers & binary D-flow replayer
├── lab/                 Layer 4: Zero-float Python differential verifiers, 14/14 SA_R2 exact rational certs, property/mutation tests, figures
├── tsotchke-bridge/     Layer 5: Tri-verified binary certs (.ap3/.ap3w/.ap4), Zig/C++20 verifiers, & clearly tagged float64 bridges (Eshkol, Moonlab, RDSEED)
├── paper/               Layer 6: Multi-format White Paper v2.1.0 (.md, AMS-LaTeX .tex, .html, .pdf) + zero-CDN renderer
├── data/MANIFEST.sha256 Cryptographic manifest of all empirical datasets & binary/JSON/LRAT certificates
└── CHECKSUMS.sha256     Repository-wide SHA-256 integrity manifest
```

## Verification Flow

1. **Kernel Layer (`lean/`):** `Neon4Erdos142.lean` imports all `24` modules with zero external dependencies (`lake build --wfail`). `VerifyAxioms.lean` prints exact axioms for all `132` headline theorems; `leanchecker Neon4Erdos142` independently replays the `.olean` environment; `NegativeTamperTest.lean` confirms the kernel rejects falsified propositions.
2. **Certificates.** Default tests check all 110 SAT records and replay the 45 saved LRAT pairs. The [full regeneration](../notes/CORE_REPLAY_2026_12_12.md) separately covers all 110. Rust and Python verify the D-flow and rational certificates described in the [replication protocol](../REPLICATION.md).
3. **Publication Layer (`paper/`):** Both `NEON4_ERDOS142_WHITE_PAPER.md` (rendered to HTML/PDF by `paper/render_paper.py` with zero raw LaTeX leaks) and `NEON4_ERDOS142_WHITE_PAPER.tex` (compiled cleanly by Tectonic) draw verbatim from verified receipts and link directly to `CLAIMS.md`.
4. **Mathlib studies.** The [power residual](../lab/power_residual/README.md) and [two-power comparisons](../lab/order_criterion/README.md) run independently of the 132 core declarations. The latter study reuses six modules from the former. Its 34 reports count those dependencies once.
