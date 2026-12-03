# Repository Architecture

`erdos-142-frontier-dossier` is organized into six strictly separated verification layers so that formal proofs, exact combinatorial certificates, floating-point numerical explorations, and publication manuscripts cannot contaminate one another.

```text
erdos-142-frontier-dossier/
├── lean/                Layer 1: Zero-Mathlib Lean 4.35.0 kernel corpus (24 modules, 132 theorems)
├── sat/                 Layer 2: 6-family Verified-LRAT SAT proofs (110/110) + pure-Python checker + SB38 tamper tests
├── rust/                Layer 3: Zero-unsafe (#![forbid(unsafe_code)]) independent verifiers & binary D-flow replayer
├── lab/                 Layer 4: Zero-float Python differential verifiers, 14/14 SA_R2 exact rational certs, property/mutation tests, figures
├── tsotchke-bridge/     Layer 5: Tri-verified binary certs (.ap3/.ap3w/.ap4), Zig/C++20 verifiers, & clearly tagged float64 bridges (Eshkol, Moonlab, RDSEED)
├── paper/               Layer 6: Multi-format White Paper v2.0.0 (.md, AMS-LaTeX .tex, .html, .pdf) + zero-CDN renderer
├── data/MANIFEST.sha256 Cryptographic manifest of all empirical datasets & binary/JSON/LRAT certificates
└── CHECKSUMS.sha256     Repository-wide SHA-256 integrity manifest
```

## Verification Flow

1. **Kernel Layer (`lean/`):** `Neon4Erdos142.lean` imports all `24` modules with zero external dependencies (`lake build --wfail`). `VerifyAxioms.lean` prints exact axioms for all `132` headline theorems; `leanchecker Neon4Erdos142` independently replays the `.olean` environment; `NegativeTamperTest.lean` confirms the kernel rejects falsified propositions.
2. **Certificate Layer (`sat/`, `rust/`, `lab/`, `tsotchke-bridge/`):** Every finite combinatorial claim is checked by independent exact integer/rational verifiers in distinct languages (Rust vs. Zig vs. C++20 vs. Python) with explicit negative tamper controls.
3. **Publication Layer (`paper/`):** Both `NEON4_ERDOS142_WHITE_PAPER.md` (rendered to HTML/PDF by `paper/render_paper.py` with zero raw LaTeX leaks) and `NEON4_ERDOS142_WHITE_PAPER.tex` (compiled cleanly by Tectonic) draw verbatim from verified receipts and link directly to `CLAIMS.md`.
