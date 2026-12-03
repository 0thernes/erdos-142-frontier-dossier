# Configuration & Environment Variables

This repository requires **no API keys, credentials, or network access** to verify any mathematical result.

| Variable | Default | Purpose |
|---|---|---|
| `ELAN_HOME` | `$HOME/.elan` | Location of pinned Lean 4.35.0 toolchain (`lean/lean-toolchain`) |
| `OMP_NUM_THREADS` | hardware default | Thread limit for optional C++20/OpenMP local recomputation tools |
| `PYTHONHASHSEED` | `0` | Deterministic hash ordering for Python test suites |
| `TECTONIC_BIN` | `tectonic` on `PATH` | Optional XeTeX/Tectonic executable for compiling `paper/NEON4_ERDOS142_WHITE_PAPER.tex` |

See `.env.example` for a template. On Windows paths containing literal square brackets (such as ReFS dev drives), pass `-LiteralPath` in PowerShell cmdlets.
