# Third-Party Notices & Licensing

Code in this repository is licensed under **Apache-2.0** ([LICENSE](LICENSE)); original manuscript text and documentation are attributed under **CC BY 4.0** unless noted otherwise below.

## Data & Literature Attributions

- **OEIS (On-Line Encyclopedia of Integer Sequences):** Reference values from sequences `A003002`, `A003003`, `A003004`, `A003005`, `A051013`, `A262347`, `A304884`, and `A334187` are redistributed/cited under **CC BY-SA 4.0** per the OEIS End-User License Agreement. Share-alike terms are preserved; OEIS data is never relicensed as Apache-2.0.
- **Raff & Zeilberger (2009):** Bounded-difference prior art (`arXiv:0907.2831v2`, $\beta_3(1\text{--}17)$, $\beta_4(1\text{--}8)$, $\beta_5(1\text{--}5)$, $\beta_6(1\text{--}4)$).
- **Csajbók & Nagy (2024/2025):** Base-4 saturation construction (`arXiv:2401.06283v3`, Construction 4.12 and Theorem 4.13); independently formalized in zero-Mathlib Lean 4.35.0.
- **Companion Collaborative Atlas:** Cross-seat findings from [`0thernes/erdos-142-atlas`](https://github.com/0thernes/erdos-142-atlas) (Apache-2.0) are explicitly separated from sovereign proofs in this repository.

## Toolchains & Dependencies

- **Lean 4 (`v4.35.0`) & `leanchecker`:** Apache-2.0 (Lean FRO). Zero Mathlib dependency.
- **Rust (`rustc` 1.94.1, standard library only):** Dual MIT / Apache-2.0.
- **Zig (`0.17.0`):** MIT.
- **CaDiCaL (`2.1.2`):** MIT (used to generate saved `.lrat` proofs verified by pure-Python `sat/lrat_checker.py`).
- **Python (`3.12`) & `markdown` / `matplotlib`:** PSF / BSD licenses.
- **Tectonic (`XeTeX`/`xdvipdfmx`):** MIT (used to compile `paper/NEON4_ERDOS142_WHITE_PAPER.tex`).
- **Local Tsotchke Corpus (`eshkol`, `moonlab`, `spinnn`):** Cited in `tsotchke-bridge/`; outputs labeled `numerical_approximation` where floating-point arithmetic is used.
