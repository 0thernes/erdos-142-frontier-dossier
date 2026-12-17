# How much mass can the most likely sizes carry?

**Version 1.0.0 · 17 December 2026** · Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID](https://orcid.org/0009-0006-8168-9648)

[Paper](Ranks.pdf) · [TeX](Ranks.tex) · [Lean](Ranks.lean) · [Exact tests](stress.py) · [Expected output](verification.txt)

Pick any collection of sizes, including nonconsecutive ones. How much probability can it capture under the uniform law on progression-free sets? On the good lengths in [the earlier paper](https://github.com/0thernes/erdos-142-frontier-dossier/releases/tag/tower-and-chords-v1.0.0), at most about 68.27% in the limit if the collection has at most the square root of the maximum size, rounded down. The proof uses the distribution of sizes and leaves the asymptotic formula for that maximum open.

## Evidence

- **Proof-checked.** Write the weights in decreasing order as $b_1,b_2,\ldots$. If the second difference of the log weights is at least $-C$ on the required neighborhoods, then $b_{k+2}\ge b_k\exp(-C(k+1)/2)$. The exact neighborhood requirement covers all sites tied at or above the threshold. See `Interior` and `RankConcentration.jump` in [Ranks.lean](Ranks.lean).
- **Proof-checked.** Theorem `RankConcentration.prefixBound` compares the sum of the first $2m$ weights to that of the first $2M$ for $m\le M$. The reference weights for the pairs are $\exp(-Cj^2/2)$, starting at $j=1$. The proof cross-multiplies, so it needs no division by a possibly zero partial sum. The paper uses positive pair counts.
- **Paper-only.** Both parity classes attain the sharp constant. Theorem 3 applies the comparison uniformly on compact positive activity intervals using the two estimates spelled out in the paper. Equality in the limit at just one positive finite scale forces the local Gaussian limit around every mode. Saturation at activity one remains open. No convergence of unbounded moments is inferred.
- **Verified finite checks.** The stress run covers all $5^7$ seven-site arrays over five integer log values and 1,000 seeded upper envelopes. It tests eligible ranks, 128 sharp examples, two omitted-hypothesis controls and 399 exact prefix comparisons. The tests use integer arithmetic.

## Replay

Use Python 3.10 or later, Git, Lean 4.35.0 and an already built [Mathlib checkout at 56a00585](https://github.com/leanprover-community/mathlib4/commit/56a005855ea17e0b0958f73ec801ae140b0a1679) with its dependencies. From this directory run

```sh
python -I -B stress.py
python -I -B replay.py /path/to/mathlib4
tectonic Ranks.tex
```

The replay accepts `--lean /path/to/lean`. It checks the revision and version, uses one Lean thread with warnings promoted to errors, and compares the two axiom reports and test output with [verification.txt](verification.txt). The installed Mathlib artifacts are trusted inputs. A clean build provides a stronger independent check. This study is separate from the Dossier's core Lean declaration count.

The analysis and verification files were developed with Codex assistance. The paper is a research note. Neither peer review nor priority is claimed.
