# Simultaneous rounded cuts for progression-free intervals

**Version 1.0.0 · 17 December 2026 · proof-checked · unrefereed.**

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID](https://orcid.org/0009-0006-8168-9648)

[Paper](RoundedCuts.pdf) · [TeX](RoundedCuts.tex) · [Six certificates](cover43.json) · [Lean without Mathlib](MeshCut.lean) · [Interval application](IntervalCut.lean) · [Replay](replay.txt)

Let $r_k(n)$ be the largest size of a subset of the first $n$ integers containing no nonconstant arithmetic progression of length $k$. Cutting the interval in two and optimizing the pieces separately can overestimate the maximum. For $k\ge3$ and all $x,y\ge0$, including empty pieces, we prove

$$
25\big(r_k(x)+r_k(y)\big)\le43r_k(x+y).
$$

For the same closed [dyadic shells](../dyadic_splits/Energy.lean), put $F_j=r_k(2^j)$, $\Delta=\log(2^H F_a/F_{a+H})$ and

$$
L_j=\max_{2^j\le x+y\le2^{j+1}}\left(\frac{r_k(x)+r_k(y)}{r_k(x+y)}-1\right).
$$

For all $a,H\ge0$, including the empty block,

$$
L_j\le\frac{18}{25},\qquad
\Delta\le\sum_{j=a}^{a+H-1}L_j\le\frac{43}{25}+\frac{168}{25}\Delta.
$$

This study gave **[3/5, 43/25]** at slope 14. The subsequent [forward bound](https://github.com/0thernes/erdos142-universal-cut-split-sa3/blob/5195ef3b32f7a000e8d7f89e19d9b8ff3cdddc3a/interval/Forward.pdf) gave **[3/5, 94417/56100]**. A further [affine estimate](https://github.com/0thernes/erdos142-universal-cut-split-sa3/blob/f267d5778b378dc10f18eca9d1e214e062be088c/interval/Affine.pdf) now gives **[3/5, 81/50]**. Its [replay](https://github.com/0thernes/erdos142-universal-cut-split-sa3/blob/f267d5778b378dc10f18eca9d1e214e062be088c/interval/README.md#rebuild) pins this study at revision 1f2ce09541a1. The [one-shell lower example](../three_part_splits/README.md) is unchanged. [Dossier issue 2](https://github.com/0thernes/erdos-142-frontier-dossier/issues/2) remains open. A bound on a sum permits sparse exceptions. It does not give the [pointwise limit](https://github.com/0thernes/erdos-142-atlas/issues/9) or an asymptotic formula for [Erdős 142](https://www.erdosproblems.com/142).

## Why the constants change

Both lengths use the same rounded grid. Each of six overlapping ranges for the shorter fraction of the total has a positive combination of cut and gluing inequalities. These combinations cancel the intermediate costs. The grid denominators are 24, 120, 120, 198, 396 and 162. The proof works at every length because it rounds the grid separately for each total.

The [earlier universal cut study](https://github.com/0thernes/erdos142-universal-cut-split-sa3) uses a cap of $31/40$ and a nonlinear charge with slope $337/50$. The smaller cap here lowers the linear charge to $6+18/25=168/25$. Changing the feasible range is essential to this comparison. We reuse the interval definitions, gluing lemma, three-part recurrence and logarithm estimates in [the previous study](../three_part_splits). AI assistance included search, verification and writing. Priority and sharpness have not been established.

## Replay

Use Python 3.10 or later. The first command checks the rational coefficients, cancellation and range coverage with standard-library fractions. It needs neither Lean nor an optimization solver. In each row the first field selects an X cut, a Y cut or a gluing pair. The final field is the positive rational multiplier.

~~~sh
python -B verify.py
lean +leanprover/lean4:v4.35.0 -j1 -s65536 -DwarningAsError=true MeshCut.lean
~~~

For the full application, use a clean, built [Mathlib checkout at 56a0058](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) with its dependencies. Run the cache command there and the remaining commands here.

~~~sh
lake exe cache get Mathlib.Combinatorics.Additive.AP.Three.Behrend Mathlib.Analysis.SpecificLimits.Normed
python -B verify.py --mathlib /path/to/mathlib4
tectonic RoundedCuts.tex
~~~

The full verifier checks the [source hashes](source-hashes.json) after normalizing CRLF to LF. It builds 24 modules in a fresh directory, rejects proof escapes and checks the reported dependencies. The arithmetic theorem uses propositional extensionality and quotient soundness. The interval application also uses classical choice. This study is separate from the Dossier's core counts.
