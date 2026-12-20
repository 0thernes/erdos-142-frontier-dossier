# Sharp variation with a real window multiplier

[Paper](Wide.pdf) · [Source](Wide.tex) · [Main proof](Wide.lean) · [Axiom reports](axioms.txt) · [Integer companion](../wide_windows/README.md)

Let $r_k(n)$ be the maximum size of a subset of $[0,n)$ without a nonconstant $k$-term progression, and set $\delta_k(n)=r_k(n)/n$. Let $C$ be **real-valued**, eventually at least 2, with $C(k)\log k=o(k)$. Then

$$
k\sup_{N,X\in\mathbb N_{\ge 1},\ X\le C(k)N}
\left(\frac{\delta_k(N)}{\delta_k(X)}-1\right)\longrightarrow 1.
$$

For example $C(k)=k^{3/4}$ works. Neither monotonicity nor rounding of the input is needed. This formalization treats the real supremum directly. The [integer proof](../wide_windows/Wide.lean) establishes the same order of growth, and taking a ceiling would already suffice for an upper bound. The contribution here is a second verified construction with explicit costs, together with the real and integer statements in one proof. No asymptotic for fixed $k$ follows.

## Proof map

1. [Coins](Coins.lean) adds the two cost inequalities for every attainable sum of reciprocal primes. The incomplete last block is covered by the same interval maximum used in the supremum.
2. [Chain](Chain.lean) halves the active diameter and retains a fuller half. Its reserve is $40\log H + 16H/s$ for $s$ primes with diameter at most $H/2$.
3. [Comparison](Comparison.lean) derives the finite estimate for a grid with a specified threshold and spacing.
4. [Wide](Wide.lean) uses the formal Chebyshev asymptotic at fixed relative endpoints. For each positive integer $t$ it eventually obtains $kW_k(C(k))\le 1+1/t$. The matching lower witness is $N=k-1$, $X=k$.

## Reproduction

Use Lean 4.35.0, Python 3.12 and the three checkouts and Mathlib cache in [BUILD.md](../scale_limits/BUILD.md). Run from this directory with the dependency directory adjusted to match your checkout.

~~~sh
deps=../../../scale-deps
python -B test_grid.py | diff -u finite.json -
python -B replay_wide.py --mathlib "$deps/mathlib" --pnt "$deps/PNT" --arch "$deps/arch"
tectonic Wide.tex
~~~

The replay uses a fresh directory for this independent module graph. Both studies have a top-level file called Wide.lean. Keep their build directories separate. The script checks five inherited and seven additional declaration reports, allowing only propositional extensionality, classical choice and quotient soundness. The upstream Wiener file has unrelated unfinished declarations as detailed in the build notes. The dependency check is specific to the named theorems. The separate exact tests cover 51 grids, 254 refinement exchanges and 357 targets.

AI assistance was used for derivation, verification, formalization and writing. No priority or peer review is claimed.

## Check the statement and the files

[Statement.lean](Statement.lean) spells out the eventual lower bound, the logarithmic growth condition, both positive integer lengths, their relative size, the density ratio and the limit. The replay compiles this example against the named theorem, then compares the freshly printed dependencies with [axioms.txt](axioms.txt). This checks the theorem against the displayed formulation relative to the interval maximum `r`. A change to the definition of `r` itself still requires mathematical review.

From the repository root, run `python -B scripts/study_integrity.py --study real_windows` to check the tracked files, including the manuscript and PDF. A file digest only identifies bytes. Run the full Lean replay above to verify the proof.
