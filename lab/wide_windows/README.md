# Sharp density loss for wider growing intervals

[Paper](Wide.pdf) · [TeX](Wide.tex) · [Main theorem](Wide.lean) · [Grid proof](WindowNet.lean) · [Finite comparison](WindowCost.lean) · [Dependencies](axioms.txt)

Let $r_k(n)$ be the largest size of a subset of an interval of $n$ integers with no nonconstant $k$-term arithmetic progression. Put $\delta_k(n)=r_k(n)/n$ for $n\ge1$. For **every** integer-valued function $C$ eventually at least 2 and satisfying $C(k)\log k/k\to 0$, the result is

$$
\lim_{k\to\infty} k \sup_{N,X\ge1,\ X\le C(k)N}
\left(\frac{\delta_k(N)}{\delta_k(X)}-1\right)=1.
$$

Both lengths are positive integers. Either may depend on $k$. For example, the result covers $\lfloor k^{2/3}\rfloor$, outside the [earlier two-prime range](../growing_windows/README.md). The limit does not address the case of fixed $k$ and growing $N$, or the all-length triples inequality in [Atlas issue 7](https://github.com/0thernes/erdos-142-atlas/issues/7).

## What the proof uses

* [WindowNet](WindowNet.lean) proves a finite reciprocal grid for any $n\ge2$ distinct integers in $[K/2,K]$. After scaling by $K^2$, the starting cost is at most $K(16\log_2 K+40K/n)$ and the overshoot is at most $8K/n$. At every bisection keep the fuller half. The decrease in diameter per point pays for uneven gaps.
* [WindowCost](WindowCost.lean) combines both inequalities from [Mesh.budget](../scale_growth/Mesh.lean) before comparing lengths. This handles short intervals and truncated blocks using the same maximum $r$ that defines [the real supremum](../scale_limits/Limits.lean).
* [Wide](Wide.lean) applies the Chebyshev asymptotic at two fixed relative endpoints for each tolerance. The proof uses the witness $N=k-1, X=k$ for sharpness. The [UV5 paper](https://github.com/0thernes/erdos-142-atlas/tree/90a4e8de791a17561820e4a7f4c626e304d1cede/lab/uniform_variation) already motivates the wider range. This proof derives its own grid with explicit constants.

## Reproduction

Prepare the three pinned checkouts and the Mathlib cache as in [BUILD.md](../scale_limits/BUILD.md). From this directory run

~~~sh
deps=../../../scale-deps
python -B test_wide.py
python -B replay_wide.py --mathlib "$deps/mathlib" --pnt "$deps/PNT" --arch "$deps/arch"
tectonic Wide.tex
~~~

Use Lean 4.35.0 and Python 3.12. The replay builds 29 modules in a fresh directory, including the two-prime study, and checks eleven named declarations. The four new reports are in [axioms.txt](axioms.txt). The allowed standard dependencies are propositional extensionality, classical choice and quotient soundness. See [the upstream notes](../scale_limits/BUILD.md) concerning unused statements in Wiener. The [rational tests](test_wide.py) exercise 2,953 sets and 20,671 targets separately from the proof.

AI assistance was used for derivation, formalization, verification and writing. No priority or peer-review claim is made.

## Check the statement and the files

[Statement.lean](Statement.lean) spells out the eventual lower bound, the logarithmic growth condition, both positive integer lengths, their relative size, the density ratio and the limit. The replay compiles this example against the named theorem, then compares the freshly printed dependencies with [axioms.txt](axioms.txt). This checks the theorem against the displayed formulation relative to the interval maximum `r`. A change to the definition of `r` itself still requires mathematical review.

From the repository root, run `python -B scripts/study_integrity.py --study wide_windows` to check the tracked files, including the manuscript and PDF. A file digest only identifies bytes. Run the full Lean replay above to verify the proof.
