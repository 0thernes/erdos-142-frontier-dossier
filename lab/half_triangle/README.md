# A fixed-cardinality moment criterion for doubling of progression-free sets

Alexander Stephen Donahue · [ORCID](https://orcid.org/0009-0006-8168-9648) · Independent Researcher, Spokane, Washington · 17 December 2026

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean](Half.lean) · [Examples](finite.tsv) · [Earlier triangular criterion](https://github.com/0thernes/erdos-142-atlas/tree/a4f29df99679680709e3c37f0574bd0bee39430c/lab/triangle_criterion)

For fixed $k\ge3$, let $r(N)$ be the largest size of a subset of the integers in $[0,N)$ containing no nonconstant $k$-term arithmetic progression. Prescribing the set size gives a test for doubling using a single weighted optimization on each even interval.

## The finite bound

Write $M_N(h)$ for the minimum of $\sum_{x\in A}(2x+1)$ over admissible sets of size exactly $h$. Put $H_N(h)=2Nh-M_N(h)$. For $1\le h\le r(n)$ and $n\le N$, the **proof-checked** comparison is

$$r(n)M_N(h)\le nh^2.$$

For $n<k$ the first $h$ sites attain equality. The proof compares two constructions. Reflect an optimal set inside a shorter interval of length $b$ where $r(b)=h$. Alternatively, use the first $h$ points and the reflected last $h$ points of a largest admissible set in $[0,n)$. Points $h$ positions apart must be at least $b$ sites apart. Combining both estimates eliminates $b$.

## What the test detects

Set $S=r(n)$, $R=r(2n)$, $h=\lceil R/2\rceil$ and $W(n)=\max_j H_n(j)$. Then

$$\frac n2(S-h)\le H_{2n}(h)-3nh\le W(n)-nh.$$

In particular, $2S-R\le 4(H_{2n}(h)-3nh)/n+1$ for $n>0$. At $k=3,n=2$ the score equals the baseline 12 even though the deficit is 1. This explains the rounding term.

| Statement | Evidence |
|---|---|
| Prefix comparison and finite moment bound | **proof-checked** in `Half.lag` and `Half.inverse`, for any upper bound on exact-size scores |
| Half-size bounds and growth | **proof-checked** in `Half.bestUpper`, `Half.finite` and `Half.grows` |
| $r(2n)\sim 2r(n)$ if and only if $H_{2n}(h)\sim 3nh$ | **proof-checked** in `Half.criterion` with reciprocal integer tolerances |
| For any fixed $0<\alpha<1$ and $h_N\sim\alpha r(N)$, doubling is equivalent to $r(N)M_N(h_N)/(Nh_N^2)\to1$ | **paper-only** in the final corollary |
| 4,685 comparisons including 665 equalities for $3\le k\le6$, $1\le n\le N\le20$ | **verified** independently by [finite.py](finite.py) |

The equivalences leave doubling and [Erdős #142](https://www.erdosproblems.com/142) open. The endpoint proportion 1 is outside the corollary. This AI-assisted study is unrefereed and makes no priority claim.

## Replay

Use Python 3.10+ and Lean 4.35.0 with Std. Set `LEAN_EXE` to an absolute path if needed. Run from this directory with LF line endings.

```sh
python -B verify.py
python -B finite.py
tectonic paper.tex
```

The first command checks [hashes](SHA256SUMS), compiles both modules in temporary storage, checks six dependency reports, rejects a false equality and runs the finite check. The second runs just the finite check. The optional third command rebuilds the paper. Use a scratch copy because PDF metadata can vary.

The verifier accepts the pinned `Triangle.lean` beside it, under `../triangle_criterion/` or as its sole argument. The normalized SHA-256 is `d5a0a089a8e9074e62fd4e038f416f8056aef99b9d12b94dab41a9e03d17d9f5`.
