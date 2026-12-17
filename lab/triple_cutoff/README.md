# Separate pair extensions for the consecutive triple cutoff

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington, USA · [ORCID](https://orcid.org/0009-0006-8168-9648) · 17 December 2026

[Paper](TripleCutoff.pdf) · [LaTeX](TripleCutoff.tex) · [Exact criterion](Matching.lean) · [Unconditional theorem](TripleCutoff.lean) · [Finite tests](checks.txt) · [Replay](replay.txt) · [Open question](https://github.com/0thernes/erdos-142-atlas/issues/10)

## Three separate pairs determine the cutoff

For a consecutive triple $E$ in $[0,n)$ let the slack be $2-\sum_{i\in E}x_i$. On all progression-free sets, how large can the degree $t$ of a test $f$ be while representing the slack times $f^2$ as a sum of squares still needs a row of degree $t+2$? Let $T$ be the largest such degree over all consecutive triples. Let $b=r_3(n)$.

**Proof-checked.** For a pair $P$ write $R(P)$ for the maximum size of a progression-free subset containing it. For $n\ge3$,

$$
 T+2=\max_E\min_{P\in\binom E2} R(P).
$$

A different extension can serve each pair. [FaceTransfer](FaceTransfer.lean) proves sufficiency for every $k\ge3$ using all faces of size $k-1$. [PairUpper](PairUpper.lean) proves necessity for triples. A short pair extension bound allows a two-row certificate via interpolation. [Matching](Matching.lean) combines the directions into the decision criterion for every level.

## A smaller error bound

For every maximizing set, [Spacing](Spacing.lean) bounds the occupancy of each window of length $\lfloor n/3\rfloor$ by $b/2$. Pairing ranks also controls the number of valid endpoint completions. [Bill](Bill.lean) combines these constraints with parity compression. [PairMarks](PairMarks.lean) inserts a pair at a controlled cost. A four-site window admits perfect matchings of both required distances, so each pair of the target triple can use the cheaper pair of the correct distance after translation.

**Proof-checked.** For $n\ge12$, $8(b-T)n\le17b^2+176n$. [RothBridge](RothBridge.lean) supplies the density theorem from Mathlib. [MatchLimit](MatchLimit.lean) and [TripleCutoff](TripleCutoff.lean) prove

$$
\limsup_{n\to\infty}\left(\frac nT-\frac nb\right)\le\frac{17}8<\frac{341}{100}.
$$

The final theorem has no density hypothesis. This proves the numerical conclusion proposed in [the earlier comparison](../edge_pairs/) by a different argument. Convergence to zero remains open. Equivalently, one needs a common location with all three pair capacities within $o(b^2/n)$ of $b$. No asymptotic formula for $r_k(n)$ or claim of priority follows. This AI-assisted study has no reported external peer review.

## Exact finite comparison

[Search](compare.py) and [independent small-case check](verify.py) cover 36 lengths from 3 through 38, with a direct enumeration of every subset at every block through length 16. The exact criterion strictly improves on the largest isolated context for 15 lengths. At $n=15$ the block $\{0,1,2\}$ has the following extensions, each of size eight.

| Required pair | Progression-free extension |
|---|---|
| 0, 1 | 0, 1, 3, 4, 9, 10, 12, 13 |
| 0, 2 | 0, 2, 3, 5, 9, 11, 12, 14 |
| 1, 2 | 1, 2, 4, 5, 10, 11, 13, 14 |

Consequently $T=6$ there, compared with four for the best isolated context. In the computed range $b-T$ is two or three. The finite search cannot establish a universal bound.

## Reproduction

Use Lean 4.35.0 with built Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679` and Python 3.10 or newer. Keep the sibling [edge_transfer](../edge_transfer/) directory. From the Mathlib root run

~~~sh
lake env python -B /path/to/lab/triple_cutoff/replay.py
~~~

The script checks hashes, compiles 13 earlier and nine new modules with warnings treated as errors, checks named dependencies, and compares finite output. From this study directory, run `python -B verify.py` for the finite comparison alone, or `tectonic TripleCutoff.tex` to rebuild the paper. PDF metadata may differ.
