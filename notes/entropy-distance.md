# Item 26 · The cost of reaching disjoint progressions

12 December 2026 · Portal III · [Atlas proof and reproducible checks](https://github.com/0thernes/erdos-142-atlas/tree/main/lab/entropy_distance) · [Manuscript](https://github.com/0thernes/erdos-142-atlas/blob/main/lab/entropy_distance/distance.pdf) · [Campaign review of items 8–28](https://github.com/0thernes/erdos-142-atlas/blob/main/lab/entropy_distance/ROADMAP.md)

For a finite host of $v$ integers, let $I$ count subsets with no nonconstant $k$-term progression. Let $\tau$ be the fewest points meeting all progressions and let $t$ be the fewest points whose removal leaves disjoint progressions. Removing a point discards all progressions through it.

## A finite upper bound

**Proof-checked.** Write $u=2^{-k}$ and $p=1-u$. The independent-set inequality applies to every finite $k$-uniform hypergraph for $k\ge3$.

$$
I\le 2^v p^\tau g_k^t,\qquad
g_3=47789/50000,\qquad
g_k=1-u(1-2u)/(3p^2)\quad(k\ge4).
$$

The proof tracks the first absent point in a short edge or in the common part of two full edges. If every common point is present, each private part needs its own absent point. A queried present point shortens a constraint. Any shortened constraint must be hit before a matching can count as a successful residual state.

## The one-point intersection determines the threshold

**Proof-checked for rational factors.** The [Lean supplement](https://github.com/0thernes/erdos-142-atlas/blob/main/lab/entropy_distance/Threshold.lean) improves the original $239/250$ for triples. Put $q_j=1-2^{-j}$, $x=q_kg$ and $a=q_{k-1}$. The branching proof checks short edges and all possible intersection sizes $1\le s<k$. For $k\ge3$ and $0<g\le1$, `valid_iff_one` proves that all these tests hold exactly when

$$
2x^2\ge x+a^2.
$$

The right side comes from two full edges sharing one point. For $k=3$, $95577/100000$ fails this test and $47789/50000$ passes. `triple_bound` applies the latter to every finite 3-uniform hypergraph. Failure of the test alone gives no counterexample to a counting inequality.

**Proof-checked · 17 December 2026.** [`RealEndpoint.lean`](https://github.com/0thernes/erdos-142-atlas/blob/main/lab/entropy_distance/RealEndpoint.lean) now proves the limit step in the [real endpoint paper](https://github.com/0thernes/erdos-142-atlas/blob/main/lab/entropy_distance/real_endpoint.pdf) ([TeX](https://github.com/0thernes/erdos-142-atlas/blob/main/lab/entropy_distance/real_endpoint.tex), [kernel replay](https://github.com/0thernes/erdos-142-atlas/blob/main/lab/entropy_distance/endpoint-axioms.txt)). For rational trial factors, `endpoint_iff` proves the threshold criterion. The theorem `uniform_endpoint` applies the bound at $(1+\sqrt{1+8a^2})/(4q_k)$ to every finite $k$-uniform hypergraph for $k\ge3$. For triples `triple_endpoint` evaluates this as $(2+\sqrt{22})/7$. This is the smallest factor for this branching test. A different argument could improve it.

## Which factor belongs to which parameter

| Comparison for triples | Exponent | Baseline for $I/2^v$ |
|---|---|---|
| [Earlier upper factor](entropy-e1.md) $46/49$ | Maximum number of overlapping pairs with pairwise disjoint supports | $(7/8)^\tau$ |
| Exact upper factor $(2+\sqrt{22})/7$ | Minimum deletions $t$ | $(7/8)^\tau$ |
| Earlier rational upper factor $47789/50000$ | Minimum deletions $t$ | $(7/8)^\tau$ |
| [Lower factor](https://github.com/0thernes/erdos-142-atlas/tree/main/lab/entropy_stability) $50/49$ | Minimum deletions $t$ | $(7/8)^e$ for $e$ progressions |

**Refuted proposal.** The set $\{0,1,2,3,7,9,11,18\}$ has five triples. The three points $0,1,7$ hit them all, and deleting $0,3$ leaves disjoint triples. Both choices are minimum. Lean checks that $I=152$. Applying $46/49$ twice would give $I\le1058/7$, which fails. This leaves the earlier packing theorem intact.

## Impact on E1

**Derived.** Put $R=r_k(N)$ and let $H_1$ be the largest log count on a subset of $[N]$ of maximum progression degree one. All logarithms here are base two. Put $\delta=-\log_2 g_k$ and $B(v)=v+(v-R)\log_2 p$. The theorem and restriction to a matching give

$$
\log_2 I\le \min\{B(v)-\delta t,H_1+t\}
\le\frac{B(v)+\delta H_1}{1+\delta}.
$$

For triples the weight on $H_1$ increases from about 1.9% in the packing comparison to 6.1%. This helps where $H_1<B(v)$. The asymptotic transfer in the paper is outside Lean. We still lack control of the two excess terms at every length. The optimal deletion coefficient, E1 and Erdős #142 remain open.
