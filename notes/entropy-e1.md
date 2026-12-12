# Item 26 · When progressions overlap

**11 December 2026.** This addendum to Portal III records a finite inequality and a test for sharpness at all lengths. E1 and Erdős #142 remain open. Independent review and priority checks are outstanding.

[Atlas manuscript and Lean checks](https://github.com/0thernes/erdos-142-atlas/tree/main/lab/entropy_e1) · [Portal III](../NEON4_MASTER_DOSSIER.md#3-portal-iii--spin-glass-physics-lee-yang-zeros-shattering--spectral-inversion)

## A sharp example for triples

Use the five points $U=\{0,1,2,3,6\}$. Their only three-term progressions are $\{0,1,2\}$, $\{1,2,3\}$ and $\{0,3,6\}$. Removing 0 and 3 hits all three, and no single point suffices. Of the 32 subsets, inclusion-exclusion leaves $32-12+4-1=23$ progression-free choices.

The bound from [Yang, Lemma 5.1](https://tianchi-yang.github.io/papers/counting-sets-without-arithmetic-progressions.pdf#page=10) gives $32(7/8)^2=24.5$. The Atlas argument gives an extra factor $46/49$, attaining 23. The restriction to a host matters. The full interval of length seven has other points and progressions.

## What generalizes

For a host of $v$ points, let $t$ be the fewest points whose removal hits every $k$-term progression. Pack $m$ pairs of distinct intersecting progressions so that no vertex occurs in two different pairs. Other progressions are allowed. For $p=1-2^{-k}$ the number $I$ of progression-free subsets satisfies

$$
I\le 2^v p^t\left(1-\frac{2^{-k}(1-2^{1-k})}{2p^2}\right)^m.
$$

The uniform counting inequality with a supplied packing is checked in Lean in the Atlas package. The all-$k$ equality construction and the extension to biased inclusion probabilities are proved in the manuscript. With a maximum packing, removing its supports leaves only disjoint progressions and isolated vertices. Thus if the cover estimate is within $o(r_k(N))$ bits, removing $o(r_k(N))$ points suffices.

## Which problem remains

For a host consisting of $a$ disjoint progressions and $b$ isolates, the count is exactly $2^b(2^k-1)^a$. An infinite sequence on which its base-two logarithm exceeds $(1+\varepsilon)r_k(N)$ for some fixed $\varepsilon>0$ would disprove E1. Near equality in Yang's prime-average upper bound with a positive normalized excess forces such a sequence by the Atlas interpolation theorem. A positive excess smaller than that upper bound could have a different structure.

At $N=16$ the exhaustive check gives a useful comparison.

| $k$ | $r_k(16)$ | Best count on a host of maximum degree one or less | Count on the whole interval |
| --- | ---: | ---: | ---: |
| 3 | 8 | 256 | 4,151 |
| 4 | 10 | 1,920 | 22,601 |
| 5 | 13 | 8,192 | 45,132 |
| 6 | 13 | 16,128 | 56,163 |

Run the [exact checker](https://github.com/0thernes/erdos-142-atlas/blob/main/lab/entropy_e1/verify.py) with Python 3.10 or newer. These finite counts do not determine the limit. The archived $N=60$ ratio of approximately 1.77421706 has the same limitation.

## Source clarification

[Pollard and OpenAI Codex](https://projectdiderot.com/papers/4d2b4f71-0035-4612-a67e-d0ed7ff74d7d) prove a logarithmic mean estimate. [Yang, Theorem 5.2](https://arxiv.org/pdf/2611.39808#page=21) states sharpness on a logarithmic-density-one set independent of fixed $k$. The proof appears in [Yang's separate manuscript](https://tianchi-yang.github.io/papers/counting-sets-without-arithmetic-progressions.pdf), Theorem 1.1 and Corollary 1.2. This resolves the apparent discrepancy between the description in the E1 entry and the S58 source entry.

The Atlas collaboration directed by Alexander Stephen Donahue developed the overlap argument with OpenAI Codex and collaborating agents. The underlying cover estimate, prime averaging and bounded-degree reduction are Yang's.
