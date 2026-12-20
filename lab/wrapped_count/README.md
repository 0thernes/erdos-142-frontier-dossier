# Wrapped progressions near the interval length

**SP-43, item 26. Research draft, version 1.0.0.** For fixed progression length $k\ge3$ and degree bound $D\ge1$, choose a host with maximal log count $H_D(n)$ in the interval $[0,n)$. A wrapped edge modulo $M$ is a $k$-term modular progression of distinct residues whose underlying set is not an ordinary progression.

Take $M=n$ when $k$ does not divide $n$, and $M=n+1$ otherwise. Write $e$ for the number of ordinary edges, $\tau_M$ for the minimum number of points meeting all wrapped edges, and $b=-\log_2(1-2^{-kD})$. The paper derives the following finite obstruction, including at lengths with irregular extremal density.

$$\tau_M+1\ge b e/3.$$

In particular, if $H_D(n)\ge(1+\epsilon)r_k(n)$ then at least $(b\epsilon r_k(n)/3-1)/k$ pairwise disjoint wrapped edges must exist at this prescribed modulus. This is a necessary condition. The existence of entropy maximizers with sublinear wrapped transversal remains unproved. The sharp deterministic count and Erdős problem 142 remain open.

## Distinct wrapped sets across moduli

Let $R=r_k(n)$, $c=1+(k-1)D$, $0<\epsilon\le1$ and $\delta=b\epsilon/(24c)$. For a maximizing host with $H_D(n)\ge(1+\epsilon)R$, arbitrarily delete up to $b\epsilon R/24$ points. Among the remaining $k$-element subsets at least

$$
\frac{\lfloor\delta n\rfloor b\epsilon R}{36k\binom{k}{3}}
$$

are wrapped for one or more moduli from $n$ to $(1+\delta)n$. Each such set occurs at most $3\binom{k}{3}$ times because the modulus equals the absolute value of a nonzero second difference in a modular ordering. The manuscript gives the argument in Section 5. This necessary condition still allows a positive relative excess.

## What the evidence covers

- Cyclic.lean proves an exact finite-field double count for a family of integer progressions subject to a finite extremal bound. It abstracts away the choice of field and the extremal function.
- Wrapped.lean treats the entropy comparison by exact products of integer counts. It uses the explicit neighborhood certificates of Crossing.lean and assumes the combinatorial image bound, optimality and mean edge loss. It also verifies the uniqueness of a large divisor of a nonzero second difference, the full-coset criterion and the disjointness estimate. The affine classification, mean loss and application to actual hosts are written arguments in Wrapped.tex.
- verify.py exhaustively checks the projection on small prime moduli and exhibits a failure when modular edges are omitted. wrap.py tests the composite-modulus calculation and all maximizing hosts for the indicated finite ranges, including the failure of dropping the divisibility exception. multiplicity.py tests the occurrence bound and exceptional families at several moduli per interval.
- The packaged Crossing.lean is unchanged from the Atlas at db1d1de4, file lab/entropy_e1/Crossing.lean. Its original Apache-2.0 header and the license are retained. The other work in this study is an AI-assisted research draft directed by Alexander Stephen Donahue. No peer review or priority is claimed.

## Reproduce

Use Python 3.12 and a built Mathlib checkout at 56a005855ea17e0b0958f73ec801ae140b0a1679 with its matching Lean 4.35.0 toolchain. The scripts accept --lean-bin to specify a different toolchain directory. Commands run inside the unpacked study directory.

~~~sh
python -B verify.py
python -B wrap.py
python -B multiplicity.py
python -B run.py --mathlib /path/to/mathlib --check
python -B run.py --mathlib /path/to/mathlib --file Wrapped.lean --check
tectonic -X compile Wrapped.tex
~~~

Compare the outputs with the included trial records and replay logs. The finite proofs and tests have distinct scopes.
