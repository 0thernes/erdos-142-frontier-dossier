# Exceptional scales for the consecutive triple cutoff

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington, USA · [ORCID](https://orcid.org/0009-0006-8168-9648) · Study 1.0.0 · December 2026

[Two-page paper](Bands.pdf) · [LaTeX](Bands.tex) · [Main Lean theorem](Bands.lean) · [Replay](replay.py) · [Open question](https://github.com/0thernes/erdos-142-atlas/issues/10)

Let $b(n)=r_3(n)$ and let $T(n)$ be the [consecutive triple cutoff](../triple_cutoff/). For large $n$ define $D(n)=n/T(n)-n/b(n)$. [Endpoint averaging](../triple_endpoint/) gives arbitrarily large lengths with error below any fixed $z>1$. Here we show how frequently that bound holds.

## What Lean checks

Fix $z>1$. There is a base $K\ge4$ and a starting index $j_0$ depending only on $z$. For $0\le j<J$ put $j$ in $S_J$ when $b(K^{j+2})<(K^2-1)b(K^j)$. Then

$$
|S_J|\log\frac{K^2}{K^2-1}\le 8\sqrt{(J+1)\log K}.
$$

For every $j_0\le j<J$ outside $S_J$, **every integer** $n$ in $[K^{j+1},K^{j+2}]$ satisfies $D(n)<z$. The base and starting index are fixed before choosing $J$.

* [BandFinite](BandFinite.lean) proves the endpoint inequality without requiring divisibility. It bounds the tail after an arbitrary intermediate length.
* [BandReal](BandReal.lean) converts those two estimates into a pointwise bound.
* [BandCount](BandCount.lean) sums two-step changes in log density and applies Mathlib's Behrend lower bound.
* [Bands](Bands.lean) chooses the base and proves the uniform conclusion using the cutoff ratio and eventual positivity.

## What follows on paper

Each geometric interval has harmonic weight at most $1+\log K$. Therefore the sum of $1/n$ over exceptional lengths $n\le X$ with $D(n)\ge z$ is $O_z(\sqrt{\log X})$. The exceptional lengths have logarithmic density zero. This last summation is a written corollary. Exceptional intervals can still be long. The global upper limit bound remains $17/8$. The [two-gap existence condition](../triple_nearby/), convergence to zero and the fixed-length asymptotic for Erdős 142 remain open.

## Rebuild

Use Lean 4.35.0, Python 3.10 or later and a built Mathlib checkout at revision 56a005855ea17e0b0958f73ec801ae140b0a1679. Keep the sibling studies together. From the Mathlib root run

~~~sh
lake env python -B /path/to/lab/triple_bands/replay.py
~~~

The runner checks [23 earlier modules](inputs.sha256) and the [local inventory](SHA256SUMS), compiles 27 modules treating warnings as errors and checks [eight dependency reports](replay.txt). The four new modules were compiled locally against previously built dependencies. Rebuild the PDF in this directory with `tectonic Bands.tex`. PDF metadata can change. AI assisted this work. Priority and independent peer review are unestablished.
