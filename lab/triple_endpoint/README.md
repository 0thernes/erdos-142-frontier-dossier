# Endpoint averaging for the consecutive triple cutoff

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington, USA · [ORCID](https://orcid.org/0009-0006-8168-9648) · 17 December 2026

[Two-page paper](Endpoint.pdf) · [LaTeX](Endpoint.tex) · [Lean theorem](Endpoint.lean) · [Rebuild](replay.py) · [New module checks](replay.txt) · [Earlier theorem](../triple_cutoff/) · [Atlas question](https://github.com/0thernes/erdos-142-atlas/issues/10)

**Proof-checked.** Put $b(n)=r_3(n)$ and let $T(n)$ be the full-cost degree cutoff for consecutive triples. Write $D(n)=n/T(n)-n/b(n)$ for sufficiently large $n$.

$$
\liminf_{n\to\infty}D(n)\le 1,\qquad
\limsup_{n\to\infty}D(n)\le 17/8.
$$

The first inequality is the result here. It means that for each positive tolerance there are arbitrarily large lengths with error at most one plus that tolerance. The [second bound](../triple_cutoff/TripleCutoff.lean) applies to the upper limit. Neither implies convergence to zero.

## How the endpoint helps

For integers $K\ge4$, $m\ge2$, and $n=Km$, [EndFinite](EndFinite.lean) gives

$$
 (b(n)-T(n))m \le b(n)b(m)+16 b(m)^2+20n.
$$

Only use new sites below $2m$. For a fixed old endpoint $y$ the possible centers $x$ of a completion $2x-y$ lie in $m$ consecutive sites. Pairs completing to a midpoint both lie below $4m$. This limits the two types of costs separately. Each inserted pair can use its own extension by the [exact criterion](../triple_cutoff/Matching.lean).

[GoodPowers](GoodPowers.lean) uses Mathlib's Behrend lower bound to rule out a permanent multiplicative loss of density at a given dilation. [EndLimit](EndLimit.lean) first takes the lower limit at fixed dilation and tolerance. It then lets the dilation grow and the tolerance decrease. [Endpoint](Endpoint.lean) joins the statements without additional hypotheses. The fixed-length asymptotic in Erdős 142 remains open. AI assisted with this study. Priority and independent peer review are unestablished.

## Reproduce

With the sibling studies present, use Lean 4.35.0, Python 3.10 or newer and built Mathlib revision 56a005855ea17e0b0958f73ec801ae140b0a1679. From the Mathlib root run

~~~sh
lake env python -B /path/to/lab/triple_endpoint/replay.py
~~~

The runner checks the [22 prerequisite hashes](inputs.sha256), verifies the local manifest and compiles the 22 prior and four additional modules in order, treating warnings as errors. The [record](replay.txt) contains the four new source hashes and six dependency reports from the local build. Rebuild the paper from this directory with `tectonic Endpoint.tex`. PDF metadata may differ.
