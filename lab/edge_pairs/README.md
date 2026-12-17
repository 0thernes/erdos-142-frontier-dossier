# Counting pair completions for the consecutive progression cutoff

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · 17 December 2026

[Paper](PairCharges.pdf) · [LaTeX](PairCharges.tex) · [Original study](../edge_transfer/README.md) · [Open question](https://github.com/0thernes/erdos-142-atlas/issues/10)

## What changed

Let $b=r_k(n)$ and let $T=T_k(n)$ be the largest test degree at which some consecutive progression requires the full sum-of-squares row degree $T+\lceil k/2\rceil$. Row degree means the degree before squaring. The [formal definition](../edge_transfer/Frontier.lean) takes a maximum over failures one degree below that threshold.

**Proof-checked finite bound.** For $n\ge k\ge3$, [PairCharge.lean](PairCharge.lean) proves

$$
T+\lceil k/2\rceil\le b\le T+\left\lfloor
\frac{3k\binom b2+(3k-1)b}{n-k+1}
\right\rfloor.
$$

An unordered pair of old sites has three possible completions to a triple. Remove its smaller site if the new block contains a completion. Average the neighbourhood deletions over starting positions as well. The survivors together with the new block contain only the one desired progression. For instance, the pair 6 and 12 needs a deletion when inserting the block 0, 1, 2. A neighbourhood deletion alone would leave the triple 0, 6, 12.

**Proof-checked implication.** For fixed $k\ge3$ and $r_k(n)/n\to0$, [PairLimit.lean](PairLimit.lean) gives

$$
\limsup_{n\to\infty}\left(\frac n{T_k(n)}-\frac n{r_k(n)}\right)
\le \frac{3k}{2}.
$$

The density assumption is explicit. Szemerédi's theorem supplies it. For triples the prior upper bound was 6 and the new one is 4.5.

**Paper-only refinement.** Count only genuine integral completions in the interval. Widely separated pairs lose at least one extrapolation. For triples, also consider only blocks beginning in a minority parity class. The better of the two averages at each length gives the upper bound $341/100$. The supplementary spacing and parity argument in Theorem 3 is outside the Lean result.

**Computer-assisted checks.** [verify.py](verify.py) exhausts 25,842 free sets, tests all 249,334 block positions in its ranges and checks the refined completion counts for 246 maximizers. The [output](checks.txt) lists the ranges for each length. These checks do not determine the cutoff or test convergence.

Whether the error tends to zero remains open. No asymptotic formula for $r_k(n)$, optimality of the constants, novelty or peer review is claimed. The note was prepared with AI assistance.

## Replay

Use Python 3.10 or later and Lean 4.35.0 in a built Mathlib checkout at revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. Keep this directory alongside `edge_transfer`. Run the first command at the Mathlib root, then the remaining commands inside this directory.

~~~sh
lake env python -B /path/to/lab/edge_pairs/replay.py
python -B verify.py
tectonic PairCharges.tex
~~~

The [runner](replay.py) checks the checksums, compiles twelve earlier modules and two new ones, and inspects the dependencies of `pair_sandwich`, `estimate` and `pair_limsup`. The [record](replay.txt) gives the source hashes and axiom reports. These Mathlib files are separate from the core Lean library. A rebuilt PDF may differ in metadata.
