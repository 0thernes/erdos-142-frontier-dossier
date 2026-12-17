# Two nearby gaps and the triple cutoff

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington, USA · [ORCID](https://orcid.org/0009-0006-8168-9648) · Study 1.0.0 · 17 December 2026

[Two-page paper](Nearby.pdf) · [LaTeX](Nearby.tex) · [Finite proof](Nearby.lean) · [Equivalence](NearbyLimit.lean) · [Checks](checks.txt) · [Open question](https://github.com/0thernes/erdos-142-atlas/issues/10)

Write $b=r_3(n)$ for the largest size of a subset of $[0,n)$ with no positive-step three-term arithmetic progression. Let $T$ be the [full-cost cutoff for consecutive triples](../triple_cutoff/) and $L=b^2/n$. For sufficiently large $n$, put $D=n/T-n/b$.

## What the equivalence says

**Proof-checked.** The discrepancy $D$ tends to zero if and only if for all sufficiently large $n$ there are two progression-free subsets of $[0,n)$, each of size at least $b-o(L)$, such that

* the first contains a pair $a,a+1$,
* the second contains a pair $u,u+2$, and
* $|a-u|=O(L)$ with a constant independent of $n$.

The two sets may coincide. The statement is existential at each length. The [earlier characterization](../triple_cutoff/Matching.lean) asks for all three pairs of one specified consecutive triple to admit separate large extensions. Here the two starts may differ and the second unit pair is unnecessary.

**Open.** The theorem does not supply these witnesses at every large length. The [upper limit bound of 17/8](../triple_cutoff/TripleCutoff.lean) and the [lower limit bound of 1](../triple_endpoint/Endpoint.lean) are both upper bounds on their respective limits. The fixed-length asymptotic for Erdős 142 is a further question.

## Why the distance between starts matters

If both sets have size at least $t$ and the starts differ by at most $h$, [midpoint_bound](Nearby.lean) gives

$$
t \le T+2+r_3(\lfloor h/2\rfloor+1).
$$

Translate the pairs toward the midpoint of their starts. Each translated set loses only points from one boundary interval, which is progression-free itself. Roth's theorem makes its contribution negligible on the scale $L$ when $h=O(L)$. Conversely, an optimal triple gives witnesses of size at least $T+2$ with the same start.

## Finite evidence

[The search](gaps.py) enumerates maximum sets for lengths 3 through 38 using the [pair-extension search](../triple_cutoff/compare.py) and checks the complete list against direct subset enumeration through length 16. At each length from 4 through 38 one maximum set has both gaps with starts one apart. This implies $b-T\le 3$ on that range. At length 6 the maximum set $\{0,1,4,5\}$ has no pair at distance two.

In [the table](checks.txt), `across` is the least separation when different sets are allowed. `best_same` and `worst_same` give the minimum and maximum over individual maximizers of their least separation. The sentinel 999 signifies a missing distance. `incomplete` counts maximizers missing a distance. The finite enumeration is a separate Python computation.

## Reproduce

Use Python 3.10 or later, Lean 4.35.0 and the Dossier sibling studies. From a built Mathlib checkout at revision 56a005855ea17e0b0958f73ec801ae140b0a1679 run

~~~sh
lake env python -B /path/to/lab/triple_nearby/replay.py
~~~

[The runner](replay.py) checks the [23 prerequisite modules and search code](inputs.sha256) and [local hashes](SHA256SUMS), rebuilds 25 Lean modules with warnings as errors, compares [seven axiom reports](replay.txt) and repeats the finite search. The two new modules were checked locally against previously compiled prerequisites. To run only the search or rebuild the PDF from this directory use

~~~sh
python -B gaps.py
tectonic Nearby.tex
~~~

PDF metadata can change on rebuild. AI assisted this study. No priority or independent peer review is claimed.
