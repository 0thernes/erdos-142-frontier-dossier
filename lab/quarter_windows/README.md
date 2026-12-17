# Common prefix cuts for separated blocks

**SP-46 · Restricted theorem · Study version 1.0.0**

[Paper](QuarterWindows.pdf) · [LaTeX](QuarterWindows.tex) · [Lean source](QuarterWindows.lean) · [Replay log](verification.txt) · [Open question](https://github.com/0thernes/erdos-142-atlas/issues/8)

Let $r(n)$ be the maximum size of a three-term-progression-free subset of $[0,n)$ and $A(n)=|A\cap[0,n)|$. An admissible schedule has integer endpoints satisfying

$$ b_0=1,\qquad 2b_i\le a_i<b_{i+1},\qquad b_{i+1}+b_i\le2a_i. $$

Allow points only at zero and in $[a_i,b_{i+1})$. **Every** progression-free filling of this support has lower prefix ratio at most $1/4$.

The earlier [pure-gap calculation](https://github.com/0thernes/erdos-142-frontier-dossier/tree/0a3a54518acc272ad6f3eaf95dc8ac03d8efed2e/lab/uniform_prefix_k3_wall) bounds available sites as a fraction of the ambient interval. Here the denominator is the finite optimum $r(n)$. The proof selects scales using the Behrend bound and covers the support by a bounded number of intervals.

## Which choices are simultaneous?

1. Given $\varepsilon>0$, choose a depth $h$.
2. For each integer $L\ge1$ there are arbitrarily large positive starts $X$. The same $X$ works for **all schedules**.
3. For a schedule and any $X\le x\le LX$ with $x\ge2b_h$, choose a cut $x\le n\le4x$.
4. At this one cut, $A(n)/r(n)\le1/4+\varepsilon$ holds for **all free fillings**. The cut can depend on the schedule and the scale.

For example, take $L=100$. Once the depth threshold is met, choosing $x=X,10X,100X$ gives three disjoint cut intervals. Their witnesses work even for fillings selected after seeing the cuts. The theorem gives no bound on the first window start.

The earlier [ternary construction](https://github.com/0thernes/erdos-142-atlas/blob/8498bff6216052112e8fa0d1671a5a2851ab3dda/lab/prefix_profiles/Uniform.lean) takes $b_i=3^i$ and $a_i=2b_i$ and attains the quarter guarantee at every prefix. Together these results determine the best lower ratio in this class. Arbitrary free sets may have other supports. The unrestricted SP-46 problem and [Erdős #142](https://www.erdosproblems.com/142) remain open.

## Reproduce the study

The single Lean file imports Mathlib directly. Use Python 3.12, Git, elan with Lean 4.35.0, and a prebuilt Mathlib checkout at `56a005855ea17e0b0958f73ec801ae140b0a1679` with its dependencies. From this directory run

```sh
sha256sum -c SHA256SUMS
python3 -I -B verify_windows.py --mathlib /path/to/mathlib4
```

The verifier checks the revision and compiler, runs [finite.py](finite.py), compiles with warnings treated as errors and checks the axiom output for `Splice.quarter_windows`, `Splice.variable_blocks_late` and `Splice.variable_blocks_liminf`. Each uses only `propext`, `Classical.choice` and `Quot.sound`. The finite checks exercise 170,586 cover instances and 1,000 rational inequalities and reject one invalid schedule. They are regression tests. The proof uses no search certificate. A clean, trusted Mathlib build is assumed.

Run `tectonic QuarterWindows.tex` to typeset the paper. The included hashes identify the distributed bytes. TeX installations may emit different PDF bytes.

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID](https://orcid.org/0009-0006-8168-9648). AI-assisted proof development and typesetting. No claim of mathematical priority or external peer review.
