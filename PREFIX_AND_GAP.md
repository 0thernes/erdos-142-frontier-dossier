# Two questions about progression-free sets

[Atlas](https://github.com/0thernes/erdos-142-atlas) · [Frontier Dossier](https://github.com/0thernes/erdos-142-frontier-dossier) · [Roadmap audit, topics 8–28](lab/prefix_profiles/campaign.md) · [Source history](CHANGELOG.md)

Write $r_k(N)$ for the largest size of a subset of $\{0,\ldots,N-1\}$ containing no nonconstant arithmetic progression of length $k$. [Erdős #142](https://www.erdosproblems.com/142) asks for an asymptotic formula. **That problem remains open.** These two studies address different choices of what to hold fixed.

| Question | Read | Inspect the proof | Check the evidence |
| --- | --- | --- | --- |
| Can one infinite set track the finite optimum? | [Prefix profiles, 5 pages](lab/prefix_profiles/Prefixes.pdf) | [Cluster values](lab/prefix_profiles/Cluster.lean) · [All lengths](lab/prefix_profiles/Uniform.lean) · [Sharpness](lab/prefix_profiles/Sharp.lean) | [47 declarations](lab/prefix_profiles/replay.txt) · [Enumeration](lab/prefix_profiles/finite.txt) |
| Can one fixed adjacent pair have a growing gap? | [Persistent gaps, 4 pages](lab/adjacent_persistence/Gaps.pdf) | [Transfer](lab/adjacent_persistence/Gap.lean) · [Selection](lab/adjacent_persistence/Selection.lean) · [Explicit inputs](lab/adjacent_persistence/Consequence.lean) | [24 declarations](lab/adjacent_persistence/replay.txt) · [Finite controls](lab/adjacent_persistence/finite.txt) |

## SP-46 · Fix the set

**Proof-checked.** For an infinite 3-AP-free set $A$, put $A(N)=|A\cap[0,N)|$. Specify any admissible initial segment, including its absent sites. Specify countably many unbounded sets of lengths. There is a **single continuation** for which $A(N)/r_3(N)$ has every subsequential limit in $[0,1]$ along each of the specified sets. The continuation can depend on that family. In particular, the best attainable limsup is one.

For example, fixing the first three membership bits to `101` prevents taking site 4. A length-five extension has at most three points, while $r_3(5)=4$. The theorem concerns arbitrarily late lengths. It permits this early loss.

A **different construction** gives $4A(N)\ge r_3(N)$ for all $N$. Its liminf equals $1/4$. This gives a lower bound on the best possible liminf. [Atlas issue 8](https://github.com/0thernes/erdos-142-atlas/issues/8) asks whether one can improve it.

**Common cuts for separated blocks.** If $b_0=1$, $2b_i\le a_i<b_{i+1}$ and $b_i+b_{i+1}\le 2a_i$, no free subset of zero and the intervals $[a_i,b_{i+1})$ can have lower ratio above $1/4$. For every tolerance there are arbitrarily late windows of any prescribed multiplicative span. At each eligible scale $x$ in a window, a single cut in $[x,4x]$ works for all free fillings of that schedule. The unrestricted question remains open. [Quantifiers and replay](lab/quarter_windows/README.md) · [Proof](lab/quarter_windows/QuarterWindows.lean) · [Paper](lab/quarter_windows/QuarterWindows.pdf)

**Adaptive prefixes · written proof for review.** The [new SP-46 study](lab/adaptive_prefix/README.md) proposes one infinite three-free set whose ratio to the finite optimum exceeds $1/4$ by a fixed positive amount at every length. At each stage it chooses one interval or two pieces of the same extremizer. It requires no doubling hypothesis. The [manuscript](lab/adaptive_prefix/Adaptive.pdf) gives the full argument. Lean checks selected steps including the bound on poorly populated prefixes and the common offset for 34 tests. The final assembly remains a written proof. The optimal ratio and Erdős #142 remain open.

[Proof map and reproduction](lab/prefix_profiles/README.md) · [TeX source](lab/prefix_profiles/Prefixes.tex)

## SP-35 · Fix the progression length

**Proof-checked in the later joint development.** Some fixed $k$ between 3 and 4096 has $r_{k+1}(N)-r_k(N)\to\infty$ through **all** sufficiently large lengths. The deduction leaves the index unidentified.

For $k\ge3$, $L\ge1$ and $N\ge 2L-1$, reserve the last $2L-1$ sites. Keep an optimal $k$-free initial block, leave $L-1$ empty sites and append a length-$L$ optimum for $k+1$. The empty sites rule out a crossing progression. Subtracting the cost of the reserved sites gives

$$
r_{k+1}(N)-r_k(N)\ \ge\ r_{k+1}(L)-r_k(2L-1)\ \ge\ r_{k+1}(L)-2r_k(L).
$$

One large surplus at $L$ therefore persists at all later lengths starting at $2L-1$. Selection over a finite chain of indices supplies a recurring index.

**Three verification stages**

1. The [original argument](lab/adjacent_persistence/Consequence.lean) formalizes the deduction from two explicit estimates. See [Bloom and Sisask on Kelley–Meka](https://arxiv.org/abs/2302.07211) and [O'Bryant, Corollary 1](https://arxiv.org/pdf/0811.3057#page=2).
2. The [agreement supplement](https://github.com/0thernes/erdos-142-frontier-dossier/tree/ef1c29d3021623e460018b6bc2edd91089fd79a6/lab/adjacent_agreement) identifies the list and finite-set optima at every length. It supplies the Rankin lower estimate, leaving the triple upper bound as the sole analytic premise of that proof.
3. The [joint completion](https://github.com/0thernes/erdos-142-frontier-dossier/tree/504dcf7f0df5c6e609ac7f5967dabc8bf0b00153/lab/persistent_gap_km) supplies the triple estimate from the pinned Erdős 140 formalization. The [terminal declarations](https://github.com/0thernes/erdos-142-frontier-dossier/blob/504dcf7f0df5c6e609ac7f5967dabc8bf0b00153/lab/persistent_gap_km/Complete.lean) Splice.sp35_complete and Adjacent.sp35_complete have no analytic hypotheses. The [audit](https://github.com/0thernes/erdos-142-frontier-dossier/blob/504dcf7f0df5c6e609ac7f5967dabc8bf0b00153/lab/persistent_gap_km/verification.txt) reports only standard Lean foundations. [Dossier issue 1](https://github.com/0thernes/erdos-142-frontier-dossier/issues/1) is closed.

The joint completion has its own replay and upstream dependencies. The two-package commands below reproduce the original developments. The index, triple-versus-four gap and a diverging ratio remain undetermined by these results.

[Proof map and reproduction](lab/adjacent_persistence/README.md) · [TeX source](lab/adjacent_persistence/Gaps.tex) · [Later supplement on the least future gap](https://github.com/0thernes/erdos-142-frontier-dossier/tree/4f970d437f958778b02d3eefa665bd441f723370/lab/profile_supplement)

## Reproduce both studies

From the repository root, use Python 3.12 and Git. The first command reruns the finite examples, checks the recorded Lean source hashes and compares the results with the checked-in transcripts. The second also compiles all 15 modules and audits the 71 public declarations using Lean 4.35.0. Supply a clean, built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) at the linked revision and the actual Lean executable.

```sh
python -B scripts/check_prefix_and_gap.py
python -B scripts/check_prefix_and_gap.py --mathlib /path/to/mathlib4 --lean /path/to/lean
```

The finite tests exercise 262,143 binary strings and 2,097,152 progression tests. The small genuine gap instances never meet the positive selector threshold. Synthetic vectors exercise that branch separately. Only the second command checks the Lean deductions. Both research packages are separate from the Dossier's historical 132-theorem core.

## Immutable sources

These Software Heritage directory identifiers cover identical proof packages in both repositories. The revision links locate their introduction in each history.

| Study | Archived files | Atlas revision | Dossier revision |
| --- | --- | --- | --- |
| SP-46 | [19 files](https://archive.softwareheritage.org/swh:1:dir:bd0e0556220c56c647faa37785de3efa3489fbe0/) | [8498bff](https://github.com/0thernes/erdos-142-atlas/commit/8498bff6216052112e8fa0d1671a5a2851ab3dda) | [c3a1a45](https://github.com/0thernes/erdos-142-frontier-dossier/commit/c3a1a45fd8b6b11477750c395a158c69c521c575) |
| SP-35 | [13 files](https://archive.softwareheritage.org/swh:1:dir:841e45a5ea727164cc1e025e9861754d6b533c4f/) | [0193512](https://github.com/0thernes/erdos-142-atlas/commit/0193512c37fcec488dbc039f4a2a2f20c35797b9) | [603acbf](https://github.com/0thernes/erdos-142-frontier-dossier/commit/603acbf1dab2ce51d70fb4808ca4731c76f4a136) |

The [21-topic audit](lab/prefix_profiles/campaign.md) records the evidence available at its two dated revisions. Later progress appears in the [changelog](CHANGELOG.md). The papers are AI-assisted research manuscripts. The checks establish the stated proof scope and file identity. Priority and peer review remain unconfirmed.
