# Interval doubling and progression-free sets

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID](https://orcid.org/0009-0006-8168-9648)

Research manuscripts of 17 December 2026, revised 20 December 2026. AI-assisted, unrefereed. No priority claim.

**Open question.** Fix an integer $k\ge3$. Let $r(n)$ be the largest size of a subset of $\{0,\ldots,n-1\}$ containing no arithmetic progression of $k$ terms with positive step. Does $r(2n)/(2r(n))$ tend to one? Even an affirmative answer would leave the density $r(n)/n$ undetermined in [Erdős problem 142](https://www.erdosproblems.com/142).

The [interior moment criterion](../lab/interior_moments/README.md) gives an equivalence. These four studies examine two ways of estimating the deficit $D_n=2r(n)-r(2n)$. They are independent of the Dossier's core theorem count.

## What each proof covers

| Study | Lean 4.35.0 coverage | Additional argument on paper |
|---|---|---|
| [Counting near misses](../lab/constraint_deletion/README.md) · [PDF](../lab/constraint_deletion/paper.pdf) | [Layers.lean](../lab/constraint_deletion/Layers.lean) bounds a weighted sum over arbitrary subsets by a product of independence polynomials. Seven reports. | Independent random deletion of progression constraints and the separate cost of joining two intervals. |
| [Block duplication](../lab/block_duplication/README.md) · [PDF](../lab/block_duplication/paper.pdf) | [Blocks.lean](../lab/block_duplication/Blocks.lean) proves the finite bound and [Transfer.lean](../lab/block_duplication/Transfer.lean) proves a conditional implication. Nine reports. | Hitting sets, disjoint patterns and simultaneous configurations forced by a proportional doubling loss. |
| [Layered construction](../lab/layer_control/README.md) · [PDF](../lab/layer_control/paper.pdf) | [Control.lean](../lab/layer_control/Control.lean) checks two folding identities, incidence bounds and a finite second-moment inequality. Six reports. | A free set of a fixed positive fraction of the maximum can have many actual lifted progressions throughout a band of widths. |
| [Two widths](../lab/shift_pair/README.md) · [PDF](../lab/shift_pair/paper.pdf) | [ShiftPair.lean](../lab/shift_pair/ShiftPair.lean) checks binary translates, subadditivity and the deletion cost for three terms. Eight reports. | For $k=3$ and $|A|\ge7r(n)/8$, every $1\le b\le n/54$ gives at least $r(n)/64$ disjoint projected supports for one of two widths and two offsets per width. |

The 30 new dependency reports exclude repeated checks of [Triangle.lean](../lab/triangle_criterion/Triangle.lean). A dependency report identifies the axioms of a named Lean declaration. It does not certify adjacent prose, mathematical novelty or the correctness of an external toolchain.

## How Lean checks the statements

The replay checks the exact reported axiom set for each of the 30 declarations. Five omit classical choice. For eight central results the replay also imports the compiled module into a fresh file and gives the original proof term a separately written type. Lean must accept that use with warnings treated as errors.

| Expected statements | What is written out again |
|---|---|
| [Duplication and conditional transfer](../lab/block_duplication/Statements.lean) | Pair-sum alternatives, the remainder and the order of the quantifiers on candidates and the doubling conclusion. |
| [Short union and deletion](../lab/shift_pair/Statements.lean) | Strictly positive steps and both offsets, allowing the same label more than once. |
| [Packing and second moment](../lab/layer_control/Statements.lean) | Incidence counts, error budget, diagonal bounds and signs of the cross terms. |
| [Partition and interval weights](../lab/constraint_deletion/Statements.lean) | The progression edge family, both weighted sums and the range of each product. |

The first two files share the definitions of count and rank from Triangle. These eight examples test the use of existing proofs. They add no new theorems. A check can still miss an error common to both formulations. The paper arguments and [the crossing-cost question](https://github.com/0thernes/erdos-142-frontier-dossier/issues/16) require separate review.

## What remains to prove

In the first study each constraint is removed independently with probability $p$. The expected maximum increases by a relative $O_k(1/\log(1/p))$ uniformly in $n$ as $p$ tends to zero. Removing all progressions crossing an interval cut creates strong dependence. Section 4 identifies the missing estimate.

The geometric approach duplicates blocks of width $b$. Let $s=n\bmod b$ and $d_b=\min(s,b-s)$. The finite Lean statement for a set $C$ clean in the sense of the block paper is

$$2|C|\le r(2n)+r(d_b).$$

One sufficient route would find such a $C$ of size $r(n)-o(r(n))$ with $d_b=o(n)$ at each large $n$. The last two studies limit what an averaging argument can prove. The layered construction permits a small constant fraction of the optimum. The two-width result reaches optimal sets for three terms, but still permits exceptional widths or offsets.

## How to challenge the claims

From the repository root use Python 3.11 or newer. Run these commands in ascending order of dependencies.

```sh
python -B scripts/test_interval_doubling.py
python -B scripts/check_interval_doubling.py --mode finite
python -B scripts/check_interval_doubling.py --mode std
python -B scripts/check_interval_doubling.py --mode all
```

- **test_interval_doubling.py** exercises nine controls in disposable copies. It checks that the bundled source passes, altered files fail, removing a proof, statement test or PDF together with its row fails, duplicate and out-of-directory entries fail, unexpected source is rejected, and local compiled files are excluded from replay.
- **finite** checks per-study manifests and reruns all four finite controls using only Python. The controls include repeated labels, truncation, affine pair counts and exact deletion masks.
- **std** adds 17 new Lean dependency reports from the two studies using only Lean 4.35.0 and its standard library. Set LEAN_EXE to the absolute binary path if needed.
- **all** adds the other 13 reports and two deliberately false statements that must fail to compile. Set MATHLIB_DIR to a built [Mathlib checkout at revision 56a0058](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). The local replay trusts the installed compiler and compiled Mathlib dependencies. Rebuild dependencies from independently obtained pinned sources for a stronger check.

The [GitHub workflow](../.github/workflows/interval-doubling.yml) runs two independent jobs. The first uses Lean Std. The second checks all four studies at the pinned Mathlib revision with its standard cache. The workflow covers changes to these studies, their shared dependency, this guide and their validators.

The verifier copies study inputs into temporary directories. The artifacts include a SHA-256 inventory for each study. Compare the enclosing repository commit with an independently trusted reference before relying on these digests. Rebuild each PDF from its own paper.tex using Tectonic in a separate copy. TeX bundles and PDF metadata may affect the byte sequence.

Concrete falsification tests include finding a clean set violating the finite duplication bound, finding an erroneous projection in the explicitly specified two-width cases, or finding a weighted-count instance violating the finite comparison. The first study's independent-deletion bound alone cannot establish the correlated-cut estimate. The papers and checked statements distinguish those quantifiers.
