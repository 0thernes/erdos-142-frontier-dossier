# From the extremal question to the proof files

[Interval doubling and progression-free sets](INTERVAL_DOUBLING.md) covers independent constraint deletion, block duplication, layered examples and the two-width obstruction for near-optimal sets. The guide distinguishes the finite Lean comparisons from the arguments on paper.

[Browse the studies by topic](STUDY_INDEX.md) for each paper, source directory and verification guide.

**[A common cube ratio on repeated squarings](../lab/cube_orbits/README.md) · proof-checked.** Under the same power lower bound on the shifted loss, one signed square mean and a common subsequential cube ratio suffice. The [four-length criterion](../lab/cube_orbits/Orbit.pdf) uses n, n², n³ and n⁴. Both estimates for the actual interval maxima remain open.

**[Four interval definitions](../lab/interval_models/README.md) · proof-checked.** The four maxima agree exactly when the interval is empty or the progression length is at least two. The [Lean proof](../lab/interval_models/IntervalModels.lean) transfers nine growth bounds to the finite-set definition used in [the two-power criterion](../lab/order_criterion/README.md).

- [Two-state growth enclosure](../lab/two_state_audit/README.md) · [Claim comparison](../lab/two_state_audit/comparison.md) · [Paper](../lab/two_state_audit/Enclosure.pdf) · [Lean statement](../lab/two_state_audit/TwoState.lean)

[Prefix and gap guide](../PREFIX_AND_GAP.md) · [SP-46 strict quarter proof](https://github.com/0thernes/erdos-142-atlas/tree/55c7981d9144c6d05a0a051f758d0a3d0f1f859c/lab/strict_quarter) · [SP-35 joint proof and replay](../lab/persistent_gap_km/README.md) · [Three-versus-four run estimates](../lab/gap_corridor/README.md)

[One infinite set for every prefix](UNIFORM_PREFIX.md) · [Proof and finite checks](../lab/uniform_prefix/README.md) · [Behrend arithmetic review](../lab/issue6_review/README.md)

**[Current Dossier version](../VERSION)** · [Research overview](../README.md) · [Replication](../REPLICATION.md) · [Roadmap](../ROADMAP.md) · [Companion Atlas](https://github.com/0thernes/erdos-142-atlas)

Write $r_k(N)$ for the largest size of a subset of $[0,N)$ containing no positive-step arithmetic progression of length $k$. [Erdős problem 142](https://www.erdosproblems.com/142) asks for an asymptotic formula for this maximum. **The formula remains open.** The contributions below are AI-assisted, unrefereed research. Each link leads to a paper or its verification instructions. A check of one entry does not validate the others.

## Which square tests detect a failed progression inequality?

One signed functional satisfies every monomial bound and violates a localizing inequality. The [exact order theorem](../lab/edge_moments/ExactOrder.lean) identifies the first degree at which it fails positivity. The [supplement](../lab/edge_moments/ExactOrder.pdf) and [replay steps](../lab/edge_moments/README.md) explain the distinction between feasible regions and optimal values.

## Interval growth at a glance

The [joint Lean proof](../lab/growth_bridge/README.md) puts all nine comparisons on one function. A [subsequent theorem](../lab/five_blocks/README.md) gives the sharp doubling factor of 3/2 for lengths of progression at least four.

[Nine comparisons](../lab/SP34.md) connect the dilation hypotheses to their Lean theorems, including the uniform doubling factor of 160/137 and a gain of 133/132 at five thirds. The [21-target audit](../lab/uniform_doubling/coverage8-28.md) records exactly which questions the pinned evidence addresses.

Run `python -B scripts/check_sp34.py` from the repository root with Lean 4.35.0 and Python 3.10 or newer. This checks the two standalone papers, their dependency reports and the finite example behind [the open 5/4 question](https://github.com/0thernes/erdos-142-atlas/issues/7). The parallel 54-part argument has [a separate replay](../lab/interval_growth/README.md).

## How can one recover an unknown exponent?

[Paper](../lab/order_criterion/Order.pdf) · [Lean criterion](../lab/order_criterion/Signed.lean) · [Two signed means](../lab/order_criterion/Corollary.lean) · [Reproduction](../lab/order_criterion/README.md)

Fix the power of the logarithmic prefactor and the constant offset. The two-power comparison recovers the remaining exponent and leading coefficient if its hypotheses hold. For three-term progressions the [Kelley–Meka estimate](https://arxiv.org/abs/2302.05537v6) supplies the growth hypothesis. Both signed limits still require proof. The [square-root study](../lab/power_residual/README.md) instead fixes the exponent and recovers the offset from a single limit.

## How small can a maximal set be?

A set is inclusion-maximal if adding any missing integer creates a progression. For k ≥ 20 every such set in an interval of length N has at least N^(7/12) elements. The [saturation paper](../lab/scale_windows/Slots.pdf) and [Lean proofs](../lab/scale_windows/README.md) give higher exponents as k increases. The [second paper](../lab/scale_windows/Windows.pdf) studies the maximum and explains the extra hypothesis needed for sharp counting.

The [GitHub workflow](../.github/workflows/scale-windows.yml) checks both papers' file identifiers, the 16 core Lean modules and four finite experiments. The [full local replay](../lab/scale_windows/README.md#reproduce-the-checks) includes the five Mathlib modules. The [evidence audit](../lab/scale_windows/AUDIT.md) reviews questions 8–28 at a fixed Atlas revision.

## Can we construct larger sets?

The [two-state reflection review](../lab/reflection_transfer/README.md) derives explicit height constants and checks the transfer to integer sets conditional on a spectral inequality. [Atlas issue 6](https://github.com/0thernes/erdos-142-atlas/issues/6) tracks review of the external construction.

[Five-term construction](../lab/scale_stability/FiveTerms.pdf) · [Lean bound](../lab/scale_stability/Bound.lean) · [Proof package](../lab/scale_stability/README.md)

For positive odd $s$, take $q=15s$. The two digit intervals $[2s,7s)$ and $[11s,15s)$ retain three fifths of the alphabet. Fixing the number of high digits eliminates two possible wraparounds. The Lean theorem `Five.five_bound` proves the finite counting inequality. The paper derives the binary coefficient $6(\log_2(5/3))^{1/3}$, approximately 5.419597, with exponent $1/3$. That optimization is a separate mathematical argument.

- [Signed Behrend kernels](../lab/behrend_signed_radius/README.md) give an exact exponential rate $1/2$ for signed differences in the affine tower. Passing from these operators to integer sets requires further arguments.
- [Seven-grid obstruction](../lab/torus7/README.md) and [missing projection fibres](../lab/fibre_growth/README.md) constrain reducible sets. Their hypotheses matter when comparing them with unrestricted constructions.

## Do the densities change slowly?

Let $\delta_k(N)=r_k(N)/N$. A vanishing average loss across many scales still allows exceptional lengths. The following tests isolate what is missing.

| Question | Route into the evidence |
|---|---|
| Can one detect a failure of slow variation from a nearly largest set? | [Stability theorem](../lab/scale_stability/Stability.pdf) and [Lean equivalence](../lab/scale_stability/Equivalence.lean). Deduct the relative shortfall from optimality before measuring excess concentration. |
| Which losses are seen at sampled scales? | [Dyadic sampling](../lab/dyadic_sampling/README.md), [interval splits](../lab/dyadic_splits/README.md) and [density windows](../lab/scale_windows/README.md). Check the starting scale, window length and the averaging operation in each theorem. |
| How does doubling relate to a weighted optimum? | [Triangular weights](../lab/triangle_criterion/README.md) test the doubling relation by changing the objective. A weighted optimizer need not maximize cardinality. |
| What happens at a specific dilation or when the forbidden length grows? | [Five thirds](../lab/five_thirds/README.md) treats a fixed dilation. [Uniform variation](../lab/uniform_variation/README.md) treats partitions as the forbidden length grows. |
| How could one recognize a relative asymptotic? | [Power residual](../lab/power_residual/README.md) tests a candidate family using the fourth and ninth powers. Establishing the required limit for the actual maxima remains a separate task. |

## What did order three settle in roadmap item 12?

In the Boolean union-moment relaxation, $L_3(H_3(N))$ grows linearly. The [interval theorem](https://github.com/0thernes/erdos-142-atlas/blob/961b89fe1122cb024f45c682d0fd2b4b58e5863a/lab/omni_unconditional_lasserre/UnconditionalLasserre/MainBarrier.lean#L1662-L1679) at $r=k=3$ gives a feasible singleton sum $c_3N$. The [positive constant](https://github.com/0thernes/erdos-142-atlas/blob/961b89fe1122cb024f45c682d0fd2b4b58e5863a/lab/omni_unconditional_lasserre/UnconditionalLasserre/Constants.lean#L14-L86) is about $2.54\times10^{-109}$, independent of $N$. For the upper bound, each two-by-two principal minor on the empty set and a singleton gives $y_v^2\le y_v$. Summing gives at most $N$. This answers the relaxation question in the [earlier roadmap](../lab/roadmap_review/ROADMAP-08-28.md). It gives no positive-density construction of actual progression-free sets.

The [exact-size transfer](../lab/exact_cardinality/README.md) imposes additional equations. For the quarter-size product test the [sharp threshold study](../lab/sharp_copies/README.md) proves that the uniform coefficient is $128/9$. Its [Lean checks](../lab/sharp_copies/SharpCopies.lean) take the block data as inputs. [Issue 11](https://github.com/0thernes/erdos-142-frontier-dossier/issues/11) tracks their formal construction. The separate $pN/9$ bound on the original domain assumes the two Fourier estimates in the paper.

## Which nearby problems change the question?

- [Persistent additive gaps](../lab/adjacent_persistence/README.md) and [the least future gap](../lab/profile_supplement/README.md) compare adjacent forbidden lengths. Additive divergence does not establish ratio separation.
- [Counting by deletion distance](../notes/entropy-distance.md) explains the Atlas upper bound for triples. Each deletion needed to leave disjoint progressions costs a factor of $47789/50000$ relative to the cover bound. A one-point intersection determines the threshold for this argument. The optimal universal factor remains open.
- [Exposed coefficients](../lab/stride_centers/README.md) cover counts by size. The finite Lean certificate and the local limit argument have different scopes.
- [Round-two step budget](../lab/sa2_step_budget/README.md) characterizes when a budget can recover the limiting relaxation value $6/13$ for triples. This is a relaxation value. The [exact-cardinality study](../lab/exact_cardinality/README.md) explains why changing the constraints can matter.

## Does removing a progression increase the number of ways to avoid them?

In the set $\{1,2,3,4,6,7,8,10\}$ replace 10 by 9. The number of three-term progressions drops from nine to eight. A lower bound improves, yet the number of independent subsets falls from 125 to 124. The [exchange note](../notes/ENTROPY_TRANSFER.md#when-fewer-progressions-give-fewer-independent-sets) explains how separated copies amplify the loss. The asymptotic count on whole intervals remains open.

## Reproduce one result at a time

Use Python 3.10 or newer and install Lean 4.35.0 through elan. Run each block from the repository root in a separate shell. These two examples use the Lean standard library.

```sh
cd lab/scale_stability
python -B replay.py
```

The runner rebuilds 12 modules, compares 35 dependency reports, runs leanchecker and exercises the exact Python checks. Compare [expected output](../lab/scale_stability/checks.txt) and [allowed dependencies](../lab/scale_stability/axioms.txt).

```sh
cd lab/sa2_step_budget
python -B replay.py
```

This checks a separate suite with [48 dependency reports](../lab/sa2_step_budget/axioms.txt) and deliberate corruption tests. For work requiring Mathlib, use the commit and the imports in that study's own instructions. The [core replication protocol](../REPLICATION.md) covers the historical 132-theorem Lean suite. That number excludes the independent lab studies. The [roadmap evidence audit](../lab/scale_stability/audit.md) records 21 investigations at pinned revisions. Several have since advanced.

## Cite the evidence you used

Record the output of `git rev-parse HEAD`, the study directory and the paper title or Lean declaration. The [citation file](../CITATION.cff) identifies the Dossier source version. The [original white paper](../paper/NEON4_ERDOS142_WHITE_PAPER.pdf) keeps its own edition. The root [checksum list](../CHECKSUMS.sha256) authenticates file contents relative to the chosen commit. It cannot determine whether a mathematical claim is true.

## How much do separate interval optima overcount?

[Preprint](../lab/dyadic_splits/paper.pdf) · [Sharp finite inequality](../lab/dyadic_splits/Cuts.lean) · [Block sum](../lab/dyadic_splits/Energy.lean) · [Replication](../REPLICATION.md#interval-splits-and-dyadic-sampling)

The finite estimate controls the absolute cost of a cut. The block theorem controls the sum of the worst relative costs, even if every scale chooses a different length and cut. The [dyadic criterion](../lab/dyadic_splits/Interval.lean) reduces pointwise doubling to one sequence of ratios. The criterion is proved and the limit remains open.

The [archived study directory](https://archive.softwareheritage.org/browse/directory/8c92699efcf6544042e2996a213162bfa48e6267/) contains the same 22 files as the [Atlas study](https://github.com/0thernes/erdos-142-atlas/tree/ba69754c1a39661bc345faae7703cf5b9047afa2/lab/dyadic_splits). [Issue #2](https://github.com/0thernes/erdos-142-frontier-dossier/issues/2) records a lower witness for the optimal additive constant.
