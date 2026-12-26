# Angle 14 · Round three on integer intervals

**26 December 2026 · Unrefereed.** Write A(N) for the maximum singleton sum on N consecutive sites, with atoms through degree four and each three-term progression inequality multiplied by at most three literals. The question is the limit of A(N)/N.

| Statement | Evidence | Scope |
|---|---|---|
| A(N)/N ≥ 952/2475 | [Six-ratio Lean theorem](https://github.com/0thernes/erdos-142-sa3-952-alln-lean4/blob/8afa695098e543887bc0bafe6d1fc3fbfccdc019/SA3AllN/Main.lean), [assignment](refined.mjs) and [symbolic enumeration](symbolic.mjs) | For every N ≥ 1 the theorem gives feasibility and singleton sum 19040N at scale 49500. This already refutes 8/21. |
| A(N)/N ≥ 1616/4195 | [Twelve-ratio study](https://github.com/0thernes/sa3-h3-world-record-lean4/tree/eeef7a6f1018506391b1ba456a9a6e2a16aaaaf5) | Computer-assisted for N ≥ 1. The all-interval edge argument requires the written reduction and Rust calculation. Lean proves full feasibility on six sites. |
| lim A(N)/N ≤ 7776/20165 | [35 lifted rows](upper.json), [integer check](check_upper.py) and [interval theorem](https://github.com/0thernes/erdos-142-atlas/blob/7e394e337d280c929ed23f45cb02059e821e4154/lab/sa3-angle14/Angle14.lean) | Proof-checked finite upper estimate. The real LP interpretation uses the written argument below. |
| Restricted optimum 952/2475 for N ≥ 28 | [19 tight rows](refined.mjs) | Requires shape invariance and additional triple and quadruple relations from the six-ratio paper. |

[Original paper](paper.pdf) · [Source](paper.tex) · [Rational window supplement](https://github.com/0thernes/erdos-142-atlas/blob/7e394e337d280c929ed23f45cb02059e821e4154/lab/sa3-angle14/rational-window.pdf) · [Supplement source](https://github.com/0thernes/erdos-142-atlas/blob/7e394e337d280c929ed23f45cb02059e821e4154/lab/sa3-angle14/rational-window.tex)

The six-ratio theorem `SA3AllN.sa3_952_symFeasible_all_N` asserts `SARoundSymFeasible 3 3 N D952 y952` and the singleton identity for every natural N. Divide by 49500N only when N is positive. The twelve-ratio witness is a different assignment.

## From finite intervals to a limit

The [threshold theorem](https://github.com/0thernes/erdos-142-atlas/blob/7e394e337d280c929ed23f45cb02059e821e4154/lab/sa3-angle14/SubadditiveLimit.lean) bounds a rational ratio reached by feasible integer-scaled arrays at arbitrarily large lengths. For a subadditive sequence, the normalized terms are bounded below by their infimum. If their limit exceeded the upper bound, a rational number strictly between the two would be exceeded at every sufficiently large length.

The [rational Cauchy estimate](https://github.com/0thernes/erdos-142-atlas/blob/7e394e337d280c929ed23f45cb02059e821e4154/lab/sa3-angle14/RationalWindow.lean) is proof-checked for nonnegative rational subadditive sequences vanishing at zero. Denominators may vary with length. The proof constructs an integer ceiling and a near-minimizing block. For every positive integer m it bounds the difference between any two sufficiently late normalized terms by 1/m. Rational optimal vertices, restriction of an LP solution to consecutive subintervals and completeness of the reals enter in the [paper](https://github.com/0thernes/erdos-142-atlas/blob/7e394e337d280c929ed23f45cb02059e821e4154/lab/sa3-angle14/rational-window.pdf).

## Comparison with the earlier construction

The original six-ratio width was 9704/9981675. The twelve-ratio comparison leaves **6736/16918435**, about 0.000398146. Both differences use the same upper endpoint. A feasible assignment and a dual upper certificate with the same objective in the same model would suffice to establish equality. No asymptotic formula for progression-free sets follows here.

The [earlier Atlas bound](https://github.com/0thernes/erdos-142-atlas/blob/7e394e337d280c929ed23f45cb02059e821e4154/lean/RookFolnerFourLevel.lean) and the earlier interval construction 53/138 provide historical comparisons. The two lower enumerations in this folder replay the six-ratio case. For the twelve-ratio calculation follow the [separate reproduction instructions](https://github.com/0thernes/sa3-h3-world-record-lean4/blob/eeef7a6f1018506391b1ba456a9a6e2a16aaaaf5/REPLICATION.md).

## Replay

With Node.js and Python 3 installed, run the following commands. No optimization package, Mathlib or network is needed. The Python command also rejects four corrupted certificates.

```sh
node refined.mjs
node symbolic.mjs
python check_upper.py
```

For the Lean proof, run `python -B test_window.py` and `python -B replay_lean.py` in the [pinned Atlas study](https://github.com/0thernes/erdos-142-atlas/tree/7e394e337d280c929ed23f45cb02059e821e4154/lab/sa3-angle14/). It includes the Lean 4.35.0 toolchain pin in the repository's lean directory. The proof targets are separate from the Dossier core. Its regression tests cover the exact comparison fractions, rounding and missing, duplicated or corrupted dependency reports.

The two six-ratio checks enumerate 6,528,583 independent systems with distinct conditioning sites, giving 240,098 ordered profiles and 1,920,784 lifted rows. Both minima are zero. One checker uses BigInt specialization, the other uses affine coefficients and recursive inclusion–exclusion. They share the mathematical reduction. Its justification is in the paper. The separate Lean source states all-length feasibility for the six-ratio assignment. The twelve-ratio lower bound still uses the written reduction and the external enumeration.

For a dual row [w,u,d,x,y,z,m], use weight w, edge (u,u+d,u+2d) and conditioning sites (x,y,z). Least-significant bit first, a one in m selects a positive literal. After identifying primitive shapes up to reversal, deleting progression-containing moments and writing a for the singleton, the sum is 7776 − 20165a − 54y({0,2,11,23}). The last moment is nonnegative. The Lean file pairs these rows with their reflections and applies the Atlas Følner theorem to unrestricted arrays. The shape calculation alone would not justify the interval statement.

## Open question

Can one raise the twelve-ratio lower bound or decrease the unrestricted interval upper bound? Keep the extra relations behind the 19-row obstruction explicit when testing new assignments.

## Credits

Alexander Stephen Donahue and the Erdős #142 collaboration. This work extends the shared SA3Ratio7 and Interval142 materials and uses the Atlas SAHierarchyExact and RookFolnerSA development. The Codex Angle 14 team derived the refinements, checked the two enumerations and assembled the interval dual. No claim of independent priority or peer review is made.
