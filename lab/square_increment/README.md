# Erdős 142 · Sliding progressions at the square scale

[Paper](Square.pdf) · [Source](Square.tex) · [Fourier argument](Resonance.tex) · [Lean proof](Sliding.lean) · [Finite controls](controls.py) · [Orbit transfer](../orbit_transfer/README.md)

## Verified result

For a triple-free subset A of [0,N), write C(x,a,n) for the number of its elements on the progression starting at x with positive step a and n positive terms. Write r(n) for the largest triple-free cardinality in [0,n). For any nonnegative number L of starts with L+(n−1)a ≤ N, Lean proves

    sum_{0 ≤ x < L} (r(n) − C(x,a,n)) + n |A| ≤ (N + 2n) r(n).

Each shortfall is nonnegative. The individual cap also holds when the progression extends outside [0,N). The sum bound is independent of the step. To see why, fix a position i on the progression. As x varies, its occupied points count an ordinary interval. The two excluded pieces together cost at most (N−L+2n)r(n)/n. Sum this over i.

For N=n² and A extremal, D=r(n)/n−r(n²)/n². The normalized sum of absolute deviations of the progression densities from the density of A, divided by N, is at most 2D+2/n. This last normalization is a written consequence. It does not promise a small average per start if very few starts exist.

## Proposed analytic extension

The five-page paper gives an argument for D ≥ c (r(n)/n)^10000 eventually. It uses a second step to handle near-integral phases and treats the case of a very short first step by a finite Fourier expansion. In checking the argument, pay particular attention to equations (2) and (3), the shift in frequency in Section 2.3 and the replacement of the interval in Section 2.4. The extension awaits independent review and has no complete Lean proof. No priority or peer review claim is made.

## Original targets

1. Vanishing signed square-defect mean remains open. Even the proposed estimate bounds an individual increment from below. The defect involves the difference of consecutive increments and a quadratic correction.
2. A common cube-ratio limit remains open. The prior conditional reduction to one cubing chain still needs that chain's convergence.
3. The new window estimate is unconditional for triples. It uses actual progression restrictions across every step. It does not eliminate all possible oscillating profiles or establish either limit.

## Replay from this directory in a repository checkout

Use Lean 4.35.0 with an already built Mathlib checkout at 56a005855ea17e0b0958f73ec801ae140b0a1679. Run Python without optimization.

    python replay.py PATH_TO_MATHLIB PATH_TO_LEAN_EXECUTABLE
    python controls.py
    tectonic Square.tex

For a page-by-page comparison with the published PDF, see the [three-paper replay](../orbit_transfer/README.md#replay).

The replay stages the exact bytes checked against the two source hashes, checks the Mathlib revision and tracked diff, builds in a fresh directory and checks all four dependency reports. Only propext, Classical.choice and Quot.sound appear. The independent finite control covers 4,335 sets, 540,666 caps and 169,558 sliding bounds. No numerical test covers the proposed asymptotic extension.

Interval.lean is unchanged from the [Frontier Dossier](https://github.com/0thernes/erdos-142-frontier-dossier/blob/bb69ecbfa31a18ee52736a8966da8336c090afa6/lab/power_residual/Interval.lean). The replay reads the [shared source](../power_residual/Interval.lean) directly. Sliding.lean contains the new formal results. The work accompanies the [orbit study](../orbit_transfer/README.md).


Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID](https://orcid.org/0009-0006-8168-9648) · December 2026. AI-assisted research and typesetting. No priority or peer review claim.
