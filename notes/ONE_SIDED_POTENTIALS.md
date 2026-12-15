# One-sided thinning and adaptive cuts in the Elsholtz–Roth tower

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)

[Study 1.0.0](https://github.com/0thernes/erdos-142-atlas/blob/10d9b27c34ae415bcbabe4fb2ee6c4de8d179141/lab/midpoint_potentials/README.md) · [Main paper](https://github.com/0thernes/erdos-142-atlas/blob/10d9b27c34ae415bcbabe4fb2ee6c4de8d179141/lab/midpoint_potentials/OneGap.pdf) · [LaTeX](https://github.com/0thernes/erdos-142-atlas/blob/10d9b27c34ae415bcbabe4fb2ee6c4de8d179141/lab/midpoint_potentials/OneGap.tex) · [OneGap.lean](https://github.com/0thernes/erdos-142-atlas/blob/10d9b27c34ae415bcbabe4fb2ee6c4de8d179141/lab/midpoint_potentials/OneGap.lean) · [Adaptive.lean](https://github.com/0thernes/erdos-142-atlas/blob/10d9b27c34ae415bcbabe4fb2ee6c4de8d179141/lab/midpoint_potentials/Adaptive.lean)

**Scope of the one-sided tower.** This entry addresses [Elsholtz and Roth, Section 8(6)](https://arxiv.org/html/2611.40206v1#S8) for the recursive tower in Definition 4.7. Erdős #142 remains open. No improvement of the leading integer constant is claimed.

| Object | Status | Result |
| --- | --- | --- |
| Recursive lift | proof-checked | Given a prepared parent and a free potential bounded by R, one low strip suffices. The next budget is 2R/g + 2. Lean declarations Ramp.lift and Ramp.reuse in Tower.lean. |
| Standard tower upper bound | proof-checked | Ramp.standard_bound gives the law and height at most (4/g)(3/g)^(d−2). Ramp.standard_levels covers the full interval [1/4, 3/8]. |
| Lower-bound arithmetic | proof-checked | RampLower.contract, RampLower.iterate and RampLower.telescope establish scalar implications under their listed inequalities. |
| Matching power and volume | paper-only | For fixed d the least oscillation has order g^(1−d). The relative volume retained is at least (1−8g)^d. |
| Adaptive upper construction | proof-checked | Adaptive.adaptive checks the midpoint inequality for the product cut. Adaptive.height bounds the shifted potential by 13 + 192(n+2)/P. Adaptive.inhabited gives a retained point. The cut-volume estimate is paper-only. |
| Arbitrary measurable deletions | paper-only | Deleting at most δ from the standard T₃ requires and suffices for oscillation of order log²(1/δ)/δ as δ tends to zero. The proposed lower bound in fixed dimensions d ≥ 3 is log^(d−1)(1/δ)/δ up to a dimension-dependent constant. |
| Integer consequence | derived | For L = ln N and A = ln(1/r∞) at the standard tower rate, ln(N/r₃(N)) ≤ 2√(2AL) + O(L^(1/4)√ln L). Uses the finite transfer in the proof of Proposition 6.2. |
| Finite checks | computer-assisted | 52,416 prescribed-strip comparisons, 3,548,635 ordered triples for each of two adaptive potentials on three grids, 328,101 adaptive lower-bound comparisons. These tests do not certify the measure argument. |

The midpoint inequality uses actual representatives in the unit cube and permits equal endpoints. The adaptive result allows any measurable deletion. The lower argument uses a common random translation in each prefix, two choices of center at each dyadic scale and a telescoping sum over scales. The upper construction uses a product cutoff and either a convex perspective of the logarithm or finitely many piecewise-linear terms.

**Review priorities.** Check that the earlier prefix translations are disjoint in all coordinate scales. Check the bounded multiplicity of the inner sites and the density estimates for every possible pair of neighboring centers. The joint survival argument is separate from the deterministic midpoint inequalities.

The recursive construction passed Lean Web 4.37.0-rc2 with Mathlib. All dependency reports in OneGap.lean, Frame.lean and Adaptive.lean list only propext, Classical.choice and Quot.sound. The geometric lower bound, deletion estimates, volume and integer transfer still lack complete Lean verification. The exact source of Adaptive.lean has intrinsic content identifier `swh:1:cnt:8477984ca726a375eb8ca161a29b5242f65b1868`. The exact source of Tower.lean has intrinsic content identifier `swh:1:cnt:6d035e1774d80c15120321fa7bd06fe7ef59216a`. This identifier is a content hash. Archive ingestion remains unconfirmed.

For d ≥ 4 the order for optimal arbitrary deletions remains unresolved by this argument. The gap between the logarithmic lower bound and the prescribed-strip upper bound is a concrete next target.

## Two-state displacement and Atlas issue 6

The [Dossier replay](../lab/issue6_review/README.md) checks the submitted rate. The [Atlas study](https://github.com/0thernes/erdos-142-atlas/blob/10d9b27c34ae415bcbabe4fb2ee6c4de8d179141/lab/midpoint_potentials/ISSUE6.md) reconstructs the same witness independently. Deldor14 developed the reflected geometry. Danil Pokulevskii (555tery) submitted the displacement, grid and witness. See [the original request](https://github.com/0thernes/erdos-142-atlas/issues/6#issuecomment-7586066305).

The submitted correction of 20 gives minimum slack 4. The pure second derivative estimates can instead be combined before rounding. [Allowance.lean](https://github.com/0thernes/erdos-142-atlas/blob/10d9b27c34ae415bcbabe4fb2ee6c4de8d179141/lab/midpoint_potentials/Allowance.lean) verifies the arithmetic yielding 18 and the consequence of the ratio test at a positive node. The [integer replay](https://github.com/0thernes/erdos-142-atlas/blob/10d9b27c34ae415bcbabe4fb2ee6c4de8d179141/lab/midpoint_potentials/review6.mjs) gives a minimum rounded ratio of 580509635952/10¹² across all 4,227,201 nodes. The [second paper](https://github.com/0thernes/erdos-142-atlas/blob/10d9b27c34ae415bcbabe4fb2ee6c4de8d179141/lab/midpoint_potentials/Reflection.pdf) uses this input to derive a base-two coefficient below 2.5053671668999 with a remainder of order L^(1/4)√log L for L = log₂ N.

The [signed curvature study](../lab/two_sided_tower/README.md) gives a stronger computer-assisted lower rate of 0.580509649939320 for this same operator. The calculation above is an independent check. The depth estimate in the second paper applies to a bounded positive subeigenfunction with positive infimum, with the trim constant adjusted by the ratio of its maximum to its minimum. A spectral radius bound alone does not supply that hypothesis.

The estimate is conditional on the finite input. It concerns a folded torus distance at modulus 2^d. The raw-coordinate law used in the one-sided tower is different. The distinction matters for the integer transfer. Neither study establishes a full asymptotic for r₃. Priority is unverified.

## Reproduction

In the linked Atlas directory run `sha256sum -c SHA256SUMS`, then compare each output from `node replay.mjs`, `node adaptive.mjs`, `node probe.mjs` and `node review6.mjs` with its JSONL. The two articles and five separate Lean files are part of that study. Its proofs are external to the Dossier core theorem and assumption counts.
