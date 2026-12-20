# A seven-pair bound for nine-term progression saturation

**Alexander Stephen Donahue** · Independent Researcher, Spokane, WA, USA · [ORCID](https://orcid.org/0009-0006-8168-9648)

[Paper](Nine.pdf) · [LaTeX](Nine.tex) · [Main theorem](Finish.lean) · [Decoder](Seven.lean) · [Replay](replay.py) · [Open question](https://github.com/0thernes/erdos-142-frontier-dossier/issues/10)

Let $A$ be an inclusion-maximal subset of $\{0,\ldots,N-1\}$ containing no nonconstant nine-term arithmetic progression. With $m=|A|$, the Lean theorem `SlotBound.Lift.Nine.nine` gives

$$
(N+4m)^{27}\le 5^{27}m^{47}.
$$

This raises the earlier project exponent $4/7$ by $1/329$. The remaining gap to $7/12$ is $5/564$. This result concerns the minimum size of a maximal set. The asymptotic maximum in [Erdős #142](https://www.erdosproblems.com/142) remains open.

## Where the saving comes from

1. [Double.lean](Double.lean) groups pairs around an occupied site next to the missing centre. On one slice, the projections at $-3,-2,2,3$ are small, and both outputs at $1,-1$ are injective.
2. [Count.lean](Count.lean) counts walks of seven ordered pairs with six prescribed label equalities. Repetitions are allowed.
3. [Seven.lean](Seven.lean) stores eight occupied entries. Their differences leave one scalar parameter. The last target is independent of this parameter. Output injectivity then fixes the parameter. Only the output at $1$ is needed in this step.
4. [Finish.lean](Finish.lean) transfers the inner bound with powers $(14,27)$ to the central bound with powers $(54,94)$ and handles the other four positions by the earlier radius-four theorem.

[The separate reduction](NineCover.lean) and `nineOfTwoOutputs` in [Double.lean](Double.lean) specify a sufficient condition for the stronger endpoint. The [base-25 construction](obstruction/README.md) disproves `TwoOutputs 3 4 7 C 1` for every absolute constant. The revised paper explains why that route fails. The [original PDF](https://github.com/0thernes/erdos-142-frontier-dossier/blob/cb6b09936f9275368d11b5d59f021cbafc850ac1/lab/nine_slots/Nine.pdf) predates the disproof. The [blocking construction](geometry/README.md) also gives a nine-term progression-free set with a slice that passes the averaging test and violates the proposed estimate by an arbitrarily large factor. Each pivot has just two targets. Other slices could work, and the saturation endpoint remains open. The unconditional theorem uses `TwoOutputs 3 14 27 loss 1`.

## What the verification covers

| Claim | Where to inspect it | Scope |
|---|---|---|
| Central bound and saturation inequality | [Finish.lean](Finish.lean) | `middleExact` proves the central estimate, including empty data. `nine` proves the saturation inequality. A separate compile check expands the hypotheses on the interval. |
| Failure of the proposed two-output estimate | [Paper](obstruction/Barrier.pdf) and [six component checks](obstruction/Barrier.lean) | Lean covers the factorial comparisons, both outputs, the pivot, the site identities and exponent bounds. Counting the chains and assembling the example are written arguments. |
| A slice passing the averaging test can fail the power bound | [Paper](geometry/Geometry.pdf) and [eight component checks](geometry/Geometry.lean) | The product and counting arguments are on paper. The example has two targets per pivot. It leaves open both the choice of a different slice and the bound for maximal sets. |

## Reproduction

Use Python 3.10 or later, elan and the pinned Lean toolchain. Keep the sibling source directories in place. From the directory containing this guide run

```sh
elan toolchain install leanprover/lean4:v4.35.0
python -B test_integrity.py
python -B replay.py
python -B obstruction/replay.py
python -B geometry/replay.py
```

[Integrity tests](test_integrity.py) remove each required manifest entry in turn and exercise altered sources, a changed toolchain and the superseded claim. The hashes detect changes against the checked-out manifest. Record the Git commit to identify the edition. The wording test checks the source of the paper. Mathematical verification is separate.

The main replay verifies file hashes, compiles 19 modules with warnings treated as errors, checks 13 dependency reports, invokes the Lean kernel checker and runs [the independent integer and rational diagnostics](test_seven.py). To run just the diagnostics use `python -B test_seven.py`. They cover the ranks, 24 single-site mutations, a changed target and all 1,048,575 subsets across $0\le N\le19$. Among 340 saturated sets, 19 need a central witness for at least one excluded point.

The proof uses the projection iteration of [Katz and Tao](https://arxiv.org/abs/math/0102135) and the [signed study](https://github.com/0thernes/erdos-142-frontier-dossier/releases/tag/signed-slots-v1.0.1). The proof status is local formal verification. No peer review or priority is claimed. OpenAI Codex assisted with the search, formalization, tests and writing.
