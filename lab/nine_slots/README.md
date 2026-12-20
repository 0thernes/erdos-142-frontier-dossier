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

[The separate reduction](NineCover.lean) and `nineOfTwoOutputs` in [Double.lean](Double.lean) specify a sufficient condition for the stronger endpoint. The [base-25 construction](obstruction/README.md) disproves `TwoOutputs 3 4 7 C 1` for every absolute constant. The paper above preserves the earlier question. The [blocking construction](geometry/README.md) also gives a nine-term progression-free set with a slice that passes the averaging test and violates the proposed estimate by an arbitrarily large factor. Each pivot has just two targets. Other slices could work, and the saturation endpoint remains open. The unconditional theorem uses `TwoOutputs 3 14 27 loss 1`.

## Reproduction

Use Python 3.10 or later, elan and the pinned Lean toolchain. Keep the sibling source directories in place. From the directory containing this guide run

```sh
elan toolchain install leanprover/lean4:v4.35.0
python -B replay.py
```

The replay verifies file hashes, compiles 19 modules with warnings treated as errors, checks 12 dependency reports, invokes the Lean kernel checker and runs [the independent integer and rational diagnostics](test_seven.py). To run just the diagnostics use `python -B test_seven.py`. They cover the ranks, 24 single-site mutations, a changed target and all 1,048,575 subsets across $0\le N\le19$. Among 340 saturated sets, 19 need a central witness for at least one excluded point.

The proof uses the projection iteration of [Katz and Tao](https://arxiv.org/abs/math/0102135) and the [signed study](https://github.com/0thernes/erdos-142-frontier-dossier/releases/tag/signed-slots-v1.0.1). The proof status is local formal verification. No peer review or priority is claimed. OpenAI Codex assisted with the search, formalization, tests and writing.
