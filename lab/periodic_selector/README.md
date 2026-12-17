# What the proposed answer language can encode

17 December 2026 UTC · [Article](PeriodicSelector.pdf) · [LaTeX](PeriodicSelector.tex) · [Lean proof](PeriodicSelector.lean) · [Checker](replay.py)

## A precise limit on the anti-trivialization argument

The evaluator in [Formal Conjectures PR 10614](https://github.com/google-deepmind/formal-conjectures/pull/10614) can represent **every rational-valued periodic sequence on natural inputs**. More generally, it can splice any finite list of expressions according to the input residue. Its countability still precludes encoding all infinite sequences.

The [reviewer's negative-base example](https://github.com/google-deepmind/formal-conjectures/pull/10614#pullrequestreview-6381134430) uses [Mathlib's real-power convention](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Analysis/SpecialFunctions/Pow/Real.lean#L95). Combining that observation with total division gives a selector. For integers $q>0$, $a\ge0$, put

$$
W(x)=(-1)^{(x-a)/q-1/2},\qquad S(x)=1-W(x)/W(x).
$$

Here $W$ equals $\sin(\pi(x-a)/q)$. At a zero, $0/0=0$ in this evaluator, so $S=1$. Elsewhere $S=0$. Hence $S(n)$ is exactly the indicator of $n\equiv a\pmod q$. For $q=2,a=0$, arbitrarily large even and odd witnesses make $S$ a nonzero germ lacking a multiplicative inverse. This rules out interpreting the full range as a Hardy field with pointwise operations.

The [formal result](PeriodicSelector.lean) covers arbitrary moduli, the finite selection construction, its periodic rational specialization, the idempotent and the absence of any eventual reciprocal. It also checks the implication from a big-O bound with logarithmic exponent $A+1$ to the corresponding little-o bound with exponent $A$. The [OpenAI manuscript](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/build/sections/09-consequences.tex#L129-L136) supplies the cited premise on paper. The Lean implication is conditional on that premise.

The selector result concerns the semantics of the proposed grammar. It neither constructs an asymptotic formula for $r_k$ nor establishes historical priority.

## Reproduction

Run the following command from this directory with Python 3.11 or later.
The argument is a checkout of [the proposal at fca52ff4](https://github.com/0thernes/formal-conjectures/tree/fca52ff4361f70ae3352bdc49481bbb7c0127be4) with Lean 4.34.1 and its pinned Mathlib already built.

~~~sh
python -B replay.py /path/to/formal-conjectures
~~~

The checker verifies both Git revisions and extracts the original evaluator from Git blob
cbdc984be90e5097fd3d7300f6452aea60c0c751. It compiles the evaluator in a fresh directory, checks which module the companion imports and then tests the six axiom reports. Each lists only propext, Classical.choice and Quot.sound. Dependency objects are reused. This study concerns the linked proposal. It makes no claim of acceptance by the upstream project.
