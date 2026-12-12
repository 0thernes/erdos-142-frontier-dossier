# When do the four interval maxima agree?

**Proof-checked · Alexander Stephen Donahue** · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)

[Lean source](IntervalModels.lean) · [Dependencies](axioms.txt) · [Replay](replay.py) · [Dossier issue 3](https://github.com/0thernes/erdos-142-frontier-dossier/issues/3)

For natural numbers $k,n$, **IntervalModels.agreement_iff** proves that the following four maximum sizes agree exactly when $n=0$ or $k\ge2$.

| Model on $[0,n)$ | Extremal function |
| --- | --- |
| [Boolean membership](../uniform_doubling/Doubling.lean) | UniformDoubling.r |
| [Supported predicate](../five_thirds/Envelope.lean) | RationalGrowth.r |
| [Supported predicate](../interval_growth/IntervalGrowth.lean) | IntervalGrowth.r |
| [Finite subsets](../power_residual/Interval.lean) | Defect142.rk |

**Proof.** Filter the first $n$ integers by the predicate or Boolean value. Induction on $n$ identifies the resulting cardinality with each recursive count. The filter removes all Boolean values outside the interval. A supported predicate already vanishes there. For $k\ge2$ all four tests forbid the same positive-step progression. A maximizer therefore gives a finite admissible set with unchanged size. Conversely the characteristic function of any such set gives each of the other three representations, preserving size. Taking the two inequalities proves equality, including the empty interval.

The boundary matters. For $k=0,1$ both supported predicate tests allow every point. For $k=1$ the finite-subset test excludes every nonempty set. For $k=0$ the empty progression is present vacuously in every set, and the natural-number supremum over the empty admissible family is zero. Thus for positive $n$ the four values cannot all agree.

**IntervalModels.bounds** transports the nine dilation inequalities for $k\ge3$ to the finite-subset supremum used in the [power residual](../power_residual/README.md) and [two-power study](../order_criterion/README.md). The sharp doubling constant and Erdős #142 remain open.

## Replay

From this directory with Python 3.10 or later and a clean built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) and its Lake dependencies, run

    python replay.py --mathlib /path/to/mathlib4

Use elan or pass `--lean /path/to/lean` for Lean 4.35.0. The script checks the four source hashes and builds in a fresh directory. It copies the five-thirds Envelope file as FiveThirds.lean without changing its bytes, avoiding a collision with the other Envelope file. All 28 reports must match, including five for this bridge. The imported modules sometimes print Classical.choice as choice inside an open namespace. This is a separate Mathlib verification with AI assistance.
