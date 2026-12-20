# Uniform prefixes and the interval maximum

**12 December 2026 · Research guide · Triple case updated 20 December 2026**

Erdős [problem 142](https://www.erdosproblems.com/142) asks for an asymptotic formula at fixed progression length. This edition investigates a different quantifier in the same extremal problem. Each prefix of one infinite set must preserve every earlier membership decision.

| Question | Current evidence | Remaining work |
|---|---|---|
| Can one set retain a positive fraction even when the prime estimate is vacuous? | [Complete blocks](../lab/short_blocks/README.md) guarantee 1/3 for $k\ge5$, 2/5 for $k\ge6$, 1/2 for $k\ge7$ and 2/3 for $k\ge11$. | Improve the unrestricted fraction without imposing the same gaps. |
| What would convergence at the ends of those gaps imply? | [Convergence criterion](../lab/short_blocks/ShortLimit.lean) identifies it with dyadic doubling for the chosen set and parameter. | Determine whether the doubling limit holds at every sufficiently large scale. |
| Can one set approximate every prefix as the forbidden length grows? | [Uniform prefix theorem](../lab/uniform_prefix/UniformPrefix.lean) gives an explicit finite error for every prime below the forbidden length, starting at five. | Improve the leading constant four without the prescribed gaps. |
| Can the loss always be smaller than order 1/k? | [Two-prefix obstruction](../lab/uniform_prefix/Obstruction.lean) and [matching witness](../lab/uniform_prefix/Attain.lean) give the exact minimum worst loss on that pair for k congruent to 3 modulo 6, starting at 9. | Find the optimal unrestricted coefficient or show how it varies with k. |
| What changes if the first finitely many lengths are ignored? | [The paper](../lab/uniform_prefix/Paper.pdf) proves that the specified gaps force a late loss of at least 4/(k+1). | The two-prefix obstruction alone gives no conclusion for the unrestricted limiting problem. |
| How regular is the finite maximum itself? | [Oscillation and all shorter lengths](../lab/dyadic_regularity/README.md) control all but a sparse set of scales. | Eliminate sparse exceptions for the true maximum and determine a main term. |
| Can an infinite triple-free set beat one quarter? | [The strict quarter theorem](https://github.com/0thernes/erdos-142-atlas/tree/55c7981d9144c6d05a0a051f758d0a3d0f1f859c/lab/strict_quarter) guarantees $1/4+1/(4q)$ at every positive length for one fixed integer $q>0$. A [different construction](../lab/prefix_profiles/README.md) achieves limsup one. | Determine the optimal liminf for triples. |
| How strong is the external Behrend evidence? | [Independent finite verification](../lab/issue6_review/README.md) records the scope of the numerical check of the latest comparator in [Atlas issue 6](https://github.com/0thernes/erdos-142-atlas/issues/6). | Check the geometric deduction and transfer separately. |

## Verification

From the repository root, run the following command with Python and Lean 4.35.0 available. It rechecks the finite enumeration and all nine modules in a fresh directory. The two prime comparison modules come from the [scale growth study](../lab/scale_growth/README.md). This replay is separate from the historical core suites.

~~~sh
python -B lab/uniform_prefix/replay.py
~~~

The separate [complete-block study](../lab/short_blocks/ShortBlocks.pdf) has a seven-module core. Four further modules use the [Mathlib sphere bound and real lower limit](../lab/short_blocks/ExactLimit.lean) to prove the exact fraction for the prescribed gaps. For any requested accuracy, one can choose arbitrarily large common lengths where no competitor respecting the gaps exceeds the target by more than that accuracy. See the [setup and pinned dependency](../lab/short_blocks/README.md) before running the second command.

~~~sh
python -B lab/short_blocks/replay.py
python -B lab/short_blocks/replay.py --mathlib /path/to/mathlib4
~~~

The [21-target audit](../lab/dyadic_regularity/ROADMAP.md) distinguishes the exact finite answers, refutations and conditional or open cases. The preprints are AI-assisted and unrefereed. The [Atlas](https://github.com/0thernes/erdos-142-atlas) and [Frontier Dossier](https://github.com/0thernes/erdos-142-frontier-dossier) share these study files.

## Independent replay in GitHub Actions

The [workflow](../.github/workflows/uniform-prefix.yml) runs separate jobs for the nine Lean modules and for the finite arithmetic in Atlas issue 6. It checks the study hashes, compiles the Lean sources with warnings promoted to errors, replays the kernel, builds the C++ witness generator with signed overflow traps, and compares the Python results with the recorded margins. [View runs](https://github.com/0thernes/erdos-142-frontier-dossier/actions/workflows/uniform-prefix.yml).

For the same two-state construction see the [exact endpoint check](https://github.com/0thernes/erdos-142-atlas/tree/22761ad793fe50fea969b69373eda9d3f25d2b8a/lab/behrend_issue6_exact) and [analytic review](https://github.com/0thernes/erdos-142-atlas/tree/c94c01bd081488fee1f607f4fe1169db1a5713dd/lab/reflection_transfer). Exact endpoint integration combines the two branches before comparison. The present checker rounds the endpoints inward and rounds each integral down separately. This explains why the two minimum margins differ.

Open questions on [infinite sets avoiding triples](https://github.com/0thernes/erdos-142-atlas/issues/8) and [pointwise regularity](https://github.com/0thernes/erdos-142-atlas/issues/9) are tracked separately.
