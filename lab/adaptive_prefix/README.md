# Adaptive prefixes for three-term-progression-free sets

**SP-46 · Version 1.1.0 · 17 December 2026 · Unrefereed, AI-assisted mathematical research**

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID](https://orcid.org/0009-0006-8168-9648)

[Adaptive paper](Adaptive.pdf) · [TeX](Adaptive.tex) · [Companion paper](TwoBands.pdf) · [Companion TeX](TwoBands.tex) · [Replay output](verification.txt) · [Atlas question 8](https://github.com/0thernes/erdos-142-atlas/issues/8)

## The claim for review

Let $r(n)$ be the maximum size of a subset of $[0,n)$ with no nonconstant three-term arithmetic progression. Is there a single infinite such set whose lower prefix ratio exceeds one quarter?

The [six-page argument](Adaptive.pdf) proposes a positive answer. It constructs one infinite set $A$ with

$$
|A\cap[0,n)|\ \ge\ \left(\frac14+\frac{10^{-12}}{2400000\cdot 3^{1020000}}\right)r(n)
\quad(n\ge1).
$$

The gain is extremely small. The statement concerns every length and uses no regularity assumption on $r$. It does not give the optimal constant or an asymptotic formula for [Erdős problem 142](https://www.erdosproblems.com/142).

**Evidence level.** This is a written proof candidate with formal verification of selected steps. There is no end-to-end Lean declaration for the displayed inequality in this edition. Priority and external review remain unverified.

## What changes at each stage

Take a free prefix below $M$. A single interval extension inserts a length-$M$ optimum above $2M$. The alternative keeps the parts on $[2M,3M)$ and $[6M,10M)$ from a **common** translated or reflected optimum. The two pieces may interact. For example, $3M-1,6M,9M+1$ is a progression across the two intervals for $M\ge2$. Using a common optimum excludes such triples. Earlier points cannot complete a crossing triple.

Try the second extension whenever it passes the three inequalities in the section on the choice at each stage. The proof controls the surplus at the end of each stage. If this surplus became too small relative to the finite maximum, the running minimum argument and a count of poorly populated prefixes would force a successful two-interval placement at a stage that used just one. The [earlier ceiling](https://github.com/0thernes/erdos-142-frontier-dossier/tree/518f445551033b37956b4ef49e90a65b5af6136c/lab/quarter_windows) requires separate intervals with a stronger spacing condition.

### Checks that matter most

1. In the adaptive paper, the three consecutive single steps in Lemma 1 are necessary for its comparison of losses. The starting state alone does not give that estimate.
2. The refined upper bound on subinterval counts comes from a fixed earlier stage. The proof uses an error proportional to the current surplus. A relative error at the current large scale alone would not control the short prefixes.
3. The 17 candidate cells have 34 starting points to check, across two orientations. One common integer offset must work for all of them.
4. The final estimate returns from the combined quantity $P$ to the original surplus $U$ using two previous single steps. The extremal function need not be smooth.

The parallel [Atlas paired-prefix study](https://github.com/0thernes/erdos-142-atlas/tree/f9b941ce66ac05a41e738d866e401f4ecfd8adb7/lab/paired_prefix) also takes two pieces from one optimum. It gives a quarter guarantee alongside a logarithmic-density estimate and proves strict improvement under a doubling hypothesis. Here the adaptive manuscript chooses between factors 3 and 10 by a finite acceptance test. The separate factor-11 manuscript proves an estimate in every sliding window of scale indices.

## What Lean and the finite checks cover

| File | Coverage |
|---|---|
| [Uniform.lean](Uniform.lean) | Earlier list definition of the true finite optimum, elementary inequalities and ternary construction. [Pinned source](https://github.com/0thernes/erdos-142-frontier-dossier/blob/a12a28a673ce2c6ae465963b70fd560af417f0ad/lab/prefix_profiles/Uniform.lean). |
| [Bands.lean](Bands.lean), [Estimates.lean](Estimates.lean), [Infinite.lean](Infinite.lean) | Companion construction at fixed ratio 11, its unboundedness, freedom, every finite cut, and conditional improvement from a numerical endpoint hypothesis. |
| [Adaptive.lean](Adaptive.lean) | Ten checks including the single-step margin, weighted split, two-piece splice, loss estimates, cell arithmetic and final gain conversion. |
| [Packing.lean](Packing.lean) | Two proofs bounding the number of bad starts under explicit count hypotheses. |
| [Offsets.lean](Offsets.lean), [OffsetBound.lean](OffsetBound.lean) | Six additional declarations. Under explicit interval, total-count and size bounds, one offset passes all 34 tests in the two orientations. |
| [verify.py](verify.py), [controls.py](controls.py) | Clean builds, axiom checks, exact small optima, placement geometry, negative tests and rational arithmetic. |

The adaptive assembly, propagation of all size bounds, running minimum selection, connection of the offset hypotheses to the two finite optima and infinite conclusion are written mathematics. The fixed-ratio companion derives a uniform moving-window estimate from the Behrend lower bound. Its ordinary lower-limit improvement is conditional. Those fixed-ratio declarations do not establish the adaptive theorem.

## Reproduction

With Python 3.12 and elan providing Lean 4.35.0, run from this directory.

~~~sh
python -I -B -X utf8 verify.py
~~~

The script rebuilds in a temporary directory using the Lean standard library. No Mathlib or prebuilt study modules are required. The exact checks cover all optimal pairs at $M=1,2$ and 2,584 orientation and placement tests. These checks are finite. To typeset the manuscripts, run the following commands with Tectonic installed.

~~~sh
tectonic Adaptive.tex
tectonic TwoBands.tex
~~~

The PDF bytes may vary with the TeX installation. The supplied SHA-256 list identifies the distributed files.
