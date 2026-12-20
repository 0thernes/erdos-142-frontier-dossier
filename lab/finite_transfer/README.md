# Finite coset transfer, skew bounds and product moments

[Working paper](FiniteTransfer.pdf) · [LaTeX](FiniteTransfer.tex) · [Lean dependencies](dependencies.json) · [Checksums](SHA256SUMS)

For integer weights on pairs of vectors over the field of five elements, an explicit correlation and a bound on translation errors force a large sum on a coset. A bound for each graph in that coset can then force a small rank parameter. The proof requires the graph bound for the same section and the same rank parameter. The paper explains where linearity and nonnegative weights enter.

This is a study of finite models for [Erdős problem 142](https://www.erdosproblems.com/142). It does not construct an interval density increment, prove a competitive codimension bound or give an asymptotic equivalent for the interval problem.

## Correction to the proposed iteration

The universal step in modules 86 and 87 requires an increase even at density one. That premise is impossible for a positive increment. A conclusion assuming it gives no bound for a progression-free set. [DensitySteps](DensitySteps.lean) proves the obstruction and the two stopping inequalities for a finite path. The path 1/4, 2/4, 4/4 witnesses that both revised hypotheses can hold. [Further state checks](OracleCases.lean) cover the specialized assumptions in 65, 66, 67, 74 and 99, with the stated eligibility conditions. These results concern the transition premises. They do not invalidate unrelated lemmas in the drafts.

## Check a claim

| Source modules | What the Lean files check | What remains separate |
| --- | --- | --- |
| 92 | [Finite differences and cyclic tests](Barrier.lean) proves the polynomial identities and the cyclic maxima 3, 4 and 4 for (5, 4), (7, 4) and (7, 5) respectively, in modulus and length order. | These maxima concern cyclic groups. |
| 117 | [Differences](Differences.lean) bounds popular differences, counts paths and proves the Ruzsa triangle inequality. | Extracting a large set with small doubling |
| 118 | [Bogolyubov](Bogolyubov.lean) proves a fourfold representation for points in an annihilator under a strict threshold. [SpectralRank](SpectralRank.lean) uses that subgroup in the conditional rank estimate. | The dimension needed for an effective iteration |
| 119 | [Graph](Graph.lean) decomposes the subgroup and its translates into fibres. | A section chosen by taking witnesses can fail to be additive. |
| 126 | [Rounds](Rounds.lean) controls the number and cumulative cost of successful steps. | The numerical hypotheses include success at each step. |
| 127 | [Transfer](Transfer.lean) passes from four shifts to a coset. A bound of D on each squared defect gives 16D for the combined shift. | The input correlation and defect budget |
| 128 and 131 | [Fibres](Fibres.lean), [GraphRank](GraphRank.lean) and [RankBudget](RankBudget.lean) sum the fibre estimates and prove the powers-of-five and powers-of-seven inequalities. | A uniform graph ceiling and the connection of the numerical rank to a particular matrix |
| 129 | [Chang](Chang.lean) gives even moments and a dimension bound for bounded, centered coordinates on a product alphabet. | Producing suitable product coordinates from a given Fourier spectrum |
| 130 | [TraceSeven](TraceSeven.lean) verifies a seven-coefficient sum of squares. [TraceForm](TraceForm.lean) bounds a quadratic form under entrywise and row hypotheses. | The affine skew estimate is proved in the paper. Character cancellation and the change of variables in that proof are not formalized here. |
| 29 and 71 | [Witnesses](Witnesses.lean) verifies a 20-point cap and three explicit finite counterexamples. | A lower witness alone does not prove optimality. The four-term count includes zero difference. |

## Reproduce

Install Python 3.12 and the toolchain named in [lean-toolchain](lean-toolchain). In this directory run

```sh
python -B verify.py
```

The script verifies file digests, rebuilds without Mathlib in an empty directory, treats warnings as failures and asks Lean for the axioms of every named public theorem in the listed sources. It checks the exact declaration names and dependency sets against the tracked report. The only permitted dependencies are `propext`, `Classical.choice` and `Quot.sound`. [The independent integer calculation](check_examples.py) checks 30 finite examples including equality and a deliberately smaller constant that fails. The examples do not replace the written argument.

To rebuild the paper, run `tectonic FiniteTransfer.tex` in a disposable copy. The PDF hash identifies this edition. A different TeX installation or timestamp can change the bytes. Use the Git commit and the accompanying digests to identify the exact sources.

## Provenance

Alexander Stephen Donahue supplied the Gemini-assisted research drafts indexed by the v55 atlas. OpenAI Codex reconstructed and revised the proofs, added the combined implications and wrote the replay checks. The module numbers identify drafts. A passing dependency report concerns the declarations in this edition only. The proofs do not certify the original draft suite or establish priority for standard tools such as Ruzsa's triangle inequality or the Bogolyubov method. The note has not been independently peer reviewed.
