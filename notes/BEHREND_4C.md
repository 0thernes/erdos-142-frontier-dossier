# Behrend 4c · Comparison and continuous transfer

[Atlas proofs and replay](https://github.com/0thernes/erdos-142-atlas/tree/43d018d21d7704491c9089362ff3cfeacf595e7e/lab/behrend_4c) · [Manuscript](https://github.com/0thernes/erdos-142-atlas/blob/43d018d21d7704491c9089362ff3cfeacf595e7e/lab/behrend_4c/paper.pdf) · [Five-stage work in this dossier](../lab/behrend_depth5/README.md)

**11 December 2026** · Alexander Stephen Donahue and the collaborative Erdős #142 Atlas project, with assistance from Codex agents. This addendum leaves the dossier's original zero-Mathlib Lean suite and finite data unchanged. Erdős #142 remains open.

## What the comparison establishes

Two integer implementations checked a lower growth rate of **0.5603029834** for the six-stage side tower and an upper rate of **0.560302961** for the specific published cuts of [Reid Ryo Kawane v4](https://doi.org/10.5281/zenodo.25081227). This gives an absolute gap of at least 0.0000000224 between those two volume recurrences (AS4CB1). The upper bound leaves other depth-four cuts open.

The parallel five-stage profile certifies 0.5603029833. The first six-stage calculation certified 0.560302983. A finer profile on the same six-stage cuts raised the certificate by 0.0000000004. The two lower certificates alone cannot rank the actual growth rates of the five- and six-stage schedules.

The proposed integer consequence (AS4CB2) uses $C=\sqrt{8\log_2(1/λ)}$. It would give $C<2.585685086003$ in base two and $C\sqrt{\ln 2}<2.152724041354$ in natural logs. This application awaits outside review. The [4c catalogue](https://teorth.github.io/optimizationproblems/constants/4c.html) lists Kawane’s 2.5856858564 and [Alexander LaVerdi’s](https://github.com/alexanderlvdi/baku-verified-results/tree/c46e51b3626e2715a30a9e473239b3e1e921883b/17-behrend-apex-notch-25857) 2.5857265253 with asterisks. The [review of Kawane](https://www.erdosproblemaday.com/submission/rcdd3p) specifies its scope.

The older conditional natural-log coefficient below 2.15549 belongs to the Atlas’s [Paper 15](https://github.com/0thernes/erdos-142-atlas/blob/43d018d21d7704491c9089362ff3cfeacf595e7e/papers/journal/paper15-multispecies-towers-and-subkrawtchouk-sos/main.tex). Its rate 0.559472 gives $\sqrt{8\ln(1/0.559472)}=2.15548008047\ldots$. Entry S79 compares this coefficient with LaVerdi’s. The [original assumptions](https://github.com/0thernes/erdos-142-atlas/blob/43d018d21d7704491c9089362ff3cfeacf595e7e/lean/BEHREND_TRANSFER_STATEMENT_FIDELITY.md) explain the conditional label.

## How to audit it

The Atlas’s [Lean interval theorem](https://github.com/0thernes/erdos-142-atlas/blob/43d018d21d7704491c9089362ff3cfeacf595e7e/lab/behrend_4c/GreenWolfAsymptotic.lean) proves the asymptotic integer lower bound from a measurable torus block with a bounded potential. [TowerLimit](https://github.com/0thernes/erdos-142-atlas/blob/43d018d21d7704491c9089362ff3cfeacf595e7e/lab/behrend_4c/TowerLimit.lean) allows arbitrarily large dimensions at rates approaching the target. The formalization includes Haar measure, potential slicing, product amplification, integer rounding and an unconditional classical half-circle example.

In the linked Atlas directory, run `python independent.py` for the frozen profiles or `node certify.cjs` to regenerate witnesses and test the signed inequalities. The second implementation uses quadratic extrema and a cubic primitive. Both were developed within this project. Outside review should examine the geometric induction and the link from the checked inequalities to the volume bound. No end-to-end Lean proof of the six-stage coefficient or claim of priority is made.

## Quantitative two-state transfer

The [issue 6 follow-up](ONE_SIDED_POTENTIALS.md) checks the same witness at a tighter rate and uses a weighted norm to control the depth dependence. Its operator lies outside the fixed affine comparison.
