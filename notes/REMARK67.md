# Midpoint potentials on the Elsholtz–Roth domains

**FS67 · gap · proof-checked · external Mathlib formalization**

Alexander Stephen Donahue · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · Independent Researcher, Spokane, Washington

The [five sources](https://github.com/0thernes/erdos-142-atlas/tree/e9980cffe3a20f61b65b420c5f532d7771f943a4/lab/remark67) accompany the [Atlas transfer statement](https://github.com/0thernes/erdos-142-atlas/blob/ab59e43cc38cdfc2b77c0c1dcc4d87bd945ab9bd/lean/BEHREND_TRANSFER_STATEMENT_FIDELITY.md). They concern the pointwise law of [Elsholtz and Roth, Definition 6.1 and Remark 6.7](https://arxiv.org/html/2611.40206v1#S6).

## Exact domains

[FourSite.lean](https://github.com/0thernes/erdos-142-atlas/blob/e9980cffe3a20f61b65b420c5f532d7771f943a4/lab/remark67/FourSite.lean) proves `noE`, `noR` and `noTower`. Neither $R_\beta$ nor $T(\beta,\gamma)\cup M^*$ supports a pointwise potential under Definition 6.1. Even arbitrary real-valued functions fail. This argument uses repeated endpoints.

## Quantitative loss

Let $0\le\beta\le1/4$ and $1/4\le\gamma\le1/2$. Bound all pairwise potential differences by $M\ge0$. Put $b=1/(2048(6M+1))$.

| Domain | Necessary loss | Sufficient loss |
| --- | --- | --- |
| First floor $E(\gamma)$ | $b$ | $1/(8(M-5/4))$ for $M\ge9/4$ |
| Two planar zones of $R_\beta$ | $b$ | No matching estimate here |
| High zone of $T(\beta,\gamma)$ | $7b/32$ | No matching estimate here |

[Seam.lean](https://github.com/0thernes/erdos-142-atlas/blob/e9980cffe3a20f61b65b420c5f532d7771f943a4/lab/remark67/Seam.lean) proves the lower bounds for arbitrary deletions in outer measure. It needs only distinct endpoints, zero vertical carry and horizontal circle cost. The finite obstruction forces a large first difference along one of three vertical progressions. A family of translated copies then forces a definite deleted area. [Hinge.lean](https://github.com/0thernes/erdos-142-atlas/blob/e9980cffe3a20f61b65b420c5f532d7771f943a4/lab/remark67/Hinge.lean) proves the upper estimate by constructing a measurable potential for the original Euclidean law.

**Derived.** Taking the infimum gives order $1/M$ uniformly on the first floor. See [Seam.tex](https://github.com/0thernes/erdos-142-atlas/blob/e9980cffe3a20f61b65b420c5f532d7771f943a4/lab/remark67/Seam.tex) for the proof. The leading constant, a bound across growing tower height and the integer asymptotic in Erdős #142 remain open here.

## Audit boundary

The three standalone sources were originally checked in Lean Web with Lean 4.37.0-rc2 and Mathlib, and subsequently replayed locally (2026-12-15) under pinned `leanprover/lean4:v4.37.0-rc1` with Mathlib commit `c47f9ad906c5ec32a953f99911b446cd26dcc123` (`lab/remark67/MATHLIB_PIN.txt` in `erdos-142-atlas`), exiting 0 with strictly `[propext, Classical.choice, Quot.sound]`. These files sit outside the Dossier’s zero-Mathlib theorem count. Both manuscripts describe the AI assistance. Independent refereeing is outstanding.

The intrinsic source identifier is `swh:1:rev:e9980cffe3a20f61b65b420c5f532d7771f943a4`. It identifies the Git revision independently of any archive visit. [DOI 10.5281/zenodo.24851292](https://doi.org/10.5281/zenodo.24851292) covers the earlier Dossier v2.1.2.

## Higher floors

[One-sided potentials and adaptive cuts](ONE_SIDED_POTENTIALS.md) continues the first-floor argument. It separates the formal upper constructions from the paper-only lower bounds for arbitrary measurable deletions.
