# Exact sizes on one interval from a sharper Fourier comparison

Alexander Stephen Donahue · [ORCID](https://orcid.org/0009-0006-8168-9648) · Study 1.0.0

[Four-page paper](FourierDirect.pdf) · [TeX source](FourierDirect.tex) · [Dependency reports](axioms.txt) · [Source hashes](inputs.sha256) · [Finite checks](finite_check.py)

## Result

**Paper proof.** For an integer $r\ge1$ put $R=2r$ and take the original Fourier density $p=1/(4C_R^2)$ defined in the paper. On $N\ge1$ points of an odd-prime vector space, the order-$r$ Boolean union-moment relaxation for avoiding nonconstant triples admits every integer size through $\max(1,\lfloor pN/4\rfloor)$. This also works on the original interval for any fixed progression length at least three. The moments through degree $2r$ are nonnegative and obey the cardinality identities below degree $2r$.

The previous direct calculation used $pN/9$. Keeping the same $p$ gives a factor $9/4$ before rounding. The density parameter is very small. For fixed order this still gives a linear lower bound of $pN/8$ on the maximum feasible size, even after imposing the exact cardinality equations. The relaxation does not certify a corresponding progression-free set. Erdős #142 remains open.

## What Lean checks

| File | Verified statement |
|---|---|
| [MaskComparison](Comparison/MaskComparison.lean) | The two-sided bound $5Q/6\le Q_*\le7Q/6$ for the actual Fourier profile on active rows. Panels with either free tuple empty vanish. The proof includes arbitrary input after projection onto active rows. |
| [ExternalSlot](ExternalSlot.lean) | A nonzero external frequency coefficient gives an isometry and the adjoint contraction. Counting measure on points and probability measure on frequencies are essential. |
| [Rejection](Rejection.lean) | The extraction estimate for one term, its extension to mixtures of different lengths and the summation over overlap levels. |
| [Assembly](Assembly.lean) | For the actual rejected coefficients, the explicit representation `HasExpansion` implies $\sum_i Q(h_i)\le U_R C_R Q(g)$. |
| [Budget](Budget.lean) | The $pN/4$ numerical implication, the large-size constants and the small-size inequality used by the greedy proof. |

The representation in Section 3 uses inclusion–exclusion and profile expansion. It is proved in the paper. Lean still needs the construction of `HasExpansion` and the complete assembly of localization and interval transfer. The [earlier comparison and extraction sources](https://github.com/0thernes/erdos-142-atlas/tree/9351da89595b13fb3c25e382adaa3904d17d7ccf/lab/omni_unconditional_lasserre/UnconditionalLasserre) supply the underlying six modules. The proof uses their source under Lean 4.35.0. The prior Atlas development targeted Lean 4.34.1.

## Replay

The [exact-size workflow](../../.github/workflows/exact-size.yml) fetches the six pinned Atlas inputs, rebuilds these eleven sources, and checks the complete transcript. The remaining algebraic construction is tracked in [issue 15](https://github.com/0thernes/erdos-142-frontier-dossier/issues/15).

Use Python 3.10 or later, Git, Lean 4.35.0 and a built Mathlib checkout at `56a005855ea17e0b0958f73ec801ae140b0a1679`. Pass the path to the six Atlas sources in the linked directory. They are also in the local replay package. Run from this study directory.

~~~sh
python -I -B finite_check.py
python -I -B verify.py --mathlib /path/to/mathlib4 --base /path/to/UnconditionalLasserre
tectonic FourierDirect.tex
~~~

The [replay script](verify.py) hashes all eleven inputs before compilation, builds into an empty directory and checks the fifteen printed dependency reports. The finite tests use exact integer or rational arithmetic. They check individual identities and the numerical margin. They cannot certify the general theorem or a claim of priority.
