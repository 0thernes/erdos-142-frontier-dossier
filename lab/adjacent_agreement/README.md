# A single analytic input for persistent adjacent gaps

**Alexander Stephen Donahue** · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)

[Supplement](Agreement.pdf) · [TeX](Agreement.tex) · [Lean](Agreement.lean) · [Axiom audit](axioms.txt) · [Source hashes](sources.sha256) · [Open input](https://github.com/0thernes/erdos-142-frontier-dossier/issues/1)

**SP-35 · derived.** The original [persistent gap selection](../adjacent_persistence/README.md) accepts two analytic estimates. The [parallel Rankin construction](../persistent_gap/README.md) proves the second in Lean. This supplement verifies that the interval maxima in the two packages agree and uses the lower estimate in the original quantitative selection theorem. The published [Kelley–Meka upper bound](https://arxiv.org/abs/2302.07211) for triples remains an explicit premise.

For any fixed $K>4096$ and any prescribed unbounded set of lengths, one index $3\le k<K$ admits arbitrarily late witnesses $L$ in that set such that for **every** $N\ge2L$,

$$r_{k+1}(N)-r_k(N)\ge\left\lfloor r_K(L)/2^{K-2}\right\rfloor.$$

The proof leaves $k$ unidentified. It does not settle the asymptotic formula in Erdős #142. The original studies retain their own theorem counts and hypotheses.

## Replay

Run the commands here with Python 3.12. The first checks the seven source hashes. The second compiles all seven modules in a fresh directory with Lean 4.35.0 and the [pinned Mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679), then checks the transcript for the four interface declarations. Supply the actual toolchain executable.

~~~sh
python -B replay.py
python -B replay.py --mathlib /path/to/mathlib4 --lean /path/to/lean
tectonic Agreement.tex
~~~

The two other study directories must remain alongside this one. The proof is a compatibility result between the two existing arguments. AI assisted with its implementation and exposition. Priority and peer review are unconfirmed.
