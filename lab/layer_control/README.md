# Progressions in duplicated blocks of large progression-free sets

Alexander Stephen Donahue · [ORCID](https://orcid.org/0009-0006-8168-9648) · Independent Researcher, Spokane, Washington · 17 December 2026

[Paper](paper.pdf) · [TeX](paper.tex) · [Formal estimates](Control.lean) · [Integer checks](finite.py) · [Expected results](controls.json)

[Statements.lean](Statements.lean) checks the packing inequality and the second moment estimate. The expected statements expand incidence counts and specify both error terms, diagonal bounds and off-diagonal signs. The replay asks Lean to use the original proof terms at these separately written types. These checks add no results to the theorem count.

For fixed k ≥ 3 and fixed 0 < λ ≤ 1/(4k), write w = floor(λ n). For all sufficiently large n, a single free set of size at least a positive constant times r_k(n) has many disjoint progressions after duplication at every integer width from w through w + floor(w/(1000k)). Even their projections are disjoint at each width.

This rules out a uniform small-packing assertion on that band based solely on freeness and size up to an unspecified constant. An optimizing set could behave differently. Neither a failure of doubling nor a proof of the doubling limit follows. The asymptotic problem is open in this study.

## Verification

Run `python verify.py` in the extracted directory. Use Python 3.11 or later, Git, Lean 4.35.0 and a built Mathlib checkout at revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. Set MATHLIB_DIR to that checkout and optionally set LEAN_EXE to an absolute binary path. Run `tectonic paper.tex` in a separate copy to rebuild the paper without changing the manifest payload.

The verifier checks hashes, rebuilds the file in a fresh directory, checks six dependency reports, requires failure of a false finite statement and recomputes the finite data. The fold formulas, finite incidence estimates and second-moment inequality are in Lean. The placement, modular probability calculation and asymptotic existence argument are on paper. No priority or peer review is claimed.

The first tests use an unshifted family to check uniqueness and degree counts. Exact tests on the seven-element field check variance. The last tests use the shifted final layer from the paper at k from 3 to 8, p in {2003,5003}, w = 6p and n = 4kw. Both placements and every indicated width are checked at the endpoints and midpoint of each integer q interval. These checks do not construct asymptotic optimizers.

The Mathlib revision and tracked source status are checked locally. The compiled dependency files and the installed toolchain must come from a trusted build. For an independent replay, rebuild these dependencies from the pinned sources. A successful run checks only the Lean declarations and finite controls described here.

[Companion paper on block duplication](../block_duplication/paper.pdf) · [Guide to all four studies](../../docs/INTERVAL_DOUBLING.md)
