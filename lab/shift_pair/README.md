# A two-width obstruction for nearly maximum three-term progression-free sets

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID](https://orcid.org/0009-0006-8168-9648) · Research draft, 17 December 2026

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean](ShiftPair.lean) · [Finite checks](check.py) · [Expected data](checks.json)

[Statements.lean](Statements.lean) checks the short union and deletion inequalities. The expected statements expand the step condition and both offset restrictions, including repeated labels, and retain the shared Triangle count and rank. The replay asks Lean to use the original proof terms at these separately written types. These checks add no results to the theorem count.

For three terms, a free set with at least seven eighths of the maximum size forces a packing of at least r₃(n)/64 actual progressions with disjoint projected supports in one of the four indicated lifts at every base width b ≤ n/54. The width can be b or 2b, with offset zero or the integer part of half the chosen width. This does not force a loss in the doubling ratio. The proof still allows a sparse exceptional width or offset.

The binary translate argument, the short union bound, subadditivity and the loss estimate are checked in Lean. The passage from covers to packings and the lift argument are on paper. The Python controls exhaust the reported finite ranges. Neither asymptotic target in Erdős 142 is resolved.

Run `python verify.py` from this folder with Python 3.11 or newer and Lean 4.35.0 on PATH or set LEAN_EXE to an absolute executable path. No Mathlib installation is needed. The verifier checks the manifest, isolates the sources, compiles with warnings treated as errors, inspects eight dependency reports and recomputes the finite data. Run `tectonic paper.tex` separately in a copy to preserve the PDF hash.

[Triangle.lean](Triangle.lean) is an unchanged dependency from the [Frontier Dossier](https://github.com/0thernes/erdos-142-frontier-dossier/blob/48bfac2acbdcc58f659a32b6af011b0de89f9b15/lab/triangle_criterion/Triangle.lean). Its [license](LICENSE) and [upstream notices](THIRD_PARTY_NOTICES.md) accompany the source. AI-assisted draft, unrefereed.

[Companion paper on block duplication](../block_duplication/paper.pdf) · [Guide to all four studies](../../docs/INTERVAL_DOUBLING.md)
