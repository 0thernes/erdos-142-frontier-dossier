# Counting near misses in progression-free sets

**Research draft · 17 December 2026 · Alexander Stephen Donahue**

Independent Researcher, Spokane, Washington · [ORCID](https://orcid.org/0009-0006-8168-9648)

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean](Layers.lean) · [Finite table](finite.tsv) · [Reproduction](verify.py)

[Statements.lean](Statements.lean) checks the partition bound and the interval comparison. The expected statements expand the definition of a progression edge and both weighted sums, with the restrictions on the weights made explicit. The replay asks Lean to use the original proof terms at these separately written types. These checks add no results to the theorem count.

For a hypergraph H without edges of size zero or one, let I(z) count its independent sets with a factor z per site. Let P(z,q) count all sets with a further factor q per edge they contain. Theorem 1 proves

$$I(z)\le P(z,q)\le\prod_{0\le j<|V|}I(zq^j)$$

for nonnegative z and q between zero and one. The proof removes a largest independent subset and counts edges forced by the remaining sites. Lean checks both inequalities and the specialization to k-term progressions on every finite interval.

## What follows on paper

* If a set may contain s forbidden progressions, where 1 ≤ s ≤ r and r is the extremal size, the extra log count is at most $s\log(r/s)+O_k(s\sqrt{\log(\mathrm{e}r/s)})$.
* Remove each progression constraint independently with probability p. The expected maximum is between r and $r(1+O_k(1/\log(1/p)))$ uniformly as p tends to zero.
* Section 4 expresses the doubling deficit to controlled error using the cost of progressions crossing the midpoint. Section 5 constructs nested hypergraphs where the single-interval estimates hold but doubling fails. The unconditional doubling limit and the full asymptotic formula for Erdős 142 remain open.

The analytic estimates use the [Campos and Samotij container theorem](https://arxiv.org/abs/2408.06617) and an adaptation of [Morris, Ortega and Rué, Section 5](https://arxiv.org/abs/2607.17746). They have not been formalized. AI-assisted, unrefereed research. Priority has not been evaluated.

## Replay

The full replay needs Python 3.10 or later, Git, Lean 4.35.0 and a built [Mathlib checkout at revision 56a005855ea17e0b0958f73ec801ae140b0a1679](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) with matching dependencies. Use a writable directory and preserve the supplied bytes.

Set MATHLIB_DIR to the Mathlib repository root. If using a binary outside the default Lean installation, set LEAN_EXE to its absolute filename. Run the following command from this directory.

```text
python -B verify.py
```

This checks hashes, the Lean and Mathlib versions, fresh compilation with warnings treated as errors, seven dependency reports, a false finite claim and exact enumeration. The script never fetches dependencies or writes to Mathlib. The separate finite checks use only Python.

```text
python -B finite.py
```

The Python program independently generates progressions two ways. It checks every subset up to n=16 for k=3 through 6, including the empty interval. Exact rational tests cover the product inequality, split comparison and edge deletion. A one-edge example rejects a faster proposed geometric decay. Build the paper with `tectonic paper.tex` in a scratch copy. TeX timestamps can change PDF bytes.

The Mathlib revision and tracked source status are checked locally. The compiled dependency files and the installed toolchain must come from a trusted build. For an independent replay, rebuild these dependencies from the pinned sources. A successful run checks only the Lean declarations and finite controls described here.

[Guide to all four studies](../../docs/INTERVAL_DOUBLING.md)
