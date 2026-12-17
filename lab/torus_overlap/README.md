# Sharp overlap tests for 163 points on the 21-grid

**Update of 17 December 2026.** The [subsequent computation](../torus55/README.md) excludes all 19, 18, 18 triples and improves the area bound to $18/49$. The text below records the earlier result.

[Paper](Overlap.pdf) · [LaTeX](Overlap.tex) · [Lean](Overlap.lean) · [Independent check](check.py) · [Dossier issue 4](https://github.com/0thernes/erdos-142-frontier-dossier/issues/4)

For a candidate **global** extremizer, align the three fibre masks in common coordinates. The [rigidity lemma](https://github.com/0thernes/erdos-142-frontier-dossier/blob/6c80767c0831aa3b48347e3eda83a9c0261ae8f3/lab/torus7/Rigidity.lean) gives two possible size profiles. Some line of sizes 19, 18, 18 must satisfy the corresponding test.

| Sizes among the nine fibres | Relevant lines | Upper bound on the smallest union | Scores of a sharp example |
|---|---:|---:|---|
| One 19, eight 18s | 4 | **41** | 14, 13, 13, 14 |
| Two 19s, one 17, six 18s | 6 | **45** | 10, 10, 10, 10, 10, 10 |

A score counts sites occupied in exactly two of the three fibres. On each line the score plus the union size is 55, because three occupied labels at one site would form a line of permanent midpoints. The examples prove optimality under these vertical constraints alone. Neither example asserts reducibility.

To use the result for exclusion, it suffices to rule out reducible triples with `(A | B | C).bit_count() <= 45` in shared coordinates. The stronger cutoff 41 applies to the first profile. The conclusion is existential over lines. **Do not apply these cutoffs to reject arbitrary stand-alone triples in issue 4.** The bound on the 21-grid remains 163.

## Reproduction

Run from this directory with Lean 4.35.0 and Python 3.10 or later.

```sh
lean Overlap.lean
python check.py
tectonic -X compile Overlap.tex
```

Lean checks two local inequalities over nine Boolean variables, the weighted summation, the four- and six-way disjunctions, and explicit examples. The script reconstructs the twelve lines by modular addition and checks both sets of examples directly from the Lean source. No solver or Mathlib installation is required. The geometry connecting these normalized profiles to deletion orders is explained in the paper.

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID](https://orcid.org/0009-0006-8168-9648). AI-assisted, unrefereed. No claim of priority or solution to Erdős #142.
