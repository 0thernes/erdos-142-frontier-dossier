# Bernoulli symmetric layers

[Paper](Layers.pdf) · [LaTeX](Layers.tex) · [Basis](Basis.lean) · [Layer calculation](Jacobi.lean) · [Earlier scalar bound](../sharp_copies/Window.lean)

This companion uses the independent product law on Boolean functions on a finite set. The parameter lies strictly between zero and one. Each centered monomial is a product of standardized bits and the inner product is an explicit finite sum with the Bernoulli weights.

## Checked and written steps

[Lean dependency reports](axioms.txt) cover the product basis, two local multiplication rules, orthogonality of the normalized layers and the unnormalized matrix entries. The square-root simplification and the assembly of the alternating test vector are written arguments. The [scalar window theorem](../sharp_copies/Window.lean) is a separate check.

## Replay

For a clean build of all three inputs and an exact comparison of the five reports, run the following command from this folder. The verifier checks the [scalar input digest](window.sha256) and the pinned Mathlib revision.

~~~sh
python -I -B verify.py --mathlib /path/to/mathlib4
~~~

### Manual inspection

Use Lean 4.35.0 with Mathlib at 56a005855ea17e0b0958f73ec801ae140b0a1679. From a Mathlib environment, place the three input files in one directory on LEAN_PATH. Use [Window.lean](../sharp_copies/Window.lean) from the sibling study. Run the following in the input directory.

~~~sh
lean -j1 -o Window.olean Window.lean
lean -j1 -o Basis.olean Basis.lean
lean -j1 -o Jacobi.olean Jacobi.lean
tectonic Layers.tex
~~~
