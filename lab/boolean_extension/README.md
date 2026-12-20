# From truncated Boolean moments to exact layers

[Lean source](BooleanExtension.lean) · [Paper](BooleanExtension.pdf) · [TeX](BooleanExtension.tex) · [Replay](verify.py)

The order-`d` union table has rows and columns of size at most `d`. Only entries through size `2d` are read. For the product theorem use `d = 2r`, hence input moments through `4r`. Missing moments above the cutoff are set to zero. The constructed weights can be negative.

* `inversion`, `mass`, `cardinality` and `support` recover the supplied moments, mass, mean and forbidden-support constraint.
* `coordinates` groups all monomials by support, including repeated coordinates. `quadratic` and `positive` pass matrix positivity to all syntactic polynomials of the prescribed degree.
* `table_layer` applies the [signed product theorem](https://github.com/0thernes/erdos-142-frontier-dossier/tree/a12a28a673ce2c6ae465963b70fd560af417f0ad/lab/sharp_copies_product) directly to truncated input. Under the stated hypotheses this gives an exact layer on disjoint copies.
* `shifted_inversion`, `table_localized` and `interval_table` give a separate route on the original interval. It requires the positive semidefinite union matrix of the shifted moments through row degree `2r-1`. Proving this for the masked Fourier law is a separate problem.

## Replay with Lean 4.35.0

Use Python 3.10 or later, Git, the Dossier lab tree at the revision linked above, and a built Mathlib checkout at `56a005855ea17e0b0958f73ec801ae140b0a1679`. From this directory run

~~~sh
python -I -B verify.py --mathlib /path/to/mathlib4 --lean /path/to/lean --lab /path/to/erdos-142-frontier-dossier/lab
tectonic BooleanExtension.tex
~~~

Without `--cache` the script checks the Dossier input hashes and builds 16 modules in a fresh temporary folder. For a quicker run, add `--cache /path/to/product-oleans` containing the 15 previously built dependencies. The latter trusts the compiled imports. Both routes compile the extension using a single worker and treat warnings as errors. The verifier expects 12 axiom reports with only `propext`, `Classical.choice` and `Quot.sound`. No unconditional Fourier estimate or solution of Erdős 142 follows.
