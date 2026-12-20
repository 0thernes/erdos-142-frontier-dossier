# Two injective outputs do not suffice

[Paper](Barrier.pdf) · [TeX](Barrier.tex) · [Lean components](Barrier.lean) · [Exact checker](check.py) · [Issue 10](https://github.com/0thernes/erdos-142-frontier-dossier/issues/10#issuecomment-7822719907)

For the auxiliary family in `TwoOutputs 3 4 7 C 1`, let $w$ count rows and $t$ count the union of the four data projections. A chain of digit vectors in base 25 gives

$$
w^4/t^7 > 2^{401L-67173}
$$

for every positive integer $L$. Hence no absolute $C$ works. This rules out one route to the stronger bound. The original question about maximal nine-term progression-free sets remains open. The proved exponent $27/47$ is unchanged.

The [pivot and strict comparison](Barrier.lean) have separate statements. `pivotInj` recovers both bounded-digit words from the pivot. `gapStrict` assumes the strict lower bound on the number of rows and the upper bound on the data. The paper supplies these counting arguments. The [blocking example](../geometry/README.md) uses the pivot result.

## Verification

The paper proves the construction by counting the choices for each next vector with specified digit counts. The Lean file checks the factorial bounds, both word injections, the projection identities and the exponent arithmetic. The general counting argument and assembly of the counterexample are written mathematics. A full formalization of the counterexample is outstanding.

From this directory with Python 3.10+, elan and Lean 4.35.0 installed, run

```sh
python -B replay.py
```

The replay checks hashes, compiles the Lean declarations, verifies the dependency reports, runs the kernel checker and executes the independent tests. The tests compare factorials with products of binomial coefficients. They also check the two output maps on all 16,275 digit pairs of widths one through three.

The [original manuscript](https://github.com/0thernes/erdos-142-frontier-dossier/blob/cb6b09936f9275368d11b5d59f021cbafc850ac1/lab/nine_slots/Nine.pdf) records the hypothesis before this construction. No priority or peer review is claimed.
