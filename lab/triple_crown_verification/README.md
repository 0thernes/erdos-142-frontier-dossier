# Triple-crown verification supplements

The exact scalar and finite-path lemmas here support research on [Tao 4a](https://github.com/teorth/optimizationproblems/blob/main/constants/4a.md), [4b](https://github.com/teorth/optimizationproblems/blob/main/constants/4b.md), and [4c](https://github.com/teorth/optimizationproblems/blob/main/constants/4c.md). **They are not new bounds on all three asymptotic constants.** Erdős #142 remains open.

## Nonnegative transfer operators

For a finite state list and nonnegative integer transition multiplicities, `TransferCertificate.lean` proves the exact implication

`p * v(s) ≤ q * T(v)(s) for all s ⇒ p^n * v(s) ≤ q^n * T^n(v)(s)`.

This is an arithmetic building block for a rational Collatz–Wielandt style certificate. To translate such a certificate to a lower bound on a cap-set or square-difference constant, or an upper bound on the Behrend constant, the relevant encoding must also be injective and forbid the stated patterns. Neither property follows from a spectral inequality alone. An explicit two-state test and an invalid-rate control check the arithmetic.

## Naslund's 4b upper bound: scalar verification only

At [Naslund's pinned revision e8ef9a2](https://github.com/enaslund/sarkozy-upper-bound-0.9999875/tree/e8ef9a2c755182382f0b48b740ea5098d48fccbf), taking conservative directions for the printed Table 13 entries in the joint closing yields Theta < 31999992668181/32000000000000. The saving in the published formulation is 1814179/141970826000. `NaslundClosing.lean` and the independent Python Fraction calculation check these exact arithmetic statements, not the literature, historical root partitions, or signed middle-prime energy hypothesis. Those remain separate proof obligations of the original argument.

Holding the numerator and other parameters of the published exponent hypothetically fixed, replacing 72 slots by 16 or 12 would yield less than 5x or 7x saving respectively. These calculations provide no evidence that the Fourier comparison survives a changed slot count.

## Replay

With Python 3.12 and Elan running the pinned Lean 4.35.0 toolchain:

```sh
python3 -I -B lab/triple_crown_verification/replay.py
```

The verifier checks all 13 named dependency reports, requires standard axioms only, rejects incomplete and contaminated outputs, and independently recomputes the scalar and small recurrence tests. Credit to the underlying published and preprint sources; the supplementary analysis was AI-assisted.
