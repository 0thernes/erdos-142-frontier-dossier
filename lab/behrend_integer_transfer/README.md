# Machine-Checked End-to-End Integer Transfers for 3-AP-Free Sets (`behrend_integer_transfer`)

**Author:** Alexander Stephen Donahue (`0009-0006-8168-9648`, Independent Researcher, Spokane, Washington, USA)
**Status:** Machine-checked in standalone zero-Mathlib Lean 4.36.0 (`-DwarningAsError=true`, zero `sorry`, zero `native_decide`, strictly standard axioms) + independent Python verification + Tectonic AMS-LaTeX preprint.

## Overview

Two theorems below give finite lower bounds for `r3`. The third concerns words over a finite list. The fourth checks integer inequalities for a specified parameter. It does not construct a progression-free set at that rate.

1. **Classical Behrend Sphere-Shell & Base-(2m−1) Embedding (`behrend_exact_finite_lower_bound`):**
   For every $d \ge 1$ and $m \ge 1$,
   $$m^d \le \bigl(d(m-1)^2 + 1\bigr)\, r_3\bigl((2m-1)^d\bigr).$$
2. **Discrete Green–Wolf Torus-Potential & Line-Averaging Transfer (`green_wolf_discrete_torus_transfer`):**
   For every $P, D, K, t \ge 1$ and $N \le P$ with $\gcd(2, P) = 1$, any subset $A \subseteq (\mathbb{Z}/P\mathbb{Z})^D$ carrying a strictly convex potential into $\{0, \dots, K-1\}$ satisfies
   $$N \cdot |A|^t \le \bigl(t(K-1) + 1\bigr)\, P^{Dt}\, r_3(N).$$
3. **Elsholtz–Roth / Hunter–Pohoata Removal-Order Histogram Pigeonhole (`nmr_histogram_pigeonhole`):**
   Any duplicate-free removal-ordered list $L$ with left and right cancellation and injective doubling $x\mapsto x+x$ yields a strictly 3-AP-free fixed-histogram slice $H \subseteq L^t$ satisfying $|L|^t \le (t+1)^{|L|} \cdot |H|$.
4. **Exact 12-Digit Kernel Exponential Certificate for $C_{4c}$ (`behrend_4c_record_exact_exponential`):**
   Proves strictly inside the Lean 4 kernel (zero floating-point arithmetic) via verified fixed-point binary exponentiation (`pow2UpBits_sound`) that for the certified $4c$ envelope rate $\lambda_- = 58{,}050{,}965{,}917 / 10^{11}$:
   - $58{,}050{,}965{,}873 < 58{,}050{,}965{,}917$,
   - $(10^{11})^{10^{12}} < 2^{784{,}608{,}022{,}421} \cdot 58{,}050{,}965{,}917^{10^{12}}$,
   - $8 \cdot 784{,}608{,}022{,}421 \cdot 10^{10} < 250{,}536{,}707{,}478^2$,
   which give the following real inequality by taking logarithms in the paper, $C_{4c} = \sqrt{8\log_2(1/\lambda_-)} < 2.50536707478$.

## Files

- `BehrendIntegerTransfer.lean` — Standalone Lean 4.36.0 formalization without Mathlib.
- `axioms.txt` — Kernel `#print axioms` audit output (LF line endings).
- `verify.py` — Independent Python verification suite checking concrete instances of all four theorems.
- `paper.tex` / `paper.pdf` — Publication-ready AMS-LaTeX preprint compiled via Tectonic.
- `SHA256SUMS.txt` — Cryptographic SHA-256 manifest of package files (LF line endings).

## Reproduction

```bash
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true BehrendIntegerTransfer.lean
python3 verify.py
tectonic paper.tex
```

## Honest Verification Boundaries

This preprint has not undergone external peer review; AI tooling assisted with formalization and verification under human mathematical oversight. All nine audited Lean 4 theorems depend strictly on standard Lean 4 axioms (`[propext, Quot.sound]` or `[propext, Classical.choice, Quot.sound]`). The unrestricted asymptotic formula sought in Erdős Problem #142 remains open.
