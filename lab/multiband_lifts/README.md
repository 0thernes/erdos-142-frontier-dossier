# Multi-Band Constant-Weight Prefix Lifts (`k = 5, 6, 7, 8`)

The three-band construction has density $17/28$, exceeding the $3/5$ ceiling of the two-interval family discussed in [FiveTerms](https://github.com/0thernes/erdos-142-frontier-dossier/blob/ab639f4adf8978094f8805d7d07e953eef48a557/lab/scale_stability/FiveTerms.tex). The two-band construction for lengths 7 and 8 has density $31/48$. The [paper](MultiBandLifts.pdf) gives the constructions and an analytic optimization. [LaTeX source](MultiBandLifts.tex).

## What the theorems establish

For every integer $N\ge 2^{216}$, the Lean theorem `simultaneous_bounds` finds one $u\ge6$ with $2^{u^3}\le N<2^{(u+1)^3}$ and proves the four inequalities below at that same $u$. The proof passes from $N$ to $N+1$ using the next index when it reaches a power of the form $2^{(u+1)^3}$. The theorem `fifth_shell_obstruction` checks the two failing powers at index 5 by kernel evaluation.

For natural numbers $u\ge6$ and $2^{u^3}\le N\le 2^{(u+1)^3}$, [GrowthThresholds.lean](GrowthThresholds.lean) proves four inequalities of the form

$$N \le K (u+1)^j 2^{\lfloor c u\rfloor} r_k(N).$$

Here $r_k(N)$ is the largest size of a subset of $[0,N)$ with no nonconstant $k$-term arithmetic progression. Each theorem gives its own explicit $K$. The paper lists these integers. All decimal entries in the second column are exact rationals.

| Length | Lean coefficient $c$ | Power $j$ | Analytic coefficient in this paper, rounded | [Lewis’s table](https://github.com/ZachL111/erdos-142/blob/51801158fdfaca691de9aa423e6a38eec4c5013b/COMPARISON.md#L67-L84), rounded |
|---|---|---|---|---|
| 5 and 6 | 5.37744 | 3 | 5.3774170 | 5.0145544162 |
| 7 | 5.145666 | 2 | 5.1456556 | 3.8877684548 |
| 8 | 5.145666 | 1 | 5.1456556 | 3.2872547607 |

All rows use the power $1/3$ of $\log_2 N$. A smaller leading coefficient gives a stronger asymptotic lower estimate at this power. The comparison uses the numbers reported at the linked revision. It does not compare finite cardinalities or certify the external proofs.

[MultibandBound.lean](MultibandBound.lean) proves the finite transfers using [three bands](ThreeBandFive.lean) and [two bands](TwoBandSevenEight.lean). [MultibandAsymptotic.lean](MultibandAsymptotic.lean) specializes the transfers assuming two growth conditions. The new module discharges both for every integer $u\ge6$. The second condition fails for both constructions at $u=4,5$. This rules out applying that proof step there. It says nothing about whether the conclusion itself holds at smaller inputs.

The real-variable optimization and the interpretation using logarithms are written arguments. The formal results concern integers. The paper has not undergone external peer review. The asymptotic equivalent in Erdős problem 142 remains open.

## Reproduce

From this directory, with Python 3 and the Lean toolchain in [lean-toolchain](lean-toolchain), run

```sh
python3 -B replay.py
```

The script checks the file list and hashes, runs the finite Python oracle, exercises both sides of the threshold and compiles all five Lean modules into a temporary directory. It compares printed axiom reports with [the twenty earlier declarations](AXIOMS.txt) and [the nine threshold and interval declarations](GrowthThresholds.log). To rebuild the PDF separately, run `tectonic MultiBandLifts.tex` in a disposable copy.

Alexander Stephen Donahue · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)
