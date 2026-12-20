# A common cube ratio on repeated squarings

**Follow-up.** The [interval transfer proof](../orbit_transfer/README.md) reduces the cube test to convergence on one cubing sequence under the growth and square-mean assumptions. The [sliding bound](../square_increment/README.md) is unconditional for triples. Both asymptotic tests remain open.

[Paper](Orbit.pdf) · [LaTeX](Orbit.tex) · [Lean](Orbit.lean) · [Axiom reports](axioms.txt) · [Open question](https://github.com/0thernes/erdos-142-frontier-dossier/issues/5)

**Proof-checked criterion.** The [two-power study](../order_criterion/README.md) uses $n,n^2,n^3,n^4,n^9$. The theorem here removes the evaluation at $n^9$. It leaves two infinite conditions to prove for the actual extremal function.

For $k\ge3$ let $r_k(n)$ be the maximum size of a subset of an interval of length $n$ with no nonconstant $k$-term arithmetic progression. Fix $d\ge0$ and $B\in\mathbb R$. Put $f(n)=\log(n/r_k(n))+d\log\log n-B$. Assume $f(n)\ge c(\log n)^a$ eventually for some $c,a>0$. For triples this input follows from [Kelley and Meka](https://arxiv.org/abs/2302.05537) outside the Lean proof.

Then $r_k(n)\sim n(\log n)^d\exp(-C(\log n)^t-B)$ for some $C,t>0$ if and only if both conditions hold.

1. The signed arithmetic means of $f(n^4)-f(n^2)^2/f(n)$ tend to zero. Start on the positive tail.
2. There is one real $b$ such that for every integer $m\ge2$ some sequence $s_j\to\infty$ of natural numbers gives $f(x_j^3)/f(x_j)\to b$ at $x_j=m^{2^{s_j}}$.

The indices may depend on $m$. The same $b$ must work for every $m$. The proof forces $b=3^t$. No claim is made that either condition has been proved for the interval maxima. **Erdős #142 remains open.**

## Why these samples work

The square condition and the growth hypothesis give a nondecreasing $v=f+o(1)$ with $v(n^2)=A v(n)$ and $A>1$. Dividing the sampled cube identity by $A^{s_j}$ gives $v(m^3)=b v(m)$ at each start. Two exact scaling laws now determine the power of the logarithm. The [integer control](control.py) shows how a model with zero square error can have constant ratios on individual orbits but no common value. This example concerns abstract scaling.

## Reproduce

From this directory in a full Dossier checkout, use Python 3.10+, Lean 4.35.0 and a clean, built Mathlib checkout at revision 56a005855ea17e0b0958f73ec801ae140b0a1679.

~~~sh
python -B control.py
python -B replay.py --mathlib /path/to/mathlib4
tectonic Orbit.tex
~~~

Pass --lean with a direct path to the Lean binary if needed. The replay reuses the order study compiler driver, builds 20 modules in a temporary directory and compares 36 dependency reports. Two belong to Orbit.lean. The only allowed axioms are propext, Classical.choice and Quot.sound. This Mathlib study is separate from the Dossier core.

Alexander Stephen Donahue · Independent Researcher, Spokane, WA, USA · [ORCID](https://orcid.org/0009-0006-8168-9648). AI-assisted research and typesetting. No priority or peer review claim.
