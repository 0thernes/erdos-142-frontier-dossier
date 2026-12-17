# Sharp density loss on growing intervals

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID](https://orcid.org/0009-0006-8168-9648)

[Manuscript](Growing.pdf) · [LaTeX](Growing.tex) · [Lean](Growing.lean) · [Replay](replay_growing.py) · [Finite checks](test_growing.py)

For the maximum size $r_k(n)$ of a subset of $n$ consecutive integers with no nonconstant $k$-term arithmetic progression, put $\delta_k(n)=r_k(n)/n$.

**Growing range.** Suppose the positive integer budget $C(k)$ is eventually at least two and $C(k)^2\log k/k\to0$. Then

$$
 k\sup_{N,X\ge1,\ X\le C(k)N}
 \left(\frac{\delta_k(N)}{\delta_k(X)}-1\right)\longrightarrow1.
$$

The lengths $N,X$ are integers. They can vary independently with $k$ subject to the displayed constraint. For example, $C(k)=\max(2,\lfloor k^{1/3}\rfloor)$ works. A fixed-range limit alone cannot justify this substitution.

### How the two primes are chosen

A fixed relative interval near $k$ eventually contains more than $C(k)^2$ primes, by the prime number theorem. Give each prime a location bin and a residue modulo $C(k)$. Two primes agree in both coordinates. The matching residues force the gap to be large enough for coverage, while the bin keeps it small enough for the rounding estimate. This discharges both spacing requirements in [the finite comparison](../scale_growth/Mesh.lean). Taking $N=k-1$ and $X=k$ gives sharpness.

The [earlier multi-prime grid](https://github.com/0thernes/erdos-142-atlas/tree/90a4e8de791a17561820e4a7f4c626e304d1cede/lab/uniform_variation) yields a wider range on paper. Its Lean comparison assumes a grid. This study addresses the formal proof for the two-prime range. The asymptotic formula for fixed $k$ in [Erdős 142](https://www.erdosproblems.com/142) remains open.

### Reproduction

Use the [pinned dependency instructions](../scale_limits/BUILD.md) with Lean 4.35.0 and Python 3.12. After preparing the checkouts there, run from this directory.

~~~sh
deps=../../../scale-deps
python -B test_growing.py
python -B replay_growing.py --mathlib "$deps/mathlib" --pnt "$deps/PNT" --arch "$deps/arch"
tectonic Growing.tex
~~~

The replay extends the six local sources in the fixed-range build with Growing. It checks the pinned dependency trees, builds 25 modules in a fresh directory and checks seven declaration reports. The two additional declarations are `ScaleGrowth.growing_comparison` and `ScaleGrowth.sharp_growing_windows`. The allowed standard axioms are propositional extensionality, classical choice and quotient soundness. See the [upstream dependency caveat](../scale_limits/BUILD.md) for the two unused auxiliary statements in Wiener. The finite test checks 14,560 subsets and 716 prime selections. These examples are independent of the proof.

AI assistance was used for mathematical development, verification and writing. Independent review and priority assessment remain open.
