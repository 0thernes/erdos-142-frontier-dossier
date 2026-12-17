# Prescribed prefixes and sharp lower limits with eventual gaps

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)

[Paper](PrescribedPrefixes.pdf) · [TeX](PrescribedPrefixes.tex) · [Splice](Seed.lean) · [Lower limit](After.lean) · [Finite controls](finite.txt) · [Dependency reports](verification.txt)

**17 December 2026 · AI-assisted preprint.** Priority and external review remain unverified. [Erdős #142](https://www.erdosproblems.com/142) asks for an asymptotic formula for the maximum size $r_k(N)$ of a set in $[0,N)$ containing no positive-step $k$-term arithmetic progression. That question remains open.

## A finite pattern and an infinite tail

Suppose $k\ge5$, $3\le n\le6$ and $2(n+2)\le(k-1)(n-2)$. At scale $j\ge0$ write $B_j=(n+2)2^j$ and $M_j=2n\,2^j$. The restriction on competitors is that they miss $[B_j,M_j)$ from some scale onward. Each competitor may use its own threshold.

For every free pattern on $[0,H)$ with $2H\ge n+2$, leave $[H,2H)$ empty and keep the [complete-block set](../short_blocks/README.md) from $2H$ onward. The result is infinite, free and has

$$
\liminf_{N\to\infty}\frac{|A\cap[0,N)|}{r_k(N)}=\frac{2}{n}.
$$

Every eventually gapped competitor satisfies the matching upper bound. Shorter prescriptions can first be padded with zeros. This statement imposes no minimum count at early lengths. For a crossing progression, look at the shell containing its last term. Its step is too small to cross that shell’s gap. The [finite splice proof](Seed.lean) uses only the Lean core and the existing finite modules.

## A simultaneous optimum

At $k=6t+3$ with $t\ge1$, take the earlier [two-prefix witness](../uniform_prefix/Attain.lean) with $H=3k-1$. It keeps every point except $k-1,2k-1,2k,2k+1$. The extension is optimal on the first prefix and loses one point on the second. The [obstruction](../uniform_prefix/Obstruction.lean) shows that the larger relative loss is exactly the smallest possible, $1/(3k-4)$. This comparison at the two lengths applies even to unrestricted competitors. The long-run comparison uses the stated gaps.

| k | Prefix lengths | Counts retained | Finite maxima | n | Sharp lower limit with these gaps |
|---:|---|---|---|---:|---:|
| 9 | 17, 26 | 16, 22 | 16, 23 | 4 | 1/2 |
| 15 | 29, 44 | 28, 40 | 28, 41 | 3 | 2/3 |

Seed.joint combines these conclusions. The infinite extension in the original [uniform-prefix study](../uniform_prefix/README.md) was on paper. The present result supplies a formal extension with positive lower limit. It leaves the unrestricted optimum, convergence of the ratio and the prime-number-theorem step of the separate large-k argument open here.

## Reproduction

Use Python 3.12, Lean and leanchecker 4.35.0 and a clean, built [Mathlib 56a0058](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). Keep the adjacent short_blocks and uniform_prefix directories. The [replay](reproduce.py) verifies hashes, rebuilds all 15 modules with warnings as errors in a temporary directory, runs leanchecker and compares the recorded axiom reports. The allowed dependencies are propext, Classical.choice and Quot.sound. The [finite controls](check.py) enumerate 7,800 seeds using short admissible tails, independently of any limiting argument.

~~~sh
python -B check.py
python -B reproduce.py --mathlib /path/to/mathlib4
tectonic PrescribedPrefixes.tex
~~~
