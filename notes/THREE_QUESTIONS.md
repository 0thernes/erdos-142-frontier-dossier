# Three open questions on progression-free sets

[Atlas source and replay](https://github.com/0thernes/erdos-142-atlas/tree/df6501dac03b4df8d780497d0ea32a730c4245c9/lab/three_questions) · [Release](https://github.com/0thernes/erdos-142-atlas/releases/tag/three-questions-v1.0.0) · [Original roadmap audit](../lab/roadmap_review/ROADMAP-08-28.md)

**Study 1.0.0 · 17 December 2026 · Alexander Stephen Donahue**

For a fixed integer $k\ge3$, let $r_k(n)$ be the largest size of a subset of $n$ consecutive integers with no nonconstant $k$-term arithmetic progression. This study narrows three questions connected to [Erdős #142](https://www.erdosproblems.com/142). All three remain open. The results are working papers with AI assistance and no independent peer review or priority determination.

| Question | Main finding | What remains |
|---|---|---|
| 18 · [212 sites](https://github.com/0thernes/erdos-142-atlas/blob/df6501dac03b4df8d780497d0ea32a730c4245c9/lab/three_questions/Sites212/README.md) | **Computer-assisted.** A 21-point class modulo three gives a sharp maximum of 42. A 44-set requires all counts in [6,19]. | Decide the [21 candidate triples](https://github.com/0thernes/erdos-142-atlas/blob/df6501dac03b4df8d780497d0ea32a730c4245c9/lab/three_questions/Sites212/summary.json) left by this test. |
| 18 · [365 sites](https://github.com/0thernes/erdos-142-atlas/blob/df6501dac03b4df8d780497d0ea32a730c4245c9/lab/three_questions/Sites365/README.md) | **Computer-assisted.** A 32-point class gives a sharp maximum of 64. A 65-set requires all counts in [3,31]. | Decide existence when all classes are smaller. |
| 25 · [D2 slow variation](https://github.com/0thernes/erdos-142-atlas/blob/df6501dac03b4df8d780497d0ea32a730c4245c9/lab/three_questions/D2/README.md) | **Derived.** The loss on doubling a step cutoff is comparable to an optimization involving disjoint progressions near half the period. | Prove the normalized optimum tends to zero, or force a positive loss along a sequence. |
| 26 · [E1 sharp counting](https://github.com/0thernes/erdos-142-atlas/blob/df6501dac03b4df8d780497d0ea32a730c4245c9/lab/three_questions/E1/README.md) | **Derived.** At a positive upper-limit counting gap with a fixed degree bound, many prime moduli must show a fixed rise in extremal density at shorter lengths. | Rule out these exceptional sequences or construct a persistent excess. |

## 18 · A direct test of the largest class

A three-term progression either stays in one residue class modulo three or uses one point of each class. Once one class is fixed, the second class excludes specific sites from the third. Testing both orders of the remaining classes permits a complete search in the specified cases. Reflection exchanges the two longest classes in both intervals. Witness coordinates in these kits start at zero.

On 212 sites the program tests four possible full rows and 4,168 possible rows of size 20 after reflection. It also checks the 43-point example from [Ergezer](https://arxiv.org/abs/2606.04016). On 365 sites the row of size 32 is unique up to the choice of residue, as in [Dybizbański, Tables 1–3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v19i2p15/pdf/). A fresh census recovers that row. The residual search allows arbitrary changes outside it. This differs from a search by distance from a fixed 64-point example, which can also address cases where neither row stays intact.

A useful next test on 212 sites is the profile (6,19,19). The known 43-point example has profile (6,18,19), so any exclusion must use the extra point. On 365 sites, the remaining class sizes can be combined with previously established constraints on overlap with the ternary seed. Neither computation supplies an unrestricted infeasibility certificate.

## 25 · What a density loss would force

Write $\beta(D)$ for the limiting maximum density when only steps up to $D$ are forbidden. For odd $q>4D$ let $M_s$ be the maximum number of occupied sites in a period of length $q$ avoiding these progressions through step $s$. For each feasible word $A$ at cutoff $D$, count the largest family of disjoint progression supports with steps from $(q+1)/2-D$ to $(q-1)/2$. Write this count as $\nu(A)$.

$$
R=\min_A (M_D-|A|+\nu(A)),\qquad R\le M_D-M_{2D}\le kR.
$$

An odd period makes doubling invertible. The extra odd differences at cutoff $2D$ pull back to exactly the indicated steps after reversing the progressions. Deleting all vertices in a maximum disjoint family removes every such obstruction. Padding with zeroes controls the error when passing to the limiting density. For any prescribed sequence of such periods with $q/D\to\infty$, D2 is equivalent to $R/M_D\to0$. The minimization matters because a single optimizer with many obstructions says little about nearby words.

## 26 · A test at logarithmic scale

Let $H_D(n)$ be the largest base-two logarithm of the number of progression-free subsets of an induced host on $[n]$ with maximum progression degree at most $D$. Here $D$ limits degree, independently of the step cutoff in D2. Suppose $C=\limsup H_D(n)/r_k(n)>1$ and consider any sequence attaining this limit superior. For every fixed $c>1$, a positive proportion of primes $p\le c\ln n$ must satisfy

$$
p\,r_k(\lceil n/p\rceil)>(1+\delta)r_k(n)
$$

for a fixed $\delta>0$ depending on $k,D,C,c$. The [paper](https://github.com/0thernes/erdos-142-atlas/blob/df6501dac03b4df8d780497d0ea32a730c4245c9/lab/three_questions/E1/PrimeBudget.pdf) gives explicit constants and a consequence at one shorter length for sufficiently large fixed $c$. The key restriction is that the sum of the logarithms of the distinct primes dividing any progression step is at most $\ln n$. The proof does not establish the required regularity of $r_k$ on those lengths. The target for unrestricted counts $I_k(n)$ remains $\log_2 I_k(n)=(1+o(1))r_k(n)$ for all lengths.

## Later evidence for question 18

**Computer-assisted.** The [endpoint study](https://github.com/0thernes/erdos-142-frontier-dossier/tree/bf25d5e9db0012b72dc66ac0d3280ca39b691421/lab/ternary365) excludes up to fifteen omissions from the 64-point ternary seed on 365 sites. This is a separate search from the full-row test below.

**Derived.** A hypothetical 65-set retains at most 48 seed points and introduces at least 17 new points. The seed uses only residues 0 and 1 in zero-based coordinates. If residue 2 contains $t$ points, all $t$ are new, so residues 0 and 1 together contribute at least $\max(0,17-t)$ new points. The bound constrains the search even when neither long row is full. It leaves the existence question open.

[212 and 365 search](https://github.com/0thernes/erdos-142-atlas/issues/17) · [D2 limit question](https://github.com/0thernes/erdos-142-frontier-dossier/issues/14) · [E1 counting question](https://github.com/0thernes/erdos-142-atlas/issues/18)

## Replay and editions

The paper links below point to the original study. The [current Atlas replay guide](https://github.com/0thernes/erdos-142-atlas/tree/main/lab/three_questions#replay-from-the-atlas-checkout) explains how to check the archive, the Lean dependencies and the LaTeX sources. The 365-site endpoint search has its own [replay procedure](../lab/ternary365/README.md#replay). Its finite enumeration remains a computational input.

## Verification guide

| Paper | Lean 4.35.0 checks | Additional evidence |
|---|---|---|
| [212](https://github.com/0thernes/erdos-142-atlas/blob/df6501dac03b4df8d780497d0ea32a730c4245c9/lab/three_questions/Sites212/Residues.pdf) | Reduction, forbidden sites, pruning inequality and implications with explicit finite hypotheses | C++ searches, second census, 282 small decisions and [results](https://github.com/0thernes/erdos-142-atlas/blob/df6501dac03b4df8d780497d0ea32a730c4245c9/lab/three_questions/Sites212/summary.json) |
| [365](https://github.com/0thernes/erdos-142-atlas/blob/df6501dac03b4df8d780497d0ea32a730c4245c9/lab/three_questions/Sites365/TernarySplit.pdf) | Class identities, midpoint tests, explicit 64-point witness and implication from finite hypotheses | C++ rank census and both residual orders |
| [D2](https://github.com/0thernes/erdos-142-atlas/blob/df6501dac03b4df8d780497d0ea32a730c4245c9/lab/three_questions/D2/Interlace.pdf) | Parity, cyclic decimation and matching inequalities with extremal assumptions | Written padding and limit arguments, [512,640 word and parameter checks](https://github.com/0thernes/erdos-142-atlas/blob/df6501dac03b4df8d780497d0ea32a730c4245c9/lab/three_questions/D2/checks.json) |
| [E1](https://github.com/0thernes/erdos-142-atlas/blob/df6501dac03b4df8d780497d0ea32a730c4245c9/lab/three_questions/E1/PrimeBudget.pdf) | Finite weighted double count | Written entropy, prime divisibility and limit arguments |

Each linked study directory contains the source paper, Lean files and replay commands. The finite exclusions depend on the code. The asymptotic arguments extend beyond the Lean theorems. The four notes and their code were developed with OpenAI Codex agents. The original studies and their proof boundaries remain available in the Atlas and Frontier Dossier.
