# Six questions about progression-free sets

**SP-46 · Proof-checked · 20 December 2026.** [The complete Lean proof](https://github.com/0thernes/erdos-142-atlas/tree/55c7981d9144c6d05a0a051f758d0a3d0f1f859c/lab/strict_quarter) gives a single infinite three-term-progression-free set and a fixed positive integer $q$ with $(q+1)r_3(n)\le4q A(n)$ at every length, where $A(n)=|A\cap[0,n)|$. The [direct comparison](https://github.com/0thernes/erdos-142-atlas/blob/55c7981d9144c6d05a0a051f758d0a3d0f1f859c/lab/strict_quarter/Audit.lean) quantifies over every finite competitor. The [adaptive manuscript](lab/adaptive_prefix/README.md) pursues the same qualitative conclusion with different estimates. Its larger numerical gain is a separate claim.

**Research guide 1.0.0 · 17 December 2026**

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID](https://orcid.org/0009-0006-8168-9648)

Write $r_k(n)$ for the maximum size of a subset of $[0,n)$ with no nonconstant $k$-term arithmetic progression. [Erdős problem 142](https://www.erdosproblems.com/142) asks for an asymptotic formula. **That question remains open.** The studies below are AI-assisted and unrefereed. Each guide links the paper, source, formal statements and replay instructions. No priority claim is made.

| Question | Strongest conclusion here | Evidence and limit |
|---|---|---|
| [1. Infinite prefixes](lab/adaptive_prefix/README.md) | One infinite set exceeds a quarter by a fixed positive margin at every positive length. | [Full Lean proof](https://github.com/0thernes/erdos-142-atlas/tree/55c7981d9144c6d05a0a051f758d0a3d0f1f859c/lab/strict_quarter). The separate adaptive paper has 18 checks of selected steps. |
| [2. Adjacent lengths](lab/gap_corridor/README.md) | For $k=3$ a growing gap holds throughout long runs in every sufficiently long window. | Nine Lean declarations for finite estimates. Sparse exceptions remain possible. |
| [3. Integer transfer](https://github.com/0thernes/erdos-142-behrend-4c-record-v3/tree/5e18f07b3280f962f0e73a31ec44f474aa077600/studies/integer-extraction) | The corrected signed construction gives a proposed loss coefficient below 2.505332198192. | Computer-assisted argument. Continuous comparison and extraction under review. |
| [4. Ternary seed](lab/ternary365/README.md) | A 65-point example on 365 sites could retain at most 48 of the 64 seed sites. | C++ search through 15 deletions. Unrestricted existence is undecided. |
| [5. Extremal regularity](lab/adaptive_prefix/TwoBands.pdf) | A second construction has uniform control of its worst prefix ratio over windows of scales. | Written sliding-window estimate. Pointwise slow variation remains open. |
| [6. Sharp counting](lab/wrapped_count/README.md) | A fixed positive counting excess forces many distinct modular progressions even after deletions. | Necessary condition. A contradictory upper bound is missing. |

## 1. Can a single infinite set exceed one quarter?

**Yes.** The [Atlas theorem](https://github.com/0thernes/erdos-142-atlas/blob/55c7981d9144c6d05a0a051f758d0a3d0f1f859c/lab/strict_quarter/StrictQuarter.lean) gives $A(n)/r_3(n)\ge 1/4+1/(4q)$ for every $n>0$ with the same $A$ and $q>0$. See the [paper](https://github.com/0thernes/erdos-142-atlas/blob/55c7981d9144c6d05a0a051f758d0a3d0f1f859c/lab/strict_quarter/StrictQuarter.pdf) and [replay](https://github.com/0thernes/erdos-142-atlas/blob/55c7981d9144c6d05a0a051f758d0a3d0f1f859c/lab/strict_quarter/replay.txt).

**Separate numerical claim.** The [adaptive manuscript](lab/adaptive_prefix/Adaptive.pdf) proposes one infinite three-free set with

$$
A(n)\ge\left(\frac14+\frac{10^{-12}}{2400000\cdot 3^{1020000}}\right)r_3(n)\qquad(n\ge1).
$$

The gain is tiny and independent of $n$. From a prefix below $M$ the construction inserts either one optimum or two intervals from a common translated or reflected optimum. The intervals themselves can support a three-term progression, making independent choices unsafe. A running minimum forces the second option before the surplus becomes too small. The proof uses no regularity hypothesis.

Check the earlier-scale bound on page 4 and the offset meeting all 34 tests on page 5. [Lean output](lab/adaptive_prefix/verification.txt) covers specific estimates and the offset argument. The full adaptive construction and the deduction for all lengths remain written mathematics. [Review thread](https://github.com/0thernes/erdos-142-atlas/issues/8#issuecomment-7822288050).

## 2. Where does the three-versus-four gap hold?

Put $\Delta(n)=r_4(n)-r_3(n)$. Count a start $n$ as bad when some $0\le j\le s$ has $\Delta(n+j)\le b$. Let $B(x,H)$ count such starts in $[x,x+H)$. For $w=2m-1$, $m,H\ge1$ and $x,b,s\ge0$ the [finite theorem](lab/gap_corridor/Corridor.lean) gives

$$
B(x+w,H)(r_4(m)-b)_+\le(w+s)r_3(H).
$$

Charging one enlarged increment costs $w+s$ in place of $w(s+1)$. The [paper](lab/gap_corridor/Corridor.pdf) deduces that with $L=\log H$ and $s=b=\lfloor\exp(aL^{2/9})\rfloor$ for some $a>0$, the bad fraction tends to zero uniformly in the location of the window. Along an unbounded sequence of record values of $H$, one can instead take $s=b=\lfloor H\exp(-2L^{17/18})\rfloor$. These written deductions use [Bloom and Sisask](https://arxiv.org/abs/2309.02353) and [Behrend](https://doi.org/10.1073/pnas.32.12.331). They allow infinitely many isolated small gaps. Proving $\Delta(n)\to\infty$ would require excluding those exceptions.

## 3. How does the corrected witness reach the integers?

For $\lambda=580518449/10^9$, the [technical supplement](https://github.com/0thernes/erdos-142-behrend-4c-record-v3/blob/5e18f07b3280f962f0e73a31ec44f474aa077600/studies/integer-extraction/Transfer.pdf) proposes

$$
\limsup_{N\to\infty}\frac{\log_2(N/r_3(N))}{\sqrt{\log_2 N}}\le\sqrt{8\log_2(1/\lambda)}<2.505332198192.
$$

This would lower-bound the size of attainable sets. The signed v3 corrections require a strict negative-memory cutoff and the corrected second power in the normalized loss. Cancellation on the constant portions of two profiles leaves one moving endpoint. The sampling argument fixes a retained midpoint before estimating the measure of steps. The replay covers 67,915 ordinary nodes, 19 marked knots, exact logarithm bounds and ten Lean algebraic implications. Interpolation, compactness and sampling need separate scrutiny. [Review thread](https://github.com/0thernes/erdos-142-behrend-4c-record-v3/issues/1#issuecomment-7822751530).

## 4. What does the search on 365 sites exclude?

The seed consists of the integers with six ternary digits all in $\{0,1\}$, allowing leading zeroes. A 65-point candidate omitting $d$ seed sites must add $d+1$ sites. The [endpoint charge paper](lab/ternary365/EndpointCharge.pdf) explains how disjoint forbidden pairs and mandatory deletions prune the search. The full enumeration excludes $d\le15$. At least 16 deletions and 17 additions are necessary.

The [data](lab/ternary365/results.json) cover 1,816,251,983 viable left masks, 89,036 prefixes, 6,726 tail roots and 15,986 calls. Using the weaker rule for the low rows gives 93,175 intermediate prefixes with the same mask, root and call totals. C++ and Rust agreed through depth 14. The depth-15 run used C++ alone. Lean checks the structural reductions. The short replay checks examples and coverage data. Recomputing exhaustion requires the full run. [Review thread](https://github.com/0thernes/erdos-142-atlas/issues/17#issuecomment-7822832201).

## 5. What regularity is available for the actual extremal sequence?

The [fixed-scale paper](lab/adaptive_prefix/TwoBands.pdf) treats another infinite set. Write $p_j$ for its least prefix ratio over $11^j\le n\le11^{j+1}$. For the actual $r_3$, the paper derives

$$
\sup_{u\ge0}\sum_{u\le j<u+H}|p_j-4/15|=O(\sqrt H).
$$

For any fixed positive tolerance, only $O(\sqrt H)$ scales can miss the target by more than that tolerance, uniformly in where the window begins. The [fixed-scale verification](lab/adaptive_prefix/README.md) covers six declarations including the bound in terms of cumulative losses. The written asymptotic argument uses a Behrend bound. For a pointwise conclusion on this specific set, $84r_3(9M)\ge755r_3(M)$ eventually at $M=11^j$ would suffice for the lower limit $233/930$. This hypothesis is unproved. The adaptive argument in section 1 avoids it. The general question of slow variation of $r_k(n)/n$ for fixed $k$ remains separate.

## 6. What must a counterexample to sharp counting contain?

Fix $k\ge3$ and $D\ge1$. Maximize the binary logarithm of the number of independent subsets over hosts in $[0,n)$ with progression degree at most $D$. Put $R=r_k(n)$ and $b=-\log_2(1-2^{-kD})$. If the maximum is at least $(1+\epsilon)R$ for a fixed $0<\epsilon\le1$, the [wrapped progression argument](lab/wrapped_count/Wrapped.pdf) forces at least $(b\epsilon R/3-1)/k$ disjoint wrapped progressions at modulus $n$ if $k$ does not divide $n$, and at modulus $n+1$ otherwise. A wrapped progression is a modular progression of distinct residues whose set is not an ordinary progression.

Even after deleting up to $b\epsilon R/24$ points, at least a positive constant times $nR$ distinct wrapped sets must remain across a short interval of moduli. A nonzero second difference of absolute value below $2n$ determines its modulus when that modulus is at least $n$. This bounds multiplicity across moduli. The [Lean files and finite checks](lab/wrapped_count/README.md) cover the stated comparisons and algebra. The reduction to actual hosts is a written argument. Sharp deterministic counting would require ruling out the excess, and this necessary condition alone allows it.
