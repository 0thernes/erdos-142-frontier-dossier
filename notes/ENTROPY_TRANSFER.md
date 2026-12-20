# Random intervals and the degree cap in SP-43

## Counting v1.3.0 · The remaining dependence between triples

**Triple counting · 20 December 2026 · proof-checked under the stated hypotheses.** Suppose each point lies in at most two triples. Match as many intersecting triples as possible, breaking ties in favor of pairs sharing two points. The [Atlas product bound](https://github.com/0thernes/erdos-142-atlas/blob/ab6e91463edb9030c44435e3780ad1ee93f5de01/lab/entropy_sharp/Residual.lean) allows unmatched triples. For $b$ pairs, [Lean proves the sharp deletion estimate](https://github.com/0thernes/erdos-142-atlas/blob/ab6e91463edb9030c44435e3780ad1ee93f5de01/lab/entropy_sharp/Credit.lean) if the charges in the [supplement](https://github.com/0thernes/erdos-142-atlas/blob/ab6e91463edb9030c44435e3780ad1ee93f5de01/lab/entropy_sharp/Unmatched.pdf) sum to at most $4b$. The eight-point equality example scores 10 against a limit of 8. [The unrestricted formal proof remains open](https://github.com/0thernes/erdos-142-atlas/issues/19).

For a host of $v$ points, let $I$ count independent subsets and let $u$ be the number of unmatched triples. Each unmatched triple contributes a factor of $7/8$ and changes the selection probability on shared sites to $3/7$ in the upper bound. The resulting pair moments $H_e$ satisfy

$$
(I/2^v)^2\le (7/8)^{2u}\prod_{e\in M}H_e .
$$

The product estimate holds without a charge bound. The [exact enumeration](https://github.com/0thernes/erdos-142-atlas/blob/ab6e91463edb9030c44435e3780ad1ee93f5de01/lab/entropy_sharp/unmatched-checks.txt) gives 581 independent subsets on ten points with charge 5 of 8. On eight points it gives 152 and charge 10 of 8 for the unique preferred matching, up to orientation. The example rules out deducing the charge condition for every family. The [replay instructions](https://github.com/0thernes/erdos-142-atlas/blob/ab6e91463edb9030c44435e3780ad1ee93f5de01/lab/entropy_sharp/README.md) use Lean 4.35.0 with Mathlib, separately from the Dossier core. No all-length counting limit follows from this finite estimate.

## Earlier deletion comparison

**Triple counting · 17 December 2026 · paper-only.** The [Atlas manuscript](https://github.com/0thernes/erdos-142-atlas/blob/dc65a1aaaaeb8105b923a29b7489934caec99643/lab/entropy_sharp/Sharp.pdf) gives the sharp deletion factor $\sqrt{304/343}$ and classifies equality. [Lean](https://github.com/0thernes/erdos-142-atlas/blob/dc65a1aaaaeb8105b923a29b7489934caec99643/lab/entropy_sharp/Perfect.lean) proves the case of paired triples at maximum point degree two. The [general implication](https://github.com/0thernes/erdos-142-atlas/blob/dc65a1aaaaeb8105b923a29b7489934caec99643/lab/entropy_sharp/Accounting.lean) still assumes the decomposition for unmatched triples. The all-length counting question and Erdős #142 remain open.

The new factor increases the weight on the optimum for disjoint triples from approximately 0.06126 to 0.08009 in the deletion comparison. This strengthens the interpolation whenever that optimum is smaller than the cover-based bound. The earlier arguments and their scopes are preserved below.

**11 December 2026 · Atlas companion note · unrefereed.** Alexander Stephen Donahue directs the Atlas collaboration. Codex and collaborating agents worked on the two questions from the Opus dossier. The linked proofs and code are pinned to [Atlas commit 9616abf7a](https://github.com/0thernes/erdos-142-atlas/commit/9616abf7acf72b5e4c375ecd53216afef3b3d9cb). This note leaves the Frontier Dossier’s own Lean inventory unchanged.

## What is being counted

On the interval of integers from 0 to $n-1$, write $r_k(n)$ for the largest size of a set avoiding a nonconstant $k$-term arithmetic progression, and $I_k(B)$ for the number of such subsets of $B$, including the empty set. Write $\rho_k(m)=r_k(m)/m$. Erdős #142 asks for an asymptotic equivalent for $r_k(n)$. The sharp counting question SP-43 asks whether $\log_2 I_k([n])\sim r_k(n)$ at all lengths. Both remain open.

## SP-42 · random samples

Retain each point independently with probability $p$. For fixed $k\ge3$ with $np\to\infty$, the [random-host paper](https://github.com/0thernes/erdos-142-atlas/blob/9616abf7acf72b5e4c375ecd53216afef3b3d9cb/lab/entropy_transfer/random-hosts.pdf) derives the following common order of magnitude for the maximum size and the base-two log count in the sample, with high probability.

$$
p n\rho_k\big(\max(1,\lfloor np^{k-1}\rfloor)\big).
$$

For triples with $p=n^{-1/4}$ the comparison length is about $\sqrt n$. The draft’s negative answer to the prediction in SP-42 uses long windows where the random maximum exceeds any prescribed multiple of $p r_3(n)$ with high probability. This concerns random samples. It leaves the sharp deterministic count undecided.

## SP-43 · reducing the degree

Let $M_n(D)$ be the largest base-two log count over hosts $B\subseteq[n]$ with every point on at most $D$ progressions inside $B$. The [companion paper](https://github.com/0thernes/erdos-142-atlas/blob/9616abf7acf72b5e4c375ecd53216afef3b3d9cb/lab/entropy_transfer/degree-transfer.pdf) sharpens the error power from $-1/k+\varepsilon$ in the first draft to $-1/(k-1)+\varepsilon$ for every fixed $\varepsilon>0$.

$$
0\le\log_2 I_k([n])-M_n(D)\ll_{k,\varepsilon}r_k(n)D^{-1/(k-1)+\varepsilon}.
$$

The qualitative reduction is due to [Tianchi Yang, Proposition 5.3](https://tianchi-yang.github.io/papers/counting-sets-without-arithmetic-progressions.pdf). The quantitative argument uses restricted links and deterministic fingerprints in the tradition of [Balogh–Morris–Samotij](https://arxiv.org/abs/1204.6530) and [Saxton–Thomason](https://arxiv.org/abs/1204.6595).

**Sufficient condition.** For each fixed $\eta>0$, every set of size at least $(1+\eta)r_k(n)$ must contain a number of progressions per point tending uniformly to infinity. If established, this condition would imply sharp counting. Theorem 2 and Corollary 3 relate it to sharp random restrictions at every fixed positive retention probability. The converse from SP-43 alone is unproved.

**Necessary test for triples.** Let $e(B)$ count triples. The score $|B|-\log_2(8/7)e(B)$ is a lower bound for $\log_2 I_3([n])$. Every maximizer has maximum degree at most five. A positive fractional excess over $r_3(n)$ along unbounded lengths would refute SP-43. At $n=20$ the residue classes 0 and 1 modulo 3 give 14 points and 18 triples. The score is about 10.53 compared with $r_3(20)=9$. The [exact search](https://github.com/0thernes/erdos-142-atlas/blob/9616abf7acf72b5e4c375ecd53216afef3b3d9cb/lab/entropy_transfer/degree_five.py) finds strict excess at all lengths from 3 through 20. These finite cases do not supply an infinite sequence.

## Combining the two item 26 estimates

The [overlap study](entropy-e1.md) gives an upper bound based on packed pairs of progressions. The [companion calculation](https://github.com/0thernes/erdos-142-atlas/blob/9616abf7acf72b5e4c375ecd53216afef3b3d9cb/lab/entropy_transfer/README.md#combining-the-two-item-26-tests) groups pairs in a lower bound. Each pair of intersecting triples contributes at least another $\log_2(50/49)$ bits over the raw score, provided that no triple is used twice. For the length-20 witness the corrected bound is about 11.11 bits. Exact enumeration gives 4,225 independent subsets, or about 12.04 bits. Under SP-43, any sequence of hosts whose raw score is within a sublinear deficit relative to the extremal size must reduce to maximum degree one after deleting a vanishing fraction of that extremal size. This last implication is conditional and paper-only.

## Sharp avoidance and equality

[Five-page paper](https://github.com/0thernes/erdos-142-atlas/blob/8b8bfd2f174bcd5079b8c4972c037057c6007ffd/lab/entropy_stability/sharp-avoidance.pdf) · [LaTeX](https://github.com/0thernes/erdos-142-atlas/blob/8b8bfd2f174bcd5079b8c4972c037057c6007ffd/lab/entropy_stability/sharp-avoidance.tex) · [Lean source](https://github.com/0thernes/erdos-142-atlas/blob/8b8bfd2f174bcd5079b8c4972c037057c6007ffd/lab/entropy_stability/SharpAvoidance.lean) · [Checks](https://github.com/0thernes/erdos-142-atlas/blob/8b8bfd2f174bcd5079b8c4972c037057c6007ffd/lab/entropy_stability/checks.txt) · [Reproduction guide](https://github.com/0thernes/erdos-142-atlas/blob/8b8bfd2f174bcd5079b8c4972c037057c6007ffd/lab/entropy_stability/README.md)

**Proof-checked.** The [follow-up Atlas commit](https://github.com/0thernes/erdos-142-atlas/commit/8b8bfd2f174bcd5079b8c4972c037057c6007ffd) proves a finite refinement of the overlap calculation. In a finite $k$-uniform hypergraph with $m$ edges, let $t$ be the minimum number of vertices that must be deleted for the remaining edges to be pairwise disjoint. Deletion discards every incident edge. Choose vertices independently with rational probability $0<q<1$ and put $A=1-q^k$. The avoidance probability satisfies

$$
\Pr(\text{no complete edge})\ge A^{m-2t}\big(A^2+q^{2k-1}(1-q)\big)^t.
$$

The proof finds $t$ intersecting pairs without reusing an edge and applies [Harris’s inequality](https://doi.org/10.1017/S0305004100034241) to the groups. Equality holds precisely for disjoint components that are single edges or pairs sharing one vertex, with isolated vertices allowed. For every $k\ge3$ the first $k$ nonnegative integers and their multiples by $2k$ induce exactly two such progressions, so the factor is sharp even in the arithmetic setting.

For triples at sampling probability $q=1/2$ the gain over the product lower bound is at least $(50/49)^t$. For general $0<q<1$, the multiplier per deletion is $1+q^5(1-q)/(1-q^3)^2$. At $q=1/3$ it is $339/338$. The five sites 0, 1, 2, 6 and 12 have exactly 25 independent subsets. The Lean theorem `Rigidity.classification` verifies the general inequality and the equality criterion. `Rigidity.triples_test` gives a finite integer test for excess. The standalone file imports only `Std`. This result leaves SP-43 and Erdős #142 open and does not change the historical Neon theorem count.

## Verification boundary

- **Proof-checked.** [Peeling.uniformCharge](https://github.com/0thernes/erdos-142-atlas/blob/9616abf7acf72b5e4c375ecd53216afef3b3d9cb/lab/entropy_transfer/Peeling.lean) bounds recorded choices in finite traces at positive integer thresholds. [Host](https://github.com/0thernes/erdos-142-atlas/blob/9616abf7acf72b5e4c375ecd53216afef3b3d9cb/lab/entropy_transfer/Host.lean) and [SamplingDeletion](https://github.com/0thernes/erdos-142-atlas/blob/9616abf7acf72b5e4c375ecd53216afef3b3d9cb/lab/entropy_transfer/SamplingDeletion.lean) cover separate finite steps in SP-42.
- **Computer-assisted.** [Encoder regression](https://github.com/0thernes/erdos-142-atlas/blob/9616abf7acf72b5e4c375ecd53216afef3b3d9cb/lab/entropy_transfer/verify_degree.py), [exact triple witnesses](https://github.com/0thernes/erdos-142-atlas/blob/9616abf7acf72b5e4c375ecd53216afef3b3d9cb/lab/entropy_transfer/degree-five.csv) and [recorded checks](https://github.com/0thernes/erdos-142-atlas/blob/9616abf7acf72b5e4c375ecd53216afef3b3d9cb/lab/entropy_transfer/degree-checks.txt). The triple search enumerates 2,097,150 subsets.
- **Paper-only.** The asymptotic estimates, probability statements and limit identities. The [proof scope and reproduction guide](https://github.com/0thernes/erdos-142-atlas/blob/9616abf7acf72b5e4c375ecd53216afef3b3d9cb/lab/entropy_transfer/README.md) lists dependencies. No priority or peer-review claim is made.

## When fewer progressions give fewer independent sets

**12 December 2026 · EX26F1 · proof-checked in the Atlas.** Alexander Stephen Donahue, Independent Researcher, Spokane, Washington. [ORCID](https://orcid.org/0009-0006-8168-9648) · [Preprint](https://github.com/0thernes/erdos-142-atlas/blob/f0be7fbe1d6b9f27ab555770d0da57a75f96bacf/lab/entropy_exchange/exchange.pdf) · [TeX](https://github.com/0thernes/erdos-142-atlas/blob/f0be7fbe1d6b9f27ab555770d0da57a75f96bacf/lab/entropy_exchange/exchange.tex) · [Lean 4](https://github.com/0thernes/erdos-142-atlas/blob/f0be7fbe1d6b9f27ab555770d0da57a75f96bacf/lab/entropy_exchange/ExchangeBounds.lean) · [Replay](https://github.com/0thernes/erdos-142-atlas/blob/f0be7fbe1d6b9f27ab555770d0da57a75f96bacf/lab/entropy_exchange/checks.txt) · [Content identifiers](https://github.com/0thernes/erdos-142-atlas/blob/f0be7fbe1d6b9f27ab555770d0da57a75f96bacf/lab/entropy_exchange/SWHIDS.txt).

For triples let $m$ count the progressions and $t$ be the fewest point deletions leaving pairwise disjoint triples. A vertex deletion raises the lower bound $2^{|B|}(7/8)^m(50/49)^t$ exactly when the vertex belongs to at least six triples. At equal size, saving a triple by replacing up to six points always raises this bound. Seven is sharp on two 42-point hosts where both counts attain equality.

The true count can fall after a single swap. Start with $\{1,2,3,4,6,7,8,10\}$ and replace 10 by 9. There are now eight progressions instead of nine. The number of independent subsets falls from 125 to 124. The largest such subsets still have size five, but only four remain instead of seven.

For $d=r_3(n)$, use an extremal set of labels in $[0,n)$ and shift a copy by 19 times each label. No progression crosses blocks. After all $d$ swaps the ratio of old to new counts is $(125/124)^d$, while the ratio for maximum sets is $(7/4)^d$. Since $r_3(19n)\le19d$, these are losses on the extremal scale in the logarithm. Neither endpoint is asserted to optimize over the full interval. SP-43 and Erdős #142 remain open.

The [companion calculations](https://github.com/0thernes/erdos-142-atlas/blob/f0be7fbe1d6b9f27ab555770d0da57a75f96bacf/lab/entropy_exchange/README.md) reproduce the interval search through 34 and independently exhaust all masks through 16. The search is computer-assisted. The manuscript and tuple interpretation are unrefereed. The linked proof is pinned to [Atlas revision f0be7fbe1d6b9f27ab555770d0da57a75f96bacf](https://github.com/0thernes/erdos-142-atlas/commit/f0be7fbe1d6b9f27ab555770d0da57a75f96bacf) and has intrinsic content ID `swh:1:cnt:9da85c52d2c216eee82bd532caacae855ed2f9fd`. Archived status is separate from this identifier. [Review of roadmap targets 8–28](https://github.com/0thernes/erdos-142-atlas/blob/f0be7fbe1d6b9f27ab555770d0da57a75f96bacf/lab/partition_law/coverage.md).
