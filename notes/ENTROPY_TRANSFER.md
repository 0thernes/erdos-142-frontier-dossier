# Random intervals and the degree cap in SP-43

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

## Verification boundary

- **Proof-checked.** [Peeling.uniformCharge](https://github.com/0thernes/erdos-142-atlas/blob/9616abf7acf72b5e4c375ecd53216afef3b3d9cb/lab/entropy_transfer/Peeling.lean) bounds recorded choices in finite traces at positive integer thresholds. [Host](https://github.com/0thernes/erdos-142-atlas/blob/9616abf7acf72b5e4c375ecd53216afef3b3d9cb/lab/entropy_transfer/Host.lean) and [SamplingDeletion](https://github.com/0thernes/erdos-142-atlas/blob/9616abf7acf72b5e4c375ecd53216afef3b3d9cb/lab/entropy_transfer/SamplingDeletion.lean) cover separate finite steps in SP-42.
- **Computer-assisted.** [Encoder regression](https://github.com/0thernes/erdos-142-atlas/blob/9616abf7acf72b5e4c375ecd53216afef3b3d9cb/lab/entropy_transfer/verify_degree.py), [exact triple witnesses](https://github.com/0thernes/erdos-142-atlas/blob/9616abf7acf72b5e4c375ecd53216afef3b3d9cb/lab/entropy_transfer/degree-five.csv) and [recorded checks](https://github.com/0thernes/erdos-142-atlas/blob/9616abf7acf72b5e4c375ecd53216afef3b3d9cb/lab/entropy_transfer/degree-checks.txt). The triple search enumerates 2,097,150 subsets.
- **Paper-only.** The asymptotic estimates, probability statements and limit identities. The [proof scope and reproduction guide](https://github.com/0thernes/erdos-142-atlas/blob/9616abf7acf72b5e4c375ecd53216afef3b3d9cb/lab/entropy_transfer/README.md) lists dependencies. No priority or peer-review claim is made.
