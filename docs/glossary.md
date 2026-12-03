# Mathematical Glossary: Symbols, Operators, Constants, Objects & Algorithms (`A44`)

## 1. Fundamental Conventions
- **Intervals:** $[N] := \{1, 2, \dots, N\}$ and $[0, N) := \{0, 1, \dots, N-1\}$ (isomorphic under translation for all $k$-AP invariants).
- **Logarithms:** $\log x := \log_e x$ (natural logarithm) throughout; non-natural bases ($\log_2$, $\log_3$, $\log_5$) are always subscripted explicitly.
- **Cyclic & Finite Groups:** $\mathbb{Z}_m := \mathbb{Z}/m\mathbb{Z}$; $G[2] := \{g \in G : 2g = 0\}$ is the $2$-torsion subgroup of an abelian group $G$; $H_p$ is the discrete Heisenberg group of order $p^3$ over $\mathbb{F}_p$; $\operatorname{AG}(3, 5)$ is the $3$-dimensional affine space over $\mathbb{F}_5$; $E_d^{\pm}$ denotes an extraspecial $2$-group of order $2^{2d+1}$.

## 2. Core Combinatorial Functions & Invariants

| Symbol | Formal Definition | Domain / Key Range |
|---|---|---|
| $r_k(N)$ | $\max\{\lvert A\rvert : A \subseteq [N],\; A \text{ contains no nontrivial } k\text{-AP}\}$ | $k \ge 3,\; N \ge 1$; OEIS `A003002`–`A003005` |
| $G_k(N)$ | Asymptotic defect $\log\!\bigl(N / r_k(N)\bigr)$ | $k=3$: $\frac{1}{6} \le \liminf \frac{\log G_3(N)}{\log\log N} \le \limsup \le \frac{1}{2}$ (cond. Raghavan 2026) |
| $f_{k,D}(n)$ | Maximum size of a subset of $[n]$ avoiding $k$-APs with common difference $d \in \{1,\dots,D\}$ | $k \ge 3,\; D \ge 1,\; n \ge 1$ |
| $\beta_k(D)$ | Bounded-difference limiting density $\lim_{n\to\infty} f_{k,D}(n)/n$ (exists by subadditivity) | Exact through $\beta_3(84)=1/5$, $\beta_4(34)=2/5$, $\beta_6(10)=17/26$ |
| $I_k(N)$ | Total number of $k$-AP-free subsets of $[N]$ (independent sets of $H_k(N)$) | Equals sliding-window automaton state count $\lvert V(k, D)\rvert = I_k((k-1)D)$ |
| $Z_N(z)$ | Independence polynomial $\sum_{m=0}^{r_3(N)} c_m(N)\, z^m$ of $H_3(N)$ | Top-tail ratio $\rho(N) := c_{r-1}(N)^2 / (c_{r-2}(N) c_r(N))$ |
| $s_k(N)$ | Minimum cardinality of an inclusion-maximal $k$-AP-free subset of $[0, N)$ (saturation number) | $\sqrt{2N/3} \le s_3(N) \le 2\sqrt{N}$; $\lceil\sqrt{N}\rceil \le s_4(N)$, $s_4(5^t)\le 3^t$ |
| $\operatorname{cap}_k(\mathbb{Z}_m)$ | Maximum size of a subset of $\mathbb{Z}/m\mathbb{Z}$ avoiding nontrivial $k$-APs | OEIS `A304884` ($k=3$); cyclic ceiling for Roth escape |
| $\alpha_k(G)$ | Maximum size of a subset of a finite group $G$ avoiding nontrivial $k$-APs $g, g h, \dots, g h^{k-1}$ ($h \neq 1$) | $\alpha_4(H_5) = m_3(\operatorname{AG}(3,5)) = 42$; $2\lvert S\rvert \le \lvert G\rvert + \lvert G[2]\rvert$ |
| $H_k(N)$ | $k$-uniform hypergraph on $[N]$ whose hyperedges are all nontrivial $k$-APs | Underlying hypergraph for LP/SDP relaxations & games |
| $\mathrm{SA}_t(H_k(N))$ | Value of the round-$t$ linear Sherali–Adams LP relaxation of $\alpha(H_k(N))$ | $U_{\mathrm{full}}(N) := \mathrm{SA}_2(H_3(N))$; exact limit $6/13$ (companion atlas `v0.18.0`) |
| $\mathrm{SA}_t^+(H_k(N))$, $L_t$ | Positive-semidefinite strengthening / degree-$2t$ Lasserre (Sum-of-Squares) SDP relaxation | $\mathrm{SA}_1^+(N) < 4N/7 \iff N \ge 15$; $L_2(H_3(N)) \ge N^{2/3}/2$ (atlas `v0.18.0`) |
| $W(r; k)$ | $r$-color van der Waerden number for $k$-APs | $W(2; 3) = 9$ (zero-TCB kernel-checked in `LratSoundness.lean`) |
| $M_{\mathrm{MF}}(k)$, $M_{\mathrm{BF}}(k)$ | Minimum $N$ for Maker to win the $k$-AP Maker–Breaker game (Maker-first / Breaker-first) | $k=3: (5,10)$; $k=4: (13,17)$; $k=5: M_{\mathrm{MF}}(5)=28$, $31 \le M_{\mathrm{BF}}(5) \le 37$ |

## 3. Fundamental Constants
- **Behrend (1946) leading constant:** $2\sqrt{2\log 2} \approx 2.354820045$ (natural-log scale).
- **EHPS (2024) constant:** $2\sqrt{\log(24/7)} \approx 2.22003899$.
- **555tery (2026) Lean-replayed constant:** $2\sqrt{\log(250/73)} \approx 2.21901014$.
- **Elsholtz–Roth (2026, unrefereed) constant:** $C < 2.60685$ (base-2) $\iff C\sqrt{\log 2} < 2.17035$ (natural-log).
- **Base-4 / Base-5 saturation exponents:** $1/2$ ($k=3$), $\log_5 3 \approx 0.68260619$ ($k=4$), $\log_{43} 20 \approx 0.79648292$ ($k=5$, companion atlas `v0.18.0`).
- **Roth-escape margins:** $56/177 - 6/19 = 2/3363$ ($k=3, D=12$); $11/15 - 5/7 = 2/105$ ($k=6, D=5$).

## 4. Algorithmic & Verification Terms
- **Roth Escape:** Phenomenon where $\beta_k(D)$ strictly exceeds $\sup_{P \ge D+1} \operatorname{cap}_k(\mathbb{Z}_P)/P$ because an optimal periodic word exploits a progression of step $> D$ that wraps around modulo $P$.
- **LRAT (Linear Resolution Asymmetric Tautology):** Indexed clausal UNSAT proof format with explicit deletion hints allowing linear-time, machine-checkable refutation replay.
- **OctTrie (`SA2CertEngine`):** Balanced depth-6 radix trie enabling $O(\log T)$ kernel stack depth ($\le 33$ frames) when summing thousands of exact rational dual inequalities inside Lean 4.
- **Epistemic Labels:** `proof-checked` (Lean kernel), `verified` (reproducible exact computation or refereed theorem), `derived` (logical consequence of named inputs), `paper-only` / `reported` (unrefereed preprint), `numerical_approximation` (float64), `conjecture` / `unverified`.
