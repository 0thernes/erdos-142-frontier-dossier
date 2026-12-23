# Research & Verification Roadmap

[Uniform prefix comparison](docs/UNIFORM_PREFIX.md) · Open questions include the best unrestricted leading constant for growing progression length and [the three-term liminf](https://github.com/0thernes/erdos-142-atlas/issues/8).

The [research guide](docs/RESEARCH_GUIDE.md) maps recent progress on five-term sets, averaging, partitions and relaxation bounds to the relevant proof files. The [8–28 audit](lab/scale_stability/audit.md) gives the historical baseline.

The [working version](VERSION) tracks updates on main. [Erdős #142](https://www.erdosproblems.com/142) remains **open**.

## Relative asymptotics for triples

The [two-power criterion](lab/order_criterion/README.md) gives a precise target for any fixed log power and offset. Prove that both signed means vanish for the actual three-term extremum, or show that at least one fails for the proposed parameters. A failure excludes only that choice. A finite table or the vanishing of just one mean does not settle the question.

## Four-Stage Bridge to Erdős #142 (22–23 December 2026)

Closing Erdős #142 requires crossing four ordered mathematical barriers beyond constant tuning or finite verification:

1. **Stage 1 — Close the 80-year $k=3$ exponent gap ($\theta_3 \in [1/4, 1/2]$):**
   - *Path 1A (Upper bound $\theta_3 \to 1/2$):* Under the kernel-verified Kelley–Meka log-loss law $\theta_3 = 1/(a+b)$ ([`0thernes/erdos-142-eleven-blindspots`](https://github.com/0thernes/erdos-142-eleven-blindspots), `B21_EntropicU3U4Sifting.lean`, & [`0thernes/erdos-142-singularities-s1-s5-wave4`](https://github.com/0thernes/erdos-142-singularities-s1-s5-wave4), `S5Erdos142Stage1AndShannon.lean`), moving from $\log^4(1/\alpha)$ to $\log^2(1/\alpha)$ requires removing two full $\log(1/\alpha)$ factors via integer PFR (navigating `0TH-2026-087`'s $\ge \log_2(4/3)$ bit $\mathbb{Z}$-boundary leakage) and single-shot spectral/entropic compression or $O(1)$ macro-rounds.
   - *Path 1B (Lower bound $\theta_3 < 1/2$):* The unconditional $dM^2$ separable-norm $x^p$ Behrend curvature lock ($\forall p \ge 2$, `B06_HigherKBarrierAndRecords.lean`) proves that every convex-shell variant cancels $M^p$ identically and stays locked at $\theta_3 = 1/2$; escaping $\sqrt{\log N}$ requires $o(d)$ carry-coupled encodings (`0TH-2026-087` `S5` witnesses at $M=4,5,6$) or non-Archimedean / high-girth hypergraph constructions (past `0TH-2026-087`'s $p$-adic sphere refutation).
2. **Stage 2 — Renormalization stability and exponent existence:** Bypass the failure of Fekete's lemma at the $\sqrt{\log N}$ scale to decide whether $\lim_{N\to\infty} \log(N/r_3(N))/\sqrt{\log N}$ exists.
3. **Stage 3 — Higher-$k$ upper bounds ($k \ge 4$) and the Rankin staircase:** Prove Quadratic Spreadness $\implies$ 4-AP Mixing over $\mathbb{F}_5^n \to \mathbb{Z}$ (`M03`) and Single-Atom Conditioned Cubic Regularity (`M04`, algebraic core in `B19_TensorRankDegree.lean`), and test whether Rankin's power-of-two exponent staircase $1/\lceil\log_2 k\rceil$ (constants certified through **Tier 10 $k=513\text{--}1024$ [`1,022/1,022` consecutive lengths `k=3..1024`] & sharpened all tiers $n\ge 6$ (`>86.71×`) to $\infty$ in `0TH-2026-093` `Tier9RankinAndAllTierTower.lean`** alongside `0TH-2026-089` & `0TH-2026-086`) reflects true asymptotics.
4. **Stage 4 — Exact structural stability and discrete-dimension oscillation:** Even $r_3(N) = N\exp(-(c_3+o(1))\sqrt{\log N})$ leaves $\exp(o(\sqrt{\log N}))$ multiplicative error; resolve whether discrete dimension jumps $d \in \mathbb{Z}$ induce permanent periodic ripples preventing any smooth closed-form $f_k(N) \in \mathcal{F}_1$.

Active companion targets across the live CI-GREEN Lean 4 corpus (including `0TH-2026-076`..`089`, `0TH-2026-090` Coset-Derangement $(\mathbb{Z}/6\mathbb{Z})^n$ & All-$k$ All-Slot GvN, `0TH-2026-091` Unconditional Analytic Crowns, `0TH-2026-092` Norm-Form Varieties / Green #13 & Non-Abelian Schoen $K^4$-BSG, `0TH-2026-093` Seven Zero-Mathlib Frontiers (Tier-10 Rankin `1,022/1,022`, 60 Paley $\le 701$ [$\omega(P_{613})=12$], 39 Shannon $C_{101}$, $\mathrm{Heis}_3(\mathbb{F}_5)$ Phase Inversion $r_3^{\mathrm{eq}}\le 24<25$, 15 Sat Jumps, Shi–Dong ABBA, & Pure-$\mathbb{N}$ Marton PFR), `0TH-2026-094` (FINAL 10/10 Wave-4: Lampert Linear Reverse Rank $\le 9r+8$, 61st Paley Prime $\omega(P_{709})=10$, World-First All-Even-Dim $D=2b$ Infinite Shannon, $\mathrm{SA}_{R3}(17)\le 8.28011920$ Separation, Waiter–Client Non-Monotonicity $N=5\to 6$, All-$k\ge 3$ Saturation, & Hilbert $d$-Cubes), `0TH-2026-095` (Wave-5 #1: Multivariate Combinatorial Nullstellensatz, Chevalley–Warning, All-$n$ EGZ, Pollard–Vosper–Kneser–Freiman $3k-4$, Ruzsa All-$s$ Modeling & Choice-Free $k$-AP Transfer, Katz–Koester–Shkredov Energy, All-Odd-Prime Affine Ovals/Qvist, $M_{\mathrm{BF}}(3)=10$, & Fano-Skewed vs 4-AP $\mathbb{Z}/8\mathbb{Z}$ Density Paradox), `0TH-2026-096` (Wave-5 #3: Sanders Quasipolynomial Bogolyubov–Ruzsa beating classical from $R=20$, Bonami–Beckner $(4,2)$/$(4/3,2)$ & KKL, Mann–Schnirelmann–Lindström–Erdős–Turán–$B_h$–Dirac, Cyclic $B_2[2]$ Dip $11\to 12\to 13$, 3-AP Supersaturation Shockwaves, & All-Odd-Prime Off-Diagonal 3-AP Overtake at $p=13$), `0TH-2026-097` (Wave-5 #2: DeepMind `#10614` Hardy-Field AST, Quantitative Furstenberg–Sárközy over $\mathbb{Z}$, All-Odd-Prime Peluse & 10 Exact Primes $3\le p\le 31$, Constructive RTTV/Green–Tao Transference [`B17` Mitigated!], All-$(k,r)$ VdW/Brauer/Schur & Rado Necessity, and Complete Order-6/Order-8 Non-Abelian Corners), and **`0TH-2026-098` (Wave-6 #2: Universal $\mathbb{F}_p$ Kernel Duality & All-5-Pattern $\alpha^8$ Variety $B_5(p,m)$, Fekete–Behrend–KM Oscillator & Unamortized Rank-Loss Barrier, 7 Exact-Integer Flag-Algebra PSD Duals $m=5,8$, Universal Rosa Drift Cost & Exact $W(p), W(4)=12, W(6)=28$ / Cameron–Erdős $F_3(1..8)$, and Korsky–Zhi–Rudin Triad)**) are indexed live in the hosted [**ISR-IPB v103.0 True 12-Tab Unified Master Atlas & Combined Frontier Dossier Hub**](https://0thernes.github.io/erdos142-battlespace-dashboard/atlas-v103.html).

## Earlier research targets

This list records the questions from the earlier core edition. Check the [Atlas bound register](https://github.com/0thernes/erdos-142-atlas/blob/main/BOUND_ZOO.csv) and [current studies](README.md) for subsequent changes.

1. **Bounded-Difference Ladders (`D`-flow):**
   - $k=3$: Advance past the tri-verified $D=84$ plateau ($\beta_3(69\text{--}84) = 1/5$) to $D = 85$ and beyond.
   - $k=4$: Advance past exact $\beta_4(27\text{--}34) = 2/5$ to $D = 35$ (lower witness $21/55$ valid through $D=54$).
   - $k=5$: Close the exact bracket $5/9 \le \beta_5(25\text{--}26) \le 3/5$.
   - $k=6$: Close the exact bracket $13/20 \le \beta_6(11) \le 15/23$ (width $1/460$) and extend $D \ge 12$.
2. **Semidefinite / Lasserre Hierarchy (`Q7`):**
   - With linear Sherali–Adams `Q6` ($6/13$), all-round $\mathrm{SA}_t$ closed in the companion atlas (`v0.19.6`), exact all-odd-$N$ cyclic $\mathrm{SA}_2 = 4N/7$ ($N\ge 5$) and exact cyclic Lasserre Level-1 Schur breakdown $49\cdot\mathbf{1}^\top(Y - xx^\top)\mathbf{1} = 2N(7-N) < 0$ for all $N \ge 8$ proven in `0TH-2026-087` (`S5Erdos142Stage1AndShannon.lean`), and $L_2(H_3(N)) \ge N^{2/3}/2$ established, determine whether fixed-degree Lasserre $L_t(H_3(N))$ achieves linear $\Omega(N)$ or sublinear $o(N)$ density.
3. **Saturation Exponents (`Q10`):**
   - Resolve convergence of $s_3(N)/\sqrt{N} \in [\sqrt{2/3}, 2]$ and tighten the unconditional $k=4$ exponent interval $[1/2, \log_5 3]$.
4. **Finite Groups (`Q13` higher ranks):**
   - Close exact $r_4((\mathbb{Z}/4\mathbb{Z})^n)$ for $n\ge 5$ (with exact $r_4((\mathbb{Z}/4\mathbb{Z})^4)=128$ and uniform extremal fiber rigidity $\forall u\in\mathbb{F}_2^4,|A_u|=8$ proven in `0TH-2026-089` alongside `erdos142-z4-4-exact128-hadamard`, and sharpened asymptotic exponential upper bound $|A|\le \frac{5}{2}\cdot 3.97652^n+\frac{1}{2}\cdot 2^n$ $\forall n\ge 1$ in `0TH-2026-085`, strictly improving Karam `arXiv:2612.27199`), exact 2D corners $c_2(\mathbb{Z}/m\mathbb{Z})$ for $m\ge 9$ (past `0TH-2026-089`'s pure-kernel exact $c_2(\mathbb{Z}/8\mathbb{Z})=26$), exact 3D corners $c_3(\mathbb{Z}/m\mathbb{Z})$ for $m\ge 5$ (past `0TH-2026-085`'s exact $c_3(\mathbb{Z}/4\mathbb{Z})=42$), and higher odd-prime Heisenberg caps $\alpha_p(H_p)$ for $p \ge 7$ (with `0TH-2026-093` proving the order-343 bracket $49\le r_3^{\mathrm{prog}}(\mathrm{Heis}_3(\mathbb{F}_7))\le 66$ via exact $r_3(\mathbb{F}_7^2)=10$, strict phase inversion $16\le r_3^{\mathrm{eq}}(\mathrm{Heis}_3(\mathbb{F}_5))\le 24 < 25$, and corroborating `0TH-2026-091`'s exact $r_3^{\mathrm{prog}}(\mathrm{Heis}_3(\mathbb{F}_5))=25$ and `0TH-2026-085`'s exact order-27 $\mathrm{Heis}_3(\mathbb{F}_3)$ separation $r_3^{\mathrm{prog}}=9 < 10=r_3^{\mathrm{eq}}$).
5. **Exact Combinatorial Frontiers (`Q9`, `Q12`, `Q14`):**
   - Decide $r_3(212) \in \{43, 44\}$; close the $N \in \{101, 102, 103\}$ top-tail log-concavity gap and scan $N \ge 105$; close $31 \le M_{\mathrm{BF}}(5) \le 37$ and kernel-verify Breaker's $N=27$ 5-AP refutation.

## Verification & Tooling Roadmap

- Maintain 100% pass rate on Build Standard v1.2.0 and Playbook v1.3 checks on every tagged release.
- Extend `lake comparator` / Lean 4 blueprint documentation as standalone challenge/solution pairs stabilize.
