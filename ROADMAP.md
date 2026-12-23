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
3. **Stage 3 — Higher-$k$ upper bounds ($k \ge 4$) and the Rankin staircase:** Prove Quadratic Spreadness $\implies$ 4-AP Mixing over $\mathbb{F}_5^n \to \mathbb{Z}$ (`M03`) and Single-Atom Conditioned Cubic Regularity (`M04`, algebraic core in `B19_TensorRankDegree.lean`), and test whether Rankin's power-of-two exponent staircase $1/\lceil\log_2 k\rceil$ (constants certified through Tier 9 $k=257\text{--}512$ [`510/510` consecutive lengths `k=3..512`] & all tiers $n\ge 6$ to $\infty$ in `0TH-2026-089` `P05_AllTierRankinInfiniteHorizon.lean` & `0TH-2026-086` `Tier8AndAllTierRankin.lean`) reflects true asymptotics.
4. **Stage 4 — Exact structural stability and discrete-dimension oscillation:** Even $r_3(N) = N\exp(-(c_3+o(1))\sqrt{\log N})$ leaves $\exp(o(\sqrt{\log N}))$ multiplicative error; resolve whether discrete dimension jumps $d \in \mathbb{Z}$ induce permanent periodic ripples preventing any smooth closed-form $f_k(N) \in \mathcal{F}_1$.

Active companion targets across the **96-suite / 51,868-declaration** live CI-GREEN Lean 4 corpus (including `0TH-2026-076` Eleven-Blindspots, `0TH-2026-077` Campaign `v65.0`, `0TH-2026-078` Target M04, `0TH-2026-079` Five Grand Singularities, `0TH-2026-080` All-Order Gowers / $\mathrm{UT}_{s+1}(\mathbb{Z})$ / Extremals, `0TH-2026-081` Operations OP-10–OP-21, `0TH-2026-082` Campaign `v67.0`, `0TH-2026-083` Target M03 Effective $r_4(\mathbb{F}_5^n)$ & M18 $(\mathbb{Z}/4\mathbb{Z})^n$, `0TH-2026-084` Ten-Frontier Pure-Kernel Sweep, `0TH-2026-085` Karam $(\mathbb{Z}/4\mathbb{Z})^n$ Exponential & Pure-Kernel Extremals, `0TH-2026-086` Seven Zero-Mathlib Frontier Pillars, `0TH-2026-087` Wave-4 Five Grand Singularities `S1`–`S5`, `0TH-2026-088` Six Unexplored Frontiers, and **`0TH-2026-089` Kneser Addition, All-Prime EG, Croot–Sisask $L^{2m}$, Tier-9 Rankin (`510/510` lengths `k=3..512`), Exact $c_2(\mathbb{Z}/8\mathbb{Z})=26$, 48 Paley Primes `≤557`, & Infinite $D=8$ Shannon Family `C_{16j+13}` + `C_85`**) are indexed live in the hosted [**ISR-IPB v89.0 True 12-Tab Unified Master Atlas & Combined Frontier Dossier Hub**](https://0thernes.github.io/erdos142-battlespace-dashboard/atlas-v89.html).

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
   - Close exact $r_4((\mathbb{Z}/4\mathbb{Z})^n)$ for $n\ge 5$ (with exact $r_4((\mathbb{Z}/4\mathbb{Z})^4)=128$ and uniform extremal fiber rigidity $\forall u\in\mathbb{F}_2^4,|A_u|=8$ proven in `0TH-2026-089` alongside `erdos142-z4-4-exact128-hadamard`, and sharpened asymptotic exponential upper bound $|A|\le \frac{5}{2}\cdot 3.97652^n+\frac{1}{2}\cdot 2^n$ $\forall n\ge 1$ in `0TH-2026-085`, strictly improving Karam `arXiv:2612.27199`), exact 2D corners $c_2(\mathbb{Z}/m\mathbb{Z})$ for $m\ge 9$ (past `0TH-2026-089`'s pure-kernel exact $c_2(\mathbb{Z}/8\mathbb{Z})=26$), exact 3D corners $c_3(\mathbb{Z}/m\mathbb{Z})$ for $m\ge 5$ (past `0TH-2026-085`'s exact $c_3(\mathbb{Z}/4\mathbb{Z})=42$), and higher odd-prime Heisenberg caps $\alpha_p(H_p)$ for $p \ge 5$ (past `0TH-2026-085`'s exact order-27 $\mathrm{Heis}_3(\mathbb{F}_3)$ separation $r_3^{\mathrm{prog}}=9 < 10=r_3^{\mathrm{eq}}$).
5. **Exact Combinatorial Frontiers (`Q9`, `Q12`, `Q14`):**
   - Decide $r_3(212) \in \{43, 44\}$; close the $N \in \{101, 102, 103\}$ top-tail log-concavity gap and scan $N \ge 105$; close $31 \le M_{\mathrm{BF}}(5) \le 37$ and kernel-verify Breaker's $N=27$ 5-AP refutation.

## Verification & Tooling Roadmap

- Maintain 100% pass rate on Build Standard v1.2.0 and Playbook v1.3 checks on every tagged release.
- Extend `lake comparator` / Lean 4 blueprint documentation as standalone challenge/solution pairs stabilize.
