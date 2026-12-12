# Research & Verification Roadmap

[Uniform prefix comparison](docs/UNIFORM_PREFIX.md) · Open questions include the best unrestricted leading constant for growing progression length and [the three-term liminf](https://github.com/0thernes/erdos-142-atlas/issues/8).

The [research guide](docs/RESEARCH_GUIDE.md) maps recent progress on five-term sets, averaging, partitions and relaxation bounds to the relevant proof files. The [8–28 audit](lab/scale_stability/audit.md) gives the historical baseline.

The [working version](VERSION) tracks updates on main. [Erdős #142](https://www.erdosproblems.com/142) remains **open**.

## Relative asymptotics for triples

The [two-power criterion](lab/order_criterion/README.md) gives a precise target for any fixed log power and offset. Prove that both signed means vanish for the actual three-term extremum, or show that at least one fails for the proposed parameters. A failure excludes only that choice. A finite table or the vanishing of just one mean does not settle the question.

## Earlier research targets

This list records the questions from the earlier core edition. Check the [Atlas bound register](https://github.com/0thernes/erdos-142-atlas/blob/main/BOUND_ZOO.csv) and [current studies](README.md) for subsequent changes.

1. **Bounded-Difference Ladders (`D`-flow):**
   - $k=3$: Advance past the tri-verified $D=84$ plateau ($\beta_3(69\text{--}84) = 1/5$) to $D = 85$ and beyond.
   - $k=4$: Advance past exact $\beta_4(27\text{--}34) = 2/5$ to $D = 35$ (lower witness $21/55$ valid through $D=54$).
   - $k=5$: Close the exact bracket $5/9 \le \beta_5(25\text{--}26) \le 3/5$.
   - $k=6$: Close the exact bracket $13/20 \le \beta_6(11) \le 15/23$ (width $1/460$) and extend $D \ge 12$.
2. **Semidefinite / Lasserre Hierarchy (`Q7`):**
   - With linear Sherali–Adams `Q6` ($6/13$) and all-round $\mathrm{SA}_t$ closed in the companion atlas (`v0.19.6`) and $L_2(H_3(N)) \ge N^{2/3}/2$ established, determine whether fixed-degree Lasserre $L_t(H_3(N))$ achieves linear $\Omega(N)$ or sublinear $o(N)$ density.
3. **Saturation Exponents (`Q10`):**
   - Resolve convergence of $s_3(N)/\sqrt{N} \in [\sqrt{2/3}, 2]$ and tighten the unconditional $k=4$ exponent interval $[1/2, \log_5 3]$.
4. **Finite Groups (`Q13` higher ranks):**
   - Close $120 \le \alpha_4(\mathbb{Z}_4^4) \le 135$ (order 256) and higher odd-prime Heisenberg caps $\alpha_p(H_p)$ for $p \ge 7$.
5. **Exact Combinatorial Frontiers (`Q9`, `Q12`, `Q14`):**
   - Decide $r_3(212) \in \{43, 44\}$; close the $N \in \{101, 102, 103\}$ top-tail log-concavity gap and scan $N \ge 105$; close $31 \le M_{\mathrm{BF}}(5) \le 37$ and kernel-verify Breaker's $N=27$ 5-AP refutation.

## Verification & Tooling Roadmap

- Maintain 100% pass rate on Build Standard v1.2.0 and Playbook v1.3 checks on every tagged release.
- Extend `lake comparator` / Lean 4 blueprint documentation as standalone challenge/solution pairs stabilize.
