# Erdős #142 Frontier Dossier (`0thernes/erdos-142-frontier-dossier`)

Zero-Mathlib Lean 4.35.0 formalizations (23 audited theorems, `leanchecker`-verified), dual-certified zero-`unsafe` Rust bounded-difference density engines, exact entropy & saturation certificates, and forensic-epistemic audits for **Erdős Problem #142** ($10,000 open prize: prove an asymptotic formula for $r_k(N)$).

**Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`, ORCID [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648), GitHub handle `0thernes`)
**Status:** Standalone research repository · **Not peer reviewed** · Erdős #142 remains **OPEN** (`0` grand conjectures retired)
**Standards:** Build Standard for LLMs v1.2.0 (`R1`–`R8`, 10-class R7 taxonomy) & Defensible Independent AI Research Playbook v1.3

---

## Headline Verified Results

1. **Bounded-Difference Density Breakthroughs (`rust/beta_exact.rs` + independent `rust/verify_beta_independent.rs`):**
   - **Closed Open Empty Cell #2 (`k = 3, D = 19`):** Exact $\beta_3(19) = 8/27$ (`V = 14,273,328`, `E = 19,925,242`, period `27`, `first_prog_step = 27`, `prefix_excess = 104`), dual-certified by independent backward & forward zero-float integer Bellman-Ford verifiers (`3/3` live negative tamper tests rejected). By monotonicity, this simultaneously proves **$\beta_3(D) = 8/27$ for all $D \in \{19, \dots, 26\}$**, doubling the known $\beta_3(D)$ table from $D=13$ to $D=26$. The period-27 optimum has zero affine equivalences to the ternary Cantor set $C_3 \pmod{27}$.
   - **Extended $k = 4, 5, 6$:** $\beta_4(7..10) = 6/11$ (`V = 2,021,678`, period `11`, `first_prog_step = 11`), $\beta_5(6) = 11/17$ (`V = 7,316,300`, period `34`), $\beta_6(1..4) = 5/6, 4/5, 4/5, 4/5$.
2. **Exact $\Theta(\sqrt{N})$ Resolution of Opposite Erdős #142 (`lean/Neon4Erdos142/Base4Saturation.lean`):**
   - Machine-proved in zero-Mathlib Lean 4.35.0 (`leanchecker` exit `0`) for **every** $N \ge 1$: $\sqrt{2N/3} \le s_3(N) \le 2\sqrt{N}$, and $s_3(4^t) \le 2^t$ via the shifted base-4 $\{0,1\}$ Cantor set $Q_t$ and carry-free bridge $P_t$.
   - Exact Rust computation (`rust/entropy_sat.rs`) proves $s_3(1..65)$ is 100% monotone with exact hits $s_3(4^t) = 2^t$ and jumps $s_3(4^t + 1) = 2^t + 1$ at $N = 1, 4, 16, 64$.
3. **Degree-2 Sum-of-Squares & Sherali-Adams Blindness Barrier (`lean/Neon4Erdos142/SoSBarrier.lean`):**
   - Zero-`Classical.choice` Lean 4.35.0 proof (`[propext, Quot.sound]`) that $\mathrm{SoS}_2(H_3(N)) \ge N/2$ for all $N \ge 1$ (`SoS₂` cannot even see Roth's $o(N)$!), while HiGHS + analytic witness prove $\mathrm{SA}_2(H_3(N)) \equiv \frac{2}{3} N$ identically.
4. **Exact 3-AP-Free Entropy & Automaton Identity (`rust/entropy_sat.rs`):**
   - Exact $I_3(1..52)$ (`I_3(52) = 1,278,115,032`, `0/52` log-concavity failures, peak $\log_2 I_3(N) / r_3(N) = 1.835180$ at $N = 50$), cross-verifying the exact identity $V(3, D) = I_3(2D)$ across two independent Rust engines for all $D = 1..19$ (`14,273,328`).
5. **Exact Behrend Horizon & Upstream Formalisation Audit (`lean/Neon4Erdos142/FormalAudit.lean`, `upstream-proposal/`):**
   - Exact Kronecker integer arithmetic locates the Behrend Horizon at $(d, m) = (11, 14)$, $N = 27^{11} \approx 5.56 \times 10^{15}$, and corrects the exact Salem–Spencer $\limsup$ to $2^{\log_3 2} \approx 1.54856265$ (full continuum $[1, 2^{\log_3 2}]$).
   - Audits `FormalConjectures/ErdosProblems/142.lean` (`answer := sorry` tautology, missing `3 ≤ k`, stale open status on `erdos_142.variants.lower` vs `3.lean`, and `OAI` vs `FC` divergence at $k \in \{0, 1\}$), with a non-vacuous inductive Hardy $\mathcal{L}\mathcal{E}$ AST proposal in `upstream-proposal/`.

---

## Visual Frontier

![Wave 2 Frontier: Extended beta_k(D), Entropy N<=52, Opposite Saturation s_3(1..65), and SoS_2 Blindness](lab/figures/neon4_wave2_beta19_entropy_sat.png)

Additional figures in `lab/figures/`:
- [`neon4_opposite_and_spinglass.png`](lab/figures/neon4_opposite_and_spinglass.png) — Opposite saturation, spin-glass crystal/glass breathing & Overlap Gap Property, spatial inversion, and spectral inversion.
- [`neon4_leeyang_games_horizon.png`](lab/figures/neon4_leeyang_games_horizon.png) — Complex Lee-Yang zeros of $Z_N(z)$, Sprague-Grundy Nimbers $\mathcal{G}_3(1..21)$, exact integer Behrend Horizon, and certified Affine-$L$-Cut LP hierarchy.

---

## Repository Map

- `lean/` — Zero-Mathlib Lean 4.35.0 library (`Neon4Erdos142`: 23 audited theorems, `0 sorry`, `0` custom axioms, `leanchecker` verified, plus `NegativeTamperTest.lean`).
- `rust/` — Zero-`unsafe` Rust 1.94.1 engines (`beta_exact.rs`, `verify_beta_independent.rs`, `entropy_sat.rs`).
- `lab/` — Exact Python probes, differential verifier (`verify_all_probes.py`), JSON/JSONL certificates (`lab/results/`), and figures (`lab/figures/`).
- `upstream-proposal/` — Targeted specification patch & audit proposal for `google-deepmind/formal-conjectures` (`142.lean`).
- `docs/NEON4_SEAT_REPORT.md` — Official Neon 4 seat report for the multi-model `0thernes/erdos-142-atlas`.
- `NEON4_MASTER_DOSSIER.md`, `AUDIT_LEDGER_R7.md`, `CLAIMS.md`, `CHECKSUMS.sha256`, `repo.yaml`.

---

## Clean-Clone Quickstart

```bash
# 1. Verify all 23 Lean 4.35.0 theorems + independent leanchecker + negative tamper test
cd lean
lake build --wfail
lake env lean VerifyAxioms.lean
lake env leanchecker Neon4Erdos142
! lake env lean NegativeTamperTest.lean   # MUST fail (exit 1)
cd ..

# 2. Compile & run independent zero-unsafe Rust verifiers + live negative tamper test
rustc -C opt-level=3 rust/verify_beta_independent.rs -o rust/verify_beta_independent
./rust/verify_beta_independent 4 7 6 11 00010110111
./rust/verify_beta_independent 4 7 1 2 NONE --expect-fail
rustc -C opt-level=3 rust/entropy_sat.rs -o rust/entropy_sat
./rust/entropy_sat sat 1 16

# 3. Run Python differential & negative verifier + SHA-256 manifest audit
python3 lab/verify_all_probes.py
sha256sum -c CHECKSUMS.sha256
```

---

## Honest Boundaries & AI-Use Disclosure

- Erdős Problem #142 remains **OPEN**. No claim of a proof or asymptotic formula for $r_k(N)$ is made.
- Exact integer/rational certificates and Lean 4.35.0 kernel theorems are deterministic and exact; float64 quantities (complex zeros of $Z_N(z)$, $C_V$, DFT bias, Gowers norms, and `R^2` curve fits) are explicitly labeled `numerical_approximation`.
- Produced interactively with **Gemini 4 Neon** under the direction of Alexander Stephen Donahue (`0thernes`) using live local Lean/Rust/Python execution. Not peer reviewed.
