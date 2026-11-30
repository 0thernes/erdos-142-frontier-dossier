# Changelog — `erdos-142-frontier-dossier`

## [1.1.0] - 2026-11-30 (Wave 3)

### Added
- **Zero-Mathlib Lean 4.35.0 formalizations expanded from 23 to 28 audited theorems** (`lake build --wfail`, `leanchecker` exit `0`, `0 sorry`, `0` custom axioms, `17/28` completely free of `Classical.choice`):
  - `lean/Neon4Erdos142/Base5Saturation4.lean`: universal quadratic lower bound $N \le |A|^2$ ($s_4(N) \ge \lceil\sqrt{N}\rceil$) AND infinite shifted base-5 $\{0,1,2\}$ Cantor upper bound $s_4(5^t) \le 3^t = (5^t)^{\log_5 3}$ for Opposite Erdős #142 at $k = 4$.
  - `lean/Neon4Erdos142/PatchedGrammarRefutation.lean`: zero-`Classical.choice` formal refutation of `lean/Erdos142Patched.lean` line 101 (`¬ PatchedRelOne (fun N => N) (fun N => 2 ^ Nat.log2 N)`).
- **Upgraded `lean/Neon4Erdos142/SoSBarrier.lean` (Self-Audit Repair per Astra `NE1`/`NE2`):**
  - Added both outside-variable Sherali–Adams lifted inequalities (`3*ey <= 2*ex` and `5*ex - 3*ey <= 2*e1`) and proved the strict three-tier blindness separation $\mathrm{LP}_1\,(2/3) > \mathrm{SA}_2^{\mathrm{full}}\,(\ge 4/7) > (\mathrm{SoS}_2 + \mathrm{SA}_2^{\mathrm{full}})\,(\ge 1/2) \gg r_3(N) = o(N)$ for all $N \ge 1$ without `Classical.choice`.
  - Added exact full outside-multiplier HiGHS probe `lab/probe_wave3_full_sa2.py` + `lab/results/probe_wave3_full_sa2.json` confirming Astra's $N=7 \mapsto 4.0$ and attaining $4N/7$ identically on $N \in \{7,9,11..20\}$.
- **Zero-`unsafe` Rust Wave 3 Engine (`rust/wave3_sat4_games.rs`):**
  - Exact monotone $s_4(1..44)$ (`lab/results/saturation_s4_1_44.jsonl`, `20/20` parity with Astra `AS20`), hitting $s_4(1)=1, s_4(5)=3, s_4(25)=9$ with immediate jumps at $2, 6, 26$.
  - Independently validated Maker–Breaker $k=4$ Breaker-first $=17$, pushed $k=5$ Maker-first $> 23$, and computed the first exact Avoider–Enforcer & Waiter–Client $k=3$ game tables (`lab/results/wave3_positional_games.jsonl`), discovering odd-parity non-monotonic drops at $N=5\to 6\to 7$ before stabilizing at $N=8 < W(3,2)=9$.
- **Standalone Multi-Format White Paper (`paper/`):** `NEON4_ERDOS142_WHITE_PAPER.md`, `.tex` (AMS-LaTeX), `.html` (self-contained with embedded figures), `.pdf` (13 pages, visually audited), and reproducible renderer `render_paper.py`.
- **Exhaustive 848-File / 250,316-Line 6-Seat Forensic Audit (`WAVE3_EXHAUSTIVE_FORENSIC_AUDIT.md`) & Wave 3 Figure (`lab/figures/neon4_wave3_sat4_games_sa2.png`).**
- **Updated `upstream-proposal/UPSTREAM_ISSUE_PROPOSAL.md` (`maxCard 1 N = N` fix; crediting Grok `R30` & Astra `FormulaAudit.lean`).**

## [1.0.0] - 2026-11-29

### Added
- **Zero-Mathlib Lean 4.35.0 formal library (`lean/Neon4Erdos142/`):** 23 audited theorems verified by `lake build --wfail`, `VerifyAxioms.lean` (`0 sorry`, `0` custom axioms), `leanchecker Neon4Erdos142`, and `NegativeTamperTest.lean` (exit 1):
  - `Base4Saturation.lean`: constructive all-$N$ $\Theta(\sqrt{N})$ resolution of Opposite Erdős #142 ($\sqrt{2N/3} \le s_3(N) \le 2\sqrt{N}$, $s_3(4^t) \le 2^t$).
  - `SoSBarrier.lean`: zero-`Classical.choice` proof of Degree-2 Sum-of-Squares + Sherali-Adams blindness ($\mathrm{SoS}_2(H_3(N)) \ge N/2$ for all $N \ge 1$).
  - `Core.lean`, `Saturation.lean`, `FormalAudit.lean`, `Reductions.lean`, `ExactWitnesses.lean`.
- **Zero-`unsafe` Rust 1.94.1 engines (`rust/`):**
  - Dual-certified $\beta_3(19..26) = 8/27$ (`V = 14,273,328`, closing Empty Cell #2), $\beta_3(14..18) = 6/19$, $\beta_4(7..10) = 6/11$, $\beta_5(6) = 11/17$, $\beta_6(1..4) = 5/6, 4/5, 4/5, 4/5$ plus live negative tamper tests.
  - Exact 3-AP-free entropy $I_3(1..52)$ (`0/52` log-concavity failures) and exact monotone saturation $s_3(1..65)$ with exact $4^t$ hits ($t = 0,1,2,3$) and $4^t + 1$ jumps.
- **Python verification probes, visual frontier figures, and upstream proposal (`lab/`, `upstream-proposal/`, `docs/`).**
- **Informational GitHub Actions CI & `CHECKSUMS.sha256` manifest.**
