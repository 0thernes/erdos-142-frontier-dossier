# Changelog — `erdos-142-frontier-dossier`

## [1.3.0] - 2026-11-30 (Wave 5 & Tsotchke 27-Repo Bridge)

### Added
- **Pure Linear Round-2 Sherali–Adams Half-Barrier Break (`C31`, zero-float certified):** Proved pure 3-local Boolean consistency (`SA3_atoms`) stays blind at $2N/3$ ($\forall N \ge 6$), while pure linear Round-2 Sherali–Adams ($\mathrm{SA}_{R2}$, zero PSD!) crosses strictly below $1/2$ at exact onset $N = 17$ ($\le 20{,}715{,}833/2{,}500{,}000 \approx 8.286333$, `0.487431/site`), tightening to `0.483758/site` ($N=18$) and `0.480612/site` ($N=19$) — completing the 5-tier separation `2/3 > 4/7 > 1/2 > SA_R2 (<=0.480612) > SoS_4 (<=0.434860) >> o(N)`. Added zero-dependency verifier `lab/verify_sa_round2_certs.py --require-below-half` + `lab/results/sa_round2_cert_N16..19.json` + `notes/SA_ROUND2_HALF_BARRIER_BREAK.md`.
- **Tsotchke 27-Repository Powered Breakthroughs (`tsotchke-bridge/`, `C32`–`C36`):**
  - **5-Independent-Kernel / 6-Run Lean 4.35.0 Certification (`C32`):** All 40 `Neon4Erdos142` theorems passed `lean v4.35.0`, `leanchecker --fresh`, `leanchecker-paranoid --fresh`, `con-leche --verified` (`3,043` decls), `con-ron --verified` (`3,043` decls), `nanoda_bin` (`3,307` decls), and live `NegativeTamperTest.lean` rejection (`tsotchke-bridge/results/neon4_six_kernel_audit.txt`).
  - **Recurring Crystalline-Jump Log-Concavity Failure (`C33`):** GCC 16.1.0 `__uint128_t` tail probe (`N=58..66`) reproduces Astra's $N=58,59$ break and proves log-concavity breaks **again across 3 consecutive lengths** at $r_3: 19 \to 20$: $N=63$ (`ratio 0.3919`), $N=64$ (`ratio 0.4799`), $N=65$ (`ratio 0.7323`), recovering at $N=66$ (`1.3417`).
  - **World-Record $\beta_3(39) \in [3/13,\, 4/17]$ (`C34`):** Tightened past Astra's `61/250` through `17/70 -> 6/25 -> 5/21 -> 19/80 -> 4/17` (`5,926,046` verified inequalities, $17 f_{39}(n) \le 4n + 108$, width `1/221 = 0.004525`).
  - **Compiled `tsotchke/eshkol` v1.3.6-evolve Exact-AD Variational Audit (`C35`):** Proved Behrend stationarity (`1.11e-16`), `0.1020148 / sqrt(ln N)` ripple coefficient, strict asymptotic 1D convexity at $\beta=0$ (`Hessian = +357 > 0`), and finite-$d=20$ optimum $\beta^* = 0.0024525$ (`grad = -6.66e-15`).
  - **Moonlab / QGTL / MBL Quantum Spin-Glass Audit (`C36`):** Refuted uniform volume-law entanglement (`0.0000 bits` at crystals `N=5, 14` vs `5.0698 bits` at glassy `N=23`), discovered **GOE quantum chaos** ($\langle r \rangle = 0.5333, 0.5183, 0.5366$ for $N=9..11$), and mapped QGTL Fubini–Study susceptibility peaks (`g_ss = 28.83` at $N=9$, `21.40` at $N=12$).
- **Priority & Errata Governance (`E01`–`E15`):** Reclassified `C18` (`Base4Saturation.lean`) to Class `(E)` crediting Csajbók–Nagy (2024/2025, `arXiv:2401.06283` Thm 4.13); explicitly credited Raff–Zeilberger (2009) on `C17`; added `docs/NOVELTY_CHECKLIST.md`, `notes/RATIO_SEPARATION_NOTE.md`, `notes/BETA_DECAY_AND_D27_MEMORY_ANALYSIS.md`, and Wave 5 Section 12 in `paper/NEON4_ERDOS142_WHITE_PAPER.{md,html,pdf}`.

## [1.2.0] - 2026-11-30 (Wave 4)

### Added
- **Zero-Mathlib Lean 4.35.0 formalizations expanded from 28 to 40 audited theorems** (`lake build --wfail` 13/13 jobs, `leanchecker` exit `0`, `0 sorry`, `0` custom axioms, **`29/40` completely free of `Classical.choice`**, including **`12/12` Wave 4 theorems strictly in `[propext, Quot.sound]`**):
  - `lean/Neon4Erdos142/TranscriptUnstudiedAudits.lean`:
    - **Object `#3` (Holographic Boundary Membrane):** completely solved — $r_3^{\partial}(N) = 4$ for **all** $N \ge 5$ (`holographic_membrane_no_interior_ge4`, `holographic_membrane_only_boundary_four`, `holographic_membrane_four_achievable`), with unique extremizer $\{0, 1, N-2, N-1\}$ for all $N \ge 8$.
    - **Object `#5` (Simultaneous Midpoint Erosion):** completely solved — 1-step collapse from $[0, N)$ to $\{0, N-1\}$ ($T(N)=1, |A_\infty|=2$) for all $N \ge 3$ (`midpoint_erosion_one_step_collapse`).
    - **Object `#18` / Option B (Carryless Binary XOR $a \oplus c = 2b$):** completely refuted — odd binary popcount proves $r_3^{\oplus}(N) \ge \lfloor N/2 \rfloor = \Theta(N)$ (`xor_shift_odd_popcount_valid`, `odd_popcount_count_even`).
    - **Object `#20` (Monotone-3-AP-Free Permutations):** completely solved via recursive parity-split — $r_k^{\mathrm{perm}}(N) = N$ for all $k \ge 3$ (`parity_split_perm_monotone_3ap_free`, crediting Davis–Entringer–Graham–Simmons 1977).
    - **Objects `#1, #9, #15, #21, #25`:** exact linear lower bound $r_3^{\mathrm{alt}}(N) \ge 2\lfloor N/4\rfloor$, Klein-bottle sandwich $r_3(\lfloor N/2\rfloor) \le r_3^{\mathrm{KB}}(N) \le r_3(N)$, Braid sublinear bound $r_3^{\mathrm{Braid}}(N) \le r_3(\lfloor N/2\rfloor)+r_3(\lceil N/2\rceil) = o(N)$, Prime-$\Omega$ fiber bound $r_3^{\Omega}(N) \le (\lfloor\log_2 N\rfloor+1)r_3(N) = o(N)$, and Syndetic gap barrier $N \le \tau(|L|+1)$ refuting $O(\log N)$ gaps for all large $N$.
- **Zero-`unsafe` Rust Wave 4 Engine (`rust/wave4_transcript_probes.rs` $\to$ `lab/results/wave4_transcript_objects.jsonl`, `314` exact witness records):**
  - Exact Klein-bottle $r_3^{\mathrm{KB}}(1..42)$ (13 splits, refuting Cantor self-destruction at `N=41: 16=16`), Carryless XOR $r_3^{\oplus}(1..40)$ (`N=31: 17/31 = 0.5484 > odd_pop_lb`), Parity-Locked balanced `m(2..32)`, Braid `1..42`, AM-GM `1..42`, Prime-$\Omega$ `1..34` (exposing `24/34 = 0.706` pre-asymptotic trap), 2-Color Disjoint `1..26` (exact $W(3,2)=9$ break), Syndetic $\tau_{\min}(1..42)$, and Option D greedy vs base-3 Cantor (`N=20..5000`, oscillating `0.81×–1.28×` with zero Behrend emergence).
- **Wave 4 Forensic Audit Report (`WAVE4_TRANSCRIPT_AUDIT_AND_25_OBJECTS.md`):** Audited 12 mathematical/computational/literature errors (`T01`–`T12`) in the external 3,643-line multi-layer transcript plus a complete 25-object + Options A–E classification preserving all 13 remaining open gaps.
- **Wave 4 4-Panel Publication Figure (`lab/figures/neon4_wave4_transcript_audit_25.png`, visually verified) & Upgraded 16-Page White Paper `v1.2.0` (`paper/NEON4_ERDOS142_WHITE_PAPER.{md,tex,html,pdf}`, `raw LaTeX leaks=0`, visually verified across all 16 pages).**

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
