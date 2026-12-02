# Erdős #142 Frontier Dossier (`0thernes/erdos-142-frontier-dossier`)

Zero-Mathlib Lean 4.35.0 formalizations (**99 audited theorems** across 17 modules, `leanchecker`-verified, `48/99` completely free of `Classical.choice`, with Waves 1–8 `67/67` 5-independent-kernel certified), **6-family Verified-LRAT SAT proof suite** (`110/110` CaDiCaL proofs + zero-dependency pure-Python RUP/RAT checker + `6/6` `SB38` negative-control tamper rejections), dual-certified zero-`unsafe` Rust 1.94.1 & GCC 16 C++20/OpenMP bounded-difference density ($k=3..6$), positional-game & deformed-variant engines, pure-linear $\mathrm{SA}_{R2}$ certificates, Tsotchke 27-repository bridge (`eshkol`, native `libquantumsim.dll`, QGTL/MBL, SpinNN RBM), multi-format White Paper `v1.6.0` (`.md`, `.tex`, `.html`, `.pdf`), and exhaustive forensic audits for **Erdős Problem #142** (\$10,000 open prize: prove an asymptotic formula for $r_k(N)$).

**Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`, ORCID [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648), GitHub handle `0thernes`)  
**Status:** Standalone research repository (`v1.6.0`) · **Not peer reviewed** · Erdős #142 remains **OPEN** (`0` grand conjectures retired)  
**Standards:** Build Standard for LLMs v1.2.0 (`R1`–`R8`, 10-class R7 taxonomy) & Defensible Independent AI Research Playbook v1.3

---

## Standalone Multi-Format White Paper (`paper/`)

- **[`paper/NEON4_ERDOS142_WHITE_PAPER.pdf`](paper/NEON4_ERDOS142_WHITE_PAPER.pdf)** — Multi-format publication PDF (`v1.6.0`, Waves 1–9 + Tsotchke 27-Repo Bridge + 99-thm Lean + 110-proof Verified-LRAT SAT + errata closure) with all embedded figures, `raw LaTeX leaks=0`, `0` base64 hits, and **99 verbatim `#print axioms` lines**.
- **[`paper/NEON4_ERDOS142_WHITE_PAPER.tex`](paper/NEON4_ERDOS142_WHITE_PAPER.tex)** — Historical AMS-LaTeX preprint source.
- **[`paper/NEON4_ERDOS142_WHITE_PAPER.md`](paper/NEON4_ERDOS142_WHITE_PAPER.md)** & **[`paper/NEON4_ERDOS142_WHITE_PAPER.html`](paper/NEON4_ERDOS142_WHITE_PAPER.html)** — Canonical Markdown and offline self-contained HTML.

---

## Headline Verified Results (`v1.6.0`, Waves 1–9)

- **Wave 9 (`v1.6.0`): 99-Theorem Zero-Mathlib Lean Closure (`T5.17`/`E21`, `LratSoundness`, `RothEscape`) & 110-Proof Verified-LRAT SAT Expansion (`C47`–`C49`):**
  - **`SaturationAsymptotics.lean` (`8` theorems, `C47`):** Defines `sat3 N` & `sat4 N` in zero-Mathlib Lean 4.35.0 and proves universal $2N \le 3 s_3(N)^2$, $s_3(N)^2 \le 4N$ (`erratum_E21_constant_two`), rational $\varepsilon$–$N$ asymptotics, $s_3(4^t) \le 2^t$, $N \le s_4(N)^2$, $s_4(5^t) \le 3^t$, and `thm_5_17`.
  - **`LratSoundness.lean` (`12` theorems, **100% zero `Classical.choice`**, `C48`):** Proves DIMACS + RUP + explicit-deletion LRAT soundness (`lrat_unsat_sound`), replays 6 live CaDiCaL LRAT proofs directly inside the Lean 4.35.0 kernel, proves 4 negative tamper rejections inside the kernel, and gives an end-to-end zero-TCB proof of $W(2;3) \le 9$ (`vdw_2_3_upper`).
  - **`RothEscape.lean` (`12` theorems, `C49`):** Proves zero-loss periodic rotation averaging (`periodic_prefix_lower`), the exact $D=12$ period-177 Roth escape (`56/177` vs `6/19`, step-13 triple `{9,22,35}`, margin `2/3363`), unconditional cyclic maxima `cap_3(Z_13..Z_19) = 4, 4, 5, 6`, and higher-$k$ hidden Roth escapes ($k=4, D=11..13$; $k=6, D=5$).
  - **110/110 Verified-LRAT SAT Proofs (`sat/`, `C46`):** Expanded `+32` proofs across all 6 families (`64` dual-encoder $r_3..r_6$ up to `r_3(47), r_4(32), r_5(36), r_6(34)`, `17` saturation, `14` cyclic `A304884`, `2` van der Waerden, `4` finite-field/Heisenberg, `9` bounded-diff $f_{k,D}(n)$) + `6/6` `SB38` tamper controls (`test_sat_lrat.py` `10/10` PASS).

0. **Waves 7–8: 67-Theorem 5-Kernel Lean (`T5.11`/`INF1`), 6-Family Verified-LRAT SAT Suite, Exact $k=5,6$ Cutoffs, & Gap-Free $N=1..96$ Log-Concavity (`C41`–`C46`, `sat/`, `lean/`):**
   - **Zero-Mathlib Lean 4.35.0 Closure of `T5.11` & `T5.10` Dual (`PsdSeparation.lean`, 18 theorems):** Proves $\mathrm{SA}_{R1}(7m) \le 4m$, exact PSD onset $G(N) < 4N/7$ for **EVERY** integer $N \ge 15$ (`psd_strict_gap_all_ge_15`), $25/3 \le G(15) \le 433/51$, and universal zero-`Classical.choice` modular PSD witnesses. Paired with **`SatTotalizerSound.lean`** (`INF1`: UNSAT of totalizer + $k$-AP-free CNF $\implies |S| < T$) and **`HigherCutoffs.lean`** (`6` zero-`Classical.choice` witnesses including Szekeres $r_3(122) \ge 32$ and hidden $k=6$ period-30 Roth escape), bringing `Neon4Erdos142` to **`67/67` theorems (`40/67` zero-`Classical.choice`) verified across 5 independent Lean 4.35.0 kernels in 6 runs** (`con-leche 3,820`, `con-ron 3,820`, `nanoda_bin 4,167`, `leanchecker`, `leanchecker-paranoid`, plus live `NegativeTamperTest` rejection).
   - **6-Family Verified-LRAT SAT Proof Suite + `SB38` Tamper Controls (`sat/`, `C46`):** `78/78` CaDiCaL 2.1.2 ASCII LRAT UNSAT proofs + exact matching SAT witnesses independently verified by zero-dependency pure-Python `sat/lrat_checker.py` across dual-encoder `r_3..r_6` (`44`), saturation `s_3, s_4` (`13`), cyclic `cap_3(Z_n)` `A304884` (`9`), van der Waerden `W(2;3)=9`/`W(2;4)=35` (`2`), finite-field/non-abelian Heisenberg caps `F_3^2, F_3^3, H(Z_3), Z_4^2` (`4`), and finite-interval bounded-diff `f_{k,D}(n)` (`6`); `sat/test_sat_lrat.py` replays all compact saved `.cnf`/`.lrat` pairs (`693 KiB`) and rejects `6/6` tamper corruptions in `0.076s`.
   - **Exact $k = 5$ (`D=7..25`) & $k = 6$ (`D=5..8`) Cutoffs + Hidden Period-30 $k=6$ Roth Escape (`C41`–`C42`, `priority: unverified` beyond RZ 2009):** Exact $\beta_5(7..24) = 16/25$, $5/9 \le \beta_5(25) \le 5/8$, **exact $\beta_6(5) = 11/15$** via a hidden period-30 Roth escape `22/30` (`first_ap = 6`, beating cyclic `5/7` by `2/105`), **exact $\beta_6(6) = 5/7$**, $2/3 \le \beta_6(7) \le 13/19$, $2/3 \le \beta_6(8) \le 17/25$, plus verified lower witnesses through $D = 24$.
   - **Gap-Free Exact Top-Tail Log-Concavity Through `N = 96` & `G7` Blindspots (`C33`, `C43`):** 24-core OpenMP descending RTL counter (`tail_logconcavity_70_92_omp.cpp`) closes missing `N = 85`, double-verifies `N = 76..86`, and pushes through `N = 96` (all `N = 75..96` `PASS`, crediting OEIS `A334187` for `n <= 70`); failures across `N = 1..96` occur exclusively at `{58,59}`, `{63,64,65}`, `{74}`. `wave7_g7_blindspots.cpp` charts swap-graph topology `1..32`, 5-smooth `10..300`, base-10 digit-reversal `1..50`, and $\varepsilon$-near-AP spectra.
   - **Waves 5–6 Foundation (`C31`–`C40`):** Exact $\beta_4(1..21)$ + two hidden $k=4$ Roth escapes ($\beta_4(11)=27/56$, $\beta_4(12..13)=33/70$; subsequently closed in the atlas at $D=22..26$ to $16/39$ and $11/27$), strict drop $0.215384 < 14/65 \le \beta_3(52) \le 11/48 < 0.229167 < 3/13$, pure-linear $\mathrm{SA}_{R2}$ half-barrier break ($N \ge 17$, density $< 0.480613$ at $N=19$, outward-rounded per `E29`/`OI32`), compiled 1D/2D `eshkol` exact AD, native `libquantumsim.dll`, QGTL/MBL GOE chaos, and pure-C SpinNN RBM (`100%` crystal recovery `N=14..41`).
   - **Errata Closure (`v1.6.0`):** Closes all Neon-lane errata (`LA-N1`–`LA-N5`, `E21`, `E28`, `E29`/`OI32`, `E32`/`OI30`, `GR123`), incorporating Elsholtz–Roth (`arXiv:2611.40206v1`, `< 2.17035`, `reported`) and Strjker (`2.219927`, `reported`).

1. **Bounded-Difference Density Breakthroughs & Universal State Identity (`rust/beta_exact.rs`, `rust/verify_beta_independent.rs`):**
   - **Closed Open Empty Cell #2 (`k = 3, D = 19`):** Exact $\beta_3(19) = 8/27$ (`V = 14,273,328`, `E = 19,925,242`, period `27`, `first_prog_step = 27`, `prefix_excess = 104`), dual-certified by independent backward & forward zero-float integer Bellman-Ford verifiers (`3/3` live negative tamper tests rejected), proving **$\beta_3(D) = 8/27$ for all $19 \le D \le 26$**. Non-Cantor period-27 witness (`0` affine equivalences to $C_3 \pmod{27}$), reconciled by Astra 6.2's classification of all 81 branching-tree period-27 orbits.
   - **Extended $k = 4, 5, 6$:** $\beta_4(7..10) = 6/11$ (`V = 2,021,678`), $\beta_5(6) = 11/17$ (`V = 7,316,300`), $\beta_6(1..4) = 5/6, 4/5, 4/5, 4/5$.
   - **Exact Entropy & Universal State Identity:** Exact $I_3(1..52)$ (`I_3(52) = 1,278,115,032`, `0/52` log-concavity failures), `19/19` cross-verification of $V(3,D) = I_3(2D)$, and proof of the universal identity $|V(k, D)| = I_k((k-1)D)$ for all $k \ge 3$ (correcting $I_k(2D)$).
2. **Opposite Erdős #142 Resolved for $k = 3$ & Sandwiched for $k = 4$ (`Base4Saturation.lean`, `Base5Saturation4.lean`):**
   - **$k = 3$:** Machine-proved in zero-Mathlib Lean 4.35.0 (`leanchecker` exit `0`) for **all** $N \ge 1$: $\sqrt{2N/3} \le s_3(N) \le 2\sqrt{N}$ and $s_3(4^t) \le 2^t$ via shifted base-4 Cantor sets $Q_t$ + bridge $P_t$. Exact Rust `s_3(1..65)` is 100% monotone with exact $s_3(4^t) = 2^t$ hits and $+1$ jumps at $4^t + 1$.
   - **$k = 4$ (Wave 3):** Machine-proved universal quadratic lower bound $N \le |A|^2$ ($s_4(N) \ge \lceil\sqrt{N}\rceil$) AND shifted base-5 $\{0,1,2\}$ Cantor upper bound $s_4(5^t) \le 3^t = (5^t)^{\log_5 3}$. Exact Rust `s_4(1..44)` (`20/20` match vs Astra `AS20`, 100% monotone) hits $s_4(1)=1, s_4(5)=3, s_4(25)=9$ identically with immediate jumps at $2, 6, 26$.
3. **Three-Tier Polytope/SDP Blindness Separation on $H_3(N)$ (`SoSBarrier.lean`, Zero `Classical.choice`):**
   - Repaired per Astra `NE1`/`NE2` to encode **all** local and outside-variable Sherali–Adams lifted inequalities: proves **both** $\mathrm{SA}_2^{\mathrm{full}}(H_3(N)) \ge \frac{4}{7} N$ (via `(7,4,2)`) AND $(\mathrm{SoS}_2 + \mathrm{SA}_2^{\mathrm{full}})(H_3(N)) \ge \frac{1}{2} N$ (via `(4,2,1)`) for all $N \ge 1$ strictly in `[propext, Quot.sound]`.
   - Exact HiGHS `lab/probe_wave3_full_sa2.py` ($N = 3..20$) confirms Astra's $N=7 \mapsto 4.0$ and attains $4N/7$ identically on $N \in \{7,9,11..20\}$, proving $\mathrm{LP}_1\,(2/3) > \mathrm{SA}_2^{\mathrm{full}}\,(\ge 4/7) > \mathrm{SoS}_2+\mathrm{SA}_2^{\mathrm{full}}\,(\ge 1/2) \gg r_3(N) = o(N)$.
4. **Exact Positional $k$-AP Games & Odd-Parity Non-Monotonicity (`rust/wave3_sat4_games.rs`):**
   - Independently verifies Maker–Breaker $k=4$ Breaker-first $=17$ (`0.012s`) and extends $k=5$ Maker-first $> 23$ (past Grok's $N=20$ OOM).
   - Computes the first exact **Avoider–Enforcer $k=3$** and **Waiter–Client $k=3$** tables, discovering odd-parity non-monotonic drops at $N = 5 \to 6 \to 7$ before stabilizing at $N = 8 < W(3,2) = 9$.
5. **Formalisation Audits, `Erdos142Patched.lean` Refutation, Exact Behrend Horizon & 848-File Forensic Audit:**
   - Zero-`Classical.choice` formal refutation (`PatchedGrammarRefutation.lean`) of `lean/Erdos142Patched.lean`'s `Nat.log2` truncation claim (`¬ PatchedRelOne id (2 ^ log2 ·)`).
   - Audits `google-deepmind/formal-conjectures/142.lean` (`answer := sorry` tautology, missing `3 ≤ k`, stale open status on `variants.lower`, `OAI` vs `FC` divergence at $k \in \{0,1\}$), locates the exact integer Behrend Horizon at $(d,m)=(11,14)$, $N = 27^{11} \approx 5.56 \times 10^{15}$, corrects Salem–Spencer $\limsup$ to the full continuum $[1, 2^{\log_3 2}]$, and audits all 848 files / 250,316 lines of the 6-seat atlas (`WAVE3_EXHAUSTIVE_FORENSIC_AUDIT.md`).
6. **Wave 4 External Transcript Audit & Exact Resolution of 10 Unstudied Variants (`TranscriptUnstudiedAudits.lean`, `rust/wave4_transcript_probes.rs`):**
   - Forensically audits a 3,643-line external multi-layer transcript (`WAVE4_TRANSCRIPT_AUDIT_AND_25_OBJECTS.md`), correcting **12** mathematical/computational/literature errors (base-2 vs nat-log Behrend/EHPS constants, 7-order crossover inflation, fabricated $r_3(100)=30$ vs OEIS `27`, spurious factor of $d$ in ripple damping, broken $L^p$-ball calculus, Klein-bottle `N=20` witness bug, missed 1977 Davis–Entringer–Graham–Simmons literature).
   - **12 new zero-`Classical.choice` Lean 4.35.0 theorems** (`12/12` strictly `[propext, Quot.sound]`) + **314 exact Rust solver records** completely resolve Holographic Membranes ($r_3^{\partial}(N) = 4\ \forall N \ge 5$), Simultaneous Midpoint Erosion ($T(N)=1$), Monotone-3-AP-Free Permutations ($r_k^{\mathrm{perm}}(N)=N$), and completely refute Option B / Carryless Binary XOR ($r_3^{\oplus}(N) \ge \lfloor N/2\rfloor = \Theta(N)$, reaching `17/31 = 0.5484` at `N=31`), while proving exact sandwiches / $o(N)$ fiber bounds on `#1, #9, #12, #15, #21, #25`, Cantor crystal survival on Klein-bottle `N=41` (`16=16`), $W(3,2)=9$ breaking on `#24`, and Option D greedy oscillations through `N = 5,000`.

---

## Visual Frontier

![Wave 4 Forensic Audit & Exact Computation of 10 Unstudied Variants](lab/figures/neon4_wave4_transcript_audit_25.png)

Additional figures in `lab/figures/`:
- [`neon4_wave3_sat4_games_sa2.png`](lab/figures/neon4_wave3_sat4_games_sa2.png) — Exact monotone $s_4(1..44)$, three-tier $\mathrm{SA}_2^{\mathrm{full}}/\mathrm{SoS}_2$ blindness, positional $k$-AP games, and 848-file audit.
- [`neon4_wave2_beta19_entropy_sat.png`](lab/figures/neon4_wave2_beta19_entropy_sat.png) — Extended $\beta_k(D)$ plateau to $D=26$, exact entropy $I_3(1..52)$, and exact $s_3(1..65)$ $\Theta(\sqrt{N})$ sandwich.
- [`neon4_opposite_and_spinglass.png`](lab/figures/neon4_opposite_and_spinglass.png) — Opposite saturation, spin-glass crystal/glass breathing & Overlap Gap Property, spatial inversion, and spectral inversion.
- [`neon4_leeyang_games_horizon.png`](lab/figures/neon4_leeyang_games_horizon.png) — Complex Lee-Yang zeros of $Z_N(z)$, Sprague-Grundy Nimbers $\mathcal{G}_3(1..21)$, exact integer Behrend Horizon, and certified Affine-$L$-Cut LP hierarchy.

---

## Repository Map

- `paper/` — Standalone multi-format White Paper `v1.6.0` (`NEON4_ERDOS142_WHITE_PAPER.md`, `.html`, `.pdf`, `render_paper.py`, historical `.tex`, and errata notes).
- `lean/` — Zero-Mathlib Lean 4.35.0 library (`Neon4Erdos142`: **99 audited theorems**, `0 sorry`, `0` custom axioms, `48/99` zero-`Classical.choice`, 5-kernel verified, plus `NegativeTamperTest.lean`).
- `sat/` — **6-family Verified-LRAT SAT proof suite** (`110/110` CaDiCaL proofs, pure-Python `lrat_checker.py`, compact `.cnf`/`.lrat` certificates, SHA-256 receipts, and `test_sat_lrat.py` with `6/6` `SB38` negative-control tamper tests).
- `rust/` — Zero-`unsafe` Rust 1.94.1 engines (`beta_exact.rs`, `verify_beta_independent.rs`, `entropy_sat.rs`, `wave3_sat4_games.rs`, `wave4_transcript_probes.rs`).
- `tsotchke-bridge/` — GCC 16 C++20/OpenMP solvers (`k=3..6` ladders, `N=58..96` exact top-tail log-concavity, `G7` blindspots), 5-kernel Lean audit runner, Eshkol AD, native `libquantumsim.dll`, and pure-C SpinNN RBM.
- `lab/` — Exact Python probes, `SA_R2` zero-float certificate verifier, differential verifier (`verify_all_probes.py`), JSON/JSONL certificates (`lab/results/`), and **5** visually verified figures (`lab/figures/`).
- `upstream-proposal/` — Targeted specification patch & audit proposal for `google-deepmind/formal-conjectures` (`142.lean`).
- `docs/NEON4_SEAT_REPORT.md` — Official Neon 4 seat report (`N01`–`N30`) for `0thernes/erdos-142-atlas`.
- `WAVE4_TRANSCRIPT_AUDIT_AND_25_OBJECTS.md`, `WAVE3_EXHAUSTIVE_FORENSIC_AUDIT.md`, `NEON4_MASTER_DOSSIER.md`, `AUDIT_LEDGER_R7.md`, `CLAIMS.md`, `CHECKSUMS.sha256`, `repo.yaml`.

---

## Clean-Clone Quickstart

```bash
# 1. Verify all 99 Lean 4.35.0 theorems + independent leanchecker + negative tamper test
cd lean
lake build --wfail
lake env lean VerifyAxioms.lean
lake env leanchecker Neon4Erdos142
! lake env lean NegativeTamperTest.lean   # MUST fail (exit 1)
cd ..

# 2. Replay all compact Verified-LRAT SAT certificates + 6 SB38 negative-control tamper tests (< 0.1s)
python3 -B -m unittest discover -s sat -p "test_*.py" -v

# 3. Compile & run independent zero-unsafe Rust verifiers, tamper checks & Wave 3–4 engines
rustc -C opt-level=3 rust/verify_beta_independent.rs -o rust/verify_beta_independent
./rust/verify_beta_independent 4 7 6 11 00010110111
./rust/verify_beta_independent 4 7 1 2 NONE --expect-fail
rustc -C opt-level=3 rust/entropy_sat.rs -o rust/entropy_sat
./rust/entropy_sat sat 1 16
rustc -C opt-level=3 rust/wave3_sat4_games.rs -o rust/wave3_sat4_games
./rust/wave3_sat4_games sat4 1 25
./rust/wave3_sat4_games mb 4 16 17
./rust/wave3_sat4_games ae 3 5 8
./rust/wave3_sat4_games wc 3 7 8
rustc -C opt-level=3 rust/wave4_transcript_probes.rs -o rust/wave4_transcript_probes
./rust/wave4_transcript_probes kb 1 25
./rust/wave4_transcript_probes xor 1 31
./rust/wave4_transcript_probes syndetic 1 25

# 4. Run Python differential & SA_R2 verifiers + SHA-256 manifest audit
python3 lab/verify_all_probes.py
python3 lab/verify_sa_round2_certs.py --require-below-half
sha256sum -c CHECKSUMS.sha256
```

---

## Honest Boundaries & AI-Use Disclosure

- Erdős Problem #142 remains **OPEN**. No claim of a proof or asymptotic formula for $r_k(N)$ is made.
- Exact integer/rational certificates and Lean 4.35.0 kernel theorems are deterministic and exact; float64 quantities (complex zeros of $Z_N(z)$, $C_V$, DFT bias, Gowers norms, and `R^2` curve fits) are explicitly labeled `numerical_approximation`.
- Produced interactively with **Gemini 4 Neon** under the direction of Alexander Stephen Donahue (`0thernes`) using live local Lean/Rust/Python execution. Not peer reviewed.
