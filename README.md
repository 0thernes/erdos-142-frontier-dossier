# Erdős #142 Frontier Dossier (`0thernes/erdos-142-frontier-dossier`)

Zero-Mathlib Lean 4.35.0 formalizations (**40 audited theorems**, **5-independent-kernel / 6-run certified**, `29/40` completely free of `Classical.choice`), dual-certified zero-`unsafe` Rust 1.94.1 & GCC 16 C++20/OpenMP bounded-difference density, positional-game & deformed-variant engines, pure-linear $\mathrm{SA}_{R2}$ certificates, Tsotchke 27-repository bridge (`eshkol`, native `libquantumsim.dll`, QGTL/MBL, SpinNN RBM), multi-format White Paper `v1.4.0` (`.md`, `.tex`, `.html`, `.pdf`), and exhaustive forensic audits for **Erdős Problem #142** (\$10,000 open prize: prove an asymptotic formula for $r_k(N)$).

**Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`, ORCID [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648), GitHub handle `0thernes`)  
**Status:** Standalone research repository (`v1.4.0`) · **Not peer reviewed** · Erdős #142 remains **OPEN** (`0` grand conjectures retired)  
**Standards:** Build Standard for LLMs v1.2.0 (`R1`–`R8`, 10-class R7 taxonomy) & Defensible Independent AI Research Playbook v1.3

---

## Standalone Multi-Format White Paper (`paper/`)

- **[`paper/NEON4_ERDOS142_WHITE_PAPER.pdf`](paper/NEON4_ERDOS142_WHITE_PAPER.pdf)** — Multi-format publication PDF (`v1.4.0`, Waves 1–6 + Tsotchke 27-Repo Bridge) with all embedded figures, `raw LaTeX leaks=0`, and 40 verbatim `#print axioms` lines.
- **[`paper/NEON4_ERDOS142_WHITE_PAPER.tex`](paper/NEON4_ERDOS142_WHITE_PAPER.tex)** — Clean AMS-LaTeX preprint source.
- **[`paper/NEON4_ERDOS142_WHITE_PAPER.md`](paper/NEON4_ERDOS142_WHITE_PAPER.md)** & **[`paper/NEON4_ERDOS142_WHITE_PAPER.html`](paper/NEON4_ERDOS142_WHITE_PAPER.html)** — Canonical Markdown and offline self-contained HTML.

---

## Headline Verified Results (`v1.4.0`, Waves 1–6)

0. **Waves 5–6 & Tsotchke 27-Repo Nuclear Frontier (`tsotchke-bridge/`, `lab/verify_sa_round2_certs.py`, `C31`–`C40`):**
   - **Complete Exact $k = 4$ World-Record Ladder $\beta_4(1..21)$ + Strict Drop at $D = 22$ + TWO Hidden High-Period $k = 4$ Roth Escapes (`C38`–`C39`):** Extending Raff–Zeilberger 2009 (`D <= 8`) by **+13 exact cutoffs** (`k4_roth_escape_cert.cpp`), we prove exact **$\beta_4(11) = 27/56$** (hidden period-56 Roth escape, `first_ap = 12`, `52,140` states, `55,983` edges), exact **$\beta_4(12) = \beta_4(13) = 33/70$** (`66/140`, hidden period-140 Roth escape, `first_ap = 14`, `302,645`/`93,383` states, beating `8/17` by razor-thin `1/1190`), exact **$\beta_4(14..16) = 8/17$**, exact **$\beta_4(17..21) = 5/11$** (`423,725` states), and strict drop **$11/27 \le \beta_4(22) \le 7/16 < 5/11$** (`3,740,792` states, `3,740,928` verified edges).
   - **Certified Strict Drop Beyond Astra's `D = 51` Plateau (`C37`):** Custom 24-byte/slot open-addressed C++20 solver proves **$14/65 \le \beta_3(52) \le 11/48 < 3/13$** via `48 f_{3,52}(n) <= 11 n + 317` (**`16,132,384` histories & verified transition inequalities**!), paired with period-65 witness `14/65` (`first_ap = 65`).
   - **Pure Linear Round-2 Sherali–Adams Breaks $1/2$ Without PSD (`C31`):** Zero-float stdlib-verified integer certificates (`lab/verify_sa_round2_certs.py --require-below-half`) prove pure linear $\mathrm{SA}_{R2}(N)$ crosses strictly below $1/2$ at exact onset $N=17$ (`0.487431/site`), tightening to `0.483758` ($N=18$) and `0.480612` ($N=19$) — completing the 5-tier separation `2/3 > 4/7 > 1/2 > SA_R2 (<=0.480612) > SoS_4 (<=0.434860) >> o(N)`.
   - **5-Independent-Kernel / 6-Run Lean 4.35.0 Certification (`C32`):** All 40 `Neon4Erdos142` theorems passed `lean v4.35.0`, `leanchecker --fresh`, `leanchecker-paranoid --fresh`, `con-leche --verified` (`3,043` decls), `con-ron --verified` (`3,043` decls), `nanoda_bin` (`3,307` decls), and live `NegativeTamperTest.lean` rejection.
   - **Double-Implementation OpenMP Log-Concavity Verification (`C33`):** Bit-exact cross-verification (`tail_logconcavity_probe.cpp` + 24-core OpenMP RTL `tail_logconcavity_independent_omp.cpp`) confirms the 3-step failure band at $N = 63, 64, 65$ (`ratios 0.3919, 0.4799, 0.7323`) and closes `N = 67..69` (`PASS`), completing (with Astra `33f77fc` `N=70..75`) the **100% gap-free `N=1..75` failure map** (`{58,59}`, `{63,64,65}`, `{74}`).
   - **Live Compiled 1D & 2D `tsotchke/eshkol` Exact AD, Native C11 `libquantumsim.dll`, QGTL/MBL GOE Quantum Chaos, & Pure-C SpinNN RBM (`C35`, `C36`, `C40`):** Live LLVM Eshkol AD (`dg/dd = 1.11e-16`, 1D convexity `+357`, unique $L_2$ optimality `dC/dp = +0.5887`, crossovers `10^{196,973.3}` / `10^{3,576.4}`), native `libquantumsim.dll` (`N=4..14`, `max_diag_err <= 1.11e-16`), GOE chaos ($\langle r \rangle \approx 0.533, 0.518, 0.537$), and SpinNN RBM `100%` exact crystal recovery (`N=14..41`).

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

- `paper/` — Standalone 16-page multi-format White Paper `v1.2.0` (`NEON4_ERDOS142_WHITE_PAPER.md`, `.tex`, `.html`, `.pdf`, `render_paper.py`).
- `lean/` — Zero-Mathlib Lean 4.35.0 library (`Neon4Erdos142`: **40 audited theorems**, `0 sorry`, `0` custom axioms, `29/40` zero-`Classical.choice`, `leanchecker` verified, plus `NegativeTamperTest.lean`).
- `rust/` — Zero-`unsafe` Rust 1.94.1 engines (`beta_exact.rs`, `verify_beta_independent.rs`, `entropy_sat.rs`, `wave3_sat4_games.rs`, `wave4_transcript_probes.rs`).
- `lab/` — Exact Python probes (`probe_wave3_full_sa2.py`, etc.), differential verifier (`verify_all_probes.py`), JSON/JSONL certificates (`lab/results/`), and **5** visually verified figures (`lab/figures/`).
- `upstream-proposal/` — Targeted specification patch & audit proposal for `google-deepmind/formal-conjectures` (`142.lean`).
- `docs/NEON4_SEAT_REPORT.md` — Official Neon 4 seat report (`N01`–`N24`) for the 6-seat `0thernes/erdos-142-atlas`.
- `WAVE4_TRANSCRIPT_AUDIT_AND_25_OBJECTS.md`, `WAVE3_EXHAUSTIVE_FORENSIC_AUDIT.md`, `NEON4_MASTER_DOSSIER.md`, `AUDIT_LEDGER_R7.md`, `CLAIMS.md`, `CHECKSUMS.sha256`, `repo.yaml`.

---

## Clean-Clone Quickstart

```bash
# 1. Verify all 40 Lean 4.35.0 theorems + independent leanchecker + negative tamper test
cd lean
lake build --wfail
lake env lean VerifyAxioms.lean
lake env leanchecker Neon4Erdos142
! lake env lean NegativeTamperTest.lean   # MUST fail (exit 1)
cd ..

# 2. Compile & run independent zero-unsafe Rust verifiers, tamper checks & Wave 3–4 engines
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

# 3. Run Python differential & negative verifier + SHA-256 manifest audit
python3 lab/verify_all_probes.py
sha256sum -c CHECKSUMS.sha256
```

---

## Honest Boundaries & AI-Use Disclosure

- Erdős Problem #142 remains **OPEN**. No claim of a proof or asymptotic formula for $r_k(N)$ is made.
- Exact integer/rational certificates and Lean 4.35.0 kernel theorems are deterministic and exact; float64 quantities (complex zeros of $Z_N(z)$, $C_V$, DFT bias, Gowers norms, and `R^2` curve fits) are explicitly labeled `numerical_approximation`.
- Produced interactively with **Gemini 4 Neon** under the direction of Alexander Stephen Donahue (`0thernes`) using live local Lean/Rust/Python execution. Not peer reviewed.
