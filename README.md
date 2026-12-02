# Erdős #142 Frontier Dossier (`0thernes/erdos-142-frontier-dossier`)

Zero-Mathlib Lean 4.35.0 formalizations (**`123` audited theorems** across `23` modules, `lake build --wfail` + `leanchecker`-verified, **`50/123` completely free of `Classical.choice`**, `0` forbidden axioms, with Waves 1–8 `67/67` and Waves 10–11 chained modules additionally 5-independent-kernel certified), **6-family Verified-LRAT SAT proof suite** (`110/110` CaDiCaL proofs + zero-dependency pure-Python RUP/RAT checker + `6/6` `SB38` negative-control tamper rejections), dual-certified zero-`unsafe` Rust 1.94.1, GCC 16 C++20/OpenMP & Zig 0.17.1 bounded-difference density ($k=3..6$), positional-game & deformed-variant engines, pure-linear $\mathrm{SA}_{R2}$ certificates, gap-free double-verified $N=1..100$ top-tail log-concavity map + **4th failure at $N=104$**, Tsotchke 27-repository bridge (`eshkol`, native 16-qubit `libquantumsim.dll`, QGTL/MBL, `quantum_rng.o`, SpinNN RBM), multi-format White Paper **`v1.8.0`** (`.md`, `.html`, `.pdf`), and exhaustive forensic audits for **Erdős Problem #142** (\$10,000 open prize: prove an asymptotic formula for $r_k(N)$).

**Author:** Alexander Stephen Donahue (`0thernes LLC, Spokane, WA, USA`, ORCID [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648), GitHub handle `0thernes`)  
**Status:** Standalone research repository (`v1.8.0`) · **Not peer reviewed** · Erdős #142 remains **OPEN** (`0` grand conjectures retired)  
**Standards:** Build Standard for LLMs v1.2.0 (`R1`–`R8`, 10-class R7 taxonomy) & Defensible Independent AI Research Playbook v1.3

---

## Standalone Multi-Format White Paper (`paper/`)

- **[`paper/NEON4_ERDOS142_WHITE_PAPER.pdf`](paper/NEON4_ERDOS142_WHITE_PAPER.pdf)** — Multi-format publication PDF (`v1.8.0`, Waves 1–11 + Tsotchke 27-Repo Bridge + **123-theorem Zero-Mathlib Lean** + **110-proof Verified-LRAT SAT** + chained frontier synthesis + full errata closure) with all embedded figures, `raw LaTeX leaks=0`, `0` base64 hits, and **123 verbatim `#print axioms` lines**.
- **[`paper/NEON4_ERDOS142_WHITE_PAPER.md`](paper/NEON4_ERDOS142_WHITE_PAPER.md)** & **[`paper/NEON4_ERDOS142_WHITE_PAPER.html`](paper/NEON4_ERDOS142_WHITE_PAPER.html)** — Canonical Markdown and offline self-contained HTML.
- **[`paper/NEON4_ERDOS142_WHITE_PAPER.tex`](paper/NEON4_ERDOS142_WHITE_PAPER.tex)** — Historical AMS-LaTeX preprint source.

---

## Headline Verified Results (`v1.8.0`, Waves 1–11)

- **Waves 10–11 (`v1.8.0`): 123-Theorem Zero-Mathlib Lean Closure (`23` Modules, `50/123` Zero `Classical.choice`) & Chained Frontier Breakthroughs (`C50`–`C61`):**
  - **`HeisenbergH5.lean` (`6` theorems, Closes `Q13`, `C50`):** Self-contained zero-Mathlib Lean 4.35.0 closure of **$\alpha_4(H_5) = m_3(\mathrm{AG}(3,5)) = 42$** (`h5_iff_ag35`, `witnessAG42_is_3cap`, `witnessH5_42_valid`, 155-plane `+606 > 0` `ag35_max_le_42`, `h5_exact_42`).
  - **`Order64Abelian.lean` (`7` theorems, `C51`):** Exact $\mathbb{Z}_2$-doubling law (`z2_doubling`, strictly `[propext, Quot.sound]`) + cyclic index-2 upper bound + 5 exact order-64 abelian 4-AP capacities (`64, 48, 40, 40, 32`).
  - **`Exponent4GroupBound.lean` & `Z4RankObstruction.lean` (`8` theorems, 5-kernel verified, `C52`–`C53`):** Universal exponent-4 abelian bound **$2|S| \le |G| + |G[2]|$** closing $\alpha_4(\mathbb{Z}_4^3) = 36$ in zero search, plus the **infinite-dimensional sharp $\mathbb{Z}_4^n$ dichotomy** $\alpha_4(\mathbb{Z}_4^n) \le 2^{n-1}(2^n+1)$ with equality **iff** $n \in \{1,2,3\}$ and strict drop $\forall n \ge 4$ (`120 <= alpha_4(Z_4^4) <= 135`).
  - **`Extraspecial3APEscape.lean` (`2` theorems, `C54`):** Universal central-unique-square half-density escape ($\alpha_3(E_d^{\pm}) \ge |G|/2$ for every extraspecial 2-group $E_d^{\pm}$, $\forall d \ge 1$) + exact order-16 non-abelian $k=3$ vs. $k=4$ sign-flip.
  - **`ErdosSelfridgeKAP.lean` (`1` theorem, strictly `[propext, Quot.sound]`, `C55`):** General $k$-AP Erdős–Selfridge potential theorem for all $k \ge 2, N \in \mathbb{N}$, underpinning the companion atlas's complete 4-AP Maker–Breaker classification (`13`/`17`) and unconditional zero-`Classical.choice` $M_{\mathrm{MF}}(5) \le 28$ (`C56`).
  - **Gap-Free Double-Verified $N=1..100$ Top-Tail Log-Concavity + 4th Failure at $N=104$ (`C60`):** Clean-room Zig 0.17.1 matches GCC 16 OpenMP bit-for-bit through $N=100$ (`PASS`); 20-thread OpenMP discovers a **fourth top-tail failure at $N=104$** ($r_3(104)=28$, `(76618, 268, 1)`, $268^2 = 71{,}824 < 76{,}618$, ratio **`0.937430`**).
  - **Companion Atlas & Native Tsotchke Receipts (`C57`–`C59`, `C61`):** Exact $\beta_3(52..64)=14/65$, $\beta_3(65..68)=14/69$, $\beta_3(69..84)=1/5$; exact $\beta_4(27..34)=2/5$; $5/9 \le \beta_5(25..26) \le 3/5$; exact $\beta_6(7..10)$ + $13/20 \le \beta_6(11) \le 15/23$ (5 consecutive hyper-periodic Roth escapes, `127.66M` dual Zig/Rust edges); zero-gap closure of `Q6` ($\lim U_{\mathrm{full}}(N)/N = 6/13$); all-round linear Sherali–Adams barrier (`Q7` linear half + Erratum `E34`); super-$\sqrt{N}$ saturation energy separation (`Q10`); compiled Eshkol AD, native 16-qubit `libquantumsim.dll`, and `quantum_rng.o` RCT (`120`-site $\mathbb{Z}_4^4$ witness).
- **Wave 9 (`v1.6.0`): `SaturationAsymptotics.lean` (`T5.17`/`E21`), `LratSoundness.lean` (6 live CaDiCaL replays + zero-TCB $W(2;3)\le 9$), `RothEscape.lean` (`P5.7`, `cap_3(Z_13..Z_19)`, higher-$k$ escapes), & `110/110` 6-Family Verified-LRAT SAT Suite (`C46`–`C49`):**
  - `110/110` CaDiCaL 2.1.2 UNSAT + SAT proofs across all 6 families (`64` dual-encoder $r_3..r_6$ up to `r_3(47), r_4(32), r_5(36), r_6(34)`, `17` saturation, `14` cyclic `A304884`, `2` van der Waerden, `4` finite-field/Heisenberg, `9` bounded-diff $f_{k,D}(n)$) + `6/6` `SB38` tamper controls (`sat/test_sat_lrat.py` `10/10` PASS).
- **Waves 7–8 (`v1.5.0`): 5-Kernel Lean (`T5.11` exact PSD onset $N=15$, `T5.10` dual, `INF1` totalizer soundness, `HigherCutoffs`), Exact $\beta_5(7..24)=16/25$, $\beta_6(5)=11/15$ (hidden period-30 Roth escape), $\beta_6(6)=5/7$, & `G7` Blindspots (`C41`–`C46`).**
- **Waves 5–6 (`v1.3.0`–`v1.4.0`): Exact $\beta_4(1..21)$ + two hidden $k=4$ Roth escapes ($27/56$, $33/70$), pure-linear $\mathrm{SA}_{R2}$ half-barrier break ($N \ge 17$, `< 0.480613` at $N=19$), compiled Eshkol AD, native `libquantumsim.dll`, QGTL/MBL GOE chaos, & pure-C SpinNN RBM (`C31`–`C40`).**
- **Waves 1–4 (`v1.0.0`–`v1.2.0`): Dual-certified $\beta_3(19..26)=8/27$ (`14.27M` states), Universal State Identity $|V(k,D)|=I_k((k-1)D)$, Opposite Erdős #142 ($k=3$ $\Theta(\sqrt{N})$ & $k=4$ $[N^{1/2}, N^{\log_5 3}]$), Three-Tier Polytope/SDP Blindness (`SoSBarrier.lean`), Exact Positional Games (Avoider–Enforcer & Waiter–Client), Formalisation Audits & `Erdos142Patched.lean` Refutation, and Wave 4 External Transcript Forensic Audit (`12` errors + `12` zero-`Classical.choice` theorems on 10 unstudied variants) (`C01`–`C30`).**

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

- `paper/` — Standalone multi-format White Paper **`v1.8.0`** (`NEON4_ERDOS142_WHITE_PAPER.md`, `.html`, `.pdf`, `render_paper.py`, historical `.tex`, and errata notes).
- `lean/` — Zero-Mathlib Lean 4.35.0 library (`Neon4Erdos142`: **`123` audited theorems across `23` modules**, `0 sorry`, `0` custom axioms, **`50/123` zero-`Classical.choice`**, `lake build --wfail` + `leanchecker` verified, plus `NegativeTamperTest.lean`).
- `sat/` — **6-family Verified-LRAT SAT proof suite** (`110/110` CaDiCaL proofs, pure-Python `lrat_checker.py`, compact `.cnf`/`.lrat` certificates, SHA-256 receipts, and `test_sat_lrat.py` with `6/6` `SB38` negative-control tamper tests).
- `rust/` — Zero-`unsafe` Rust 1.94.1 engines (`beta_exact.rs`, `verify_beta_independent.rs`, `entropy_sat.rs`, `wave3_sat4_games.rs`, `wave4_transcript_probes.rs`).
- `tsotchke-bridge/` — GCC 16 C++20/OpenMP solvers (`k=3..6` ladders, `N=58..104` exact top-tail log-concavity + Zig 0.17.1 cross-check, `G7` blindspots), 5-kernel Lean audit receipts, Eshkol AD, native `libquantumsim.dll`, `quantum_rng.o` RCT, and pure-C SpinNN RBM.
- `lab/` — Exact Python probes, `SA_R2` zero-float certificate verifier, differential verifier (`verify_all_probes.py`), JSON/JSONL certificates (`lab/results/`), and **5** visually verified figures (`lab/figures/`).
- `upstream-proposal/` — Targeted specification patch & audit proposal for `google-deepmind/formal-conjectures` (`142.lean`).
- `docs/NEON4_SEAT_REPORT.md` — Official Neon 4 seat report (`N01`–`N30`) for `0thernes/erdos-142-atlas`.
- `WAVE4_TRANSCRIPT_AUDIT_AND_25_OBJECTS.md`, `WAVE3_EXHAUSTIVE_FORENSIC_AUDIT.md`, `NEON4_MASTER_DOSSIER.md`, `AUDIT_LEDGER_R7.md`, `CLAIMS.md`, `CHECKSUMS.sha256`, `repo.yaml`.

---

## Clean-Clone Quickstart

```bash
# 1. Verify all 123 Lean 4.35.0 theorems (23 modules) + independent leanchecker + negative tamper test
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
- Exact integer/rational certificates and Lean 4.35.0 kernel theorems (`123/123`, `0` forbidden axioms) are deterministic and exact; float64 quantities (complex zeros of $Z_N(z)$, $C_V$, DFT bias, Gowers norms, AD/ED/DLL metrics, and `R^2` curve fits) are explicitly labeled `numerical_approximation`.
- Produced interactively with **Gemini 4 Neon** under the direction of Alexander Stephen Donahue (`0thernes LLC`) using live local Lean/Rust/C++/Zig/Eshkol/Python execution. Not peer reviewed.
