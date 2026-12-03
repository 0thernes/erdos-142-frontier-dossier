# Pre-Registration: Controlled Hardware Entropy (`RDSEED` / Moonlab Born) vs. Classical PRNG Study

**Study ID:** `NEON4-QRNG-RCT-2026-12-01`  
**Status:** Executed & Reported (`NULL_HELD_NO_ENTROPY_ADVANTAGE`, `C64`)  
**Principal Investigator:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`)

## 1. Pre-Registered Null & Alternative Hypotheses
- **$H_0$ (Null):** Under identical simulated-annealing (SA) schedules, step budgets, and objective landscapes, replacing high-quality classical PRNG streams (`SPLITMIX64`, `XOSHIRO256PP`) with hardware quantum/thermal entropy (`HW_RDSEED`, Intel `RDSEED` instruction) or quantum Born-rule sampling (`MOONLAB_BORN`, native C11 `libquantumsim.dll`) produces zero statistically significant advantage in final 3-AP-free or 4-AP-free independent-set cardinality.
- **$H_1$ (Alternative):** At least one entropy source shifts the distribution of final independent-set sizes at family-wise $\alpha = 0.05$ after Holm–Bonferroni correction.

## 2. Pre-Specified Experimental Design (`B28`–`B32`)
- **Benchmarks (2 distinct landscapes):**
  1. Integer 3-AP problem on $[0, 64)$ (`60` independent trials per arm $\times 4$ arms $= 240$ trials).
  2. Affine 4-AP / 3-cap problem on $\mathrm{AG}(3, 5)$ (`60` independent trials per arm $\times 4$ arms $= 240$ trials).
- **Total Trials & Compute Budget:** `480` independent trials, `16,000` SA steps/trial (`7,680,000` total SA steps), logging real Intel `RDSEED` hardware retries (`18,648,182` retries recorded).
- **Arms (4):** `HW_RDSEED`, `MOONLAB_BORN`, `SPLITMIX64`, `XOSHIRO256PP`.
- **Pre-Specified Statistical Protocol:** Nonparametric Kruskal–Wallis $H$-test across the 4 arms per benchmark, followed by pairwise Mann–Whitney $U$-tests with Holm–Bonferroni multiplicity adjustment and nonparametric Cliff's $\delta$ effect sizes with bootstrap confidence intervals.

## 3. Observed Outcome & Deviations Log
- **Outcome:** `NULL_HELD_NO_ENTROPY_ADVANTAGE` on both benchmarks:
  - $[0, 64)$ 3-AP: Kruskal–Wallis $H = 5.1212$, $p = 0.1631$, $\max |\text{Cliff's }\delta| \le 0.1435$.
  - $\mathrm{AG}(3, 5)$ 4-AP: Kruskal–Wallis $H = 3.1009$, $p = 0.3763$, $\max |\text{Cliff's }\delta| \le 0.1133$.
- **Deviations from Pre-Registration:** None. All 480 trials ran to completion and are archived verbatim in `tsotchke-bridge/results/qrng_controlled_study_summary.json` (hashed in `data/MANIFEST.sha256` and `CHECKSUMS.sha256`).
