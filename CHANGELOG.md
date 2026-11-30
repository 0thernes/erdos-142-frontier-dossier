# Changelog — `erdos-142-frontier-dossier`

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
