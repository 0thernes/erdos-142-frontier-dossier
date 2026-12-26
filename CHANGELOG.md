# Changelog — `erdos-142-frontier-dossier`

## Unreleased

- **26 December 2026.** Add [finite length and step obstructions](lab/angle16/Lengths.pdf), an [integer calculator](lab/angle16/screen.py), five Lean modules and an independent replay. The partition theorem transfers exact small-block bounds. The growing-level rate remains open. Pin and verify the Lean installer for the main test job.

- **26 December 2026.** Record the two [closed cyclic Lasserre gaps](lab/angle16/README.md), distinguish rounded capacities from fractional values, and link the full paper, standalone integer check and bounded-size obstruction. The 11 December interval note and earlier roadmap snapshots remain dated evidence.

- **26 December 2026.** Add the [734-point candidate checker](docs/AFFINE_734.md) for affine three-space over the field of order 19. Compare two exhaustive line traversals and run three geometric controls and eleven input checks in CI. This is an independent Python tool. The Lean core and its theorem counts are unchanged.

- **26 December 2026.** [Multiband prefix lifts](lab/multiband_lifts/README.md) now prove both growth conditions from index 6, test failure at 5 and cover all $N\ge2^{216}$ in Lean. Added a [clean replay](lab/multiband_lifts/replay.py), dependency reports, a revised [paper](lab/multiband_lifts/MultiBandLifts.pdf) and a dedicated workflow. Corrected the comparison with Lewis, the signed-circle hypotheses and the descriptions of the Behrend transfer results.

- [HalfPrime formal companion 1.0.0](lab/half_prime/README.md#real-infimum) proves the real infimum bounds over all positive integer lengths. The [replay](.github/workflows/half-prime.yml) checks nine modules, ten theorem dependency reports and two manuscripts. The numerical estimates are unchanged. The prime number theorem application remains on paper.

**20 December 2026 · computer-assisted.** The [first-deletion study](lab/torus_first_small/README.md) checks the torus bound of 162 by a second approach. The [combined prime argument](https://github.com/0thernes/erdos-142-atlas/tree/d2273bd8be398c83bd2c1a999a2567f35330b38a/lab/prime_thresholds/allprime) uses four native evaluations. [Kernel-only work](lab/prime_thresholds/README.md) remains at 17, 19 and 23. The [cap-set proof](https://github.com/0thernes/erdos-142-atlas/tree/d2273bd8be398c83bd2c1a999a2567f35330b38a/lab/capset_packing) states two packing hypotheses. The [upper-bound audit](https://github.com/0thernes/erdos-142-atlas/tree/d2273bd8be398c83bd2c1a999a2567f35330b38a/lab/upper_comparison) checks scalar inequalities and separates them from the analytic estimates.

- Add [exact-size verification](.github/workflows/exact-size.yml) for three companion papers. The workflow rebuilds 30 Lean sources and checks 32 dependency reports, including the conditional rejection theorem. The [expansion](https://github.com/0thernes/erdos-142-frontier-dossier/issues/15) remains a written step.

- Pinned the [Five Fronts verification guide](https://github.com/0thernes/erdos-142-atlas/blob/b7375ff55e1e599b00a9f7680792624cada0d063/lab/five_fronts/VERIFICATION.md) and separated the earlier five-term bounds from their sharper successors. The three-interval digit test and the two-interval concentration proof remain separate.

- **20 December 2026.** Updated the [prefix and gap guide](PREFIX_AND_GAP.md) with separate replay instructions for the strict quarter theorem and the joint proof of the persistent gap. Distinguished the original two studies, the adaptive numerical claim and the remaining question for $k=3$.

- **20 December 2026 · Citation correction.** Linked the [v2.7.0 archive](docs/DOSSIER_CITATION.md) to its release commit and DOI. The metadata check now distinguishes the primary citation from historical records and the collection DOI.

- Linked [Counting v1.3.0](https://github.com/0thernes/erdos-142-atlas/blob/ab6e91463edb9030c44435e3780ad1ee93f5de01/lab/entropy_sharp/README.md) and recorded the extra charge hypothesis for the sharp deletion estimate. The general theorem remains paper-only.

- **20 December 2026 · [Nine-term saturation](lab/nine_slots/README.md).** Correct the paper’s account of the disproved two-output estimate. Lean now proves the exact central bound including empty data, the pivot injection and the strict arithmetic comparison under explicit size hypotheses. The two constructions still use written counting arguments. Replays check the required inputs and include mutation tests. The exponent 7/12 remains open.

- **19, 18, 18 transcript.** [Replay instructions](lab/torus55/README.md) now include a pinned digest, exact depth and terminal counts, and eight regression tests. A counter comparison cannot authenticate who ran the search.

- **20 December 2026.** Corrected the [prime threshold inventory](lab/prime_thresholds/README.md) and links to the Atlas DRAT evidence. The combined replay checks the names and dependencies of all 18 eleven-term declarations. The [integer](lab/wide_windows/Statement.lean) and [real](lab/real_windows/Statement.lean) window replays now type-check the expanded statements and check the saved reports. The [inventory checker](scripts/study_integrity.py) detects missing and stale entries in all three packages.
- **Triple cutoff verification · December 2026.** The [combined replay](docs/TRIPLE_CUTOFF.md) checks two finite searches, 32 Lean modules and 33 named dependency reports. Six mutation tests exercise missing or modified evidence. The workflow separates compilation from the finite checks and the guide distinguishes the written logarithmic-density corollary.

- **20 December 2026.** Added [one-chain transfer and interval packing](lab/orbit_transfer/README.md) and [sliding progression counts](lab/square_increment/README.md). The three papers have separate statements of scope. The proposed density drop has no complete formal proof. The two limits remain open.
- **20 December 2026.** [Interval doubling studies](docs/INTERVAL_DOUBLING.md) include four papers, 30 new Lean dependency reports and finite controls. The replay separates the standard-library and Mathlib studies. No change to the core theorem count.

- **20 December 2026.** Added the [NoPlane76 cap catalogue, normalization and core certificates](lab/torus_plane76/README.md) with explicit coverage hypotheses and an [independent rational replay](docs/interpolation/README.md) of 4,096 interpolation inequalities.

- **Fourier study 1.0.0 · gap · 20 December 2026.** The [comparison](lab/fourier_direct/Comparison/MaskComparison.lean) is proof-checked. The [same-interval proof](lab/fourier_direct/README.md) improves the denominator from 9 to 4 for the relaxation. The full construction of the rejection expansion remains paper-only. Added the truncated Boolean transfer and finite Bernoulli calculations.

- [Nine-term blocking construction](lab/nine_slots/geometry) · 20 December 2026. A slice can pass the averaging test and violate the proposed fourth-to-seventh power bound. The paper proves the construction with two targets per pivot. Lean checks eight components. [Issue 10](https://github.com/0thernes/erdos-142-frontier-dossier/issues/10) remains open.

- **SP-46 · 20 December 2026 · proof-checked.** Linked the [end-to-end strict prefix proof](https://github.com/0thernes/erdos-142-atlas/tree/55c7981d9144c6d05a0a051f758d0a3d0f1f859c/lab/strict_quarter) and distinguished its existential gain from the earlier adaptive manuscript’s numerical claim.

- **Exceptional scales · Study 1.0.0 · December 2026.** For each threshold above one, the [Lean theorem](lab/triple_bands/README.md) controls all lengths outside O(√J) of the first J geometric intervals, with base chosen for that threshold. The logarithmic-density consequence is a written corollary.

- **[Six research questions · guide 1.0.0](SIX_QUESTIONS.md)** · 17 December 2026. The [adaptive prefix manuscript](lab/adaptive_prefix/Adaptive.pdf) proposes a strict improvement over one quarter at every length. The [adjacent-gap study](lab/gap_corridor/README.md) proves finite bounds for runs of consecutive lengths. The [counting study](lab/wrapped_count/README.md) shows what a persistent excess would force. The guide also covers the signed integer transfer, the 365-site search through fifteen deletions and the difference between average and pointwise regularity.

- **Affine interval estimate · 17 December 2026 · proof-checked.** The [paper](https://github.com/0thernes/erdos142-universal-cut-split-sa3/blob/f267d5778b378dc10f18eca9d1e214e062be088c/interval/Affine.pdf) and [Lean proof](https://github.com/0thernes/erdos142-universal-cut-split-sa3/blob/f267d5778b378dc10f18eca9d1e214e062be088c/interval/Affine.lean) improve the dyadic upper bound to 81/50 plus 1783/150 times the logarithmic drop. The [replay](https://github.com/0thernes/erdos142-universal-cut-split-sa3/blob/f267d5778b378dc10f18eca9d1e214e062be088c/interval/README.md#rebuild) includes the earlier forward estimate.

- [Two-output obstruction](lab/nine_slots/obstruction) · 17 December 2026. Disprove the proposed auxiliary inequality in a written construction. Lean checks the digit injections, site identities, factorial inequalities and exponent arithmetic. The nine-term saturation endpoint remains open.

- **Two nearby gaps · Study 1.0.0 · 17 December 2026.** The [Lean equivalence](lab/triple_nearby/README.md) characterizes vanishing reciprocal-density error by two short gaps in near-maximum sets. The finite search covers lengths 3 through 38. The general existence question remains open.

- Linked the [five-question study](https://github.com/0thernes/erdos-142-atlas/blob/9351da89595b13fb3c25e382adaa3904d17d7ccf/lab/five_fronts/README.md) and separated the verified five-term results from the conditional three-term calculations. The existing edition and earlier receipts retain their original scope.

- **Roadmap 18, 25 and 26 · Study 1.0.0 · 17 December 2026.** The [new evidence review](notes/THREE_QUESTIONS.md) links four papers and the exact Atlas revision. It separates computer-assisted exclusions on 212 and 365 sites from the Lean reductions, and identifies the remaining steps for slow variation and sharp counting. All three questions remain open.

- [Nine-term saturation](lab/nine_slots) · 17 December 2026. Prove the exponent 27/47 for a central hole and for inclusion-maximal sets. Add the four-page paper, Lean replay, exact rank tests and finite enumeration. The endpoint in issue 10 remains open.

- **Triple counting · 17 December 2026 · paper-only.** The [Atlas manuscript](https://github.com/0thernes/erdos-142-atlas/blob/dc65a1aaaaeb8105b923a29b7489934caec99643/lab/entropy_sharp/Sharp.pdf) gives the sharp deletion factor $\sqrt{304/343}$ and classifies equality. [Lean](https://github.com/0thernes/erdos-142-atlas/blob/dc65a1aaaaeb8105b923a29b7489934caec99643/lab/entropy_sharp/Perfect.lean) proves the case of paired triples at maximum point degree two. The [general implication](https://github.com/0thernes/erdos-142-atlas/blob/dc65a1aaaaeb8105b923a29b7489934caec99643/lab/entropy_sharp/Accounting.lean) still assumes the decomposition for unmatched triples. The all-length counting question and Erdős #142 remain open.

- **17 December 2026.** The [13-term threshold](lab/prime_thresholds/kernel13/README.md) is 159. Lean checks all 91 cases and isolates the three remaining prime exclusions.

- **17 December 2026.** **Wider growing intervals.** For every integer budget $C(k)$ eventually at least two with $C(k)\log k=o(k)$, the supremum of the relative density loss over $X\le C(k)N$ is asymptotic to $1/k$. Lean derives a reciprocal grid from a fixed-width prime count and includes incomplete blocks. [Paper](lab/wide_windows/Wide.pdf) · [Theorem](lab/wide_windows/Wide.lean) · [Reproduction](lab/wide_windows/README.md).

- **Torus grid · 17 December 2026 · computer-assisted.** The [unrestricted search](lab/torus55/README.md) excludes reducible lines of sizes 19, 18, 18 across 104,137,121,424 fixed pairs. This gives $M(21,2)\le162$ and $v_2\le18/49$. Lean checks the projection and the conditional counting arguments. The enumeration uses C++ and the area step uses translation averaging.

- **SP-35 and SP-46 · 17 December 2026 · derived.** Linked the [uniform count of exceptional lengths](https://github.com/0thernes/erdos-142-atlas/tree/f9b941ce66ac05a41e738d866e401f4ecfd8adb7/lab/translated_gaps) and [paired prefix construction](https://github.com/0thernes/erdos-142-atlas/tree/f9b941ce66ac05a41e738d866e401f4ecfd8adb7/lab/paired_prefix) at a fixed Atlas revision. The conditional doubling implication is proof-checked. The logarithmic-density bound uses Behrend on paper.

- **Dyadic split constant · 17 December 2026 · proof-checked.** The companion [paper](https://github.com/0thernes/erdos142-universal-cut-split-sa3/blob/5195ef3b32f7a000e8d7f89e19d9b8ff3cdddc3a/interval/Forward.pdf) and [Lean proof](https://github.com/0thernes/erdos142-universal-cut-split-sa3/blob/5195ef3b32f7a000e8d7f89e19d9b8ff3cdddc3a/interval/Forward.lean) use the endpoint at 64 times the initial length. The additive bound at coefficient 14 falls from 43/25 to 94417/56100. The [sharp constant](https://github.com/0thernes/erdos-142-frontier-dossier/issues/2) remains open.

- **Five-strip volume comparison · 17 December 2026 · computer-assisted.** A [different integer test](lab/tower_rounded/README.md) narrows the interval for the same operator from 73 to 55 units of 10⁻¹¹. Lean checks the 514 rows and the two obstructions to tighter endpoints with this table. The [paper](lab/tower_rounded/Rounded.pdf) gives the analytic argument. The discrete transfer remains separate.

- **Signed product transfer · 17 December 2026 · proof-checked.** [The formal construction](lab/sharp_copies_product/README.md) derives the centered energy bound and both local forms from signed block weights. The proof ends at an exact-size moment witness for disjoint copies. The single-domain Fourier estimate remains separate.

- **Uniform moment criterion · 17 December 2026 · proof-checked.** The [new study](lab/interior_moments/README.md) proves the doubling test for any sequence of cardinalities uniformly separated from zero and full rank. The fraction may oscillate. Under doubling, convergence is uniform up to full rank. The limit itself remains open.

- Linked the [five-placement proof and replay](https://github.com/0thernes/erdos-142-atlas/releases/tag/h5-encoding-v1.0.0) and distinguished the Lean results from the computer-assisted upper bound of 70. The [formal verification of all concrete exclusions](https://github.com/0thernes/erdos-142-atlas/issues/15) remains open.

- Corrected three [local checksums](lab/h5_five/SHA256SUMS) for the LF bytes of the committed orbit data and two logs. The old values hashed CRLF copies. The data, Lean files and logs are unchanged.

- **Prescribed prefixes and eventual gaps · 17 December 2026 · proof-checked.** Every admissible finite prefix extends to an infinite progression-free set attaining the sharp lower limit under the stated eventual gaps. For k = 9, the same set keeps 16 of 16 and 22 of 23 points at lengths 17 and 26 and has lower limit 1/2. [Paper](lab/prescribed_prefixes/PrescribedPrefixes.pdf) · [Proof and replay](lab/prescribed_prefixes/README.md)

- **17 December 2026.** **Growing intervals.** For integer $C(k)\ge2$ with $C(k)^2\log k=o(k)$, the worst relative density loss over $X\le C(k)N$ is asymptotic to $1/k$. A two-prime argument verifies the growing range in Lean. [Paper](lab/growing_windows/Growing.pdf) · [Theorem](lab/growing_windows/Growing.lean) · [Range, prior work and replay](lab/growing_windows/README.md).

- **Five-term progressions · 17 December 2026.** [The two-band prefix test](lab/prefix_barrier/README.md) has sharp limiting density 3/5. The [uniform lower bound](lab/five_uniform/README.md) proves the exact binary coefficient $6(\log_2(5/3))^{1/3}$ with prefactor proportional to $(\log_2 N)^{-2/3}$ for $N\ge 2^{4096}$. Both studies include a paper, Lean sources and replay instructions. The fixed-length asymptotic remains open.
- Corrected the header of the [earlier integer estimate](lab/scale_stability/FiveAsymptotic.lean) to identify the actual 5.41986 witness and its two size conditions. Its original proof is unchanged. The December 12 replay retains its original scope.


- **Proof-checked · 17 December.** [Item 26](notes/entropy-distance.md) links the Atlas proof of the exact real endpoint, including the triple factor $(2+\sqrt{22})/7$.

- Added the [four-length asymptotic criterion](lab/cube_orbits/README.md) with Lean sources, a paper, an exact control and a replay that checks 36 dependency reports. The earlier five-length study remains unchanged.

- **[Sharp copy threshold](lab/sharp_copies/README.md) · 17 December 2026.** For the quarter-size product inequality, $B\delta\ge128r/9$ suffices and the uniform coefficient is sharp. Lean checks the block estimates and limiting obstruction. The [paper](lab/sharp_copies/SharpCopies.pdf) connects them to Boolean moments and derives the conditional $pN/9$ bound on the original domain.
- Restored the exact-cardinality PDF and source to the [deposited version](https://zenodo.org/records/25120511). Added checksums and arithmetic replay for the Fourier and sharp copy studies.

- **Sharp concentration for arbitrary sets of sizes · 17 December 2026.** The [rank comparison](lab/rank_concentration/README.md) bounds the weight of any collection of sizes, including separated ones. Lean checks both finite inequalities. The [paper](lab/rank_concentration/Ranks.pdf) derives the Gaussian bound on the earlier good lengths. Whether the uniform law attains it remains open.

- [Fixed-cardinality moment test](lab/half_triangle/README.md) adds a sharp finite inequality and a Lean proof of the half-size doubling equivalence. The [uniform extension](lab/interior_moments/README.md) now has a separate Lean proof. Doubling and Erdős #142 remain open.

- [Signed projections v1.0.1](lab/signed_slots) · 17 December 2026 · proof-checked. For inclusion-maximal progression-free sets the first length threshold drops from 12 to 10 with three classes, and from 20 to 16 with one. The paper and Lean proof cover all stages. The maximum-size asymptotic remains open.

- **Two missing fibres and real cutoff densities · 17 December 2026 · proof-checked.** The [two-fibre theorem](lab/two_fibres/README.md) gives the full bonus from any two missing projected values, even when both mixed projections are occupied. The [density proof](lab/limsup/README.md) identifies the finite-prefix criterion with real limsup equality, proves convergence and gives an explicit gap below the window bound. [Product paper](lab/two_fibres/TwoFibres.pdf) · [Density paper](lab/limsup/Limsup.pdf). These are finite-group and bounded-step results. Erdős #142 remains open.

- Added the integer Behrend transfer, Lu cap-set transfer, signed-circle obstruction and uniform prefix wall to the study index. CI now verifies both the index and checksum coverage for every tracked file except the checksum list itself.

- **Mirrored Three Sealed Zero-Mathlib Pure-Kernel Lean 4.35.0 Packages (`lab/slice_rank_torus_decay/`, `lab/post_szekeres_echo/`, `lab/torus_cap_bridge/`):** Added standalone `leanchecker --fresh`-verified formalizations, exact Python negative-control verifiers, and zero-overfull AMS-LaTeX PDFs for (i) the Ellenberg–Gijswijt slice-rank cap-set theorem & universal all-$d$, all-$m$ discrete $d$-torus exponential decay ($|E|/(3m)^d \le 3 \cdot 0.918369^d$), (ii) the universal all-$m \ge 4$ Post-Szekeres Echo `1, 4, 14, 41, 99, 260 (+2)` with boundary-notched splits, $N=46, 127$ tri-residue bridges, and the all-$m \ge 6$ bridge-termination obstruction predicting $a(370)=260$, and (iii) the pure-kernel Pellegrino theorem $r_3(\mathbb{F}_3^4) = 20$ & 4D torus ceiling $v_4 \le 20/81$; refreshed `docs/STUDY_INDEX.md`.
- **Mirrored December 15, 2026 Beyond-the-Frontier Lean 4 Breakthroughs (`lab/`):** Mirrored all four sealed zero-Mathlib `leanchecker --fresh`-verified breakthrough packages (`lab/ag3q_farkas_records/` universal $+43.86\%$ all-$q$ asymptotic quartic record $\alpha^* = 0.595901\dots$ + 9 finite `AG(3,q)` Lean records + exact DP `r_19 ≤ 6125`; `lab/capset_world_record/` ternary cap-set world record $C_4 > 2.2297163214$ 1D / $2.2297163382$ 2D; `lab/multiband_lifts/` $C_5 = 5.3774170$ & $C_7 = C_8 = 5.1456556$; `lab/planar_notch_blowup/` `OrderedField` blow-up + Attack `#45` kernel closure) together with `lab/h5_five/OrbitCover5.lean` (`leanchecker --fresh` PASS closing `F-HOL-01`) and refreshed `docs/STUDY_INDEX.md`.

## 2.7.0 · 15 December 2026

- **Breakthrough Suite 1 (`lab/uniform_doubling_k/`) · proof-checked.** Added Palomar-isolated zero-Mathlib Lean 4.35.0 formalization of 6 theorems + 4 higher Cantor corollaries (`leanchecker`-verified, strictly `[propext, Classical.choice, Quot.sound]`, 3 negative controls rejected, exact rational Python verifier) and 7-page AMS-LaTeX preprint (`Donahue_2026_all_k_uniform_doubling.pdf`).
- **Breakthrough Suite 2 (`lab/planar_notch_obstruction/`) · proof-checked.** Added Palomar-isolated Lean 4.37.0-rc1 + Mathlib formalization of 4 theorems directly over $\mathbb{R} \times \mathbb{R}$ and 2D Lebesgue outer measure (`leanchecker`-verified, strictly `[propext, Classical.choice, Quot.sound]`, 3 negative controls rejected, exact `Fraction` witness verifier) and 8-page AMS-LaTeX preprint (`Donahue_2026_planar_notch_obstruction.pdf`).
- **Zero-TCB closure & forensic sync.** Mirrored pure-kernel `lab/torus7/Grid.lean` (zero `bv_decide`) and 2,155-line zero-Mathlib `lab/h5_five/AffineRealization.lean`; scrubbed four unpublished Zenodo 404 draft IDs (`25120419`, `25120443`, `25120511`, `25120734`) and rebuilt all four lab PDFs cleanly; merged cross-link sections from archived local branch `archive/local-59af3efa-pre-sync`. Erdős #142 remains open; preprints are not peer-reviewed.

- **Zenodo release labels.** Root `.zenodo.json` no longer pins version `2.3.0` or the power-residual title. Zenodo applies that file over the GitHub release tag and ignores `CITATION.cff` while the file is present, which labeled the 12 December 2026 releases after `v2.3.0` as version `2.3.0`. The version field is omitted so the release tag stays the Zenodo version. `scripts/check_release_metadata.py` rejects a hardcoded version. The published records are unchanged; see `ERRATA.md`.

- **[Complete blocks v1.1.0](lab/short_blocks/README.md) · proof-checked.** [Corollary 4](lab/short_blocks/ExactLimit.lean) now proves the exact real lower limit using Mathlib. Arbitrarily late common prefix lengths give an upper bound for every set with the same gaps. [Kernel replay](lab/short_blocks/limit-axioms.txt).

- **[Complete dyadic blocks](lab/short_blocks/README.md) · proof-checked.** One infinite progression-free set retains at least a third of every finite maximum for $k\ge5$, two fifths for $k\ge6$, half for $k\ge7$ and two thirds for $k\ge11$. The [paper](lab/short_blocks/ShortBlocks.pdf) gives the construction. [Lean](lab/short_blocks/ShortLimit.lean) also relates convergence at the ends of its gaps to the open doubling question.

- Added a [study index](docs/STUDY_INDEX.md) linking each tracked lab guide to its papers and source files. Use `python3 scripts/study_index.py --check` to check the index and `--write` to regenerate it.

- [One extremal function for nine comparisons](lab/growth_bridge/README.md) verifies the equivalence of three Lean developments and checks their combined theorem in isolation.

- The [deletion-distance note](notes/entropy-distance.md) explains the Atlas improvement from $239/250$ to $47789/50000$ for triples and separates the Lean theorem from its real-valued extension.
- Corrected the [replication guide](REPLICATION.md) and [quickstart](README.md) to distinguish 45 stored SAT proof pairs from 110 records. Thirteen of the 14 certified round-two bounds are strictly below $1/2$ per site.

- **[SP-35 verified end to end](lab/persistent_gap_km/README.md) · 12 December 2026.** For one fixed integer $3\le k\le4096$, the additive gap $r_{k+1}(N)-r_k(N)$ tends to infinity through all lengths. [Both Lean statements](lab/persistent_gap_km/Complete.lean) now have no analytic hypotheses. The [verification addendum](lab/persistent_gap_km/Verification.pdf) credits the external three-term proof and explains the lower construction. Identifying the index and solving Erdős #142 remain open.

- [Three-part interval bounds](lab/three_part_splits/README.md) reduce the upper estimate for the sum of split losses from 8 + 14Δ to 9/5 + 7Δ. The optimal constant in [Dossier issue 2](https://github.com/0thernes/erdos-142-frontier-dossier/issues/2) remains open.

- **Two-state tower · 12 December 2026 · computer-assisted.** [Signed curvature bounds](lab/two_sided_tower/README.md) put the growth rate of Pokulevskii’s fixed operator between 0.580509649939320 and 0.580509661883028. The [paper](lab/two_sided_tower/Enclosure.pdf) separates this estimate from the conditional application to integer sets. [Lean](lab/two_sided_tower/NormGrowth.lean) checks the abstract growth comparison. Added [automated numerical replays](.github/workflows/size-and-tower.yml) for the tower and exact cardinality studies.

- Added an [independent algebraic replay](lab/behrend_issue6_exact/README.md) of 555tery’s two-state witness and the [signed affine kernel proof](lab/behrend_signed_radius/README.md). Their integer applications remain under review.

- **SP-35 · derived.** The [combined proof](lab/adjacent_agreement/README.md) supplies the Rankin lower estimate to the original adjacent-gap argument. Four Lean declarations connect the interval definitions and reduce the analytic inputs to the published upper bound for triples.

## 2.6.0 · 12 December 2026

**Prime-length progressions · computer-assisted · unrefereed.** The [paper](lab/prime_thresholds/Grid.pdf) gives an argument for Maran, Reddy, Sharma and Tripathi’s Conjecture 4.2, $w_2(p;p+2)=p(p-1)+3$ for primes $p>3$. It combines a rigidity proof for $p\ge29$ with exhaustive checks through 23. [Lean components and independent SAT replay](lab/prime_thresholds/README.md) · [Exact thresholds near primes](lab/prime_thresholds/Thresholds.pdf) · [Local curvature and counterexamples](lab/local_curvature/README.md). The fixed-length asymptotic question in Erdős #142 remains open.

- Added three papers and 18 Lean modules across two independent packages. Each package includes a replay script, transcripts, hashes and a statement of proof scope.

## 2.5.1 · 12 December 2026

- **One-sided interpolation · 12 December 2026 · computer-assisted.** [Exact integration at 4,227,201 nodes](lab/one_sided/README.md) raises the certified rate for the fixed 555tery witness in Deldor14’s construction to 0.58050964981133. The [paper](lab/one_sided/margin.pdf) bounds the interpolation allowance by 2. Under the geometric transfer the base-two coefficient is below 2.505367111909. [Lean](lab/one_sided/Margin.lean) checks the scalar arithmetic. External review is pending and Erdős #142 remains open.
- [Triangular weights](lab/triangle_criterion/README.md) give a finite inverse for interval doubling, a summable excess bound and a joint counting criterion. Both studies now have a [continuous replay](.github/workflows/triangle-and-interpolation.yml).

## Historical study notes · 12 December 2026

- **Study v1.0.0 · 12 December 2026.** Added [sharp total variation and Pearson bounds](lab/prime_windows/README.md) with a standalone proof, LaTeX, PDF and exact tests. The sharp total variation range now includes every sublinear cell budget. The [round-two step criterion](lab/sa2_step_budget/README.md) and its [21-target audit](lab/sa2_step_budget/Roadmap.md) address a separate relaxation.

- **[Four interval definitions](lab/interval_models/README.md) · proof-checked.** The four maxima agree exactly when the interval is empty or the progression length is at least two. The [Lean proof](lab/interval_models/IntervalModels.lean) transfers nine growth bounds to the finite-set definition used in [the two-power criterion](lab/order_criterion/README.md).

## [2.5.1]· GitHub working version · 12 December 2026

- [Two-state growth enclosure](lab/two_state_audit/README.md) · [Claim comparison](lab/two_state_audit/comparison.md) · [Paper](lab/two_state_audit/Enclosure.pdf) · [Lean statement](lab/two_state_audit/TwoState.lean)

The new comparison uses a fixed displacement and witness. The [scalar affine bound](lab/affine_ceiling/README.md) covers arbitrary depths in another family. Neither result resolves Erdős #142. These versions identify source on main. Cite the exact commit when reproducing a calculation.

- **Distribution across progressions · 12 December 2026.** Among all interval lengths, all extremizers and partitions into at most $H$ arithmetic progressions, the worst total variation between the two cell distributions is asymptotic to $1/k$ for $2\le H=o(k/\log k)$. The [finite bounds](lab/uniform_variation/UniformVariation.lean) are proof-checked. The [paper](lab/uniform_variation/variation.pdf) derives the limit as $k$ grows using the prime number theorem. [Tests and proof scope](lab/uniform_variation/README.md).

- Added [continuous verification](.github/workflows/sharp-growth.yml) for the sharp doubling result, interval growth above 55/34 and the three real limits. The [interval guide](lab/SP34.md) now isolates the remaining triple case of Atlas issue 7.

- Added the [exact five-strip calculation](lab/strip6/README.md), two integer integration checks, the [paper](lab/strip6/Strips.pdf) and a separate Lean verification of the interpolation step. [Issue 4](https://github.com/0thernes/erdos-142-frontier-dossier/issues/4) tracks the unresolved fibre profile.

- [Uniform prefix replay](docs/UNIFORM_PREFIX.md) now checks all nine Lean modules and the independent [issue 6 arithmetic](lab/issue6_review/README.md) in separate [GitHub Actions jobs](.github/workflows/uniform-prefix.yml).

- **Distribution across progressions · 12 December 2026.** Among all interval lengths, all extremizers and partitions into at most $H$ arithmetic progressions, the worst total variation between the two cell distributions is asymptotic to $1/k$ for $2\le H=o(k/\log k)$. The [finite bounds](lab/uniform_variation/UniformVariation.lean) are proof-checked. The [paper](lab/uniform_variation/variation.pdf) derives the limit as $k$ grows using the prime number theorem. [Tests and proof scope](lab/uniform_variation/README.md).

## [2.5.0] · GitHub working version · 12 December 2026

- Added [dyadic sampling and interval splits](lab/dyadic_splits/README.md), a six-page preprint, 13 Lean modules, 44 dependency reports and an independent exact enumeration. The study proves a block bound and equivalent pointwise tests. Erdős #142 remains open.
- Linked [triangular weights](lab/triangle_criterion/README.md), [uniform variation](lab/uniform_variation/README.md) and the [21-item evidence audit](lab/dyadic_splits/STATUS.md). Separated the Mathlib replay from the 132-theorem core.
- Tracked the [optimal additive constant](https://github.com/0thernes/erdos-142-frontier-dossier/issues/2) with a reproducible lower witness.

**Finite interval witnesses.** The [paper](lab/finite_windows/Finite.pdf) and [Lean proof](lab/finite_windows/README.md) show that one sufficiently dense prefix forces an exact periodic optimizer. They extend the [window inequalities](lab/period_transfer/README.md) to asymptotic equality without assuming periodicity. The [projection supplement](lab/fibre_growth/README.md) strengthens [strict growth for reducible sets](lab/strict_cube/README.md). The unrestricted asymptotic remains open.

**[Recovering a logarithmic exponent from two power comparisons](lab/order_criterion/README.md) · proof-checked.** The [new criterion](lab/order_criterion/Order.pdf) tests a relative asymptotic with unknown exponent and leading coefficient. It uses the lengths n, n², n³, n⁴ and n⁹. For triples, the Kelley–Meka estimate reduces this family of formulas to [two signed mean limits](lab/order_criterion/Corollary.lean). Both limits and Erdős #142 remain open. The [earlier criterion](lab/power_residual/README.md) treats the square-root exponent separately.

The [replay](lab/order_criterion/replay.py) checks 13 new modules and six from the earlier study. Its 34 [dependency reports](lab/order_criterion/axioms.txt) include 22 from the new proofs. This version identifies the working files on main. For a reproducible citation, include the commit.

- **12 December 2026.** **Sharp density variation · proof-checked.** As $k\to\infty$, the worst relative loss at doubling over all interval lengths is asymptotic to $1/k$. [The revised paper](lab/scale_limits/GrowthII.pdf) and [Lean proof](lab/scale_limits/Sharp.lean) cover the prime number theorem input, real suprema and limits. The fixed-$k$ formula in Erdős #142 remains open. [Replay and dependencies](lab/scale_limits/README.md) · [Audit of items 8–28](lab/scale_growth/ROADMAP_08_28.md).

- Added [exact moment separation](lab/edge_moments/README.md). Seven Lean modules verify the general signed witness, its first failure of positivity and the exact unnormalized violation. [Paper](lab/edge_moments/ExactOrder.pdf) · [Replay](lab/edge_moments/replay.txt).

- **12 December 2026.** **Sharp doubling for $k\ge4$ · proof-checked.** For every positive $n$, $2r_k(2n)\ge3r_k(n)$, with equality at $k=4,n=2$. This reduces [the proposed $5/4$ bound](https://github.com/0thernes/erdos-142-atlas/issues/7) to triples. For all $k\ge3$ a five-block construction gives a uniform positive gain at every fixed dilation above $55/34$. [Paper](lab/five_blocks/Five.pdf) · [Lean proof](lab/five_blocks/Lower.lean) · [Examples and replay](lab/five_blocks/README.md).

- Linked [nine interval bounds](lab/SP34.md) to their Lean proofs and added [CI replay](.github/workflows/interval-growth.yml) for two companion papers. The [sharpness question](https://github.com/0thernes/erdos-142-atlas/issues/7) remains open for triples and four-term progressions. Clarified how many SAT proof pairs are stored.

- **[Adjacent ratios and infinite prefixes](lab/persistent_gap/README.md) · study version 1.0.0 · 12 December 2026.** The [Lean proof](lab/persistent_gap/PersistentGap.lean) connects SP-35 and SP-46. A bounded adjacent gap along a subsequence forces an infinite progression-free set whose prefix counts are at least half the next maximum minus a fixed constant. The [paper](lab/persistent_gap/PersistentGap.pdf) gives a sharp buffer for arbitrary blocks and an explicit lower estimate for all progression lengths above 4096. The three-versus-four gap and the asymptotic formula remain open.

## 2.4.0 · 12 December 2026

- **One infinite set for all prefixes · 12 December 2026.** For long progressions, one infinite set attains at least $1-(4+o(1))/k$ of the finite optimum at every prefix length. When $k=6t+3$ and $t\ge1$, the best worst relative loss at the two lengths $2k-1$ and $3k-1$ is exactly $1/(3k-4)$. The [finite theorems](lab/uniform_prefix/README.md) are proof-checked. The [paper](lab/uniform_prefix/Paper.pdf) derives the limit bounds. The fixed-$k$ formula in Erdős #142 remains open.
- **Behrend comparison · computer-assisted.** The [independent check of Atlas issue 6](lab/issue6_review/README.md) reconstructs the witness reported by 555tery, checks all 4,227,201 node inequalities and brackets the base-two coefficient. The geometric and asymptotic transfer remains a separate review task.

- **12 December 2026 · Reducible sets.** Added the [torus preprint and replay](lab/torus7/README.md), an exact 7-grid theorem, two searches on three fibres and a classification of the possible equality profiles at 163. The asymptotic problem remains open.

- Added the [research guide](docs/RESEARCH_GUIDE.md), with direct links to individual results, prerequisites, checked scopes and replay commands.
- Integrated work on [fixed and growing forbidden lengths](lab/uniform_variation/README.md), [triangular weights](lab/triangle_criterion/README.md), [step budgets](lab/sa2_step_budget/README.md) and [signed kernels](lab/behrend_signed_radius/README.md).
- Distinguished the historical core audit and paper edition from subsequent lab studies. The asymptotic question remains open.

- Added [a uniform affine volume ceiling](lab/affine_ceiling/README.md), the eight-page paper, 15 Lean modules and exact scalar, profile and notch checks. The bound controls a construction for roadmap items 8 and 9.

- Added [persistent additive gaps](lab/adjacent_persistence/README.md), a four-page derivation, five Lean modules and a finite checker.

## 2.3.0 · 12 December 2026

**[A power residual for progression-free sets](lab/power_residual/README.md) · proof-checked.** For fixed k ≥ 3 and d ≥ 0, put F(n) = log(n/rₖ(n)) + d log log n. The limit 12F(n) − 3F(n⁴) − 2F(n⁹) → L is equivalent to rₖ(n) ∼ n (log n)ᵈ exp(−C√(log n) − L/7) for some C ≥ 0. Convergence of the signed averages also suffices. A tail error of e in the first statement costs at most e/7 in log scale. The [Lean proof](lab/power_residual/MeanCriterion.lean) starts with the finite interval definition. The [paper](lab/power_residual/Residual.pdf) uses published estimates to exclude this shape for k ≥ 5. Convergence for k = 3, 4 and Erdős #142 remain open.

### Exact cardinality and core replay

- **Exact cardinality · 12 December 2026.** [Lean checks the finite transfer](lab/exact_cardinality/README.md) from a size inequality to exact-size moments. The [paper](lab/exact_cardinality/ExactSize.pdf) gives a fixed-order density equivalence and a conditional bound on the original vertex set. The [21-item review](lab/exact_cardinality/CAMPAIGN.md) records what remains open. These results concern relaxations. Erdős #142 remains open.
- Added a [pinned core replay](notes/CORE_REPLAY_2026_12_12.md) and distinguished stored SAT evidence from the full regeneration.

### Prefix profiles

- Added [prescribed prefix counts](lab/prefix_profiles/README.md), a five-page paper, ten Lean modules and independent enumeration.

### Joint profiles · 12 December 2026

- [Joint profiles and adjacent ratios](lab/power_profiles/README.md) · Countable selection, two simultaneous ratios or eventual decay, and the 7/26611 upper double logarithmic density bound. [Article](lab/power_profiles/Profiles.pdf) · [Research audit](lab/power_profiles/ROADMAP.md)

## 2.2.0 · 12 December 2026

- Added [dyadic oscillation and simultaneous regularity](lab/dyadic_regularity/README.md), an eight-page preprint with eleven Mathlib modules, a finite test suite and a [review of items 8–28](lab/dyadic_regularity/ROADMAP.md).
- Preserved the separate 132-theorem core and earlier release evidence. The SAT test replays 45 saved proofs among 110 records. The new work does not resolve Erdős #142.

## Historical working notes · 11 December 2026

- Added [three power lower bounds for saturation](lab/saturation_powers/README.md), a five-page paper, six standalone Lean proofs and an independent finite check.

## Historical working notes · Earlier additions

- 12 December 2026 · [Five thirds](lab/five_thirds/README.md) gives a 133/132 factor at dilation 5/3 and proves two rational interpolation inequalities in Lean.

- 12 December 2026 · [Uniform dilation](lab/uniform_doubling/README.md) answers SP-34 at every positive scale. The comparison uses the contribution of the final partial block. For k ≥ 7 it gives a doubling factor of 18/11. Includes a [21-target evidence audit](lab/uniform_doubling/coverage8-28.md).

- **11 December 2026 · P9.** Added the [three-term upper-bound audit](lab/p9/README.md), a draft explicit constant, finite Lean proofs and an exact Python replay. The proposed coefficient is paper-only. The exponent window remains unchanged.

## Historical study notes · Earlier additions

- **Roadmap 27 · 11 December 2026.** The [adjacent-ratio proof](lab/adjacent_windows/README.md) raises the upper natural density guarantee to one and adds upper logarithmic density one. Lean checks the interval reduction with explicit hypotheses. External inputs and real-density deductions are documented in the [paper](lab/adjacent_windows/paper.pdf).

- 11 December 2026 · [Attack 25](lab/exceptional_cutoffs/README.md) gives a sharp finite dilation bound for triples, a natural-density test and a weighted comparison estimate. The [table](lab/exceptional_cutoffs/ratios.tsv) records 42 exact ratios and three enclosures from prior data.

- 11 December 2026 · The [six-stage comparison and Green–Wolf transfer](notes/BEHREND_4C.md) add a lower witness at λ = 0.5603029834 and an upper witness for Kawane’s specific cuts. The numerical application remains unverified.

## [2.1.0] - 2026-12-03

### Mathematical English, AMS-LaTeX Proof Depth, Companion Atlas `v0.19.6` Sync & Playbook v1.3 Completion
- **Automated Math Prose, Notation & Table-Pipe Linter (`scripts/lint_math_prose.py`, live in CI):** Eliminated all `116` subtle typography/style issues in `paper/NEON4_ERDOS142_WHITE_PAPER.md` (converted all `56` raw `..` math ranges to AMS en-dashes, removed all `23` informal prose exclamation marks, standardized all remaining `\ln` to `\log` per §1 convention, standardized 100% AMS/US English `Formalization`/`Renormalization`, and enforced zero unescaped table-cell math pipes).
- **Compiled Zero-Overfull AMS-LaTeX Preprint PDF (`paper/NEON4_ERDOS142_WHITE_PAPER_AMS.pdf`):** Upgraded `NEON4_ERDOS142_WHITE_PAPER.tex` with explicit `\begin{proof}[Proof mechanism]` blocks for every headline theorem, Table 4 (Statement-Fidelity & Non-Vacuity Witness Summary), and **0 Overfull `\hbox` warnings** under Tectonic, shipping the compiled `740 KiB` AMS journal-submission PDF alongside the full 6-figure `3.52 MB` white paper PDF.
- **Companion Atlas `v0.19.6` (Edition 7.6) Synchronization:** Updated companion frontier references from `v0.18.0` to `v0.19.6` (`325` `.lean` files, `5,619` proved-tier theorems, 5-group Order-64 Commutator Rigidity Staircase `36 > 34 > 32` + `Q_8 × Q_8 = 28`, universal 5-kernel all-$N$/all-$k$ Avoider–Enforcer parity monotonicity & quadruple $k=4$ oscillation, and exact $s_4(1\text{--}46)$ + `LeanLRAT` $s_4(1\text{--}22)$) while maintaining strict sovereign vs. companion provenance separation.
- **Complete Playbook v1.3 & Build Standard v1.2.0 Documentation (`60/60` automated checks):** Added `docs/STATEMENT_FIDELITY.md` (Playbook items 8 & 10), `docs/LITERATURE_SEARCH_LOG.md` (items 15 & 16), `docs/LEGAL_AND_EXPORT_SCREEN.md` (items 24, 35, 37), and `docs/BUILD_STANDARD_AUDIT.md` (full 73-item matrix).

## [2.0.1] - 2026-12-03

### CI & Packaging Fix
- Explicitly unignored and tracked .env.example (previously excluded by workstation global gitignore .env.*), bringing clean-clone Ubuntu python-verify + Build Standard v1.2.0 self-audit (54/54) to 100% green alongside lean-verify, 
ust-verify (ASan+UBSan), and windows-parity.

## [2.0.0] - 2026-12-02

### Academic Composition, Mathematical Typography & Build Standard v1.2.0 Upgrade
- **AMS-LaTeX Publication Monograph (`paper/NEON4_ERDOS142_WHITE_PAPER.tex`):** Upgraded to publication-ready `amsart` with MSC 2020 classifications, keywords, unified title (`Tri-Certified Automaton Flows`), standardized $\log \equiv \ln$ convention, Table of Principal Symbols/Operators/Constants, Algorithmic Architecture & Complexity table, formal Definition/Theorem/Proposition/Remark environments, Limitations & Threats to Validity, verified 19-entry AMS bibliography (`\begin{thebibliography}`), zero internal `Q6` contradiction, and zero Tectonic badness-10000 warnings.
- **Markdown/HTML/PDF White Paper (`paper/NEON4_ERDOS142_WHITE_PAPER.{md,html,pdf}`):** Unified title and logarithmic notation, added §1.1 Notation/Constants table, §11.2 Limitations & Threats to Validity, §16.8 Algorithmic Complexity table, §16.9 Companion Atlas `v0.18.0` (Edition 6.0) frontier synchronization (exact zero-gap `Q6 = 6/13`, Rook-Placement SA law, strict $L_3^+(\mathbb{Z}_{13}) < L_2^+(\mathbb{Z}_{13})$, $L_2(H_3(N)) \ge N^{2/3}/2$, $s_5(43^t) \le 20^t$, complete `11/11` order-64 abelian Lean + `345` LRAT, and 0-axiom 3-AP AE parity paradox), and §18 Verified References; removed all hype language (`"Nuclear Breakthroughs"` -> `"Multi-Toolchain Computational & Formal Extensions"`), fixed stale relative paths, and expanded `paper/render_paper.py` Unicode math rendering (`0` raw LaTeX leaks).
- **Full Build Standard v1.2.0 & Playbook v1.3 Compliance:** Added `.editorconfig`, `.env.example`, `CONTRIBUTING.md`, `CODE_OF_CONDUCT.md`, `SECURITY.md`, `SUPPORT.md`, `ROADMAP.md`, `THIRD_PARTY_NOTICES.md`, `LIMITATIONS.md`, `ERRATA.md`, `PREREGISTRATION.md`, `REPLICATION.md`, `justfile`, agent entry points (`AGENTS.md`, `CLAUDE.md`, `GEMINI.md`, `.cursor/rules/build-standard.mdc`, `llms.txt`), `.github/labels.yml`, `.github/ISSUE_TEMPLATE/`, `docs/ARCHITECTURE.md`, `docs/adr/0001..0003`, `docs/configuration.md`, `docs/operations.md`, `docs/threat-model.md`, `docs/run-log.md`, `docs/faq.md`, `docs/glossary.md`, `docs/reviews/red-team-10-pass-review.md`, `docs/media/social-preview.png`, `data/MANIFEST.sha256`, `lab/test_property_metamorphic_mutation.py`, `scripts/audit_build_standard.py`, `CITATION.cff` Software Heritage SWHID, and upgraded `.github/workflows/ci.yml` with tag triggers, `windows-latest` cross-platform parity, `-D warnings`, C++20 ASan+UBSan self-check, `SHA256SUMS`, and report-only build provenance attestation.

## [1.9.1] - 2026-12-02 (Zero-Drift Companion Doc Synchronization — Seat Report `N31`–`N38`, Tsotchke Bridge & Master Dossier Alignment)

### Fixed
- **Zero-Drift Companion Documentation:** Extended `docs/NEON4_SEAT_REPORT.md` from `N30` (`v1.5.0`) through `N38` (`v1.9.1`) covering Waves 9–11 (`132/132` sovereign Lean theorems across `24` modules, `D = 84`, `14/14` `SA_R2` duals through `N = 40`, `K6RothEscape`, `N = 104` opposite-traversal Zig/OpenMP `Q9` failure, and the 480-trial `RDSEED` null study); harmonized `tsotchke-bridge/TSOTCHKE_ERDOS142_BRIDGE.md` (`C57`–`C64`, `132/132`) and `NEON4_MASTER_DOSSIER.md` (`C01`–`C64`, `N01`–`N38`, `132/132`); updated `paper/NEON4_ERDOS142_WHITE_PAPER.tex` Build Standard tally to `73/73` (`100.0%`); regenerated multi-format White Paper HTML/PDF (`0/6` leaks) and `CHECKSUMS.sha256` (`274/274` LF-verified).

## [1.9.0] - 2026-12-02 (Unified Wave 11 Seal — 132-Theorem Zero-Mathlib Lean Across 24 Modules, Unconditional `K6RothEscape`, Tri-Verified Binary D-Flow Certs Through `D = 84`, 14 Zero-Float `SA_R2` Certs Through `N = 40`, Double-Verified Zig `ReleaseSafe` `N = 104`, Eshkol/Moonlab/RDSEED Controlled Study & Tectonic-Clean AMS-LaTeX `v1.9.0`)

### Added
- **9 New Self-Contained Zero-Mathlib Lean 4.35.0 Audited Theorems (`123 -> 132/132` across `23 -> 24` modules, `51/132` zero-`Classical.choice`, `0` forbidden axioms, `lake build --wfail` + `leanchecker Neon4Erdos142` exit `0`, `NegativeTamperTest.lean` exit `1`, `C62`):**
  - `lean/Neon4Erdos142/K6RothEscape.lean` (`9` newly audited theorems): Self-contained zero-Mathlib proof of the complete exact 6-term bounded-difference ladder $\beta_6(1)=5/6$, $\beta_6(2..4)=4/5$, **$\beta_6(5)=11/15$** (`1,343`-state closed BST + period-30 Roth escape `22/30`), **$\beta_6(6)=5/7$** (`3,424`-state closed BST + cyclic period-7 `5/7`), unconditional all-period globally 6-AP-free cyclic ceiling $\max_{P \ge 6} |A|/P = 5/7$ (`max_cyclic_density_k6_ge_6`), exact higher-$k$ Roth-escape margin **`11/15 - 5/7 = 2/105`** (`k6_d5_roth_escape`), and kernel verification of the CaDiCaL-discovered `k=6, D=7` period-50 step-8 escape `34/50 = 17/25 > 2/3` (`k6_d7_period50_lower`, `resK6D7_has_step8_ap` strictly `[propext, Quot.sound]`).
- **Tri-Verified Compressed Binary D-Flow Certificates & Safe-Rust / Zig `ReleaseSafe` Verifiers (`C63`):**
  - Added `#![forbid(unsafe_code)]` Rust verifier `rust/verify_dflow_cert.rs` (wired directly into GitHub Actions CI replaying `208,619,811` transitions of `cutoff52_k3_14_65.ap3`), Zig 0.17 `ReleaseSafe` verifier `tsotchke-bridge/verify_dflow_cert.zig`, C++20/OpenMP/BMI2 ASM solver `tsotchke-bridge/dflow_checkpoint_omp_asm.cpp`, and all four compressed binary certificates: `cutoff52_k3_14_65.ap3` ($\beta_3(52..64)=14/65$, `+466`), `cutoff65_k3_14_69.ap3w` ($\beta_3(65..68)=14/69$, `+530`, `3.788B` transitions), `cutoff69_k3_1_5.ap3w` ($\beta_3(69..84)=1/5$, `+39`, `5.878B` transitions), and `cutoff27_k4_2_5.ap4` ($\beta_4(27..34)=2/5$, `+32`, `2.365B` transitions).
- **10 New Zero-Float Rational `SA_R2` Dual Certificates Through `N = 40` (`14/14` Verified by Default in `lab/verify_sa_round2_certs.py --require-below-half`, `C63`):**
  - Added `lab/results/sa_round2_cert_neon_N{26,27,28,29,30,32,34,36,38,40}.json`, tightening finite-$N$ rational `SA_R2` certificates to `SA_R2(40)/40 <= 94,340,413 / 200,000,000 = 0.471702065` (complementing the companion atlas's asymptotic Følner limit `lim U_full(N)/N = 6/13` in `SA2ExactLimit.lean`).
- **Bit-for-Bit Zig `ReleaseSafe` Verification of Fourth Log-Concavity Failure at `N = 104` (`C60`):**
  - Added `tsotchke-bridge/results/tail_logconcavity_104_zig_safe.csv` confirming `(c_26, c_27, c_28) = (76618, 268, 1)` (`268^2 = 71,824 < 76,618`, ratio `0.937430`, `FAIL_TOP`) bit-for-bit across opposite traversal directions (ascending LTR Zig `ReleaseSafe` `u128` vs. descending RTL C++20/OpenMP).
- **Native Exotic-Toolchain Syntheses, 480-Trial Controlled QRNG Null Study & Figure 6 (`C64`):**
  - Added compiled Eshkol Elsholtz–Roth 2026 higher-order AD (`eshkol_elsholtz_roth_2026.{esk,txt}`), native C11 Moonlab `k=3..6` entanglement/QGTL phase-transition map (`moonlab_roth_escape_qgt.c`, `moonlab_dflow_entanglement_qgt.csv`), pre-registered 480-trial Intel `RDSEED` + Moonlab Born vs. SplitMix64/Xoshiro256++ study (`qrng_controlled_study.{c,csv}`, `analyze_qrng_study.py`, `qrng_controlled_study_summary.json` -> `NULL_HELD_NO_ENTROPY_ADVANTAGE`), and 4-panel Figure 6 (`lab/figures/neon4_wave10_frontier_chain.png`).
- **Full Current `v1.9.0` Multi-Format White Paper (`paper/NEON4_ERDOS142_WHITE_PAPER.{md,tex,html,pdf}`):**
  - Upgraded `.md`/`.html`/`.pdf` (`0` raw LaTeX leaks, `0` base64 hits, all `132` verbatim `#print axioms` lines, Figure 6 embedded) AND completely rewrote AMS-LaTeX `paper/NEON4_ERDOS142_WHITE_PAPER.tex` to current `v1.9.0` (Tectonic-verified: `0` errors, `0` overfull hboxes).

### Fixed
- **Affiliation & Standard Compliance (`Playbook v1.3`):** Standardized author affiliation across `README.md`, `CITATION.cff`, `CLAIMS.md`, and `paper/NEON4_ERDOS142_WHITE_PAPER.{md,tex}` to `Independent Researcher, Spokane, WA, USA` (`0thernes` research handle).
- **Edition-Portable Safe Rust:** Added explicit `use std::convert::TryInto;` in `rust/verify_dflow_cert.rs` for zero-flag compilation across Rust 2015–2024 editions; fixed `paper/render_paper.py` `\frac`/`\%` ordering (`0/6` syntax leaks).

## [1.8.0] - 2026-12-02 (Waves 10–11 — 123-Theorem Zero-Mathlib Lean Closure across 23 Modules, Infinite-Dimensional Group Caps, Chained Frontier Receipts & Fourth Log-Concavity Failure at N=104)

### Added
- **24 New Zero-Mathlib Lean 4.35.0 Audited Theorems (`99 -> 123/123` across `17 -> 23` modules, `50/123` zero-`Classical.choice`, `0` forbidden axioms, `lake build --wfail` + `leanchecker Neon4Erdos142` exit `0`, `NegativeTamperTest.lean` exit `1`, `C50`–`C55`):**
  - `lean/Neon4Erdos142/HeisenbergH5.lean` (`6` theorems, closes `Q13`): Self-contained exact closure of $\alpha_4(H_5) = m_3(\mathrm{AG}(3,5)) = 42$ (`h5_iff_ag35`, `witnessAG42_is_3cap`, `witnessH5_42_valid`, 155-plane `+606 > 0` `ag35_max_le_42`, `h5_exact_42`, `cap43_has_plane_ge_10`).
  - `lean/Neon4Erdos142/Order64Abelian.lean` (`7` theorems): Exact $\mathbb{Z}_2$-doubling law (`z2_doubling`, strictly `[propext, Quot.sound]`), cyclic index-2 upper bound, and 5 exact order-64 abelian 4-AP capacities (`64, 48, 40, 40, 32`).
  - `lean/Neon4Erdos142/Exponent4GroupBound.lean` (`3` theorems, 5-kernel verified): Universal exponent-4 abelian bound $2|S| \le |G| + |G[2]|$, closing $\alpha_4(\mathbb{Z}_4^3) = 36$ in zero search and $\alpha_4(\mathbb{Z}_4^4) \le 136$.
  - `lean/Neon4Erdos142/Z4RankObstruction.lean` (`5` theorems, 5-kernel verified): Infinite-dimensional sharp $\mathbb{Z}_4^n$ dichotomy ($\alpha_4(\mathbb{Z}_4^n) \le 2^{n-1}(2^n+1)$ with equality iff $n \in \{1,2,3\}$ and strict drop $\forall n \ge 4$; $\alpha_4(\mathbb{Z}_4^4) \le 135$).
  - `lean/Neon4Erdos142/Extraspecial3APEscape.lean` (`2` theorems): Universal central-unique-square half-density escape on every extraspecial 2-group $E_d^{\pm}$ ($\forall d \ge 1$) plus exact order-16 non-abelian $k=3$ vs. $k=4$ sign-flip.
  - `lean/Neon4Erdos142/ErdosSelfridgeKAP.lean` (`1` theorem, strictly `[propext, Quot.sound]`): General $k$-AP Erdős–Selfridge potential theorem for all $k \ge 2, N \in \mathbb{N}$.
- **Six Verified Wave 11 Frontier Receipts (`tsotchke-bridge/results/`, `C56`–`C61`):**
  - `results_87_100_zig_complete.csv` & `tail_logconcavity_100_104_omp.csv`: Clean-room Zig 0.17.1 double-verifies gap-free top-tail log-concavity through $N=100$ (`PASS`); 20-thread OpenMP discovers the **4th top-tail failure at $N=104$** (`(76618, 268, 1)`, ratio `0.937430`).
  - `zig_rust_dflow_receipt.txt` & `six_kernel_chain_audit.txt`: Dual Zig/Safe Rust (`127.66M` verified edges) and 5-kernel/6-run Lean audit (`36` chained frontier theorems across `SAHierarchyBlindness`, `GeneralCompression`, `HigherCutoffsFrontier`, `Exponent4GroupBound`, `Z4RankObstruction`).
  - `eshkol_chained_ad_receipt.txt` & `moonlab_qgt_qrng_receipt.txt`: Native compiled Eshkol v1.3.6 AD, 16-qubit C11 `libquantumsim.dll` ($\mathbb{Z}_4^2$ vs. $\mathbb{Z}_{16}$), and 40-trial `quantum_rng.o` RCT (`120`-site $\mathbb{Z}_4^4$ witness).
- **Upgraded Standalone Multi-Format White Paper `v1.8.0` (`paper/NEON4_ERDOS142_WHITE_PAPER.{md,html,pdf}`, `raw LaTeX leaks=0`, `0` base64 hits, all `123` verbatim `#print axioms` lines) and `CLAIMS.md` (`C01`–`C61`).**

### Fixed
- **Honest Axiom-Prose & Staleness Purge:** Replaced stale `67/67` Section 10 axiom block and outdated `v1.5.0`/`v1.6.0` open-gap prose in `paper/NEON4_ERDOS142_WHITE_PAPER.md` with live `123/123` output and current Dec 2, 2026 frontier status; corrected `v1.6.0`'s over-broad zero-`Classical.choice` wording on `LratSoundness.lean` against live `#print axioms` output; tightened `paper/render_paper.py` macro coverage and leak scanner.

## [1.6.0] - 2026-12-02 (Wave 9 — 99-Theorem Zero-Mathlib Lean Closure & 110-Proof Verified-LRAT SAT Suite)

### Added
- **32 New Zero-Mathlib Lean 4.35.0 Audited Theorems (`67 -> 99/99`, `48/99` Zero-`Classical.choice`, `lake build --wfail` + `leanchecker` exit `0`, zero `sorry`, zero `native_decide`, `C47`–`C49`):**
  - `lean/Neon4Erdos142/SaturationAsymptotics.lean` (`8` theorems): Defines `sat3 N` & `sat4 N` and formally closes `T5.17` (`thm_5_17`) and Erratum `E21` (`erratum_E21_constant_two`, $s_3(N)^2 \le 4N$).
  - `lean/Neon4Erdos142/LratSoundness.lean` (`12` theorems, 100% zero `Classical.choice`): Formalizes DIMACS + RUP + explicit-deletion LRAT checking (`lrat_unsat_sound`), replays 6 live CaDiCaL LRAT certificates directly in the Lean kernel (`vdw_2_3_W9`, `r4_N7_tot`, `r5_N9_tot`, `r6_N11_tot`, `cap3_Z8`, `f_3_D1_N12`), proves 4 kernel-checked negative tamper controls, and closes end-to-end zero-TCB $W(2;3) \le 9$ (`vdw_2_3_upper`).
  - `lean/Neon4Erdos142/RothEscape.lean` (`12` theorems): Proves `periodic_prefix_lower`, the exact $D=12$ period-177 Roth escape (`56/177`, step-13 triple `{9,22,35}`, margin `2/3363` over `6/19`), unconditional cyclic maxima `cap_3(Z_13..Z_19) = 4, 4, 5, 6`, and higher-$k$ hidden Roth escapes ($k=4, D=11..13$; $k=6, D=5$).
- **Expanded 6-Family Verified-LRAT SAT Proof Suite (`78 -> 110/110` Verified CaDiCaL UNSAT + SAT Proofs, `C46`):**
  - Added 32 new verified certificates across dual-encoder $r_3..r_6$ (`44 -> 64`, up to `r_3(47)`, `r_4(32)`, `r_5(36)`, `r_6(34)`), saturation (`13 -> 17`), cyclic `A304884` (`9 -> 14`, adding compact saved `cap3_Z15` & `cap3_Z17` `.cnf`/`.lrat` certs), and bounded-diff $f_{k,D}(n)$ (`6 -> 9`); `sat/test_sat_lrat.py` passes `10/10` including `6/6` `SB38` tamper rejections.
- **Upgraded Standalone Multi-Format White Paper `v1.6.0` (`paper/NEON4_ERDOS142_WHITE_PAPER.{md,html,pdf}`, `raw LaTeX leaks=0`, `0` base64 hits).**

## [1.5.1] - 2026-12-02

### Fixed
- Normalized 3 text files (`paper/ERRATA-2026-12-01.md`, `tsotchke-bridge/results/tail_logconcavity_70_92_omp.csv`, `tsotchke-bridge/results/wave7_g7_blindspots.txt`) from CRLF to LF and regenerated `CHECKSUMS.sha256` for byte-exact cross-OS `sha256sum -c` parity on Ubuntu CI.

## [1.5.0] - 2026-12-02 (Waves 7–8 — 67-Theorem 5-Kernel Lean, 6-Family Verified-LRAT SAT, Exact $k=5,6$ Cutoffs, Gap-Free $N=1..96$ Log-Concavity & Errata Closure)

### Added
- **27 New Zero-Mathlib Lean 4.35.0 Theorems (`40 -> 67/67` Audited Theorems, `40/67` Zero-`Classical.choice`, 5-Independent-Kernel / 6-Run Verified, `C32`, `C44`, `C45`):**
  - `lean/Neon4Erdos142/PsdSeparation.lean` + `PsdSeparationData.lean` (`18` theorems): Formally closes **`T5.11`** (exact PSD onset at $N = 15$: $G(N) < 4N/7$ for every $N \ge 15$ via 7 certified seeds + interval restriction, $G(15) \le 17/2$ via Schur complement + $2Q - 9S \le 68\cdot\text{scale}$, $G(15) \le 433/51$ via 114-row center cut, and universal zero-`Classical.choice` modular PSD witnesses giving $G(N) = 4N/7$ for $N \le 14$ and $G(15) \ge 25/3$) plus **`T5.10`** matching dual (`sa1_block7_upper`, `sa1_block7_multiples`: $\mathrm{SA}_{R1}(7m) \le 4m$).
  - `lean/Neon4Erdos142/SatTotalizerSound.lean` (`3` theorems, `INF1`): Proves UNSAT of the Bailleux–Boufkhad totalizer + $k$-AP-free CNF implies every valid $k$-AP-free subset $S \subseteq [0, N)$ satisfies $|S| < T$ (`totalizer_unsat_implies_no_subset`).
  - `lean/Neon4Erdos142/HigherCutoffs.lean` (`6` zero-`Classical.choice` theorems): Certifies `k5_period25_free_24` (`16/25`), `k5_period27_free_26` (`5/9`), `k6_period30_roth_escape` (`11/15`, first 6-AP at step 6), `k6_period7_exact_witness` (`5/7`), `k3_period65_witness` (`14/65`), and Szekeres `szekeres122_valid` ($r_3(122) \ge 32$, `SB14`).
  - All 67 theorems verified across `lean v4.35.0 --wfail` (`17` jobs), `leanchecker --fresh`, `leanchecker-paranoid --fresh`, `con-leche --verified` (`3,820` decls), `con-ron --verified` (`3,820` decls), `nanoda_bin` (`4,167` decls), and live `NegativeTamperTest.lean` rejection (`exit 1`).
- **6-Family Verified-LRAT SAT Proof Suite & `SB38` Negative-Control Tamper Controls (`sat/`, `C46`):**
  - `78/78` CaDiCaL 2.1.2 ASCII LRAT UNSAT proofs + matching exact SAT witnesses independently checked by zero-dependency pure-Python `sat/lrat_checker.py` across dual-encoder $r_3..r_6$ (`44`), exact saturation $s_3, s_4$ (`13`), cyclic $\mathrm{cap}_3(\mathbb{Z}_n)$ `A304884` (`9`), $W(2;3)=9$/$W(2;4)=35$ (`2`), finite-field & non-abelian Heisenberg caps $\mathbb{F}_3^2, \mathbb{F}_3^3, H(\mathbb{Z}_3), \mathbb{Z}_4^2$ (`4`), and finite-interval bounded-diff $f_{k,D}(n)$ (`6`).
  - `sat/test_sat_lrat.py` (wired into `.github/workflows/ci.yml`) replays all compact saved `.cnf`/`.lrat` certificates (`693 KiB`) against SHA-256 receipts and verifies `6/6` `SB38` tamper rejections in `0.076s`.
- **Exact $k = 5$ (`D=7..25`) & $k = 6$ (`D=5..8`) Cutoffs + Hidden Period-30 $k = 6$ Roth Escape (`tsotchke-bridge/prefix_k5d25_and_k6.cpp`, `C41`, `C42`):**
  - Proves exact $\beta_5(7..24) = 16/25$, $5/9 \le \beta_5(25) \le 5/8 < 16/25$, **exact $\beta_6(5) = 11/15$** via a hidden period-30 Roth escape `22/30` (`first_ap = 6`, beating cyclic `5/7` by `2/105`), **exact $\beta_6(6) = 5/7$**, $2/3 \le \beta_6(7) \le 13/19$, $2/3 \le \beta_6(8) \le 17/25$, plus verified lower witnesses through $D = 24$.
- **Gap-Free Exact Top-Tail Log-Concavity Through `N = 96` (`tsotchke-bridge/tail_logconcavity_70_92_omp.cpp`, `C33`) & `G7` Blindspots (`wave7_g7_blindspots.cpp`, `C43`):**
  - Closes missing `N = 85`, double-verifies `N = 76..86`, and pushes 10 full steps to `N = 96` (`results/tail_logconcavity_70_92_omp.csv`, `results/tail_logconcavity_93_96_omp.csv`, crediting OEIS `A334187` for `n <= 70`); all `N = 75..96` pass.
  - Charts exact 1/2-swap topology `1..32`, 5-smooth `10..300`, base-10 digit-reversal `1..50`, and $\varepsilon$-near-AP spectra.

### Fixed
- **Full Neon-Lane Errata Closure (`LA-N1`–`LA-N5`, `E21`, `E28`, `E29`/`OI32`, `E32`/`OI30`, `GR123`):** Updated `NEON4_ERDOS142_WHITE_PAPER.{md,html,pdf}` (`v1.5.0`, `0` raw LaTeX leaks, `0` base64 hits, added `\mathbb{F}`, `\langle`, `\rangle` to `render_paper.py`), `CLAIMS.md`, and `docs/NEON4_SEAT_REPORT.md` to add Elsholtz–Roth (`arXiv:2611.40206v1`, `< 2.17035`, `reported`) & Strjker (`2.219927`, `reported`), fix EHPS vs Elkin/Green–Wolf attribution, label the $k=3$ defect window `derived`, outward-round all rigorous interval endpoints (`< 0.480613`, `> 0.215384`), credit Astra exact $\beta_3(39..51)=3/13$ & $\beta_4(22..26)$, enforce `CC BY-SA 4.0` OEIS terms, and add Section 15 CRediT/COI/Errata pointers.

## [1.4.0] - 2026-11-30 (Wave 6 — Tsotchke Nuclear Breakthroughs)

### Added
- **Complete Exact $k = 4$ World-Record Ladder $\beta_4(1..21)$ + Strict Drop at $D = 22$ + TWO Hidden High-Period $k = 4$ Roth Escapes (`C38`, `C39`, `TS-7`):**
  - Self-contained 128-bit positive-prefix + Bellman–Ford positive-cycle certifier (`tsotchke-bridge/k4_roth_escape_cert.cpp`, `prefix_k4_ladder.cpp` $\to$ `results/beta4_D11_22_exact_cert.txt`, `results/beta4_D11_24_ladder.csv`) extends the exact $\beta_4(D)$ table by **+11 new exact cutoffs beyond Wave 2 (`D=10`) and +13 beyond Raff–Zeilberger 2009 (`D=8`)**:
  - **Hidden Roth Escape #1 ($D=11$):** $\beta_4(11) = \mathbf{27/56}$ (`0.482143`, period `56`, `first_ap = 12` — NOT globally 4-AP-free; `52,140` states, `55,983` verified edges, `56 f_{4,11}(n) <= 27n + 215`; beats `8/17` by `11/952`).
  - **Hidden Roth Escape #2 ($D=12, 13$):** $\beta_4(12) = \beta_4(13) = \mathbf{33/70}$ (`66/140 = 0.471429`, period `140`, `first_ap = 14` — NOT globally 4-AP-free; `302,645`/`93,383` states, `345,301`/`95,979` verified edges, `70 f_{4,12}(n) <= 33n + 278`; beats `8/17` by razor-thin `1/1190`).
  - **Exact globally 4-AP-free return & drop:** $\beta_4(14..16) = \mathbf{8/17}$ (`63,752` states, `first_ap = 17`), $\beta_4(17..21) = \mathbf{5/11}$ (`423,725` states, `first_ap = 22`), and certified strict drop **$11/27 \le \beta_4(22) \le 7/16 < 5/11$** (`3,740,792` states, `3,740,928` verified edges, `16 f_{4,22}(n) <= 7n + 82`, LB `first_ap = 27`).
- **Certified Strict Drop Beyond Astra's `D = 51` Plateau at $\beta_3(52)$ (`C37`, `TS-6`):**
  - 24-byte/slot open-addressed 128-bit positive-prefix solver (`tsotchke-bridge/cyclic_and_prefix_d52.cpp` $\to$ `results/beta3_D52_strict_drop.txt`) proves **`14/65 <= beta_3(52) <= 11/48 < 3/13`** via `48 f_{3,52}(n) <= 11n + 317` (**`16,132,384` histories & verified transition inequalities**!), paired with period-65 witness `14/65` (`first_ap = 65`).
- **Double-Implementation OpenMP Verification of `C33` (`N=63..69`) & Gap-Free `N=1..75` Log-Concavity Failure Map (`TS-1`):**
  - 24-core OpenMP descending RTL brancher (`tsotchke-bridge/tail_logconcavity_independent_omp.cpp` $\to$ `results/tail_logconcavity_omp_63_69.csv`) matches `tail_logconcavity_probe.cpp` bit-for-bit on `N=63..66` and closes `N=67..69` (`PASS`), combining with Astra `33f77fc` (`N=70..75`, break at `N=74`) for a 100% gap-free failure map (`{58,59}`, `{63,64,65}`, `{74}`).
- **Live Native C11 `libquantumsim.dll` (`N=4..14`), Pure-C SpinNN RBM (`N=14..58`), & Compiled 2D Eshkol AD (`C35`, `C36`, `C40`, `TS-8`–`TS-10`):**
  - Direct C11 link against Tsotchke's `libquantumsim.dll` (`moonlab_native_entanglement.c` $\to$ `results/moonlab_native_entanglement_4_14.csv`, `max_diag_err <= 1.11e-16`), pure-C SpinNN RBM recovering `100%` exact crystals `N=14, 20, 30, 41` (`spinnn_3ap_rbm.c` $\to$ `results/spinnn_3ap_rbm.csv`), and compiled 2D Eshkol exact AD (`eshkol_2d_ehps_block.esk` $\to$ `results/eshkol_2d_ehps_block.txt`).
- **Upgraded White Paper `v1.4.0` (`paper/NEON4_ERDOS142_WHITE_PAPER.{md,html,pdf}`, `raw LaTeX leaks=0`) & Audited Claims Ledger (`C01`–`C40`).**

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
