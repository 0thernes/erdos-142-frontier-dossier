# Study index for Erdős #142

Erdős #142 asks for an asymptotic formula for the largest size of a subset of an interval containing no arithmetic progression of a fixed length. The problem remains open.

Browse **138 study guides** and **138 PDFs**. The first link in each row opens the study guide. The last link opens its source directory. We count direct children of `lab/` with a tracked `README.md` and PDFs in those directories.

## Where to start

- [Research guide](RESEARCH_GUIDE.md) introduces the central questions and connects them to their proofs.
- [Roadmap items 8–28](../lab/roadmap_review/ROADMAP-08-28.md) compares 21 targets at pinned revisions. Consult the studies below for later results.
- [Counting and exchange bounds](../notes/ENTROPY_TRANSFER.md) explains why one fewer progression can mean fewer independent sets. The note links to the proof in the companion Atlas.
- [Core reproduction](../REPLICATION.md) covers the separate 132-declaration Lean library, finite certificates and integrity checks. Each study defines its own proof and computational scope.
- [Release history](../CHANGELOG.md) records changes between versions. The [v2.1.0 white paper](../paper/NEON4_ERDOS142_WHITE_PAPER.pdf) describes the earlier core.

A formal proof covers the declarations in its source. Some papers also use unformalized theorems or conditional transfers. A successful finite computation applies within the tested range.

## Dilation, sampling and asymptotic tests

| Study and evidence | Papers | Files |
| --- | --- | --- |
| [A common extremal function for the interval papers](../lab/growth_bridge/README.md) | [PDF](../lab/growth_bridge/GrowthBridge.pdf) | [Source](../lab/growth_bridge/) |
| [Uniform doubling by separated prime blocks](../lab/prime_block_doubling/README.md) | [PDF](../lab/prime_block_doubling/PrimeBlocks.pdf) | [Source](../lab/prime_block_doubling/) |
| [One prime suffices for interval doubling](../lab/half_prime/README.md) | [HalfPrime](../lab/half_prime/HalfPrime.pdf) · [Infimum](../lab/half_prime/Infimum.pdf) | [Source](../lab/half_prime/) |
| [When do the four interval maxima agree?](../lab/interval_models/README.md) | See guide | [Source](../lab/interval_models/) |
| [SP-34 · One extremum for three proofs](../lab/sp34_bridge/README.md) | [PDF](../lab/sp34_bridge/Bridge.pdf) | [Source](../lab/sp34_bridge/) |
| [Uniform growth for progression-free intervals below the golden ratio](../lab/interval_growth/README.md) | [PDF](../lab/interval_growth/paper.pdf) | [Source](../lab/interval_growth/) |
| [Five blocks and uniform growth for progression-free intervals](../lab/five_blocks/README.md) | [PDF](../lab/five_blocks/Five.pdf) | [Source](../lab/five_blocks/) |
| [Uniform dilation bounds for progression-free sets](../lab/uniform_doubling/README.md) | [PDF](../lab/uniform_doubling/Doubling.pdf) | [Source](../lab/uniform_doubling/) |
| [A uniform gain at dilation five thirds for progression-free sets](../lab/five_thirds/README.md) | [PDF](../lab/five_thirds/Envelope.pdf) | [Source](../lab/five_thirds/) |
| [Sharp density variation for progression-free sets as the progression length grows](../lab/scale_growth/README.md) | [PDF](../lab/scale_growth/Growth.pdf) | [Source](../lab/scale_growth/) |
| [Sharp density variation for progression-free sets as the progression length grows](../lab/scale_limits/README.md) | [PDF](../lab/scale_limits/GrowthII.pdf) | [Source](../lab/scale_limits/) |
| [Sharp density loss on growing intervals](../lab/growing_windows/README.md) | [PDF](../lab/growing_windows/Growing.pdf) | [Source](../lab/growing_windows/) |
| [Sharp density loss for wider growing intervals](../lab/wide_windows/README.md) | [PDF](../lab/wide_windows/Wide.pdf) | [Source](../lab/wide_windows/) |
| [Sharp variation with a real window multiplier](../lab/real_windows/README.md) | [PDF](../lab/real_windows/Wide.pdf) | [Source](../lab/real_windows/) |
| [Five-term constructions and density stability](../lab/scale_stability/README.md) | [FiveTerms](../lab/scale_stability/FiveTerms.pdf) · [Stability](../lab/scale_stability/Stability.pdf) | [Source](../lab/scale_stability/) |
| [Doubling losses in the Atlas countermodel](../lab/angle28/README.md) | [PDF](../lab/angle28/Doubling.pdf) | [Source](../lab/angle28/) |
| [Dyadic oscillation and simultaneous regularity of progression-free sets](../lab/dyadic_regularity/README.md) | [PDF](../lab/dyadic_regularity/paper.pdf) | [Source](../lab/dyadic_regularity/) |
| [Sharp dyadic sampling of logarithmic deficits for progression-free sets](../lab/dyadic_sampling/README.md) | [PDF](../lab/dyadic_sampling/Sampling.pdf) | [Source](../lab/dyadic_sampling/) |
| [Dyadic sampling and sharp bounds for interval splits in progression-free sets](../lab/dyadic_splits/README.md) | [PDF](../lab/dyadic_splits/paper.pdf) | [Source](../lab/dyadic_splits/) |
| [Simultaneous rounded cuts for progression-free intervals](../lab/rounded_cuts/README.md) | [PDF](../lab/rounded_cuts/RoundedCuts.pdf) | [Source](../lab/rounded_cuts/) |
| [A triangular weight test for doubling of progression-free sets](../lab/triangle_criterion/README.md) | [PDF](../lab/triangle_criterion/paper.pdf) | [Source](../lab/triangle_criterion/) |
| [A fixed-cardinality moment criterion for doubling of progression-free sets](../lab/half_triangle/README.md) | [PDF](../lab/half_triangle/paper.pdf) | [Source](../lab/half_triangle/) |
| [A uniform moment criterion for doubling of progression-free sets](../lab/interior_moments/README.md) | [PDF](../lab/interior_moments/paper.pdf) | [Source](../lab/interior_moments/) |
| [Block duplication and simultaneous patterns forced by a doubling loss](../lab/block_duplication/README.md) | [PDF](../lab/block_duplication/paper.pdf) | [Source](../lab/block_duplication/) |
| [A two-width obstruction for nearly maximum three-term progression-free sets](../lab/shift_pair/README.md) | [PDF](../lab/shift_pair/paper.pdf) | [Source](../lab/shift_pair/) |
| [Progressions in duplicated blocks of large progression-free sets](../lab/layer_control/README.md) | [PDF](../lab/layer_control/paper.pdf) | [Source](../lab/layer_control/) |
| [Counting near misses in progression-free sets](../lab/constraint_deletion/README.md) | [PDF](../lab/constraint_deletion/paper.pdf) | [Source](../lab/constraint_deletion/) |
| [A power residual for progression-free sets](../lab/power_residual/README.md) | [PDF](../lab/power_residual/Residual.pdf) | [Source](../lab/power_residual/) |
| [Recovering a logarithmic exponent from two power comparisons](../lab/order_criterion/README.md) | [PDF](../lab/order_criterion/Order.pdf) | [Source](../lab/order_criterion/) |
| [A common cube ratio on repeated squarings](../lab/cube_orbits/README.md) | [PDF](../lab/cube_orbits/Orbit.pdf) | [Source](../lab/cube_orbits/) |
| [One cubing sequence and a signed square mean](../lab/orbit_transfer/README.md) | [Packing](../lab/orbit_transfer/Packing.pdf) · [Transfer](../lab/orbit_transfer/Transfer.pdf) · [TeX](../lab/orbit_transfer/Transfer.tex) · [Packing TeX](../lab/orbit_transfer/Packing.tex) | [Source](../lab/orbit_transfer/) · [Criterion](../lab/orbit_transfer/OneChain.lean) · [Bound](../lab/orbit_transfer/SquareBound.lean) · [Replay](../lab/orbit_transfer/replay.py) |
| [Erdős 142 · Sliding progressions at the square scale](../lab/square_increment/README.md) | [PDF](../lab/square_increment/Square.pdf) · [TeX](../lab/square_increment/Square.tex) · Fourier extension under review | [Source](../lab/square_increment/) · [Lean](../lab/square_increment/Sliding.lean) · [Replay](../lab/square_increment/replay.py) |
| [Attack 25 · Slow variation and exceptional cutoffs](../lab/exceptional_cutoffs/README.md) | [PDF](../lab/exceptional_cutoffs/cutoffs.pdf) | [Source](../lab/exceptional_cutoffs/) |

## Adjacent lengths, distributions and prescribed prefixes

| Study and evidence | Papers | Files |
| --- | --- | --- |
| [SP-35 with both analytic estimates checked in Lean](../lab/persistent_gap_km/README.md) | [PDF](../lab/persistent_gap_km/Verification.pdf) | [Source](../lab/persistent_gap_km/) |
| [A single analytic input for persistent adjacent gaps](../lab/adjacent_agreement/README.md) | [PDF](../lab/adjacent_agreement/Agreement.pdf) | [Source](../lab/adjacent_agreement/) |
| [Sharp distribution bounds for progression-free sets as the forbidden length grows](../lab/prime_windows/README.md) | [PDF](../lab/prime_windows/PrimeWindows.pdf) | [Source](../lab/prime_windows/) |
| [Adjacent ratios on intervals of lengths](../lab/adjacent_windows/README.md) | [PDF](../lab/adjacent_windows/paper.pdf) | [Source](../lab/adjacent_windows/) |
| [Joint defect profiles and persistent adjacent ratios for progression-free sets](../lab/power_profiles/README.md) | [PDF](../lab/power_profiles/Profiles.pdf) | [Source](../lab/power_profiles/) |
| [Persistent additive gaps between adjacent progression-free maxima](../lab/adjacent_persistence/README.md) | [PDF](../lab/adjacent_persistence/Gaps.pdf) | [Source](../lab/adjacent_persistence/) |
| [The least future gap between adjacent progression-free maxima](../lab/profile_supplement/README.md) | [PDF](../lab/profile_supplement/Supplement.pdf) | [Source](../lab/profile_supplement/) |
| [Adjacent ratios, persistent gaps and infinite progression-free prefixes](../lab/persistent_gap/README.md) | [PDF](../lab/persistent_gap/PersistentGap.pdf) | [Source](../lab/persistent_gap/) |
| [How evenly do extremizers meet arithmetic progressions?](../lab/uniform_variation/README.md) | [PDF](../lab/uniform_variation/variation.pdf) | [Source](../lab/uniform_variation/) |
| [Window deficits and cyclic progression-free sets](../lab/period_transfer/README.md) | [PDF](../lab/period_transfer/PeriodTransfer.pdf) | [Source](../lab/period_transfer/) |
| [Prescribed prefix counts in infinite sets without three-term progressions](../lab/prefix_profiles/README.md) | [PDF](../lab/prefix_profiles/Prefixes.pdf) | [Source](../lab/prefix_profiles/) |
| [Common prefix cuts for separated blocks](../lab/quarter_windows/README.md) | [PDF](../lab/quarter_windows/QuarterWindows.pdf) | [Source](../lab/quarter_windows/) |
| [Adaptive prefixes for three-term-progression-free sets](../lab/adaptive_prefix/README.md) | [Adaptive](../lab/adaptive_prefix/Adaptive.pdf) · [TwoBands](../lab/adaptive_prefix/TwoBands.pdf) | [Source](../lab/adaptive_prefix/) |
| [Long intervals between the three- and four-term maxima](../lab/gap_corridor/README.md) | [PDF](../lab/gap_corridor/Corridor.pdf) | [Source](../lab/gap_corridor/) |
| [Quadratic concentration of progression-free sets](../lab/partition_law/README.md) | [PDF](../lab/partition_law/paper.pdf) | [Source](../lab/partition_law/) |
| [One infinite set for all finite progression-free optima](../lab/uniform_prefix/README.md) | [PDF](../lab/uniform_prefix/Paper.pdf) | [Source](../lab/uniform_prefix/) |
| [Tracking finite progression-free maxima with complete dyadic blocks](../lab/short_blocks/README.md) | [PDF](../lab/short_blocks/ShortBlocks.pdf) | [Source](../lab/short_blocks/) |
| [Prescribed prefixes and sharp lower limits with eventual gaps](../lab/prescribed_prefixes/README.md) | [PDF](../lab/prescribed_prefixes/PrescribedPrefixes.pdf) | [Source](../lab/prescribed_prefixes/) |
| [Universal $k = 3$ Uniform Prefix $1/4$ Pure-Gap Wall & Pythagorean-Comma Obstruction](../lab/uniform_prefix_k3_wall/README.md) | See guide | [Source](../lab/uniform_prefix_k3_wall/) |

## Counting, maximal sets and games

| Study and evidence | Papers | Files |
| --- | --- | --- |
| [Local curvature of progression-free rank sequences](../lab/local_curvature/README.md) | [PDF](../lab/local_curvature/Curvature.pdf) | [Source](../lab/local_curvature/) |
| [Problem 22 · Coefficients of the 3-AP-free triangle](../lab/interval_shape/README.md) | [PDF](../lab/interval_shape/shape.pdf) | [Source](../lab/interval_shape/) |
| [Adjacent coefficients of progression-free sets](../lab/adjacent_coefficients/README.md) | [PDF](../lab/adjacent_coefficients/Bulk.pdf) | [Source](../lab/adjacent_coefficients/) |
| [Exposed coefficients and local limits for progression-free sets](../lab/stride_centers/README.md) | [PDF](../lab/stride_centers/Exposed.pdf) | [Source](../lab/stride_centers/) |
| [How much mass can the most likely sizes carry?](../lab/rank_concentration/README.md) | [PDF](../lab/rank_concentration/Ranks.pdf) · [TeX](../lab/rank_concentration/Ranks.tex) | [Source](../lab/rank_concentration/) · [Lean](../lab/rank_concentration/Ranks.lean) · [Replay](../lab/rank_concentration/replay.py) |
| [Power lower bounds for progression saturation](../lab/saturation_powers/README.md) | [PDF](../lab/saturation_powers/Saturation.pdf) | [Source](../lab/saturation_powers/) |
| [Dyadic density losses and maximal progression-free sets in intervals](../lab/scale_windows/README.md) | [Slots](../lab/scale_windows/Slots.pdf) · [Windows](../lab/scale_windows/Windows.pdf) | [Source](../lab/scale_windows/) |
| [Signed projections for small maximal progression-free sets](../lab/signed_slots/README.md) | [PDF](../lab/signed_slots/Signed.pdf) · [TeX](../lab/signed_slots/Signed.tex) | [Source](../lab/signed_slots/) · [Lean](../lab/signed_slots/Signed.lean) · [Replay](../lab/signed_slots/replay.py) |
| [Wrapped progressions near the interval length](../lab/wrapped_count/README.md) | [PDF](../lab/wrapped_count/Wrapped.pdf) | [Source](../lab/wrapped_count/) |
| [A seven-pair bound for nine-term progression saturation](../lab/nine_slots/README.md) | [PDF](../lab/nine_slots/Nine.pdf) · [TeX](../lab/nine_slots/Nine.tex) | [Source](../lab/nine_slots/) · [Lean](../lab/nine_slots/Finish.lean) · [Replay](../lab/nine_slots/replay.py) |
| [Prime-length progressions and exact mixed thresholds](../lab/prime_thresholds/README.md) | [Grid](../lab/prime_thresholds/Grid.pdf) · [ProjectedCounts](../lab/prime_thresholds/ProjectedCounts.pdf) · [Thresholds](../lab/prime_thresholds/Thresholds.pdf) | [Source](../lab/prime_thresholds/) |
| [Three second moves suffice and two fail on 31 cells](../lab/mb5_boundary/README.md) | See guide | [Source](../lab/mb5_boundary/) |

## Optimization and moment relaxations

| Study and evidence | Papers | Files |
| --- | --- | --- |
| [Item 12 · Fourier mixtures for progression-free sets](../lab/lasserre_fourier/README.md) | [PDF](../lab/lasserre_fourier/FourierLasserre.pdf) | [Source](../lab/lasserre_fourier/) |
| [Angle 13 · Order-two Lasserre on intervals](../lab/interval_l2_13/README.md) | [PDF](../lab/interval_l2_13/interval.pdf) | [Source](../lab/interval_l2_13/) |
| [Angle 14 · Round three on integer intervals](../lab/sa3-angle14/README.md) | [PDF](../lab/sa3-angle14/paper.pdf) | [Source](../lab/sa3-angle14/) |
| [Sparse steps suffice at round two](../lab/sa2_sparse_steps/README.md) | [PDF](../lab/sa2_sparse_steps/IntervalRate.pdf) | [Source](../lab/sa2_sparse_steps/) |
| [How many common differences suffice at round two for three-term progressions?](../lab/sa2_step_budget/README.md) | [PDF](../lab/sa2_step_budget/StepBudget.pdf) | [Source](../lab/sa2_step_budget/) |
| [Angle 16 · Strict Lasserre gaps on the interval and two cyclic groups](../lab/angle16/README.md) | [Lengths](../lab/angle16/Lengths.pdf) · [angle16](../lab/angle16/angle16.pdf) | [Source](../lab/angle16/) |
| [Sharp localizing degrees for progression-free sets](../lab/edge_transfer/README.md) | [PDF](../lab/edge_transfer/EdgeTransfer.pdf) | [Source](../lab/edge_transfer/) |
| [The exact positivity order of an isolated progression witness](../lab/edge_moments/README.md) | [PDF](../lab/edge_moments/ExactOrder.pdf) | [Source](../lab/edge_moments/) |
| [Counting pair completions for the consecutive progression cutoff](../lab/edge_pairs/README.md) | [PDF](../lab/edge_pairs/PairCharges.pdf) | [Source](../lab/edge_pairs/) |
| [Separate pair extensions for the consecutive triple cutoff](../lab/triple_cutoff/README.md) | [PDF](../lab/triple_cutoff/TripleCutoff.pdf) | [Source](../lab/triple_cutoff/) |
| [Endpoint averaging for the consecutive triple cutoff](../lab/triple_endpoint/README.md) | [PDF](../lab/triple_endpoint/Endpoint.pdf) | [Source](../lab/triple_endpoint/) |
| [Two nearby gaps and the triple cutoff](../lab/triple_nearby/README.md) | [PDF](../lab/triple_nearby/Nearby.pdf) | [Source](../lab/triple_nearby/) |
| [Exceptional scales for the consecutive triple cutoff](../lab/triple_bands/README.md) | [PDF](../lab/triple_bands/Bands.pdf) | [Source](../lab/triple_bands/) |
| [Exact cardinality in Boolean moment relaxations for progression-free sets](../lab/exact_cardinality/README.md) | [PDF](../lab/exact_cardinality/ExactSize.pdf) | [Source](../lab/exact_cardinality/) |
| [A sharp threshold for the product cardinality inequality](../lab/sharp_copies/README.md) | [PDF](../lab/sharp_copies/SharpCopies.pdf) | [Source](../lab/sharp_copies/) |
| [Exact layers for products of signed Boolean weights](../lab/sharp_copies_product/README.md) | [PDF](../lab/sharp_copies_product/ProductLayer.pdf) | [Source](../lab/sharp_copies_product/) |
| [Exact sizes on one interval from a sharper Fourier comparison](../lab/fourier_direct/README.md) | [PDF](../lab/fourier_direct/FourierDirect.pdf) | [Source](../lab/fourier_direct/) |
| [From truncated Boolean moments to exact layers](../lab/boolean_extension/README.md) | [PDF](../lab/boolean_extension/BooleanExtension.pdf) | [Source](../lab/boolean_extension/) |
| [Bernoulli symmetric layers](../lab/bernoulli_layers/README.md) | [PDF](../lab/bernoulli_layers/Layers.pdf) | [Source](../lab/bernoulli_layers/) |

## Constructions, upper bounds and transfer to intervals

| Study and evidence | Papers | Files |
| --- | --- | --- |
| [An explicit three-term coefficient · P9](../lab/p9/README.md) | [PDF](../lab/p9/P9.pdf) | [Source](../lab/p9/) |
| [Roadmap 9 · Five side stages for the Behrend constant](../lab/behrend_depth5/README.md) | [PDF](../lab/behrend_depth5/depth-five.pdf) | [Source](../lab/behrend_depth5/) |
| [How much can more Behrend stages buy?](../lab/behrend_depth_limit/README.md) | [PDF](../lab/behrend_depth_limit/joint.pdf) | [Source](../lab/behrend_depth_limit/) |
| [Signed affine Behrend kernels](../lab/behrend_signed_radius/README.md) | [PDF](../lab/behrend_signed_radius/radius.pdf) | [Source](../lab/behrend_signed_radius/) |
| [A uniform volume ceiling for affine Behrend towers](../lab/affine_ceiling/README.md) | [PDF](../lab/affine_ceiling/paper.pdf) | [Source](../lab/affine_ceiling/) |
| [P11 · Can a digit construction explain the staircase?](../lab/p11_staircase/README.md) | [PDF](../lab/p11_staircase/paper.pdf) | [Source](../lab/p11_staircase/) |
| [A sharp two-band limit for five-term progressions](../lab/prefix_barrier/README.md) | [PDF](../lab/prefix_barrier/paper.pdf) | [Source](../lab/prefix_barrier/) |
| [An exact coefficient for a five-term lower bound](../lab/five_uniform/README.md) | [PDF](../lab/five_uniform/paper.pdf) | [Source](../lab/five_uniform/) |
| [Strict growth for non-midpoint reducible sets](../lab/strict_cube/README.md) | [PDF](../lab/strict_cube/Cube.pdf) | [Source](../lab/strict_cube/) |
| [A three-fibre obstruction for reducible sets on the two-dimensional torus](../lab/torus7/README.md) | [PDF](../lab/torus7/Torus.pdf) | [Source](../lab/torus7/) |
| [Missing fibres in products of reducible sets](../lab/fibre_growth/README.md) | [PDF](../lab/fibre_growth/Fibres.pdf) | [Source](../lab/fibre_growth/) |
| [Two missing fibres in a product of reducible sets](../lab/two_fibres/README.md) | [PDF](../lab/two_fibres/TwoFibres.pdf) | [Source](../lab/two_fibres/) |
| [Machine-Checked End-to-End Integer Transfers for 3-AP-Free Sets (`behrend_integer_transfer`)](../lab/behrend_integer_transfer/README.md) | [PDF](../lab/behrend_integer_transfer/paper.pdf) | [Source](../lab/behrend_integer_transfer/) |
| [Synchronized cap sets and the conditional Perron transfer](../lab/capset_lu_transfer/README.md) | [PDF](../lab/capset_lu_transfer/paper.pdf) | [Source](../lab/capset_lu_transfer/) |
| [End-to-End Machine-Checked $k = 4$ Signed-Circle Obstruction (`four_ap_signed_circle`)](../lab/four_ap_signed_circle/README.md) | [PDF](../lab/four_ap_signed_circle/paper.pdf) | [Source](../lab/four_ap_signed_circle/) |

## Two-state constructions and independent checks

| Study and evidence | Papers | Files |
| --- | --- | --- |
| [Reflection-doubling towers and the transfer to integers](../lab/reflection_transfer/README.md) | See guide | [Source](../lab/reflection_transfer/) |
| [Independent arithmetic replay of the bound in Atlas issue 6](../lab/issue6_review/README.md) | See guide | [Source](../lab/issue6_review/) |
| [Atlas issue 6 · Independent check of the two-state certificate](../lab/behrend_issue6_exact/README.md) | See guide | [Source](../lab/behrend_issue6_exact/) |
| [One-sided interpolation for a two-state progression-free construction](../lab/one_sided/README.md) | [PDF](../lab/one_sided/margin.pdf) | [Source](../lab/one_sided/) |
| [How much volume can this reflection-doubling tower supply?](../lab/tower_envelope/README.md) | [PDF](../lab/tower_envelope/Envelope.pdf) | [Source](../lab/tower_envelope/) |
| [Two volume bounds for the nine-step reflection-doubling tower](../lab/tower_envelope_record/README.md) | [PDF](../lab/tower_envelope_record/paper.pdf) | [Source](../lab/tower_envelope_record/) |
| [A narrower interval for the five-strip reflection-doubling operator](../lab/tower_rounded/README.md) | [PDF](../lab/tower_rounded/Rounded.pdf) · [TeX](../lab/tower_rounded/Rounded.tex) | [Source](../lab/tower_rounded/) · [Lean](../lab/tower_rounded/Rounded.lean) · [Replay](../lab/tower_rounded/replay.py) |
| [How much can the fixed two-state tower improve?](../lab/two_sided_tower/README.md) | [PDF](../lab/two_sided_tower/Enclosure.pdf) | [Source](../lab/two_sided_tower/) |
| [A two-sided growth enclosure for a fixed two-state Behrend operator](../lab/two_state_audit/README.md) | [PDF](../lab/two_state_audit/Enclosure.pdf) | [Source](../lab/two_state_audit/) |
| [Exact endpoint integration for a two-state Behrend tower](../lab/strip6/README.md) | [PDF](../lab/strip6/Strips.pdf) | [Source](../lab/strip6/) |

## Finite restrictions, groups and bounded differences

| Study and evidence | Papers | Files |
| --- | --- | --- |
| [Periodic witnesses from finite window counts](../lab/finite_windows/README.md) | [PDF](../lab/finite_windows/Finite.pdf) | [Source](../lab/finite_windows/) |
| [From integer prefix tests to real extremal densities](../lab/limsup/README.md) | [PDF](../lab/limsup/Limsup.pdf) | [Source](../lab/limsup/) |
| [Attack 18 · Two finite restrictions for three-term progression-free sets](../lab/attack18/README.md) | [Attack18](../lab/attack18/Attack18.pdf) · [PrefixPacking](../lab/attack18/PrefixPacking.pdf) | [Source](../lab/attack18/) |
| [Endpoint charges near the 64-point ternary set](../lab/ternary365/README.md) | [PDF](../lab/ternary365/EndpointCharge.pdf) | [Source](../lab/ternary365/) |
| [Five-term right progressions in H₅](../lab/h5_five/README.md) | [PDF](../lab/h5_five/paper.pdf) | [Source](../lab/h5_five/) |
| [Frontier 4a · Two scores for ternary cap sets](../lab/capacity32/README.md) | [PDF](../lab/capacity32/paper.pdf) | [Source](../lab/capacity32/) |
| [Cutoff doubling and exact interval maxima](../lab/angle23/README.md) | [PDF](../lab/angle23/angle23.pdf) | [Source](../lab/angle23/) |
| [Angle 17 · A unique period of 89 at the six-term cutoff](../lab/dflow17/README.md) | [PDF](../lab/dflow17/cutoff89.pdf) | [Source](../lab/dflow17/) |

## Further studies

| Study and evidence | Papers | Files |
| --- | --- | --- |
| [`lab/ag3q_farkas_records` — Universal Asymptotic & Finite World Records for Line-Free Sets in $\mathrm{AG}(3, q)$](../lab/ag3q_farkas_records/README.md) | [PDF](../lab/ag3q_farkas_records/AG3QFarkasRecords.pdf) | [Source](../lab/ag3q_farkas_records/) |
| [Seven-dimensional ternary cap-set construction and finite certificates](../lab/capset_world_record/README.md) | [PDF](../lab/capset_world_record/CapSetWorldRecord.pdf) | [Source](../lab/capset_world_record/) |
| [Finite coset transfer, skew bounds and product moments](../lab/finite_transfer/README.md) | [PDF](../lab/finite_transfer/FiniteTransfer.pdf) | [Source](../lab/finite_transfer/) |
| [Which vertical shears straighten Heisenberg progressions?](../lab/h5_shears/README.md) | [PDF](../lab/h5_shears/Shear.pdf) | [Source](../lab/h5_shears/) |
| [MORQ71CountingBridge — Every-N Container-Counting Bridge & Bad-Scale Barriers (Dossier Point 37)](../lab/mor_q71_counting_bridge/README.md) | [PDF](../lab/mor_q71_counting_bridge/paper.pdf) | [Source](../lab/mor_q71_counting_bridge/) |
| [Multi-Band Constant-Weight Prefix Lifts (`k = 5, 6, 7, 8`)](../lab/multiband_lifts/README.md) | [PDF](../lab/multiband_lifts/MultiBandLifts.pdf) | [Source](../lab/multiband_lifts/) |
| [A repeated group in the order-16 progression census](../lab/order16_correction/README.md) | [PDF](../lab/order16_correction/Order16Correction.pdf) | [Source](../lab/order16_correction/) |
| [What the proposed answer language can encode](../lab/periodic_selector/README.md) | [PDF](../lab/periodic_selector/PeriodicSelector.pdf) | [Source](../lab/periodic_selector/) |
| [`lab/persistent_rank` — Retaining Rational Value Spaces Through Density Increments](../lab/persistent_rank/README.md) | See guide | [Source](../lab/persistent_rank/) |
| [Planar Notch Exponential Blowup & Distinct-Endpoint (`x ≠ z`) Resolution](../lab/planar_notch_blowup/README.md) | [PlanarNotchBlowup](../lab/planar_notch_blowup/PlanarNotchBlowup.pdf) · [paper](../lab/planar_notch_blowup/paper.pdf) | [Source](../lab/planar_notch_blowup/) |
| [`erdos-142-planar-notch-obstruction`](../lab/planar_notch_obstruction/README.md) | See guide | [Source](../lab/planar_notch_obstruction/) |
| [The Universal Post-Szekeres Echo `1, 4, 14, 41, 99, 260 (+2)` & All-$m \ge 6$ Bridge Obstruction](../lab/post_szekeres_echo/README.md) | [PDF](../lab/post_szekeres_echo/paper.pdf) | [Source](../lab/post_szekeres_echo/) |
| [SA3Refutes8Over21 — 11-Integer 50/131 Round-3 Sherali–Adams Witness & Lean 4 Foundations (Dossier Point 26)](../lab/sa3_refutes_8_over_21/README.md) | [PDF](../lab/sa3_refutes_8_over_21/paper.pdf) | [Source](../lab/sa3_refutes_8_over_21/) |
| [Zero-Mathlib Pure-Kernel Ellenberg–Gijswijt Slice-Rank Theorem & All-$d$, All-$m$ Midpoint-Reducible Torus Volume Decay](../lab/slice_rank_torus_decay/README.md) | [PDF](../lab/slice_rank_torus_decay/paper.pdf) | [Source](../lab/slice_rank_torus_decay/) |
| [Three-part bounds for interval splits in progression-free sets](../lab/three_part_splits/README.md) | [PDF](../lab/three_part_splits/Splits.pdf) | [Source](../lab/three_part_splits/) |
| [No reducible line of sizes 19, 18, 18](../lab/torus55/README.md) | [PDF](../lab/torus55/Triple55.pdf) | [Source](../lab/torus55/) |
| [Torus–Cap-Set Bridge & Pure-Kernel Lean 4 Proof of Pellegrino's Theorem (`r_3(F_3^4) = 20`)](../lab/torus_cap_bridge/README.md) | [PDF](../lab/torus_cap_bridge/TorusCapBridge_Pellegrino20.pdf) | [Source](../lab/torus_cap_bridge/) |
| [The first deletion from a smaller fibre](../lab/torus_first_small/README.md) | [PDF](../lab/torus_first_small/FirstSmall.pdf) | [Source](../lab/torus_first_small/) |
| [Sharp overlap tests for 163 points on the 21-grid](../lab/torus_overlap/README.md) | [PDF](../lab/torus_overlap/Overlap.pdf) | [Source](../lab/torus_overlap/) |
| [A local obstruction for NoPlane76](../lab/torus_plane76/README.md) | [PDF](../lab/torus_plane76/Plane76.pdf) | [Source](../lab/torus_plane76/) |
| [Triple-crown verification supplements](../lab/triple_crown_verification/README.md) | See guide | [Source](../lab/triple_crown_verification/) |
| [Sharp All-$k$ Uniform Interval Doubling and Binary-Tree Cantor Packing for $r_k(N)$](../lab/uniform_doubling_k/README.md) | See guide | [Source](../lab/uniform_doubling_k/) |

---

Run `python3 scripts/study_index.py --check` from the repository root to compare this index with the tracked studies. Use `--write` to refresh it.
