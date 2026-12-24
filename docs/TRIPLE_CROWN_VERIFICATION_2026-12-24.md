# Verification status of Tao's 4a, 4b and 4c
24 December 2026 | Alexander Stephen Donahue | ORCID 0009-0006-8168-9648

This is a source-pinned research update rather than a claim of three new records. It supersedes the numerical status of the historical v109 dashboard where the older 4a v2 trial was still described as certified. Erdős Problem #142 remains open.

## Comparative baseline

Source: [Tao's optimization-constants repository](https://github.com/teorth/optimizationproblems/tree/25e9ad2aa3e576a01d1b0b3842cfb8de92581ec7/constants), checked 24 December 2026. Asterisks are the maintainer's verification markers, not peer review. They are not altered by this document.

| Direction | Merged table at this snapshot | New research evidence |
|---|---|---|
| 4a lower | Qian 2.229671139787 unstarred; Tiruviluamala 2.2304323250* (certificate correction raised for review) | Corrected numerical trial 2.230432074522, dependent on credited external transfer |
| 4a upper | Classical EG 2.756 displayed | All-dimension Lean enclosure 2.755104613024, a finer rounding of the known result |
| 4b lower | Naslund 473797394875551/625000000000000 unstarred; Tiruviluamala 0.758076588229* | Binary equal-length extraction proved; candidate 0.7580765968129 is not proven by the finite budget alone |
| 4b upper | Naslund 1 - 1814179/141970826000* (merged PR #1449) | Exact independent scalar replay, no new exponent |
| 4c lower | 0 | Positive lower bound remains open |
| 4c upper | Elsholtz–Roth 2.60685 unstarred; Donahue 2.505331884734* | Two-regime rate expression <2.5053318842698251792, conditional on the credited construction; separate end-to-end Mathlib bound 2.505332611* |

## 4a correction and repaired test

The minimum failure count in Lu's quotient is over all nine possible readings. The former packed extraction selected the first numerically sorted row; sorting a+32b+1024c does not ensure the least a comes first. Our new verifier fixes it with the minimum of all three low fields. An explicit reachable three-condition example and independent raw-table enumeration check the defect. Full corrected replays at the former own and Tiruviluamala targets produce negative numeric margins, so those specific certificates do not prove those targets. This does not disprove the inequalities. The original Lu and older Donahue tuple implementations do not have this particular defect.

The corrected 222,533-histogram trial uses dyadic quotient exponent 25089125255/34359738368; its strict outward rate margin is 3166808/10^18 at 2.230432074522. The actual construction and parameter transfer still require review.

- [Corrected repository and exact erratum](https://github.com/0thernes/erdos142-capset-4a-lu-v2-record/tree/4c586ce665cbcf25748f3a0f357658b69c2b8110), with regression, Lean audit and manuscript. Historical tags are unchanged.
- [Correction reported for maintainer review on Tao PR #1197](https://github.com/teorth/optimizationproblems/pull/1197#issuecomment-8029382849).
- [Classical EG supplement](https://github.com/0thernes/erdos-142-capset-deg6-unconditional-closure/tree/c9ed573779b5630e21cd832da2e4cf81e103e668), exact all-dimensional bound, not an improved asymptotic method. Six existing challenge targets remain unchanged. The precise new enclosure is not separately registered.

## 4b binary bridge and upper-bound scope

[Updated binary-return supplement](https://github.com/0thernes/erdos142-sarkozy-4b-record/tree/308e891b7d7c6539805d0d82082cc7c1f99b5afd): 392 leaves, 153,272 ordered pairs, 49,061 interval-order edges; independent rational moment replay and a machine-checked weighted equal-length extraction. The normalized integer mass exceeds 2^128 by 1694265160200129663062904, a strict lower margin. The geometric generation and both composite-moment schedules must be connected to the full asymptotic criterion.

In 0TH-106, [the master theorem](https://github.com/0thernes/erdos-142-dp1-behrend-sarkozy-crt-ag3-and-sa-duals/blob/416486b01fa50e87ffe1b598c9950ddb176c395f/Wave8Crowns/SarkozyIntervalMomentCRT.lean) takes a universal block-family hypothesis hBlock. The seven- and nine-component rational budget checks do not themselves establish it. Thus the arithmetic candidate 0.75336 should not be called an unconditional instantiation of that theorem. The separately reported Naslund unstarred result is registered/formalized according to the current table, not an unformalized result.

The [local scalar and transfer verifier](../lab/triple_crown_verification/) reproduces Naslund's outward Table 13 closing, checks the denominator-free finite transfer induction, and refuses overstatements. It does not certify the analytic input of the 72-slot upper bound. Slot-count compression is a research hypothesis, not a proved exponent change.

## 4c rate refinement and statement fidelity

[Updated two-regime certificate](https://github.com/0thernes/erdos-142-battlespace-campaign-v65/tree/5f507a90f0dd1e8b68033cdec45a5b90d66f09eb) checks all 32,768 rational rows and the conservative integer forms. The new fixed-witness rate 580518528116805469013/10^21 provides an upper-bound expression below 2.5053318842698251792 under the existing two-regime transfer. The new exact finite checker and bottleneck Lean slice do not constitute a new full Lean sweep of every row or a new formal analytic bridge. The upper-bound expression is not an enclosure of the unknown true C4c.

Separate row-memory 2.505332611 remains the stronger end-to-end formal result for an unstarred review path; existing public metadata and proof packaging still require a qualifying registry or independent maintainer-approved replay. No new unstarred status is asserted.

## Submission gates

An exact finite certificate, a proven statement with explicit domains, and the asymptotic transfer are distinct requirements. The next priority is to discharge the missing transfer and instantiation hypotheses in 4a and 4b, and complete the external review of the 4c end-to-end result, while searching structural constructions rather than merely adjusting decimal precision. No contribution may represent an archived DOI, Git hash, asterisks, or successful CI as independent review. All earlier contributors retain attribution. No new DOI or Palomar issuance is claimed here.

AI assistance was used for mathematical audit, code, verification and drafting; the updated statements identify the limits of the checks.
