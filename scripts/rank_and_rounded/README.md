# Rechecking the two rank inequalities and the rounded tower

These are two separate results about Erdős problem 142. The [rank paper](../../lab/rank_concentration/Ranks.pdf) studies the distribution of sizes. The [tower paper](../../lab/tower_rounded/Rounded.pdf) encloses the rate of a fixed operator. The asymptotic formula for the maximum size remains open.

## Reproduce the checks

Run from the repository root with Python 3.10 or newer. The first command needs only the standard library. The other two also require Lean 4.35.0 through elan. The rank check requires a built [Mathlib checkout at 56a00585](https://github.com/leanprover-community/mathlib4/commit/56a005855ea17e0b0958f73ec801ae140b0a1679) and its dependencies.

```sh
python -I -B scripts/rank_and_rounded/audit.py
python -I -B scripts/rank_and_rounded/audit.py --mathlib /path/to/mathlib4
python -I -B scripts/rank_and_rounded/audit.py --tower
```

| Check | Evidence for a pass | Limit |
| --- | --- | --- |
| Default | The stress output matches the rank transcript. The six printed change counts match the decompressed witness differences. All 514 rows partition 32,768 horizontal cells and pass the positivity, seed and slack inequalities. The two negative minima are reproduced at the printed cells. | The quick pass reads the row certificate. It does not rederive its integrals. |
| `--mathlib` | The original two Lean declarations and their dependency reports pass. The independent [statement checks](RankContracts.lean.in) spell out the order statistics with ties, both neighborhoods, the logarithmic inequality and the even-prefix cross product. Lean type-checks these against the original theorems in a temporary source file. | This checks the finite statements. The sharpness examples, limiting law and application in Theorem 3 remain written arguments. The compiler and the installed Mathlib artifacts are trusted. |
| `--tower` | The replay reconstructs 4,227,201 integers from scratch, checks both implementations against the Lean table, and compares the entire recorded transcript including 17 dependency reports. | The interpolation and identification of the operator with the hypotheses are written arguments. The obstructions apply to this fixed certificate. Discrete realization remains open. |

## What would falsify the checks?

The quick check accepts both forms of Lean dependency output. It requires four reports in order, one each for `RankConcentration.jump`, `RankConcentration.prefixBound`, `RankConcentrationContracts.twoRank` and `RankConcentrationContracts.evenPrefix`. Ten synthetic changes test the parser, including a renamed theorem and an extra axiom-free report. Only the `--mathlib` run compiles the combined rank source and checks its live output.

The tower check fixes all 17 declaration names independently of the source and transcript. The table theorem `RoundedTower.BandComparison.checked` must remain axiom-free. The other reports may use only `propext`, `Classical.choice` and `Quot.sound`. Eight changes test the frequencies, boxed bound, minimum slack, obstruction endpoint, interval width, declaration names and dependency restrictions. The [reference checker](../../lab/tower_envelope_record/independent_dual.py) supplies the earlier endpoints. All test mutations stay in memory.

For the seed at depth three, the last strict inequality is checked as
$60\cdot58050965981^3>11\cdot10^{33}$. The calculation uses integers throughout. For the table below, increasing the lower endpoint or reducing the upper one by one unit means a change of $10^{-11}$.

| Trial | Minimum scaled slack | Horizontal cells, inclusive |
| --- | ---: | ---: |
| Published lower | 745,150,714,902 | 0–63 |
| Published upper | 1,080,770,501,223 | 0–63 |
| Lower increased | −3,750,879,487,329 | 21568–21631 |
| Upper decreased | −803,850,534,020 | 26816–26879 |

## Papers and provenance

The [workflow](../../.github/workflows/rank-and-rounded.yml) compiles both TeX sources twice with XeLaTeX, checks for missing references and characters, and looks for key claims in each published and rebuilt PDF. These checks do not establish byte identity or peer review. The exact [rank](../../lab/rank_concentration/verification.txt) and [tower](../../lab/tower_rounded/verification.txt) transcripts are stored alongside the sources. Review the [rank hypotheses](../../lab/rank_concentration/README.md) and [operator assumptions and credits](../../lab/tower_rounded/README.md) before using either result.

These verification tools were developed with Codex assistance.
