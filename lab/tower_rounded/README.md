# A narrower interval for the five-strip reflection-doubling operator

**17 December 2026 · computer-assisted · Erdős #142 remains open**

Alexander Stephen Donahue · Independent Researcher, Spokane, WA, USA · [ORCID](https://orcid.org/0009-0006-8168-9648)

[Paper](Rounded.pdf) · [TeX](Rounded.tex) · [Lean](Rounded.lean) · [Replay](replay.py) · [Transcript](verification.txt) · [Reference study](../tower_envelope_record/README.md)

Changing the integer test array and recalculating its two step corrections narrows the rate interval for **the same operator**. The parameters, mesh and 514 bands are fixed. For $V_1=1/3$ and $V_{d+1}=TV_d$, the interval bounds $\sup_{d\ge1} V_d(0,0)^{1/d}$.

| Test | Lower endpoint | Upper endpoint | Width in units of $10^{-11}$ |
| --- | ---: | ---: | ---: |
| Nine integer iterations | 0.58050965917 | 0.58050965990 | 73 |
| Rounded array | 0.58050965926 | 0.58050965981 | 55 |

The width falls by $18/73$, about 24.66%. Moving the lower endpoint up another unit fails on cells 21568 through 21631. Moving the upper endpoint down one unit fails on cells 26816 through 26879. These obstructions concern the fixed table with these corrections. Better enclosures or different tests may improve the interval.

## Scope

- **Verified.** Two calculations use integer and rational arithmetic to check the 4,227,201 nodal values and the 514 band enclosures. Floating-point output in the transcript only displays the exact fractions.
- **Proof-checked.** Lean checks the table, coverage, comparison under operator hypotheses and the two failed inward moves. The table check uses kernel reduction. The standalone proof adapts [the earlier comparison](https://github.com/0thernes/erdos-142-frontier-dossier/blob/e52dabbacd22782c5bf421cac292022013ad6ee9/lab/tower_envelope_record/Certificate.lean).
- **Written argument.** The paper explains interpolation, the operator hypotheses and passage to all depths. The construction draws on [Deldor14](https://github.com/Deldor14/open-math-agents/tree/901dc30a656092214809e79071587d9303dc5f4b/research/erdos142-geometry-dossiers/two-state-window) and [Danil Pokulevskii](https://github.com/555tery/quandle-orbit-series/tree/091d255a21a654eb91e83e3b72af43c7ea3cafca/behrend-constant-2505367). The estimate applies only to the fixed operator. The optimized discrete transfer remains a separate question.

## Reproduction

Run here with Python 3.10+ and the Lean 4.35.0 toolchain installed through elan. Keep the sibling `tower_envelope_record` folder. The default computation needs no network, GPU, external Python modules or previous generated witness.

```sh
python -I -B replay.py --check
python -I -B replay.py
```

The quick check verifies the inputs, slacks and obstructions only. The full run compiles Lean, regenerates the reference array, reconstructs the rounded array and replays both calculations in a temporary directory. To reuse an existing reference, pass `--reference ../tower_envelope_record/record_witness.bin`. Its full digest is checked before use.

The recovered input comes from a floating-point search. Replay starts from the exact saved integers, independent of GPU rounding. [delta.zlib](delta.zlib) is a zlib stream of one unsigned byte per node in row-major order. Subtract one from each byte and add the signed difference to the corresponding reference integer. Both arrays are little-endian unsigned 64-bit integers.

| Array | SHA-256 |
| --- | --- |
| Nine-step reference | `fab9ee77e4d573e609a192df8a5cd163abf9485d6402b02735f5df3334ef2d58` |
| Rounded test | `4a15feda8d085e2e1f78ac0b2d57bbe4471ef29417265f4a095e507c221f57b8` |
