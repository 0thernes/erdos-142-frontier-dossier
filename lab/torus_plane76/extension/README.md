# Formal normalization and finite incidence check

The files in this directory extend [the local obstruction](../README.md) and use the [canonical cap catalogue](../catalogue/Catalogue.lean). They prove that the supplied list of 16,302 ordered corner quadruples contains no quadruple whose four side pairs lie in the two supplied 78 by 78 matrices. This is a kernel proof about the supplied data. It does not yet prove the two inclusions connecting that data to all geometric configurations.

## Reproduce the proof

Use Python 3.10 or later, Git, g++ with C++20 and Elan with Lean 4.35.0. From the parent folder run the following, where `torus-source` is a checkout of [the upstream repository](https://github.com/0thernes/erdos142-torus-reducibility-v3).

```sh
python extension/replay_extension.py --repo torus-source
```

Both modes of the computational enumeration regenerate the exported table contents and must match [JoinData.lean](JoinData.lean). The script then rebuilds the four upstream modules directly from Git objects at `42040e9e849f98cf3a2a6366341924f91ea3cb2c` in an isolated directory. It checks the root reduction, cap catalogue, translation normalization, matrix certificate and coverage implications. Add `--cached` only for a faster development check using an existing upstream build. This option skips upstream source verification.

## What Lean checks

1. [Normalize.lean](Normalize.lean) verifies affine translation freedom in the high coordinates. The values at residues 00, 01 and 22 may be chosen independently. Every local peeling test and every size is preserved.
2. [NormalizedCatalogue.lean](NormalizedCatalogue.lean) applies the proved catalogue completeness theorem. A passing board has a passing representative whose fibres 0, 1 and 8 have canonical cap masks.
3. [JoinCheck.lean](JoinCheck.lean) checks the provided data by kernel reduction. The 78 canonical 9-cap masks are sorted. Rows store four 7-bit indices in order 0, 1, 3, 4 from the least significant field. Bit `78*i+j` of either side matrix denotes an allowed ordered pair. `rows_checked` has only the standard axiom `propext`. `no_join` also uses `Quot.sound`.
4. [Coverage.lean](Coverage.lean) proves `LocalExclusion`, `NoPlane76` and the two torus consequences **conditional on both coverage statements**. `CrossCoverage` says every normalized cross that peels projects to some listed row. `SideCoverage` says every line that peels with the required sizes contributes the corresponding allowed pair.

## What the external verifier supplies

[trace_join.py](trace_join.py) adds output statements to a temporary copy of [plane.cpp](../plane.cpp). Each mode produces 19,188 reducible crosses and 2,268 pairs per side direction. Discarding the centre and identifying equal ordered quadruples yields 16,302 rows. The two modes share the midpoint and projection logic. Testing both modes checks the optional group-action acceleration. The geometric inclusion proofs remain external. Neither the numerical table sizes nor the kernel proof of the table intersection alone proves completeness.
