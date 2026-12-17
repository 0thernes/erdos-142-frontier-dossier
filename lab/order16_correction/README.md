# A repeated group in the order-16 progression census

[Article](Order16Correction.pdf) · [LaTeX](Order16Correction.tex) · [Lean proof](Order16Correction.lean) · [Independent checker](check.py)

The [original file](https://github.com/0thernes/erdos-142-frontier-dossier/blob/52244716179a5556fe078cdf5d6a18376c88c652/lean/Neon4Erdos142/Extraspecial3APEscape.lean#L967-L992) uses two different multiplications for the **same** group. Its symbol `G16_SG16_3` names a second copy of the Pauli group. Its theorem giving 10 holds for that encoded law. Counting these two labels as distinct isomorphism classes leaves a gap in the claimed census.

Here a progression is a sequence of distinct points with a common right multiplier. The corrected identification agrees with the separate [Atlas tables](https://github.com/0thernes/erdos-142-atlas/blob/1ad15c8c1a61ce244ce6d821c134d91691e7317a/lean/NonAbelianOrder16Defs.lean#L1301-L1339) and [extremal results](https://github.com/0thernes/erdos-142-atlas/blob/1ad15c8c1a61ce244ce6d821c134d91691e7317a/lean/NonAbelianOrder16Atlas.lean#L100-L119). Both groups have seven involutions and eight elements of order four. Their centres distinguish them.

| Encoded law | Catalogue | Centre | Three-term maximum | Four-term maximum |
|---|---|---|---:|---:|
| `m_SG16_3`, `m_D8cpZ4` | [16,13](https://www.people.maths.bris.ac.uk/~matyd/GroupNames/1/C4oD4.html) | Cyclic of order four | 8 | **10** |
| `third`, Atlas `G_C4xC2semiC2Mul` | [16,3](https://www.people.maths.bris.ac.uk/~matyd/GroupNames/1/C2%5E2sC4.html) | Klein four | 8 | **12** |

## Replay

Run in this directory using Lean 4.35.0 and Python 3.10 or newer. Neither step requires Mathlib. The Python program uses only the standard library.

~~~sh
lean +leanprover/lean4:v4.35.0 -j1 -s65536 Order16Correction.lean
python -B check.py
~~~

To check the bindings in both repositories, give their root directories as arguments.

~~~sh
python -B check.py --dossier /path/to/erdos-142-frontier-dossier --atlas /path/to/erdos-142-atlas
~~~

The Python checker detects an enclosing Dossier checkout when present. The field `source_blocks_checked` records exactly which source comparisons ran. With both checkout paths it checks the literal definitions, multiplication bindings and the Atlas theorem statements. The catalogue identifiers come from GroupNames. The Lean proof uses the encoded operations directly. It does not import either project's compiled modules.

## Verification boundary

- `duplicate`, `atlasPauli` and `atlasThird` check three explicit bijections and every multiplication identity. `separated` rules out any isomorphism between the repeated row and the intended row.
- `labelled_max` and `third_max` certify the two four-term maxima by explicit witnesses, a partition into pairs for the Pauli group and four disjoint progressions for the other group. Each of the six axiom reports lists only `propext` and `Quot.sound`.
- The independent Python check constructs the operations, verifies the group laws and tests all 65,536 subsets per law and length. The three-term values above are checked here by enumeration and already have separate proofs in the Atlas. The extra optimizer counts in the program output are computational.
- This note resolves the discrepancy for these two rows. It makes no priority claim and gives no asymptotic for the unrestricted interval problem.
