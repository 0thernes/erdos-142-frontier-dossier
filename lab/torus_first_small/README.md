# The first deletion from a smaller fibre

**Study 1.0.0 · 20 December 2026 · computer-assisted.** Compare the [affine pair enumeration](../torus55/README.md), which proves the same exclusion with different representatives. Here both continuations share the one-layer enumeration. The two terminal counts use different search trees and must not be added. See [the seven-grid premise](../torus7/README.md).

The [manuscript](FirstSmall.tex) and its [compiled PDF](FirstSmall.pdf) give a computer-assisted exclusion of (19,18,18) in the three fibres of F₇² × F₃. By heredity this also excludes (19,19,18). It removes the two surviving profiles of size 163 on the 21-grid. The conclusions are upper bounds M(21,2) ≤ 162 and v₂ ≤ 18/49. Attainment and Erdős 142 remain open in this work.

## Reproduce the searches

Use a little-endian system with Python 3.11+ and GCC with C++20 and OpenMP. From this source directory run

~~~sh
python -B replay.py ../fresh-torus -j 3
~~~

Supply a new output directory for each run. No input data, network, or prebuilt search binaries are needed. Allow space for the 191,033,472-byte class stream, sort buffers, executables and logs. Each executable must succeed. A row mismatch, changed class stream or different depth count fails the replay. The raw log hashes in expected.json describe the reference run only, since elapsed time and parallel row order can differ.

1. Classes.hpp with GENERATE enumerates normalized one-fibre sets. There are zero of size 20. There are 89 affine representatives of size 19 and 23,879,184 translation classes of size 18.
2. Multiplicity.cpp checks the row cap and every small representative, with 43,842,960 ordered starts across the classes.
3. Search.cpp uses projection and tests the original triples for the remaining completions. All 3,930,071 terminal tests fail.
4. Direct.cpp follows the deletion order by a different search. There are 16,785 nodes at depth 18 and none at 19.
5. check.py compares the two prefixes and seed counts for each of the 89 cases. There are 43,378,420 seeds. Both routes depend on the same single-fibre enumeration. Agreement is evidence against errors in the two continuations. It does not independently certify that enumeration.

## Lean and attribution

Use Lean 4.35.0 and Mathlib at 56a005855ea17e0b0958f73ec801ae140b0a1679. In an environment with the Mathlib build on LEAN_PATH add the output directory to that path. Compile Projection, Quotient, Rigidity and FirstSmall in order with lean -j2 -DwarningAsError=true -o NAME.olean NAME.lean.

[First-deletion declarations](AXIOMS.txt) · [Reference counts and stream hashes](expected.json) · [Source hashes](SHA256SUMS)

Rebuild the paper with `tectonic FirstSmall.tex`. A surviving original triple would refute this exclusion. Different class-stream hashes require a fresh enumeration audit before comparing search totals.

FirstSmall.first proves the constraint at the first deletion from either smaller fibre after relabeling. FirstSmall.bound assumes the fibre cap and line exclusion. The C++ search and the averaging over translates are outside Lean. See the [previous obstruction and inherited Lean sources](https://github.com/0thernes/erdos-142-frontier-dossier/tree/4f3fc672eab94e57084ed8b7331e3945a350e045/lab/torus7) and the accompanying Apache-2.0 license. The torus formulation follows [Elsholtz and Roth, §7](https://arxiv.org/abs/2611.40206). This is an unrefereed research artifact.
