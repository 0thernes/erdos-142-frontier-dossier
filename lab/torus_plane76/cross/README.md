# A core in each of 6,732 crosses

[Paper](Cores.pdf) · [LaTeX](Cores.tex) · [Lean proof](Cross.lean) · [Remaining inclusion](SixLines.lean) · [Replay transcript](../extension/replay.log)

The two diagonal lists admit 420,138 matches at the centre. Filtering by the existence of an independent completion on each side leaves 6,732 five-fibre configurations. A core is a nonempty subset in which every point is a midpoint of two distinct members. Lean checks an explicit core in **every supplied configuration**. Each such configuration is therefore irreducible.

This changes the order of tests in the [earlier enumeration](../README.md). The earlier filter kept 19,188 crosses that peel and then asked about the four sides. The counts refer to different intermediate sets.

## Reproduction

Run the [extension replay](../extension/README.md) to build the Lean files. To regenerate the columns from this directory, use C++20 and Python 3.10 or later.

```sh
set -eu
g++ -std=c++20 -O3 -Wall -Wextra -Werror sieve.cpp -o sieve
./sieve > fast.txt
./sieve --direct > direct.txt
python3 -B export.py fast.txt
python3 -B export.py direct.txt
```

The comparison uses the sorted ten-mask rows. The first five masks record the original fibres 0, 1, 3, 4 and 8. The last five record their surviving cores. The first endpoint of each diagonal and the shared centre use canonical translations. The other endpoint is shifted by minus the sum of the translations applied to those two fibres. [Blocks.lean](Blocks.lean) stores bits in the transposed order, one integer per group element and one bit per configuration.

**Formal boundary.** The theorem `blocked` verifies the core conditions in the original group, independently of how the columns were generated. The implication `noPlane76_of_six` still assumes `SixCoverage`. That inclusion requires every normalized board of the given sizes with six individually reducible lines to contain a listed cross. The two computational modes check this externally and share the same joining code. The geometric coverage proof remains open in Lean.
