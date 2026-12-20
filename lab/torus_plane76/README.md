# A local obstruction for NoPlane76

**20 December supplement.** The [cap catalogue](catalogue/README.md) and [normalization and incidence proof](extension/README.md) reduce the geometric coverage question. A [second route](cross/README.md) proves in Lean that every one of 6,732 supplied crosses contains a nonempty core. Its remaining hypothesis, `SixCoverage`, requires the list to cover every normalized board of the prescribed sizes passing the six line tests. The computational exclusion stands separately from this conditional Lean result.

Alexander Stephen Donahue · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)

## Result and proof status

For a midpoint-reducible subset of `C3 × C9 × C9` with 9 points in each of the four specified corner fibres, any counterexample to the bound 75 must have size vector `9 9 8 / 9 9 8 / 8 8 8`. Lean proves this and reduces the bound to five local peeling tests on a 243-bit board. The tests restrict the board to the cross `01348` and the sides `012`, `036`, `345`, `147`.

Both C++ modes compute zero simultaneous passes. This gives a finite computational proof of the local obstruction. The remaining Lean goal is `TorusReducible.Plane.LocalExclusion`. No custom axiom supplies that proposition. The Lean theorems deriving `NoPlane76`, the 222 bound and the lifted ratio 74/243 explicitly require it. These results concern the separate three-dimensional torus program. They do not prove the full Erdős problem.

- [Paper](Plane76.pdf) and [LaTeX source](Plane76.tex) explain the normalization and exhaustive coverage.
- [Lean reduction](Plane76.lean) and [axiom transcript](Plane76.log) contain the formal part.
- [Finite verifier](plane.cpp), [accelerated run](fast.log), [direct run](direct.log) and [replay script](replay.py) cover the computational part.

## Reproduction

Use Python 3.10 or later, a C++20 compiler named `g++`, Git and Lean 4.35.0 via Elan. Tectonic is needed only for the optional PDF build. From the directory containing this README, run the following commands. An existing clone containing the pinned Git objects also works.

```sh
git clone https://github.com/0thernes/erdos142-torus-reducibility-v3.git torus-source
elan toolchain install leanprover/lean4:v4.35.0
python replay.py --repo torus-source
python replay.py --cpp-only --paper
```

The script extracts four files from [the pinned repository revision](https://github.com/0thernes/erdos142-torus-reducibility-v3/tree/42040e9e849f98cf3a2a6366341924f91ea3cb2c/TorusReducible) using `git show`. It builds `GridCore`, `F3Geometry`, `C9Cube3D`, then `NoLine27` in an isolated temporary directory and points `LEAN_PATH` there. It never switches branches or writes to the upstream checkout. The exact Git commit is `42040e9e849f98cf3a2a6366341924f91ea3cb2c`. The only axioms in the six printed dependency reports are `propext`, `Classical.choice` and `Quot.sound`.

For a minimal computational replay without Python or Git, use the following commands.

```sh
g++ -std=c++20 -O3 -Wall -Wextra -Werror plane.cpp -o plane
./plane
./plane --direct
```

The default mode uses 24 ordered-pair representatives. The direct mode tests all 6,084 ordered pairs against all 63,180 eight-caps, or 384,387,120 triples. These modes share the peeling and joining code. The direct mode checks the optional symmetry optimization. The common totals are 32,616 normalized lines, 420,138 diagonal joins and 19,188 reducible crosses. The histogram uses bits 1, 2, 4 and 8 in the side order above. Its final entry is zero. Either executable invocation returns a nonzero status on failure.

The underlying repository includes a separate seven-orbit computation. This package checks the local statement by a different enumeration. Publication and review status are outside the scope of the checks.
