# No reducible line of sizes 19, 18, 18

[Paper](Triple55.pdf) · [TeX](Triple55.tex) · [Counters](classes.txt) · [Verification summary](verification.txt) · [Question and discussion](https://github.com/0thernes/erdos-142-frontier-dossier/issues/4)

**17 December 2026 · Study v1.0.0 · Computer-assisted exclusion.** Alexander Stephen Donahue, Independent Researcher, Spokane, Washington. [ORCID](https://orcid.org/0009-0006-8168-9648).

No reducible subset of $\mathbb F_7^2\times\mathbb F_3$ has layer sizes 19, 18, 18. The computation covers every union size, including the [previous cutoff of 45](../torus_overlap/README.md). Together with the [seven-grid maximum](../torus7/README.md), this gives

$$
M(21,2)\le162,\qquad v_2\le162/441=18/49.
$$

If a 19-point layer occurs, at most 161 points are possible. At 162 every layer must have 18 points, and at least one line of three layers has union at most 38. The existence of such a grid, the exact area and the asymptotic problem [Erdős #142](https://www.erdosproblems.com/142) remain open in this study.

## Evidence and limits

| Check | Result |
|---|---:|
| Normalized 18-point masks | 913,395 |
| Affine classes of 18-point masks | 11,863 |
| Distinct 18-point masks | 1,170,080,016 |
| Pairs with 89 fixed 19-point representatives | 104,137,121,424 |
| Deepest projected level visited | 8 |
| Full tests with union at most 45 | 2,905,612,628 |
| Full tests with larger union | 1,073,827 |
| Total terminal tests with multiplicity | 2,906,686,455 |
| Successful tests | 0 |

**Why both smaller layers are covered.** In a successful order name the first 18-point layer touched B. Apply a common affine map to normalize A. Expand every affine image of B. For C, start with every base site outside the intersection of A and B. The projection retains every original site of C, even a previously deleted one, by allowing sites outside the current midpoint set. See the lemma in the [paper](Triple55.pdf). Test every 18-subset at a terminal pool by peeling the original three layers. Repeated tests are possible. No union cutoff enters the rejection rule.

**Lean 4.35.0.** [Projection55](Projection55.lean) proves the trace invariant and heredity. [Grid55](Grid55.lean) proves rigidity given the size cap and line exclusions. [Union38](Union38.lean) proves the incidence test on 49 cap masks of total weight 162. These declarations use only standard axioms. The explicit enumeration is C++20, and the area argument is by translation averaging on paper. The finite exclusion has no end-to-end Lean certificate.

## Replay

Run in this directory with [the sibling source](../torus7/Projection.cpp) present. Use a fresh working copy. The search appends to its log. A nonzero exit, a witness file or an incomplete log requires investigation. Compiler support for OpenMP is needed for the parallel search. The thread count below can be changed.

```sh
set -eu
python3 -B verify.py
lean Projection55.lean
lean Grid55.lean
lean Union38.lean
g++ -std=c++20 -O3 generate.cpp -o generate
g++ -std=c++20 -O3 verify18.cpp -o verify18
./generate
./verify18 representatives.txt normal18.bin
g++ -std=c++20 -O3 -fopenmp project55.cpp -o search
test ! -e fresh.log
test ! -e witness.txt
./search 0 11863 8 fresh.log
python3 -B verify.py fresh.log
```

Use Python 3.10 or later. The first invocation audits the supplied log only. The final invocation compares a recomputation row by row. To split the run, give the search disjoint half-open ranges of indices and a different log for each. Pass all fresh logs to the final invocation. A witness causes exit 42 before that class is written. To compile the paper run `tectonic -X compile Triple55.tex`.

[generate.cpp](generate.cpp) regenerates the normalized census. [verify18.cpp](verify18.cpp) checks the [representatives](representatives.txt) using a separate coordinate calculation. Each line gives a decimal mask and its stabilizer order. A representative is indexed by its zero-based position. The orbit check is independent of the order in which representatives were first chosen. Bit $x+7y$ denotes $(x,y)$.

[project55.cpp](project55.cpp) writes one completed row per class. The first five fields are the index, representative, fixed pair count, terminal test count and number of those tests with union at most 45. Fields 6 through 19 give the numbers of paths visited at depths 2 through 15. The reference is sorted by index with LF endings. The [log audit](verify.py) checks indices, masks and orbit masses. For assurance about the mathematical result, inspect the sources and replay the enumeration.
