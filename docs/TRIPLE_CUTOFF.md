# How to verify the four triple-cutoff studies

Let $b=r_3(n)$ be the largest size of a subset of $[0,n)$ containing no positive-step three-term arithmetic progression. For a consecutive triple $E$, test polynomials of degree at most $t$ multiplied after squaring by $2-\sum_{i\in E}x_i$. Write $T$ for the largest $t$ for which some such test requires row degree $t+2$ in a sum of squares on the progression-free sets. For sufficiently large $n$, let $D(n)=n/T-n/b$.

**Erdős #142 remains open.** A bound on $D$ compares the sum-of-squares cutoff with the unknown extremal size. An asymptotic formula for $r_k(n)$ is a separate objective. These author-supplied studies have no independent peer review claimed here.

| Claim | Paper and source | Lean evidence | What would be stronger |
| --- | --- | --- | --- |
| $\limsup D\le17/8$ and the exact separate-pair criterion | [PDF](../lab/triple_cutoff/TripleCutoff.pdf) · [TeX](../lab/triple_cutoff/TripleCutoff.tex) | [TripleCutoff](../lab/triple_cutoff/TripleCutoff.lean) · [Matching](../lab/triple_cutoff/Matching.lean) | A bound tending to zero |
| $\liminf D\le1$ | [PDF](../lab/triple_endpoint/Endpoint.pdf) · [TeX](../lab/triple_endpoint/Endpoint.tex) | [Endpoint](../lab/triple_endpoint/Endpoint.lean) | A uniform upper limit of one |
| $D\to0$ is equivalent to a two-gap condition on nearly maximum sets | [PDF](../lab/triple_nearby/Nearby.pdf) · [TeX](../lab/triple_nearby/Nearby.tex) | [NearbyLimit](../lab/triple_nearby/NearbyLimit.lean) | Existence of the required sets for every sufficiently large length |
| For any fixed $z>1$, all lengths in all but $O_z(\sqrt J)$ of the first $J$ geometric intervals satisfy $D(n)<z$, after a finite initial segment | [PDF](../lab/triple_bands/Bands.pdf) · [TeX](../lab/triple_bands/Bands.tex) | [Bands](../lab/triple_bands/Bands.lean) · [BandCount](../lab/triple_bands/BandCount.lean) | Control of every exceptional interval |

In the last row the base depends on $z$. The conclusion that exceptional lengths have logarithmic density zero follows in the paper by summing harmonic weights. That final summation is outside the Lean statement. Neither this argument nor the finite searches establish convergence to zero. See [Atlas issue 10](https://github.com/0thernes/erdos-142-atlas/issues/10) for the remaining question.

## Check a specific revision

Use a clean checkout. Record the complete Git revision and the verification output. From the Dossier root with Python 3.12 run

~~~sh
git rev-parse HEAD
git status --short
python3 -B scripts/checksum_inventory.py --check
python3 -B scripts/test_triple_studies.py -v
python3 -B scripts/replay_triple_studies.py
~~~

The [negative controls](../scripts/test_triple_studies.py) change disposable copies only. They test changed proof and PDF bytes, a missing dependency, a changed dependency report, an omitted prerequisite and an unlisted module. Some mutations refresh the local manifest to exercise checks beyond the basic hash comparison.

The [combined runner](../scripts/replay_triple_studies.py) matches inventories and recorded source digests, then repeats both exact Python searches. Check [the cutoff table](../lab/triple_cutoff/checks.txt) and [the gap table](../lab/triple_nearby/checks.txt) for lengths 3 through 38. A second direct subset enumeration covers lengths through 16. The searches are computational evidence restricted to those ranges.

## Compile the Lean statements

Use Lean 4.35.0 and the pinned Mathlib revision below. The following shell commands assume that the Dossier and a clean Mathlib clone are siblings. Start at the Dossier root.

~~~sh
repo=$(pwd)
targets=$(python3 -B scripts/replay_triple_studies.py --imports)
test -n "$targets" || exit 1
cd ../mathlib4
git checkout --detach 56a005855ea17e0b0958f73ec801ae140b0a1679
lake exe cache get $targets
python3 -B "$repo/scripts/replay_triple_studies.py" --lean
~~~

The [dedicated workflow](../.github/workflows/triple-studies.yml) uses a fresh checkout and keeps the finite and Lean results separate. Check the run for the exact commit under review. A successful Dossier core build alone does not certify these Mathlib studies.

The Lean run compiles 13 shared modules and 19 study modules in a new temporary directory with warnings treated as errors. It compares 33 named dependency reports with the recorded lists. Those reports allow propext, Classical.choice and Quot.sound. A missing report, a changed reported dependency or a failed compilation stops the run. Mathlib itself uses its prebuilt cache. To audit the mathematical statement, compare the definitions and quantifiers in each linked theorem to its paper.

## Check the papers and attribution

Each linked source can be compiled from its study directory with Tectonic, for example by running `tectonic Bands.tex`. Inspect the output for missing references, clipped formulas and unexpected changes in the hypotheses. The hashes bind the distributed files to the selected revision. A fresh PDF may have different metadata. A hash match alone establishes neither authorship nor equivalence of mathematical statements. Record the Git commit, any signature verification, the tool versions and the checks actually run when citing a result.
