# One cubing sequence and a signed square mean

Alexander Stephen Donahue · 17 December 2026 · Independent Researcher · [ORCID](https://orcid.org/0009-0006-8168-9648)

**The two limits for the true extremal function remain open.** This study reduces the cube test, gives a uniform weighted estimate for the signed means, and analyzes the parameters and obstructions.

## A bound for the actual triple-free maximum

[Three-page supplement](Packing.pdf) · [TeX](Packing.tex) · [Search](Rank17.lean) · [Interval proof](Packing.lean) · [Sharper bound](SquareBound.lean)

For every $n\ge137$, Lean proves $r_3(n^2)\le\min((n-1)r_3(n),n r_3(n-1))$. This uses no asymptotic assumption. An 18-point triple-free selection with successive gaps at least $n$ has span at least $17n+17$. For $n\ge18$ an explicit example attains this span. The kernel checks the obstruction by finite reduction and proves that every putative counterexample is covered. An independent enumeration also runs with all pruning disabled. These are finite-length bounds. They give a strictly positive lower bound for the square increment of the loss that decays to zero.

## Read the results

[Paper](Transfer.pdf) · [TeX](Transfer.tex) · [Proof reports](axioms.txt) · [Underlying study](https://github.com/0thernes/erdos-142-frontier-dossier/tree/bb69ecbfa31a18ee52736a8966da8336c090afa6/lab/cube_orbits)

Let $G(n)=\log(n/r_k(n))$, $f=G+d\log\log n-B$, $k\ge 3$, $d\ge 0$ and $B$ real. Assume $f(n)\ge c(\log n)^a$ eventually for some positive $a,c$. [Kelley and Meka](https://arxiv.org/abs/2302.05537) supply this input externally for triples. Set $X_i=2^{3^i}$, $E(n)=f(n^4)-f(n^2)^2/f(n)$, $M(N)=\sum_{n<N}E(n)/N$ with indices starting at zero under the Lean convention.

| Result | Evidence |
|---|---|
| If $M\to 0$ and $f(X_{i+1})/f(X_i)\to b$, the ratio $f(n^3)/f(n)$ tends to the same $b$ through all integers. The two tests together are necessary and sufficient for the stated family of relative asymptotics. | [OneChain.lean](OneChain.lean) |
| The exact square representative satisfies $v(mn)\le v(m)+v(n)$. This excludes the old staircase example at $8\cdot2=16$. | [Mixed.lean](Mixed.lean), [Transfer.lean](Transfer.lean), [Phases.lean](Phases.lean) |
| Under growth alone, $M-E$ is bounded and the discrepancy of the weighted sum from the change in square ratio is $O((\log n)^{-a})$ uniformly in the number of squarings. | [Prefix.lean](Prefix.lean), [Balance.lean](Balance.lean) |
| Finite identity for shifts of the loss and algebraic parts of the controls | [Calibration.lean](Calibration.lean) |
| If the square ratio fails to converge, the signed mean visits every real level arbitrarily closely. One-sided boundedness suffices for the transfer from a cubing sequence. Affine drift of the raw mean identifies the only possible correction parameters. Two integer models separate the tests even with padded products. | Analytical proofs in sections 4 and 5, only the specified intermediate steps checked in Lean |

## Replay

The [GitHub workflow](../../.github/workflows/orbit-studies.yml) runs the finite tests separately from compilation. Its two fresh builds share one source, Interval.lean. Together they cover 31 distinct modules and 71 distinct declaration reports. Edits to the two study directories or the imported Lean sources trigger a run on main. Run `python -B scripts/check_orbit_transfer.py` from the repository root for the finite tests alone. The verifier rejects duplicate source pins, missing files and changes to pinned bytes. It stages the verified bytes in a fresh directory, so a concurrent edit cannot substitute a different source during compilation. A later invocation checks the edited tree again.

A separate job rebuilds Transfer, Packing and Square with Tectonic 0.17.0. To repeat the comparison, install Tectonic and Poppler (or PyMuPDF if pdftotext is unavailable). From the repository root run

~~~sh
python -B scripts/check_orbit_transfer.py --papers
~~~

Use --only-cached with --papers for an offline run after populating the Tectonic cache. The checker compares extracted text one page at a time with the published PDFs, rejects unresolved references, and tests a swapped document and a changed final page. The comparison does not cover pixel identity, every typographic detail or the mathematical validity of the paper-only Fourier estimate.

Use Python 3.12 and Lean 4.35.0, with a clean built Mathlib at revision 56a005855ea17e0b0958f73ec801ae140b0a1679. In this directory run

~~~sh
python -B control.py
python -B gaps.py
python -B replay.py --mathlib /path/to/mathlib4
~~~

Pass --lean with the absolute path to the Lean executable when necessary. The default lab tree supplies the 20 shared modules. Use --lab to supply an alternative lab tree. The script checks all 30 source hashes, compiles in a temporary directory with warnings as errors and compares 69 dependency reports. Use --packing-only to compile the four modules for the supplement alone. The --check-only option validates source and toolchain pins without compiling. Rebuild the paper by running tectonic Transfer.tex in the paper directory with Drift.tex and Models.tex alongside it. Run tectonic Packing.tex for the supplement.

### Checking the dependency reports

Each of the 30 pinned modules has one namespace. For each `#print axioms` command the replay compares the fully qualified name and the ordered dependency list against [the recorded output](axioms.txt). Of the 69 declarations, 66 use `propext`, `Classical.choice` and `Quot.sound`. The remaining three lie in `Rank17`. Only `propext` occurs for `empty`. Both `span` and `sharp` use `propext` and `Quot.sound`.

Run `python -B scripts/check_orbit_transfer.py` from the repository root for the fast checks. They reject a substituted namespace, repeated or missing axioms, `sorryAx`, reordered reports, and missing or extra rows. These checks compare saved evidence. Use the compilation command above to produce fresh reports from Lean.

The control script checks rational bounds, finite phase comparisons and interval maxima through seven by enumeration. It does not test any limit. The manuscript and proof search were AI-assisted. No priority or peer review claim is made.


## Follow-up

[Sliding progression counts](../square_increment/README.md) bound the sum of shortfalls for every positive step. The proposed analytic extension remains open for review. [Issue 5](https://github.com/0thernes/erdos-142-frontier-dossier/issues/5) tracks the signed means for the actual interval maximum.
