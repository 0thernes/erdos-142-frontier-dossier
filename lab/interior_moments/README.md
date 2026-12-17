# A uniform moment criterion for doubling of progression-free sets

Alexander Stephen Donahue · [ORCID](https://orcid.org/0009-0006-8168-9648) · Independent Researcher, Spokane, Washington · 17 December 2026

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Main theorem](Interior.lean) · [Replay](replay.txt) · [Earlier half-size test](https://github.com/0thernes/erdos-142-frontier-dossier/releases/tag/half-moment-v1.0.0)

Let $r(n)$ be the greatest size of a subset of the integers in $[0,n)$ with no nonconstant arithmetic progression of a fixed length $k\ge3$. Among these sets of size exactly $h$, let $M_n(h)$ be the minimum sum of $2x+1$ over their points.

**Proof-checked.** Fix a positive integer $C$. Choose any sequence of positive sizes satisfying $r(n)/C\le h_n\le (1-1/C)r(n)$ eventually. Then

$$r(2n)\sim 2r(n)\quad\Longleftrightarrow\quad\frac{r(n)M_n(h_n)}{nh_n^2}\longrightarrow1.$$

The proportion can oscillate. Taking one third of the rank on even lengths and two thirds on odd lengths, rounding down, is an example. In particular, every convergent proportion strictly between zero and one qualifies. The namespace `Interior` expresses both limits with reciprocal integer tolerances.

Under doubling the convergence is uniform even for the wider range $r(n)/C\le h\le r(n)$. The proof chooses a block boundary after seeing $h$, making the finite error independent of that choice. The reverse direction still uses the upper separation from full rank. The full-rank equivalence remains outside the theorem.

| Module | What to check |
|---|---|
| [Base](Base.lean) | The score complement, the exact feasibility conditions and the shorter-interval inequality |
| [Forward](Forward.lean) | `finiteForward` proves $mnh^2\le m r(n)M_n(h)+5n r(n)^2$ if $1\le h\le r(n)$, $m\ge1$, $n\ge m^2$ and $m^2r(\lfloor n/m\rfloor)\le(m+1)r(n)$. The theorem `uniform` chooses the same threshold for all allowed sizes. |
| [Converse](Converse.lean) | `densityStep` handles both feasible and infeasible sizes on a shorter interval. `converse` applies a finite density grid. |
| [Interior](Interior.lean) | `minimum` proves the optimization agrees with the explicit sum. `criterion` joins both implications. |

The equivalence leaves the doubling limit and [Erdős #142](https://www.erdosproblems.com/142) open. This AI-assisted work is unrefereed and makes no priority claim.

## Replay

From this directory run `python -B verify.py` with Python 3.10+ and Lean 4.35.0 incl. Std. Set `LEAN_EXE` to an absolute path if necessary. Preserve LF line endings. The replay checks [hashes](SHA256SUMS), compiles six modules in a new temporary directory with warnings as errors, checks eight dependency reports, rejects an incorrect moment of 3 for sites 0 and 1, and compares an independent enumeration with [finite.tsv](finite.tsv).

The two pinned parent modules are [Triangle.lean](https://github.com/0thernes/erdos-142-frontier-dossier/blob/ca65afda7535c1c9440fca720c8a6d1cc4879b2c/lab/triangle_criterion/Triangle.lean) and [Half.lean](https://github.com/0thernes/erdos-142-frontier-dossier/blob/ca65afda7535c1c9440fca720c8a6d1cc4879b2c/lab/half_triangle/Half.lean). The standalone ZIP includes both. A repository checkout uses the sibling study directories.

Run `python -B finite.py` for enumeration alone. All feasible positive sizes are checked through length 16 for progression lengths 3–6. The 16,411 additional abstract count tests exercise arithmetic in a branch that did not occur in the small intervals. To rebuild the manuscript, run `tectonic paper.tex` in a scratch copy.
