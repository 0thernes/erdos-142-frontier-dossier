# SP-34 · One extremum for three proofs

**Alexander Stephen Donahue** · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · [0thernes](https://github.com/0thernes) · 12 December 2026

[Paper](Bridge.pdf) · [LaTeX](Bridge.tex) · [Lean](Bridge.lean) · [Replay](replay.py) · [Dependency report](verification.txt) · [Dossier issue 3](https://github.com/0thernes/erdos-142-frontier-dossier/issues/3)

**Gap · proof-checked.** Three SP-34 proofs model a progression-free subset of $[0,n)$ by a Boolean function or a supported predicate. For every $k\ge2$ and $n\ge0$ their maximum cardinalities coincide. The bridge also proves all nine inequalities in the [original comparison table](https://github.com/0thernes/erdos-142-frontier-dossier/blob/bd5be9a78d9683637fbd88e9965b14b27896c964/lab/SP34.md) as statements about one function. These are existing bounds. The fixed-$k$ asymptotic question in [Erdős #142](https://www.erdosproblems.com/142) remains open.

| Declaration in `SP34` | What the proof establishes |
|---|---|
| `counts`, `predicateCounts` | Pointwise agreement on the interval suffices to identify the counts. |
| `feasible` | Intersect the Boolean selection with $[0,n)$ to enforce support. Conversely, take a predicate’s truth value at each point. These translations preserve feasible cardinalities when $k\ge2$. |
| `boolean_eq`, `predicate_eq`, `agree` | Both predicate maxima agree for all $k$. The Boolean maximum agrees with them for $k\ge2$. The requested statement for $k\ge3$ follows. |
| `singleton` | At $k=n=1$, the Boolean convention yields zero and the interval predicate yields one. |
| `comparisons` | All nine inequalities hold simultaneously in terms of `IntervalGrowth.r`. |

## Reproduction

With Python 3.10 or later, Lean 4.35.0 and `leanchecker` on the search path, run the following from this directory.

```sh
python -B replay.py
```

The script copies the unmodified sources into a fresh temporary directory, checks all four SHA-256 digests, builds with warnings as errors and inspects the printed dependencies. It then runs `leanchecker` on all four modules. If using elan, install `leanprover/lean4:v4.35.0` and put its actual `bin` directory on the search path. The three inputs come from the [pinned Dossier revision](https://github.com/0thernes/erdos-142-frontier-dossier/tree/bd5be9a78d9683637fbd88e9965b14b27896c964/lab) and may also be placed beside the script.

| Path relative to `lab` | Imported namespace |
|---|---|
| `uniform_doubling/Doubling.lean` | `UniformDoubling` |
| `five_thirds/Envelope.lean` | `RationalGrowth` |
| `interval_growth/IntervalGrowth.lean` | `IntervalGrowth` |

The eight new theorems use only `propext`, `Classical.choice` and `Quot.sound`. The intrinsic identifier of `Bridge.lean` is `swh:1:cnt:d377ed6afcd61ffff37593153ab77b4ee373cf45`. AI agents developed the proof, code and paper under the author's project direction. External peer review remains open.

To build the standalone ZIP and LaTeX source archive, run `python -B lab/sp34_bridge/bundle.py` from the repository root. It writes both files in the current working directory and prints their SHA-256 digests.
