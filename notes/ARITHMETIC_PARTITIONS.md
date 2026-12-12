# How often can an extremal set concentrate in short arithmetic progressions?

[Local proof package](../lab/partition_law/README.md) · [Paper](../lab/partition_law/paper.pdf) · [21-topic audit](../lab/partition_law/coverage.md). The audit links to the original Atlas revision. Software Heritage archived the [original Atlas package](https://archive.softwareheritage.org/swh:1:dir:1c486aa6a1d2bd0d26318e749d5c56e6a3123d8a/).

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)

**12 December 2026 · proof-checked · gap.** Fix k ≥ 3. In each of H consecutive scales starting at exponent J+L, take any length n from 3^t through 3^(t+1), any extremal set S and any partition into at most 3^L arithmetic progressions. Let p and u be the probability distributions on the cells induced by the uniform measures on S and on the interval.

The sum of the order-two Rényi divergences log Σ pᵢ²/uᵢ is at most **(2L + 48) log(2 · 3^H / rₖ(3^H))**. The proof allows weighted overlapping families with at most unit coverage on S. A ternary digit construction makes the quadratic error contract by a factor 3/4.

The result controls the frequency of concentration. It permits sparse exceptional lengths. It gives neither the full asymptotic equivalent for Erdős #142 nor an all-length resolution of attacks 25–28.

## Evidence

* [Four-page paper](https://github.com/0thernes/erdos-142-atlas/blob/9395e172dc2280b81da4332e000e996445c720a5/lab/partition_law/paper.pdf) and [source](https://github.com/0thernes/erdos-142-atlas/blob/9395e172dc2280b81da4332e000e996445c720a5/lab/partition_law/paper.tex)
* [Formal statement](https://github.com/0thernes/erdos-142-atlas/blob/9395e172dc2280b81da4332e000e996445c720a5/lab/partition_law/Partition.lean) and [kernel reports](https://github.com/0thernes/erdos-142-atlas/blob/9395e172dc2280b81da4332e000e996445c720a5/lab/partition_law/axioms.txt)
* [Reproduction instructions](https://github.com/0thernes/erdos-142-atlas/blob/9395e172dc2280b81da4332e000e996445c720a5/lab/partition_law/README.md) and [exact small cases](https://github.com/0thernes/erdos-142-atlas/blob/9395e172dc2280b81da4332e000e996445c720a5/lab/partition_law/checks.txt)

The pinned Atlas revision is `9395e172dc2280b81da4332e000e996445c720a5`. Its package has the intrinsic directory identifier `swh:1:dir:1c486aa6a1d2bd0d26318e749d5c56e6a3123d8a`. This identifies the tree independently of archive availability. The supplementary Mathlib development sits outside the Dossier's core Lean counts. The asymptotic interpretation invokes a published lower bound. The finite theorem has no such dependency.
