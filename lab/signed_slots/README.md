# Signed projections for small maximal progression-free sets

**Study version 1.0.1 · 17 December 2026 · proof-checked · unrefereed**

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)

[Paper](Signed.pdf) · [TeX](Signed.tex) · [Lean](Signed.lean) · [Theorem dependencies](axioms.txt) · [Checksums](SHA256SUMS)

An inclusion-maximal set contains no arithmetic progression of length $k$ with positive step, and adding any missing point creates one. Let $m$ be its size in an interval of $N$ integers. The following bounds hold for **every** such set, including the smallest. [Erdős #142](https://www.erdosproblems.com/142) asks for the asymptotic maximum. That problem remains open.

* For $k\ge 10$, $(N+2m)^{14}\le 3^{14}m^{24}$.
* For $k\ge 16$, $N^{14}\le m^{24}$.

For $r=2^n$, start with $(E,F)=(14,24)$ and take $n$ steps of $(E,F)\mapsto(2F,4F-E)$. The theorem `signedTower` gives $(N+(3r-1)m)^E\le (3r)^E m^F$ for $k\ge10r$. The theorem `singleTower` gives $N^E\le m^F$ for $k\ge20r-4$. Both are in `SlotBound.Lift.Signed`.

| Exponent | Earlier length and classes | Signed length and classes | Earlier single class | Signed single class |
|---|---|---|---|---|
| 7/12 | 12, 4 | 10, 3 | 20 | 16 |
| 24/41 | 24, 8 | 20, 6 | 44 | 36 |
| 41/70 | 48, 16 | 40, 12 | 92 | 76 |

The comparison is with [Thin](../scale_windows/Thin.lean) and [One](../scale_windows/One.lean). The [earlier two-class result](../scale_windows/Two.lean) still has its own range. We keep both entries of each projected pair and use a signed row at radius four. The four decoding identities and a recursion modulo five reduce the required lengths. The exponent recurrence is unchanged. See the [earlier paper](../scale_windows/Slots.pdf) and [Katz and Tao](https://arxiv.org/abs/math/0102135). No claim of priority or optimality is made.

## Reproduce

Use a checkout containing this directory and its sibling [scale_windows](../scale_windows/). From the repository root with Python 3.10 or later and elan installed, run

```sh
elan toolchain install leanprover/lean4:v4.35.0
python -B lab/signed_slots/replay.py
python -B lab/signed_slots/test_signed.py
```

The replay compiles the imports from source in an empty directory, checks nine theorem reports, and runs the Lean kernel checker. The only dependencies in those reports are `propext`, `Classical.choice` and `Quot.sound`. The proof uses the Lean standard library. This study is separate from the Dossier's core theorem count.

The exact Python checks cover four decoding matrices and four rejected mutations, 972 candidate matrices at radius three, 71,620 slot positions, and all subsets for $0\le N\le17$ and $10\le k\le17$ plus $(N,k)=(19,10)$. These are diagnostics. The radius-three search excludes only this particular coding pattern.

To rebuild the paper, run `tectonic Signed.tex` in this directory. PDF metadata may vary between builds. Check the distributed hashes before rebuilding. The code adapts the collision and slicing proofs in [Six](../scale_windows/Six.lean) and [Fixed](../scale_windows/Fixed.lean) under their original dual license. OpenAI Codex assisted with the search, formalization, tests and writing.
