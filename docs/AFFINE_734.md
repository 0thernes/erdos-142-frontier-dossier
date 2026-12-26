# Checking a proposed 734-point blocker

**Question.** Can 734 points in three-dimensional affine space over the field of order 19 meet every line? A verified example would attain the known upper bound of 6,125 for the size of a line-free complement. This note records a test for examples. It supplies no such example.

[Run the checker](../scripts/check_blocker19.py) · [Geometric question](https://github.com/0thernes/erdos-142-atlas/issues/29) · [Upper-bound paper](https://github.com/0thernes/erdos-142-atlas/blob/21f22b1c764a89bd4ce1d6d0611f06d8a8612543/lab/ag3q_farkas_records/AG3QFarkasRecords.pdf) · [Certificate limits](https://github.com/0thernes/erdos-142-atlas/blob/b73c282d1c22dd955e2048ac2823c547130e0258/lab/ag3q_barrier/Barrier734.pdf)

## Three different claims

| Status | Claim | Evidence and limit |
| --- | --- | --- |
| Proof-checked | Every blocker has at least 734 points. | The [order-19 theorem](https://github.com/0thernes/erdos-142-atlas/blob/21f22b1c764a89bd4ce1d6d0611f06d8a8612543/lab/ag3q_farkas_records/Order19.lean) excludes size 733. A smaller blocker could be enlarged. |
| Proof-checked | All three specified tests reject every certificate at size 734. | The [63 weighted patterns](https://github.com/0thernes/erdos-142-atlas/tree/b73c282d1c22dd955e2048ac2823c547130e0258/lab/ag3q_barrier) satisfy the tested constraints. The normalized number of full lines in this witness lies strictly between 3 and 4. |
| Open here | A 734-point blocker exists. | A geometric construction must meet every line. A universal exclusion would lower the upper bound to 6,124. Rejecting a single list of points establishes only that the list fails. |

## Try a candidate

Use Python 3.10 or later in the root of this repository. The script has no third-party dependencies.

```sh
python3 -I -B scripts/check_blocker19.py --self-test
python3 -I -B scripts/check_blocker19.py --candidate points.json
```

The input is a UTF-8 JSON array with exactly 734 distinct triples. A row such as `[0, 5, 18]` contains three integers between 0 and 18. Coordinates are checked before any field arithmetic. Negative numbers, repeated triples, Boolean values, decimal numbers and strings are rejected.

| Exit | Meaning |
| --- | --- |
| 0 | The requested self-test passed, or the supplied 734-point candidate met every line. |
| 1 | A well-formed candidate missed at least one line. Inspect the JSON output. A program failure also exits nonzero and must never be counted as geometric evidence. |
| 2 | The arguments or input were invalid, or an internal consistency check failed. |

For a valid list, retain the original file and the complete JSON output. The histogram entry at index `i` counts lines containing exactly `i` supplied points. The checker records two SHA-256 digests, one over the input bytes and one over the sorted triples with each coordinate stored as a single byte. Reordering a list changes only the first of those two digests.

If `first_missed_line` gives an origin $a$ and direction $v$, the 19 points $a+t v$ for $t=0,\dots,18$ all lie outside the candidate, with coordinates reduced modulo 19. Checking those points gives a short independent reason for rejection.

## Why the traversal is exhaustive

Normalize each nonzero direction by setting its first nonzero coordinate to 1. There are $19^2+19+1=381$ choices. The program builds these representatives explicitly, then compares them with all 6,858 nonzero vectors after normalization. Each line meets the corresponding coordinate-zero plane in exactly one point. That plane supplies $19^2=361$ origins per direction.

For each direction, one traversal subtracts the pivot coordinate times the direction from every candidate point and counts the resulting origins. A second traversal starts at each origin and tests all 19 points on its line. Both must give the same count for each of the 137,541 lines. For $n$ input points and histogram $h$, the code also checks

$$\sum_i h_i=137541,\qquad \sum_i i h_i=381n,\qquad \sum_i i(i-1)h_i=n(n-1).$$

The second identity counts incidences. The last counts ordered pairs of distinct points, each of which determines exactly one line.

## Controls and limits

| Self-test input | Expected outcome |
| --- | --- |
| Union of the three coordinate planes, 1,027 points | All lines met. The set exceeds the target size. |
| Same union without the origin | Exactly 324 lines missed. These are the lines through the origin with all three direction coordinates nonzero. |
| First 734 triples in lexicographic order | Exactly 6,231 lines missed. |
| Nine malformed point lists and two faulty direction lists | All eleven rejected. |

This Python checker provides finite computational evidence. The proof-checked results in the table above belong to the cited Atlas sources. The checker does not extend the Dossier Lean core. Neither question establishes an asymptotic formula for progression-free sets in integer intervals.
