# Angle 16 · Strict Lasserre gaps on the interval and two cyclic groups

**All three requested separations have closed Lean proofs.** The shortest interval has length eight. The cyclic proofs at orders 23 and 29 use the same level-two witnesses as the earlier computational study, together with different upper certificates. The interval argument is independent.

[New cyclic paper](https://github.com/0thernes/erdos-142-atlas/blob/33edec1aac891bdfef321ba7abc6899e6d5b68c4/lab/angle16_kernel/CyclicGaps.pdf) · [TeX](https://github.com/0thernes/erdos-142-atlas/blob/33edec1aac891bdfef321ba7abc6899e6d5b68c4/lab/angle16_kernel/CyclicGaps.tex) · [Complete proof files](https://github.com/0thernes/erdos-142-atlas/tree/33edec1aac891bdfef321ba7abc6899e6d5b68c4/lab/angle16_kernel) · [Printed tables](https://github.com/0thernes/erdos-142-atlas/blob/33edec1aac891bdfef321ba7abc6899e6d5b68c4/lab/angle16_kernel/tables.json)

[Original four-page note](angle16.pdf) · [TeX source](angle16.tex) · [Pinned Atlas verification files](https://github.com/0thernes/erdos-142-atlas/tree/e3ed08197abc470d7377124a2b5a1ad24b72be11/lab/angle16)

**Verified scope, 11 December 2026.** We work in the Boolean quotient with the forbidden three-term progressions set to zero. At level r, the moment matrix has rows and columns indexed by monomials of degree at most r. The positive model additionally bounds each moment between zero and the normalization. No symmetry of the input is assumed.

## Proof-checked interval

At eight consecutive sites, level three equals 4 and positive level two is at least 4.00304. The upper bound allows signed moments. For the seven smaller positive lengths the two levels have equal values 1, 2, 2, 3, 4, 4, 4. Thus eight is minimal under both conventions.

The Atlas proves `Angle16.strict_interval_eight` and `Angle16.minimal_interval` in Lean 4.35.0 with `propext`, `Classical.choice` and `Quot.sound`. These statements use integer numerators and a positive common denominator. The real-moment argument appears in the note. This companion result is outside the Dossier's original 132-theorem release count.

## Closed cyclic proofs

| Order | Positive level three at most | Feasible positive level two | Integer maximum |
|---:|---:|---:|---:|
| [23](https://github.com/0thernes/erdos-142-atlas/blob/33edec1aac891bdfef321ba7abc6899e6d5b68c4/lab/angle16_kernel/Gap23.lean) | 94875586135 / 13750022385 | 6.9208495 | 6 |
| [29](https://github.com/0thernes/erdos-142-atlas/blob/33edec1aac891bdfef321ba7abc6899e6d5b68c4/lab/angle16_kernel/Gap29.lean) | 146822797541 / 17499266953 | 8.4286180 | 8 |

The level-two optimum exceeds the integer maximum at both orders. Rounding down gives the maximum, in agreement with the original spectral theorem. The [transfer](https://github.com/0thernes/erdos-142-atlas/blob/33edec1aac891bdfef321ba7abc6899e6d5b68c4/lab/angle16_kernel/Transfer.lean) and the [order-23](https://github.com/0thernes/erdos-142-atlas/blob/33edec1aac891bdfef321ba7abc6899e6d5b68c4/lab/angle16_kernel/Floor23.lean) and [order-29](https://github.com/0thernes/erdos-142-atlas/blob/33edec1aac891bdfef321ba7abc6899e6d5b68c4/lab/angle16_kernel/Floor29.lean) proofs cover both the positive mask and signed list formulations. The paper gives the real approximation argument.

## What this does for Erdős #142

These examples show that the extra square tests change the achievable values. They give small exact tests for a proof method. There is a limit to extending them by local constraints alone. For fixed $M$, assign probability $1/M$ to each singleton on any set of at most $M$ sites and put the remaining mass on the empty set. These local distributions agree on intersections. Their objective is $n/M$. The [Lean obstruction](https://github.com/0thernes/erdos-142-atlas/blob/33edec1aac891bdfef321ba7abc6899e6d5b68c4/lab/angle16_kernel/LocalLimit.lean) proves the integer-scaled limit, and a single square involving all sites gives $1-n/M<0$ when $n>M$. A global argument can use information these local tests miss.

## How long must a test interval be?

[Five-page note](Lengths.pdf) · [TeX source](Lengths.tex) · [Exact calculator](screen.py) · [Independent checks](replay.py) · [Open question on growing levels](https://github.com/0thernes/erdos-142-atlas/issues/30)

Consider an upper bound of $N/r^{p/q}$ at level $r$, with $p,q$ positive integers. At $r=4096$ and $p=q=1$ there are two restrictions.

| Proposed test | What rules it out |
| --- | --- |
| Full interval through $N=10{,}000{,}000$ | A progression-free class has at least $N/3712$ points. |
| Any positive length with only steps $1$ through $2{,}097{,}152$ forbidden | A periodic class has at least $N/3840$ points and avoids every forbidden step. |

Both obstructions use actual sets. The periodic class can contain longer progressions. Its conclusion concerns methods that use only the truncated constraints. Larger parameters remain undecided.

For $b,d\ge1$ set $M=(2b)^d$ and $K=2^d(1+d\lfloor(b-1)^2/4\rfloor)$. The [centered coloring](DigitColor.lean) and [rank-one witness](Window.lean) exclude all lengths through $M$ when $K^q<r^p$. The [periodic coloring](Steps.lean) excludes every step cutoff through $M$ when $(2K)^q<r^p$. The [block argument](Block.lean) transfers a valid cardinality bound on any block of at most $r$ sites to feasible moments. In particular, consecutive blocks and Roth's theorem give vanishing relative density as $r$ grows with $N\ge r$. Getting a specified power of $r$ remains open here.

[Audit.lean](Audit.lean) tests the three length examples in the paper, the step example and a six-site partition. The Lean statements use integer-scaled moments and integer polynomial coefficients. The paper handles real coefficients, the asymptotic estimates and the proof that the parameter search exhausts this family. The construction uses the classical Behrend method. No claim of a new asymptotic constant is intended.

With Python 3.10 or newer and Lean 4.35.0 on the path, run from this directory

```sh
python -I -B replay.py
python -I -B screen.py 4096 1 1
python -I -B screen.py 4096 1 1 --step
```

The arguments are $r,p,q$ in that order. The calculator uses exact integers and needs only the Python standard library. The full replay checks five Lean modules, 26 axiom reports, a fresh kernel replay, 85,512 progression tests inside the boxes, 690,060 tests on repeated boxes and 768 parameter comparisons.

## Sharper computer-assisted upper bounds

| Group | Upper bound on positive level three | Lower bound on positive level two |
|---|---:|---:|
| Order 23 | 6.025724 | 6.9208495 |
| Order 29 | 8.010331 | 8.4286180 |

The sharper upper values in this table use the earlier affine-orbit data and an executable check. Closing those particular checker hypotheses is a different task. The new kernel proofs instead combine two anchored squares with a third square in the objective. The level-two matrices have dimensions 277 and 436. These results leave the exact cyclic optima and the asymptotic problem open.

## Reproduction and attribution

From the [new Atlas revision](https://github.com/0thernes/erdos-142-atlas/tree/33edec1aac891bdfef321ba7abc6899e6d5b68c4/lab/angle16_kernel), use Python 3.10 or later and Lean 4.35.0. The first check only needs Python and the two compact files [tables.py](https://github.com/0thernes/erdos-142-atlas/blob/33edec1aac891bdfef321ba7abc6899e6d5b68c4/lab/angle16_kernel/tables.py) and [tables.json](https://github.com/0thernes/erdos-142-atlas/blob/33edec1aac891bdfef321ba7abc6899e6d5b68c4/lab/angle16_kernel/tables.json). The last two commands perform fresh Lean replays.

```sh
python -I -B lab/angle16_kernel/tables.py
python -I -B lab/angle16_kernel/check_local.py
python -I -B lab/angle16_kernel/replay.py
```

For the original interval study run `python -B lab/angle16/replay.py` and `python -B lab/angle16/verify_interval.py`. The [recorded replay](https://github.com/0thernes/erdos-142-atlas/blob/e3ed08197abc470d7377124a2b5a1ad24b72be11/lab/angle16/replay.txt) includes the axiom lists and corruption tests.

Alexander Stephen Donahue and the collaborative Erdős #142 project with OpenAI Codex assistance. The order-13 proof, the base Lean theory and the sharper cyclic duals come from the earlier Atlas work. Priority remains unverified. The research note is unrefereed.
