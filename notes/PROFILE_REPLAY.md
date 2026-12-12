# Checking the profile and future gap results

The [profile paper](../lab/power_profiles/Profiles.pdf) and the [supplement](../lab/profile_supplement/Supplement.pdf) share six Lean modules. The supplement also uses the [SP-35 gap transfer](../lab/adjacent_persistence/Gap.lean). These studies have their own checks, separate from the [132 declarations in the core](CORE_REPLAY_2026_12_12.md).

## Reproduce both studies

Use a full checkout with Python 3.12 and elan with Lean 4.35.0 installed. Run these commands from the repository root or use `just profiles`. The [Linux Lean job](../.github/workflows/ci.yml) runs the same pair of commands after checking the core.

```sh
python3 -B lab/power_profiles/replay.py
python3 -B lab/profile_supplement/replay.py
```

Both scripts use fresh temporary directories, treat Lean warnings as errors, inspect the dependencies of named declarations and run `leanchecker`. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The printed SHA-256 digests cover Lean sources with LF line endings.

| Run | What to check in the output |
| --- | --- |
| [Profiles](../lab/power_profiles/verification.txt) | Six modules, 23 named declarations, 96 interval maxima, 32,341 admissible triples and 27,225 score paths. The final negative control must reject a strict inequality at equality. |
| [Supplement](../lab/profile_supplement/verification.txt) | Eleven modules, 17 named declarations, 855 future transfers through 18 sites and 21,044 checks of schedules and their terminal intervals. |

The counts overlap. Both runs audit `PowerFusion.common_windows`. Only the first run exercises the strict endpoint control and the [original finite checks](../lab/power_profiles/tests.py).

## Interpreting a successful replay

For $k\ge3$, let $r_k(n)$ denote the maximum size of a subset of an interval of length $n$ without a nonconstant $k$-term arithmetic progression. Write $M_k(n)$ for the least value of $r_{k+1}(N)-r_k(N)$ over **all** $N\ge n$. For every $n\ge1$, [`FutureGap.comparison`](../lab/profile_supplement/Future.lean) gives

$$
r_k(n)\le r_{k+1}(n)-M_k(n)\le r_k(2n-1)\le 2r_k(n).
$$

The finite regression truncates the future at 18. The Lean theorem has no upper cutoff. Dividing by $r_{k+1}(n)$ shows that along any unbounded set of lengths, the adjacent ratio tends to zero exactly when the normalized future minimum tends to one.

The [fixed-index argument](../lab/profile_supplement/CommonGap.lean) and [frequency bounds](../lab/profile_supplement/Frequency.lean) use explicit integer hypotheses. The two selection arguments can yield different indices. The analytic inputs, passage to real limits and conversion to the upper double logarithmic density bound $7/26611$ are explained in the papers. Erdős #142 remains open.
