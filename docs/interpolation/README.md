# Independent check of the 4,096 interpolation inequalities

**All 4,096 residuals strictly exceed $228561\cdot10^{-18}$ at $\mu=0.580518528100$.** The unique smallest residual is in ordinary bin 0. Its value lies strictly between $2.285617096655\cdot10^{-13}$ and $2.285617096656\cdot10^{-13}$. This matches the [author's transcript](https://github.com/ZachL111/erdos-142/blob/e17dfad0403a4ed5328a4df5310d5992dd9a7b61/tower-interpolation/verification.txt) at the reported precision.

[Exact results](audit.json) · [One rational residual per row](residuals.csv) · [Independent Python implementation](audit.py) · [Input heights](https://github.com/ZachL111/erdos-142/blob/e17dfad0403a4ed5328a4df5310d5992dd9a7b61/tower-interpolation/heights.json) · [Related 4c comparison at its earlier cutoff](../FOUR_C_20261217.md)

## Source and scope

This check concerns the finite proposition in [section 5 of Zachary J. Lewis's interpolation manuscript](https://github.com/ZachL111/erdos-142/blob/e17dfad0403a4ed5328a4df5310d5992dd9a7b61/tower-interpolation/main.tex#L507-L641). I inspected the [external verifier](https://github.com/ZachL111/erdos-142/blob/e17dfad0403a4ed5328a4df5310d5992dd9a7b61/tower-interpolation/verify.py) as text. It dynamically loads a sibling Python file even with an existing profile. No code from either external verifier ran during this audit. Only the JSON heights were retrieved for calculation. The earlier profile was already present locally. Both input digests are checked before parsing.

| Input | SHA-256 |
|---|---|
| [Lewis's 4,096 heights](https://github.com/ZachL111/erdos-142/blob/e17dfad0403a4ed5328a4df5310d5992dd9a7b61/tower-interpolation/heights.json) | 9325b28515740fabc994558b3e26906f2c9e1a9198d95fd0f65187d7d050b86f |
| [Two-regime profile generator](https://github.com/ZachL111/erdos-142/blob/e17dfad0403a4ed5328a4df5310d5992dd9a7b61/two-regime-tower/verify.py) | 911e5b8f12e5731356e8907ee95b1b401d7da229da88fca37f307ea98b1aa86b |

For each bin I evaluated $H_i+P_i+K_i(Y)-(\mu-\lambda)U_i-\mu Y_i$ using exact fractions, with $\lambda=0.580518527690$ and $Y_i$ in units $10^{-24}$. I enumerated all 118 selector pieces to count only pieces wholly contained in each branch. I integrated the two step functions and their pointwise minimum by summing complete bins and the two partial end bins directly. The ordinary extrema use the 65 fine-grid ordinates per eligible bin. The script checks input bounds, the strict threshold and the minimum's location.

| Parent type | Ordinary child | Nonordinary child | Minimum of both | Total |
|---|---:|---:|---:|---:|
| Ordinary | 1,400 | 647 | 1 | 2,048 |
| Nonordinary | 1,389 | 610 | 49 | 2,048 |

At fixed heights and all other inputs fixed, raising $\mu$ by $10^{-11}$ makes all 4,096 residuals nonpositive. Setting $H_i=P_i=0$ makes 4,046 nonpositive. These controls test sensitivity of this particular vector. They impose no optimality bound.

**Limits.** This validates the final finite comparison given the supplied profile, heights and section 5 estimates. It does not reconstruct the base profile, regenerate the 24 search iterations, check the 217 marked evaluations, prove the analytic estimates supplying the coefficients, verify the integer transfer or establish an asymptotic equivalent for Erdős #142. This is a computational replay of an existing proposition.

## Replay

Use Python 3.12 with the standard library. Supply the two-regime profile whose digest appears above. The [upstream instructions](https://github.com/ZachL111/erdos-142/blob/e17dfad0403a4ed5328a4df5310d5992dd9a7b61/tower-interpolation/README.md) describe generating it with the [pinned two-regime verifier](https://github.com/ZachL111/erdos-142/blob/e17dfad0403a4ed5328a4df5310d5992dd9a7b61/two-regime-tower/verify.py) and the option `--dump-witness profile.json`. Place the resulting file in this directory. The independent check uses only the numeric inputs.

~~~sh
python3 -I -B inputs.py
python3 -I -B audit.py profile.json
~~~

The first command retrieves and checks the pinned heights. The second runs offline and writes [the summary](audit.json) and [all rational residuals](residuals.csv). Preserve the original bytes of both inputs, including line endings.
