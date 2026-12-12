# Angle 16 · The shortest Lasserre separation on an interval

[Four-page note](angle16.pdf) · [TeX source](angle16.tex) · [Pinned Atlas verification files](https://github.com/0thernes/erdos-142-atlas/tree/e3ed08197abc470d7377124a2b5a1ad24b72be11/lab/angle16)

**Verified scope, 11 December 2026.** We work in the Boolean quotient with the forbidden three-term progressions set to zero. At level r, the moment matrix has rows and columns indexed by monomials of degree at most r. The positive model additionally bounds each moment between zero and the normalization. No symmetry of the input is assumed.

## Proof-checked interval

At eight consecutive sites, level three equals 4 and positive level two is at least 4.00304. The upper bound allows signed moments. For the seven smaller positive lengths the two levels have equal values 1, 2, 2, 3, 4, 4, 4. Thus eight is minimal under both conventions.

The Atlas proves `Angle16.strict_interval_eight` and `Angle16.minimal_interval` in Lean 4.35.0 with `propext`, `Classical.choice` and `Quot.sound`. These statements use integer numerators and a positive common denominator. The real-moment argument appears in the note. This companion result is outside the Dossier's original 132-theorem release count.

## Computer-assisted cyclic results

| Group | Upper bound on positive level three | Lower bound on positive level two |
|---|---:|---:|
| Order 23 | 6.025724 | 6.9208495 |
| Order 29 | 8.010331 | 8.4286180 |

Two different families of upper certificates suffice. The sharper bounds here use the prior Atlas affine-orbit data. The alternative uses two anchored squares per prime and only moments through degree five after Boolean reduction. The full level-two matrices have dimensions 277 and 436. The cyclic Lean proof establishes soundness of a checker whose inputs pass executable evaluation. Establishing both acceptance facts in the kernel remains open. No exact cyclic optimum or asymptotic solution follows.

## Reproduction and attribution

From the linked Atlas revision run `python -B lab/angle16/replay.py` and `python -B lab/angle16/verify_interval.py`. The [recorded replay](https://github.com/0thernes/erdos-142-atlas/blob/e3ed08197abc470d7377124a2b5a1ad24b72be11/lab/angle16/replay.txt) includes the axiom lists and corruption tests.

Alexander Stephen Donahue and the collaborative Erdős #142 project with OpenAI Codex assistance. The order-13 proof, the base Lean theory and the sharper cyclic duals come from the earlier Atlas work. Priority remains unverified. The research note is unrefereed.
