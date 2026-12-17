# Exact layers for products of signed Boolean weights

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID](https://orcid.org/0009-0006-8168-9648) · 17 December 2026

[Two-page paper](ProductLayer.pdf) · [TeX](ProductLayer.tex) · [Formal endpoints](CopyTransfer.lean) · [Dependencies](axioms.txt) · [Verification script](verify.py) · [Issue 11](https://github.com/0thernes/erdos-142-frontier-dossier/issues/11)

## Result

Let $w$ be a signed weight on the subsets of a set of size $n\ge1$. Assume total mass one, mean size $pn$ with $0\le p\le1$, and positivity on squares of Boolean polynomials of degree at most $2r$. Let $B$ be the number of independent copies. For integers $r\ge1$ and $2r\le m\le Bpn/4$, assume $9Bp\ge128r$.

**Proof-checked.** The product satisfies $\mathcal E[Xg^2]\ge(m+2r)\mathcal E[g^2]$ whenever $\deg g<2r$. Here $X$ counts the selected vertices across all copies. If $w$ vanishes on supersets of forbidden sets, the signed product gives an exact-size order-$r$ moment witness on the disjoint union. The witness has nonnegative moments through degree $2r$, the exact cardinality equations below that degree and a positive semidefinite union matrix through order $r$.

The Lean input is the signed weight. The proof derives all the block data used by the [earlier estimate](../sharp_copies/SharpCopies.lean) and calls the [existing transfer](../exact_cardinality/Transfer.lean). Passing from an abstract truncated moment table to this weight, sharpness of the constant and the conditional single-domain Fourier estimate are separate questions. The construction concerns disjoint copies. Erdős #142 remains open.

## Reading the proof

| Module | What to check |
|---|---|
| [CopyDefs](CopyDefs.lean) | The tuple law, Boolean packing, bounded factor span and centered supports |
| [CopySplit](CopySplit.lean) | Each multiplication by a Boolean bit adds at most one active block |
| [CopyPSD](CopyPSD.lean) | The Schur product of the block Gram matrices gives positivity even for signed weights |
| [CopyOrth](CopyOrth.lean) | Tensor factorization and orthogonality at a block in the symmetric difference |
| [CopyEnergy](CopyEnergy.lean) | The sum of centered energies is bounded by degree times total energy, including zero-norm cases |
| [CopyPair](CopyPair.lean) | Boolean masks and their complements yield the two local forms |
| [CopyPush](CopyPush.lean) | Mass, total cardinality and forbidden sets pass to the Boolean cube |
| [CopyTransfer](CopyTransfer.lean) | The quarter-size inequality gives `product_localized`, then `product_layer` applies the exact-size transfer |

## Reproduce

Use Python 3.10 or later, Git, Lean 4.35.0 and a built Mathlib checkout at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The [CI workflow](../../.github/workflows/signed-product.yml) gives the cache commands for a fresh checkout. From this directory run the following with the path to that Mathlib checkout.

~~~sh
sha256sum -c SHA256SUMS
python3 -I -B verify.py --mathlib /path/to/mathlib4
~~~

The verifier compares [the 15 Lean input hashes](inputs.sha256), compiles from source in a new temporary directory and treats warnings as errors. It checks 42 dependency reports, including 11 in the new namespace. The allowed dependencies are `propext`, `Classical.choice` and `Quot.sound`. The seven prerequisite modules are taken from the sibling studies. The Mathlib cache and compiler are trusted. This separate Mathlib development leaves the Dossier's core theorem count unchanged.

Run `tectonic ProductLayer.tex` to build the paper. Regenerated PDF metadata may differ from the distributed PDF. The proof uses no PDF data.
