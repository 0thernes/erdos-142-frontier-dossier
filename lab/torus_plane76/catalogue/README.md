# Exact cap catalogues in the three-dimensional ternary space

[Paper](Caps.pdf) · [LaTeX](Caps.tex) · [Proof and enumeration receipt](verification.txt)

These results cover a necessary input to the [five-fibre test](../Plane76.lean). They leave the joint compatibility of the translated fibres as a separate mathematical assertion.

| Size | Caps before normalization | Translation classes |
|---:|---:|---:|
| 9 | 2,106 | 78 |
| 8 | 63,180 | 2,340 |

**Kernel-checked statements.** For every size $k$, [Catalogue.lean](Catalogue.lean) proves coverage of the pruned search, existence of a minimizing translation and minimality. [CatalogueSound.lean](CatalogueSound.lean) proves the reverse implication. Its theorem **catalogue_iff** says a number is listed precisely when it is the minimum translated code of a cap of size $k$. [Codec.lean](Codec.lean) proves that bit $9x+3y+z$ recovers the indicator at $(x,y,z)$ and relates the canonical code to a translated support. The only logical dependencies reported are propext, Classical.choice and Quot.sound.

**Computed numbers.** [Census.lean](Census.lean) runs the two instances of this Lean enumerator. Its printed counts are evaluation results. No cardinality check on a concrete large list is used as an axiom. A line catalogue or the later diagonal and side joins require additional verification.

## Connecting the 78 nine-point masks to the incidence test

[FormBridge.lean](FormBridge.lean) proves **nine_forms** for every nine-point cap. Its canonical code belongs to [Join.forms](../extension/JoinData.lean), the same list used by the side and cross tests. The theorem **nine_catalogue_subset** gives the equivalent list inclusion. The argument uses the upstream affine classification of nine-point caps. It is independent of the numerical evaluation in Census.lean.

[FormChecks.lean](FormChecks.lean) checks all 81 ternary plane masks, all 2,106 shifts, and all 19,683 triples of matrix rows in the Lean kernel. Every triple supplies either a nonzero kernel vector or an index into the translated masks. The checks prove each translated support agrees bit for bit with its representative shifted by the stated vector and has code at least the representative. The [data file](FormData.lean) is a certificate. Its [generator](make_form_data.py) has no trusted role in the proof. Running it is optional. A shift table of the right size alone would be insufficient.

The resulting form inclusion guarantees a valid index into the incidence arrays for any size-nine cap. Side and cross coverage still require separate proofs. Nothing in this step asserts that every pair of indices is realizable.

## Replay

Use Lean 4.35.0 with [torus sources at 42040e9](https://github.com/0thernes/erdos142-torus-reducibility-v3/tree/42040e9e849f98cf3a2a6366341924f91ea3cb2c). The companion replay script can rebuild the four pinned upstream modules. If using prebuilt objects, verify the revision and the absence of local changes in those source files first.

In this directory set LEAN_PATH to the upstream .lake/build/lib/lean directory and the current directory, separated by a semicolon on Windows or a colon on Unix. Then run the following commands in order.

~~~sh
lean +leanprover/lean4:v4.35.0 -j2 -o Catalogue.olean Catalogue.lean
lean +leanprover/lean4:v4.35.0 -j2 -o CatalogueSound.olean CatalogueSound.lean
lean +leanprover/lean4:v4.35.0 -j2 -o Codec.olean Codec.lean
lean +leanprover/lean4:v4.35.0 -j2 -R ../extension -o JoinData.olean ../extension/JoinData.lean
lean +leanprover/lean4:v4.35.0 -j2 -o FormData.olean FormData.lean
lean +leanprover/lean4:v4.35.0 -j2 -o FormChecks.olean FormChecks.lean
lean +leanprover/lean4:v4.35.0 -j2 -o FormBridge.olean FormBridge.lean
lean +leanprover/lean4:v4.35.0 -j2 Census.lean
tectonic -X compile Caps.tex
~~~

The last Lean invocation should print (2106, 78) and (63180, 2340). It may take several minutes. The receipt records the exact sources and the observed outputs. The proof of the catalogue characterization does not depend on these outputs.
