# SP-35 with both analytic estimates checked in Lean

**Alexander Stephen Donahue** · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · [0thernes](https://github.com/0thernes)

Verification supplement 1.0.0 · 12 December 2026 · [Paper](Verification.pdf) · [LaTeX](Verification.tex) · [Conclusions](Complete.lean) · [Audit](verification.txt) · [Pinned sources](km_sources.json) · [Issue 1](https://github.com/0thernes/erdos-142-frontier-dossier/issues/1)

**Proof-checked.** For one fixed $3\le k\le4096$ the additive gap $r_{k+1}(N)-r_k(N)$ tends to infinity along all positive integers. Both terminal Lean declarations have no analytic parameters or hypotheses. The first additionally verifies the full tail inequality at arbitrarily late witness lengths. The result leaves the identity of the index, the case $k=3$, and [Erdős #142](https://www.erdosproblems.com/142) open.

## How the two inputs are discharged

1. [KelleyBound.lean](KelleyBound.lean) obtains the exponent $1/12$ from the ordered-count argument in the [Erdős 140 formalization](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos140.lean). The public qualitative statement alone would be too weak. With the ordered-count constant $K'>0$, the explicit coefficient is $\log(2)/(2(K')^{1/12})$. The proof uses natural logarithms and an eventual integer threshold.
2. [Rankin.lower](../persistent_gap/PersistentGap.lean) supplies the exponent $1/13$ at 4097 from a finite-difference construction, twelve degree reductions and interval covering.
3. [AdjacentBridge.lean](AdjacentBridge.lean) equates the list and finite-set maxima for all $k\ge3$ on $[0,n)$. It identifies the triple maximum with Mathlib's rothNumberNat. Transport preserves the estimates pointwise.
4. [Complete.lean](Complete.lean) proves Splice.sp35_complete and Adjacent.sp35_complete. The latter calls the [original two-input theorem](../adjacent_persistence/Consequence.lean) via the bridge. Both use only the three standard Lean foundations in the axiom audit.

## Replay

Use Python 3.10 or newer, Elan, Lean 4.35.0, and a clean compiled [Mathlib checkout at 56a00585](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). A full Mathlib cache is needed. Keep the two sibling directories adjacent_persistence and persistent_gap. From the directory containing this file, choose a fresh work directory for each run.

~~~text
python -B replay_km.py --work /path/to/new-directory --mathlib /path/to/mathlib4 --jobs 1
~~~

The default online path retrieves the 79 upstream modules at pinned revisions. For an offline run add the following three checkout roots in this order.

~~~text
--offline /path/to/lean-proofs /path/to/apap /path/to/add-combi
~~~

Use --prepare-only for a source check without Lean. The replay verifies the published and prepared hashes after normalizing line endings. It builds dependencies first, rejects an incomplete proof and checks the final axiom reports. The recorded local verification used incremental compilation. The online and offline preparations produced identical sources for all 88 modules. We compared the 86 dependency sources, timestamps and compiler logs before building the final two modules. Full clean recompilation by a third party would add independent evidence.

## Attribution and scope

The upstream development credits Kelley and Meka for the mathematics and Codex and GPT-5.6 Sol for the formalization. See also [Bloom and Sisask, Theorem 1](https://arxiv.org/pdf/2302.07211). The replay uses [APAP](https://github.com/YaelDillies/apap/tree/77b71151ce7656c187e3ee2172dd255b73da8e91) and [add-combi](https://github.com/leanprover-community/add-combi/tree/e6fb8d30cd318865f82227d711885831c1f0f578). Upstream files are fetched independently. Three source files receive compatibility edits. The replay drops an unused positivity extension and its dummy import, updates the nonnegative product comparison in Chang, and updates the nonnegative product upper bound in RelativeDissociation. The original repositories remain untouched.

Codex assisted with this verification and manuscript. The contribution is the connection and checked application of the two estimates. Priority and peer review are unconfirmed. Content identifiers do not assert archive availability.
