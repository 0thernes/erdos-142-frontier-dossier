# An obstruction inside a nine-term blocking family

[Written proof](Geometry.pdf) · [LaTeX](Geometry.tex) · [Lean components](Geometry.lean) · [Input construction](https://github.com/0thernes/erdos-142-frontier-dossier/tree/c63c41433332a4150b749b27425ef6d257492a39/lab/nine_slots/obstruction)

A single slice can satisfy the numerical averaging condition and still violate every fixed bound of the form $|W_d|^4\le C|T_d|^7$. This holds for an actual family of blocked middle points inside a nine-term progression-free set. The construction uses two targets per pivot. A different slice may work, and the example does not answer the question for maximal sets.

The general product construction and its counting proof are in the paper. The Lean source checks eight component statements on tags, division, no carries, moments, the pivot and cost arithmetic. The [companion proof](../obstruction/Barrier.lean) separately verifies that a pivot recovers both base-25 words. The finite tests exercise small examples only.

With Python 3.10+, elan and Lean 4.35.0 installed, run `python -B replay.py` in this folder. This verifies the hashes, rebuilds the Lean file, checks its dependency reports, invokes leanchecker and runs the finite diagnostics.
