# Thirteen-term progression transversals

**Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID](https://orcid.org/0009-0006-8168-9648)**

[Paper](Threshold13.pdf) · [TeX](Threshold13.tex) · [Exclusion](WFFinal13.lean) · [Exact values](WFJoint13.lean) · [Dependency reports](axioms.txt) · [Replay](verify13.py)

Fourteen sites meet every 13-term arithmetic progression in $[1,158]$. On $[1,159]$ every such transversal has at least fifteen sites. The mixed threshold is $w_2(13,15)=159$, and $r_{13}(156+s)=144$ for $s=0,1,2,3$.

The proof checks all 91 allocations of the two surplus sites. [Word coverage](WFWords.lean) proves that the recursion misses no admissible singleton run. [Mask rejection](WFMask13.lean) certifies the pruning step against the pinned checker. The 13 row files supply the cases by kernel reduction. [Aggregation](WFAggregate.lean) uses the earlier [11-term proof](../kernel11/README.md) and the imported results at 5, 7 and all primes at least 29. The theorem `MRST.Wide.established_range` excludes 17, 19 and 23. The declaration `remaining` takes the three exclusions as hypotheses. See [Dossier issue 7](https://github.com/0thernes/erdos-142-frontier-dossier/issues/7).

The numerical threshold was previously computed. This is an AI-assisted formalization without a claim of priority or peer review. The general fixed-length asymptotic remains open.

## Clean replay

Use Python 3.12, Git and Lean 4.35.0 through elan. In this directory, with a fresh dependency path, run

~~~sh
mrst="$(pwd)/../mrst-source"
git clone https://github.com/0thernes/erdos142-mrst-all-prime.git "$mrst"
git -C "$mrst" checkout --detach bc1decf57c303804575d6f3299f13d32f3135555
python -B verify13.py --mrst "$mrst"
~~~

The script builds the two MRST targets, copies the 11-term proof to a temporary directory, runs its checker, compares all 18 declaration names and dependencies with [the reference record](../kernel11/Replay.txt) and builds the 20 local modules there. It rejects warnings, compilation failures, changes in the recorded dependency reports and dependencies outside the standard three axioms. The accepted source files contain the explicit ordering of each finite case, so no external search program is needed.
