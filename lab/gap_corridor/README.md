# Long intervals between the three- and four-term maxima

**SP-35 · Study 1.0.0 · 17 December 2026**

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID](https://orcid.org/0009-0006-8168-9648)

Let $r_k(n)$ maximize the size of a subset of the first $n$ nonnegative integers avoiding nonconstant $k$-term arithmetic progressions. Set $\Delta(n)=r_4(n)-r_3(n)$. The [Atlas study](https://github.com/0thernes/erdos-142-atlas/tree/f9b941ce66ac05a41e738d866e401f4ecfd8adb7/lab/translated_gaps) bounds the number of individual small gaps. We control the minimum over every consecutive group of $s+1$ lengths.

## What was checked

For $m,H\ge1$ let $w=2m-1$. Let $B(x,H)$ count starts $n$ in $[x,x+H)$ for which $\Delta(n+j)\le b$ for some $0\le j\le s$. The [Lean proof](Corridor.lean) gives, for all nonnegative $x,b,s$,

$$B(x+w,H)(r_4(m)-b)_+\le (w+s)r_3(H),\qquad B(x,H)(r_4(m)-b)_+\le (w+s)r_4(H).$$

Each minimum costs one enlarged increment. Applying the individual estimate to each of the $s+1$ offsets separately would cost $w(s+1)$ in the first bound.

## Written consequences

Write $L=\log H$. The [paper](Corridor.pdf) uses the [Bloom–Sisask estimate](https://arxiv.org/abs/2309.02353) and [Behrend's lower construction](https://doi.org/10.1073/pnas.32.12.331). In each row, $B(x,H)/H$ tends to zero uniformly in $x$.

| Window lengths $H$ | Run length $s+1$ and guaranteed gap $>b$ |
|---|---|
| Every sufficiently large $H$ | $s=b=\lfloor\exp(aL^{2/9})\rfloor$ for some $a>0$ |
| Strict records of $\log(H/r_3(H))/L^{1/18}$, starting at $H=2$ | $s=b=\lfloor H\exp(-2 L^{17/18})\rfloor$ |

For large $H$ in the indicated range, each interval of $H$ lengths contains one entire such run. This allows infinitely many isolated small gaps. Full divergence for $k=3$ and the [asymptotic problem](https://www.erdosproblems.com/142) remain open. The analytic implications have not been formalized. This research is AI-assisted and unrefereed, with no priority claim.

## Replay from the extracted package

Use Python 3.12, elan with Lean 4.35.0 installed and Tectonic for the paper. From the extracted directory run

~~~text
python -I -B replay.py
tectonic Corridor.tex
~~~

The script checks the Git object IDs of the bundled standard-library imports, rebuilds three modules with warnings treated as errors, and verifies nine dependency lists. To use an Atlas checkout containing the indicated commit, run `python -I -B replay.py --atlas PATH` instead. The [replay output](verification.txt) reports source hashes. [Gap.lean](Gap.lean) and [Window.lean](Window.lean) are unchanged from the linked Atlas revision and retain the [Apache 2.0 license](LICENSE).
