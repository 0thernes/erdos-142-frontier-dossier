# Which vertical shears straighten Heisenberg progressions?

[Paper (PDF)](Shear.pdf) · [TeX source](Shear.tex) · [Ordered progressions](Shear.lean) · [Collinearity](Lines.lean) · [Dossier comparison](Bridge.lean)

Over $\mathbb F_5$, use the product $(x,y,z)(u,v,w)=(x+u,y+v,z+w+xv)$.
Exactly 125 maps $(x,y,z)\mapsto(x,y,z+f(x,y))$ send every four-term right progression with nonidentity step to four collinear points. They have

$$f(x,y)=2xy+ax+by+c,\qquad a,b,c\in\mathbb F_5.$$

Each preserves the original order with a constant additive step, even for longer progressions. The uncorrected powers of $(1,1,0)$ already fail the collinearity test. The classification concerns only this family of maps. It does not supply the two exhaustion hypotheses of the Dossier’s finite upper bound.

## Verification

Run from this directory with Python 3.10 or later, elan and Lean 4.35.0.

```sh
python replay.py
python replay.py --dossier ../..
tectonic --keep-logs Shear.tex
```

The first command checks both core files, including `classify_line`, `exactly_125` and `direction_bijection`. The second also checks `Bridge.lean` against the [pinned source](https://github.com/0thernes/erdos-142-frontier-dossier/blob/4f3fc672eab94e57084ed8b7331e3945a350e045/lean/Neon4Erdos142/HeisenbergH5.lean). Supply a local clone containing that revision if the checkout is shallow. The replay reads the Git object, verifies its SHA-256 and recompiles in a fresh temporary directory. It accepts only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. No Mathlib installation is required. The final command rebuilds the paper.
