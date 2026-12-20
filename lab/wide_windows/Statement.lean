import Wide

/- The statement in the paper, independently spelled out. This should stop
   compiling if the budget, domain, density ratio or leading constant changes. -/
open Filter Topology ScaleGrowth

example (C : ℕ → ℕ) (lower : ∀ᶠ k in atTop, 2 ≤ C k)
    (growth : Tendsto (fun k : ℕ => (C k : ℝ) * Real.log k / k) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => (k : ℝ) * sSup
      {x : ℝ | ∃ N X : ℕ, 0 < N ∧ 0 < X ∧ (X : ℝ) ≤ (C k : ℝ) * N ∧
        x = ((r k N : ℝ) / N) / ((r k X : ℝ) / X) - 1}) atTop (𝓝 1) :=
  ScaleGrowth.sharp_wide_windows (C := C) ⟨lower, growth⟩
