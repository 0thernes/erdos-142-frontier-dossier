import ErdosProblems.Erdos140

open Filter Erdos140

/-- The ordered count in the concrete Kelley–Meka proof implies the exponent 1/12. -/
theorem explicit_kelley :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      (rothNumberNat N : ℝ) ≤
        (N : ℝ) * Real.exp (-c * (Real.log N) ^ (1 / 12 : ℝ)) := by
  obtain ⟨K, hK, hraw⟩ := ConcreteSupply.exists_rawConcreteSupply
  obtain ⟨K', N₀, hcount⟩ :=
    exists_orderedCount_of_exists_holderCertificates
      ⟨8 + 2050 * (2 : ℝ) ^ 12 * K,
        FinalAssembly.holderCertificates_of_rawConcreteSupply hK hraw⟩
  have hK' : 0 < K' := hcount.1
  refine ⟨Real.log 2 / (2 * K' ^ (1 / 12 : ℝ)), ?_, ?_⟩
  · exact div_pos (Real.log_pos (by norm_num)) (by positivity)
  simpa only [r3_eq_rothNumberNat] using eventually_r3_le_stretchedExp_of_orderedCount hcount

#print axioms explicit_kelley
