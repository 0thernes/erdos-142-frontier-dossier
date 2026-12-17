/- Copyright (c) 2026 Alexander Stephen Donahue and contributors.
SPDX-License-Identifier: Apache-2.0 -/
import Frontier
import Mathlib.Combinatorics.Additive.Corner.Roth

/-! Transfer Mathlib's Roth theorem to the extremal size used by EdgeTransfer. -/
set_option autoImplicit false
namespace EdgeTransfer.Parity
open Filter Topology

private theorem threeAPFree_of_free {B : Finset ℕ} (hB : Free 3 B) :
    ThreeAPFree (B : Set ℕ) := by
  have noRise (a b c : ℕ) (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B)
      (eq : a + c = b + b) (lt : a < b) : False := by
    apply hB a (b-a) (by omega)
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · simpa using ha
    · rwa [show a + 1 * (b-a) = b by omega]
    · rwa [show a + 2 * (b-a) = c by omega]
  intro a ha b hb c hc eq
  rcases lt_trichotomy a b with lt | e | gt
  · exact (noRise a b c ha hb hc eq lt).elim
  · exact e
  · exact (noRise c b a hc hb ha (by omega) (by omega)).elim

/-- The density of a largest three-term progression-free subset of `range n`
tends to zero by Roth's theorem. -/
theorem triple_density : Tendsto (fun n : ℕ => (size 3 n : ℝ) / n) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_ge_atTop (cornersTheoremBound (ε / 3)),
    eventually_gt_atTop (0 : ℕ)] with n hn hn₀
  obtain ⟨B, hB, eq⟩ := size_attained 3 n (by decide)
  have bound : (B.card : ℝ) < ε * n := lt_of_not_ge fun h =>
    roth_3ap_theorem_nat ε hε hn B hB.1 h (threeAPFree_of_free hB.2)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), ← eq]
  exact (div_lt_iff₀ (by positivity : (0 : ℝ) < n)).mpr bound

end EdgeTransfer.Parity
#print axioms EdgeTransfer.Parity.triple_density
