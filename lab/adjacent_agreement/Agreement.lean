import Consequence
import PersistentGap

/-!
The list and finite-set formulations of interval progression avoidance agree.
This supplies the lower input of Adjacent.sp35 from Rankin.lower.
-/

open Filter
namespace Adjacent

theorem eq_splice (k n : ℕ) : r k n = Splice.r k n := by
  by_cases hk : 0 < k
  · apply Nat.le_antisymm
    · obtain ⟨T, ⟨nd, sub, free⟩, size⟩ := attained k n hk
      rw [← size, ← List.toFinset_card_of_nodup nd]
      apply Splice.card_le
      · intro x hx
        exact Finset.mem_range.mpr (sub x (List.mem_toFinset.mp hx))
      · intro a d hd hall
        exact free a d hd (fun i hi => List.mem_toFinset.mp (hall i hi))
    · obtain ⟨S, sub, free, size⟩ := Splice.extremizer hk n
      rw [← size, ← Finset.length_toList]
      refine upper k n S.toList ⟨S.nodup_toList, ?_, ?_⟩
      · intro x hx
        exact Finset.mem_range.mp (sub (Finset.mem_toList.mp hx))
      · intro a d hd hall
        exact free a d hd (fun i hi => Finset.mem_toList.mp (hall i hi))
  · simp [r, Splice.r, hk]

theorem rankin_input :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, (n : ℝ) *
      Real.exp (-C * (Real.log n) ^ (1/13 : ℝ)) ≤ (r 4097 n : ℝ) := by
  simp only [eq_splice]
  exact Rankin.lower (by decide)

theorem sp35_of_triple_upper (c : ℝ) (hc : 0 < c)
    (hu : ∀ᶠ n : ℕ in atTop, (r 3 n : ℝ) ≤
      (n : ℝ) * Real.exp (-c * (Real.log n) ^ (1/12 : ℝ))) :
    ∃ k, 3 ≤ k ∧ k ≤ 4096 ∧ ∀ b, ∃ n, ∀ N ≥ n, r k N + b ≤ r (k+1) N := by
  obtain ⟨C, hC, hl⟩ := rankin_input
  exact sp35 c C hc hC hu hl

theorem cofinal_of_triple_upper {K : ℕ} (hK : 4096 < K) (c : ℝ) (hc : 0 < c)
    (hu : ∀ᶠ n : ℕ in atTop, (r 3 n : ℝ) ≤
      (n : ℝ) * Real.exp (-c * (Real.log n) ^ (1/12 : ℝ)))
    (P : ℕ → Prop) (hp : ∀ X, ∃ L ≥ X, P L) :
    ∃ k, 3 ≤ k ∧ k < K ∧
      (∀ X, ∃ L ≥ X, P L ∧ ∀ N ≥ 2*L,
        r k N + r K L / (2*2^(K-3)) ≤ r (k+1) N) ∧
      (∀ b, ∃ n, ∀ N ≥ n, r k N + b ≤ r (k+1) N) := by
  obtain ⟨C, hC, bound⟩ := Rankin.lower hK
  refine published_inputs K (by omega) c C hc hC hu ?_ P hp
  simp only [eq_splice]
  exact bound

#print axioms cofinal_of_triple_upper
#print axioms eq_splice
#print axioms rankin_input
#print axioms sp35_of_triple_upper
end Adjacent
