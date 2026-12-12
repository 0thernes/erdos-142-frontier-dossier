import Consequence
import PersistentGap

/-! The list and finset definitions use the same half-open interval and a
strictly positive common difference. Transport the estimates without changing
either constant, natural logarithm or threshold. -/
set_option autoImplicit false
namespace Adjacent
open Filter

theorem r_eq_splice {k : ℕ} (hk : 3 ≤ k) (n : ℕ) : r k n = Splice.r k n := by
  apply le_antisymm
  · obtain ⟨T,hT,hc⟩ := attained k n (by omega)
    have hs : T.toFinset ⊆ Finset.range n := by
      intro x hx
      exact Finset.mem_range.mpr (hT.2.1 x (List.mem_toFinset.mp hx))
    have hf : Splice.Free k T.toFinset := by
      intro a d hd hp
      exact hT.2.2 a d hd (fun i hi => List.mem_toFinset.mp (hp i hi))
    rw [← hc, ← List.toFinset_card_of_nodup hT.1]
    exact Splice.card_le hs hf
  · obtain ⟨S,hs,hf,hc⟩ := Splice.extremizer (show 0 < k by omega) n
    have hg : Good k S.toList n := by
      refine ⟨Finset.nodup_toList _, ?_, ?_⟩
      · intro x hx
        exact Finset.mem_range.mp (hs (Finset.mem_toList.mp hx))
      · intro a d hd hp
        exact hf a d hd (fun i hi => Finset.mem_toList.mp (hp i hi))
    rw [← hc, ← Finset.length_toList]
    exact upper k n S.toList hg

theorem r_three_eq_roth (n : ℕ) : r 3 n = rothNumberNat n :=
  (r_eq_splice le_rfl n).trans (Splice.r_three_eq_rothNumberNat n)

theorem lower_4097 :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * Real.exp (-C * (Real.log n) ^ (1/13 : ℝ)) ≤ (r 4097 n : ℝ) := by
  simpa only [r_eq_splice (show 3 ≤ 4097 by decide)] using
    Rankin.lower (show 4096 < 4097 by decide)

theorem sp35_of_roth_upper
    (h : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      (rothNumberNat n : ℝ) ≤ (n : ℝ) * Real.exp (-c * (Real.log n) ^ (1/12 : ℝ))) :
    ∃ k, 3 ≤ k ∧ k ≤ 4096 ∧ ∀ b, ∃ n, ∀ N ≥ n, r k N + b ≤ r (k+1) N := by
  obtain ⟨c,hc,hu⟩ := h
  obtain ⟨C,hC,hl⟩ := lower_4097
  refine sp35 c C hc hC ?_ hl
  simpa only [r_three_eq_roth] using hu

#print axioms r_eq_splice
#print axioms r_three_eq_roth
#print axioms lower_4097
#print axioms sp35_of_roth_upper
end Adjacent
