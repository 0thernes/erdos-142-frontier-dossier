/- Copyright (c) 2026 Alexander Stephen Donahue and contributors.
SPDX-License-Identifier: Apache-2.0 -/
import Frontier

/-! If one pair has no extension of the required size, its quadratic
correction can be interpolated one degree lower on the allowed family. -/
set_option autoImplicit false
namespace EdgeTransfer
open Finset
noncomputable section

private theorem small_support {g : Fn} {r : ℕ} (hg : Deg r g) (U : Site)
    (zero : ∀ S : Site, S ⊆ U → S.card ≤ r → g S = 0) : g U = 0 := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases h : U.card ≤ r
    · exact zero U Subset.rfl h
    apply hg.top (by omega)
    exact fun S hs => ih S hs (fun T sub => zero T (sub.trans hs.1))

theorem weak_pair {n t i j k : ℕ} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (bad : ∀ S, Allowed 3 n S → i ∈ S → j ∈ S → S.card ≤ t+1)
    (miss : ∀ S, Allowed 3 n S → ¬ ({i,j,k} : Site) ⊆ S) :
    Transfer (Allowed 3 n) {i,j,k} t (t+1) := by
  intro f hf
  let F : Fn := fun S => bit i S * (bit j S * f S)
  obtain ⟨g,hg,agree⟩ := extend (range n) F (t+1)
  have ev (S : Site) (h : Allowed 3 n S) : g S = F S := by
    by_cases small : S.card ≤ t+1
    · exact agree S h.1 small
    have zero (U : Site) (sub : U ⊆ S) : F U = 0 := by
      by_cases hi : i ∈ U
      · have hj : j ∉ U := fun hj => small (bad S h (sub hi) (sub hj))
        simp [F,bit,hj]
      · simp [F,bit,hi]
    rw [zero S Subset.rfl]
    exact small_support hg S (fun U hu hb => (agree U (hu.trans h.1) hb).trans (zero U hu))
  let u : Fn := fun S => f S - bit k S * f S - g S
  let v : Fn := fun S => f S - bit i S * f S - bit j S * f S + g S
  have hu : Deg (t+1) u := ((hf.mono (Nat.le_succ _)).sub (hf.coord k)).sub hg
  have hv : Deg (t+1) v := (((hf.mono (Nat.le_succ _)).sub
    (hf.coord i)).sub (hf.coord j)).add hg
  refine ⟨2,fun r => if r = 0 then u else v,?_,?_⟩
  · intro r _
    dsimp only
    split <;> assumption
  intro S h
  have no := miss S h
  simp only [insert_subset_iff,singleton_subset_iff] at no
  simp only [sum_range_succ,sum_range_zero,zero_add,ite_true,Nat.succ_ne_zero,
    ite_false,u,v,ev S h,F,slack]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> by_cases hk : k ∈ S <;>
    simp [bit,ij,ik,jk,hi,hj,hk] at no ⊢ <;> ring_nf <;> simp

/-- Necessity: a full-cost test requires a large allowed extension
of each pair separately. -/
theorem face_upper {n t : ℕ} {E : Site} (he : E.card = 3)
    (miss : ∀ U, Allowed 3 n U → ¬ E ⊆ U)
    (fail : ¬ Transfer (Allowed 3 n) E t (t+1)) :
    ∀ S : Site, S ⊂ E → S.card = 2 →
      ∃ U : Site, Allowed 3 n U ∧ S ⊆ U ∧ t+2 ≤ U.card ∧ ¬ E ⊆ U := by
  intro S sub hc
  obtain ⟨i,j,ij,rfl⟩ := card_eq_two.mp hc
  obtain ⟨k,hk,nk⟩ := exists_of_ssubset sub
  simp only [mem_insert,mem_singleton,not_or] at nk
  have ik := Ne.symm nk.1
  have jk := Ne.symm nk.2
  have hE : ({i,j,k} : Site) = E := by
    apply eq_of_subset_of_card_le
    · have h := sub.1
      simp only [insert_subset_iff,singleton_subset_iff] at h ⊢
      exact ⟨h.1,h.2,hk⟩
    · simp [he,ij,ik,jk]
  subst E
  by_contra hn
  apply fail
  apply weak_pair ij ik jk _ miss
  intro U hu hi hj
  by_contra lt
  exact hn ⟨U,hu,insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩,by omega,miss U hu⟩

end
end EdgeTransfer
#print axioms EdgeTransfer.face_upper
