-- SPDX-License-Identifier: Apache-2.0
import CopyTransfer
import Mathlib.Data.Nat.Choose.Sum

/-! A truncated union-moment table suffices for the disjoint-copy exact layer.
The arbitrary entries of the input above degree 2d are never used. -/
noncomputable section
open Finset ExactLayer CopyProduct
set_option autoImplicit false
namespace BooleanExtension

variable {V : Type} [DecidableEq V] [Fintype V]

/-- Extend by zero and invert the upper Boolean zeta transform. -/
def weight (d : ℕ) (y : Finset V → ℝ) (A : Finset V) : ℝ :=
  ∑ T ∈ levels V (2*d), if A ⊆ T then (-1:ℝ)^(T \ A).card * y T else 0

private theorem delta (S T : Finset V) :
    (∑ A : Finset V, if S ⊆ A ∧ A ⊆ T then (-1:ℝ)^(T \ A).card else 0)
    = if S = T then 1 else 0 := by
  by_cases h : S ⊆ T
  · rw [← sum_filter]
    calc
      _ = ∑ U ∈ (T \ S).powerset, (-1:ℝ)^U.card := by
        refine sum_bij' (fun A _ => T \ A) (fun U _ => T \ U) ?_ ?_ ?_ ?_ (by intros; rfl)
        · intro A ha
          exact mem_powerset.mpr (sdiff_subset_sdiff (Subset.refl _) (mem_filter.mp ha).2.1)
        · intro U hu
          refine mem_filter.mpr ⟨mem_univ _, ?_, sdiff_subset⟩
          intro v hv
          exact mem_sdiff.mpr ⟨h hv, fun e => (mem_sdiff.mp (mem_powerset.mp hu e)).2 hv⟩
        · exact fun A ha => Finset.sdiff_sdiff_eq_self (mem_filter.mp ha).2.2
        · exact fun U hu => Finset.sdiff_sdiff_eq_self (Subset.trans (mem_powerset.mp hu) sdiff_subset)
      _ = _ := by
        by_cases he : S = T
        · simp [he]
        · have hn : (T \ S).Nonempty := nonempty_iff_ne_empty.mpr
            (fun hh => he (Subset.antisymm h (sdiff_eq_empty_iff_subset.mp hh)))
          rw [ite_eq_right he]
          exact_mod_cast sum_powerset_neg_one_pow_card_of_nonempty hn
  · rw [ite_eq_right (fun e : S = T => h (e ▸ Subset.refl S))]
    apply sum_eq_zero
    intro A _
    exact ite_eq_right (fun ha => h (Subset.trans ha.1 ha.2))

theorem inversion (d : ℕ) (y : Finset V → ℝ) (S : Finset V) :
    (∑ A, if S ⊆ A then weight d y A else 0)
      = if S.card ≤ 2*d then y S else 0 := by
  calc
    _ = ∑ A : Finset V, ∑ T ∈ levels V (2*d),
        (if S ⊆ A ∧ A ⊆ T then (-1:ℝ)^(T \ A).card else 0) * y T := by
      apply sum_congr rfl
      intro A _
      by_cases ha : S ⊆ A <;> simp [ha, weight, ite_mul]
    _ = _ := by
      rw [sum_comm]
      simp_rw [← sum_mul, delta, ite_mul, one_mul, zero_mul]
      rw [sum_ite_eq]
      simp [levels]

theorem mass {d : ℕ} {y : Finset V → ℝ} (h : y ∅ = 1) :
    ∑ A, weight d y A = 1 := by
  simpa [h] using inversion d y ∅

theorem cardinality {d : ℕ} (hd : 1 ≤ d) (y : Finset V → ℝ) :
    (∑ A, weight d y A * (A.card : ℝ)) = ∑ i : V, y {i} := by
  have hm (i : V) : y {i} = ∑ A : Finset V, if i ∈ A then weight d y A else 0 := by
    simpa [show 1 ≤ 2*d by omega] using (inversion d y {i}).symm
  simp_rw [hm]
  rw [sum_comm]
  apply sum_congr rfl
  intro A _
  rw [← sum_filter, show univ.filter (fun i => i ∈ A) = A by ext; simp, sum_const,
    nsmul_eq_mul, mul_comm]

theorem support {d : ℕ} {y : Finset V → ℝ} {bad : Finset V → Prop}
    (hz : ∀ S, bad S → ∀ T : Finset V, S ⊆ T → T.card ≤ 2*d → y T = 0) :
    ∀ S, bad S → ∀ A, S ⊆ A → weight d y A = 0 := by
  intro S hs A hsa
  apply sum_eq_zero
  intro T ht
  split
  next hat => rw [hz S hs T (Subset.trans hsa hat) (mem_filter.mp ht).2, mul_zero]
  next => rfl

/- First list all terms, allowing repeated supports and repeated coordinates. -/
omit [Fintype V] in
private theorem listTerms {d : ℕ} {f : Finset V → ℝ} (hf : Deg d f) :
    ∃ (J : Type) (_ : Fintype J) (S : J → Finset V) (a : J → ℝ),
      (∀ j, (S j).card ≤ d) ∧ ∀ A, f A = ∑ j, if S j ⊆ A then a j else 0 := by
  induction hf with
  | mono S a => exact ⟨Unit, inferInstance, fun _ => S, fun _ => a, by simp⟩
  | up _ h ih =>
    obtain ⟨J, t, S, a, hs, eq⟩ := ih
    exact ⟨J, t, S, a, fun j => (hs j).trans h, eq⟩
  | add _ _ ih ik =>
    obtain ⟨J, t, S, a, hs, eq⟩ := ih
    obtain ⟨K, u, T, b, ht, eq'⟩ := ik
    refine ⟨J ⊕ K, inferInstance, Sum.elim S T, Sum.elim a b, ?_, ?_⟩
    · rintro (j|k)
      · exact hs j
      · exact ht k
    · intro A
      rw [Fintype.sum_sum_type]
      exact congrArg₂ (· + ·) (eq A) (eq' A)
  | scale c _ ih =>
    obtain ⟨J, t, S, a, hs, eq⟩ := ih
    exact ⟨J, t, S, fun j => c * a j, hs, fun A => by simp [eq, mul_sum, mul_ite]⟩
  | coord v _ ih =>
    obtain ⟨J, t, S, a, hs, eq⟩ := ih
    refine ⟨J, t, fun j => insert v (S j), a, ?_, ?_⟩
    · exact fun j => (card_insert_le _ _).trans (Nat.add_le_add_right (hs j) 1)
    · intro A
      by_cases h : v ∈ A <;> simp [insert_subset_iff, h, eq]

theorem coordinates {d : ℕ} {f : Finset V → ℝ} (hf : Deg d f) :
    ∃ a, ∀ A, f A = poly (levels V d) a A := by
  obtain ⟨J, t, S, b, hs, eq⟩ := listTerms hf
  refine ⟨fun I => ∑ j : J with S j = I, b j, ?_⟩
  intro A
  have h (j) (_ : j ∈ univ) : S j ∈ levels V d := mem_filter.mpr ⟨mem_univ _, hs j⟩
  rw [eq, ← sum_fiberwise_of_maps_to h (fun j => if S j ⊆ A then b j else 0)]
  apply sum_congr rfl
  intro I _
  by_cases hi : I ⊆ A
  · rw [ite_eq_left hi]
    refine sum_congr rfl fun j hj => ite_eq_left ?_
    exact (mem_filter.mp hj).2.symm ▸ hi
  · rw [ite_eq_right hi]
    refine sum_eq_zero fun j hj => ite_eq_right ?_
    rw [(mem_filter.mp hj).2]
    exact hi

theorem quadratic {d : ℕ} {w y : Finset V → ℝ}
    (mom : ∀ U : Finset V, U.card ≤ 2*d → (∑ A, if U ⊆ A then w A else 0) = y U)
    (a : Finset V → ℝ) :
    (∑ A, w A * (poly (levels V d) a A)^2) =
      ∑ S ∈ levels V d, ∑ T ∈ levels V d, a S * a T * y (S ∪ T) := by
  simp only [poly, pow_two, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro S hs
  rw [sum_comm]
  apply sum_congr rfl
  intro T ht
  have hu : (S ∪ T).card ≤ 2*d := by
    rw [two_mul]
    exact (card_union_le S T).trans (Nat.add_le_add (mem_filter.mp hs).2 (mem_filter.mp ht).2)
  rw [← mom _ hu, mul_sum]
  apply sum_congr rfl
  intro A _
  by_cases h : S ⊆ A <;> by_cases k : T ⊆ A <;> simp [h, k, union_subset_iff]
  ring

def TablePSD (d : ℕ) (y : Finset V → ℝ) : Prop :=
  ∀ a : Finset V → ℝ, 0 ≤ ∑ S ∈ levels V d, ∑ T ∈ levels V d, a S * a T * y (S ∪ T)

theorem positive_of_moments {d : ℕ} {w y : Finset V → ℝ}
    (mom : ∀ U : Finset V, U.card ≤ 2*d → (∑ A, if U ⊆ A then w A else 0) = y U)
    (hp : TablePSD d y) :
    ∀ f, Deg d f → 0 ≤ ∑ A, w A * (f A)^2 := by
  intro f hf
  obtain ⟨a, ha⟩ := coordinates hf
  simp_rw [ha]
  rw [quadratic mom]
  exact hp a

theorem positive {d : ℕ} {y : Finset V → ℝ} (hp : TablePSD d y) :
    ∀ f, Deg d f → 0 ≤ ∑ A, weight d y A * (f A)^2 :=
  positive_of_moments (fun U hu => (inversion d y U).trans (ite_eq_left hu)) hp

/-- Moments of the signed law multiplied by the cardinality minus a threshold. -/
def shifted (y : Finset V → ℝ) (t : ℝ) (S : Finset V) : ℝ :=
  (∑ i : V, y (insert i S)) - t * y S

theorem shifted_inversion {d : ℕ} (y : Finset V → ℝ) (t : ℝ)
    (S : Finset V) (hs : S.card + 1 ≤ 2*d) :
    (∑ A, if S ⊆ A then weight d y A * ((A.card : ℝ) - t) else 0) = shifted y t S := by
  have h (U : Finset V) (hu : U.card ≤ 2*d) :
      y U = ∑ A, if U ⊆ A then weight d y A else 0 :=
    ((inversion d y U).trans (ite_eq_left hu)).symm
  have hi (i : V) := h (insert i S) ((card_insert_le i S).trans hs)
  unfold shifted
  simp_rw [hi]
  rw [h S (by omega), sum_comm, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro A _
  by_cases ha : S ⊆ A
  · simp only [insert_subset_iff, ha, and_true, ite_true]
    rw [← sum_filter, show univ.filter (fun i => i ∈ A) = A by ext; simp, sum_const,
      nsmul_eq_mul]
    ring
  · simp [insert_subset_iff, ha]

/-- On the original domain, a second union-moment matrix supplies localization. -/
theorem table_localized {r m : ℕ} {y : Finset V → ℝ}
    (hr : 1 ≤ r) (hm : y ∅ = 1) (pos : TablePSD (2*r) y)
    (loc : TablePSD (2*r-1) (shifted y ((m:ℝ) + 2*r))) :
    Localized (weight (2*r) y) m r := by
  refine ⟨mass hm, positive pos, ?_⟩
  intro d f hd hf
  simp_rw [sub_sub]
  exact positive_of_moments
    (w := fun A => weight (2*r) y A * ((A.card:ℝ) - ((m:ℝ) + 2*r)))
    (fun U hu => shifted_inversion y _ U (by omega)) loc f (hf.up (by omega))

theorem interval_table {N r m : ℕ} {y : Finset (Fin N) → ℝ}
    (hr : 1 ≤ r) (lower : 2*r ≤ m) (hm : y ∅ = 1) (pos : TablePSD (2*r) y)
    (loc : TablePSD (2*r-1) (shifted y ((m:ℝ) + 2*r)))
    (hz : ∀ T : Finset (Fin N), HasProgression 3 T → T.card ≤ 2*(2*r) → y T = 0) :
    ∃ z : Finset (Fin N) → ℝ, (∑ i, z {i}) = (m:ℝ) ∧
      ∀ k : ℕ, 3 ≤ k → Layer z m r (HasProgression k) := by
  apply interval_transfer hr lower (table_localized hr hm pos loc)
  rintro A ⟨a,d,hd,h⟩
  apply sum_eq_zero
  intro T ht
  split
  next hat =>
    have hf : HasProgression 3 T := by
      refine ⟨a,d,hd,?_⟩
      intro i hi
      obtain ⟨v,hv,eq⟩ := h i hi
      exact ⟨v,hat hv,eq⟩
    rw [hz T hf (mem_filter.mp ht).2, mul_zero]
  next => rfl

/-- Exact layer on disjoint copies from order-2r union moments alone.
No signed law is assumed as input. -/
theorem table_layer (I : Type) [Fintype I] [DecidableEq I]
    {r m : ℕ} {p : ℝ} (bad : Finset V → Prop) (y : Finset V → ℝ)
    (hz : ∀ S, bad S → ∀ T : Finset V, S ⊆ T → T.card ≤ 2*(2*r) → y T = 0)
    (hm : y ∅ = 1) (pos : TablePSD (2*r) y)
    (mean : (∑ v : V, y {v}) = p * Fintype.card V)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hn : 1 ≤ Fintype.card V)
    (hr : 1 ≤ r) (budget : 128*(r:ℝ) ≤ 9*(Fintype.card I:ℝ)*p)
    (lower : 2*r ≤ m)
    (small : (m:ℝ) ≤ (Fintype.card I:ℝ)*p*Fintype.card V/4) :
    Layer (normalized (productWeight (I := I) (weight (2*r) y)) m r) m r (unionBad bad) :=
  product_layer I bad (support hz) (mass hm) (positive pos)
    ((cardinality (by omega : 1 ≤ 2*r) y).trans mean) hp hp' hn hr budget lower small

#print axioms inversion
#print axioms mass
#print axioms cardinality
#print axioms support
#print axioms coordinates
#print axioms quadratic
#print axioms positive_of_moments
#print axioms positive
#print axioms shifted_inversion
#print axioms table_localized
#print axioms interval_table
#print axioms table_layer
end BooleanExtension
