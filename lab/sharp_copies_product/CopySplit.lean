-- SPDX-License-Identifier: Apache-2.0
import CopyDefs
import Mathlib.Tactic.Convert

/-! Expansion of a Boolean polynomial into centered tensor layers. -/
noncomputable section
open Finset ExactLayer
set_option autoImplicit false
namespace CopyProduct
variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V]
variable {w : Finset V → ℝ} {D : ℕ}

/-- Keep the support of each term until the final grouping by support. -/
private inductive Expansion (w : Finset V → ℝ) (d : ℕ) : ((I → Finset V) → ℝ) → Prop
| pure (S : Finset I) (hs : S.card ≤ d) (f : I → Finset V → ℝ)
    (h : ∀ i, Deg d (f i)) (hc : ∀ i ∈ S, ∑ A, w A * f i A = 0)
    (ho : ∀ i ∉ S, ∀ A, f i A = 1) : Expansion w d (tensor f)
| add {g h} : Expansion w d g → Expansion w d h → Expansion w d (fun x => g x + h x)
| scale {g} (c : ℝ) : Expansion w d g → Expansion w d (fun x => c * g x)

omit [Fintype V] in
private theorem deg_const (c : ℝ) : Deg D (fun _ : Finset V => c) := by
  simpa using (Deg.mono (∅ : Finset V) c).up (show (∅ : Finset V).card ≤ D by simp)

omit [DecidableEq I] in
private theorem Expansion.raise {g : (I → Finset V) → ℝ} (h : Expansion w D g)
    {e : ℕ} (he : D ≤ e) : Expansion w e g := by
  induction h with
  | pure S hs f hd hc ho => exact .pure S (hs.trans he) f (fun i => (hd i).up he) hc ho
  | add _ _ ih jh => exact .add ih jh
  | scale c _ ih => exact .scale c ih

omit [DecidableEq V] [Fintype V] in
private theorem tensor_put (f : I → Finset V → ℝ) (i : I) (u : Finset V → ℝ)
    (x : I → Finset V) :
    tensor (Function.update f i u) x = u (x i) * ∏ j ∈ univ.erase i, f j (x j) := by
  unfold tensor
  rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self]
  congr 1
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

private theorem Expansion.coord (hm : ∑ A, w A = 1) (i : I) (v : V)
    {g : (I → Finset V) → ℝ} (hg : Expansion w D g) :
    Expansion w (D+1) (fun x => if v ∈ x i then g x else 0) := by
  induction hg with
  | add h k ih jh =>
    convert Expansion.add ih jh using 1
    funext x
    split <;> simp
  | scale c h ih =>
    convert Expansion.scale c ih using 1
    funext x
    split <;> simp
  | pure S hs f hd hc ho =>
    let z : Finset V → ℝ := fun A => if v ∈ A then f i A else 0
    let c := ∑ A, w A * z A
    let u : Finset V → ℝ := fun _ => 1
    let t : Finset V → ℝ := fun A => z A + -c
    have ht : ∑ A, w A * t A = 0 := by
      simp only [t, mul_add, sum_add_distrib, ← sum_mul, hm, one_mul]
      exact add_neg_cancel c
    have hz : Deg (D+1) z := Deg.coord v (hd i)
    have htdeg : Deg (D+1) t := .add hz (deg_const (-c))
    have h0 : Expansion w (D+1) (tensor (Function.update f i u)) := by
      refine .pure (S.erase i) (le_trans card_erase_le (by omega)) _ ?_ ?_ ?_
      · intro j
        by_cases hj : j = i
        · subst j
          rw [Function.update_self]
          exact deg_const 1
        · rw [Function.update_of_ne hj]
          exact (hd j).up (by omega)
      · intro j hj
        simp only [Function.update_of_ne (mem_erase.mp hj).1]
        exact hc j (mem_erase.mp hj).2
      · intro j hj A
        by_cases hji : j = i
        · subst j
          rw [Function.update_self]
        · rw [Function.update_of_ne hji]
          exact ho j (fun h => hj (mem_erase.mpr ⟨hji,h⟩)) A
    have h1 : Expansion w (D+1) (tensor (Function.update f i t)) := by
      refine .pure (insert i S) ((card_insert_le _ _).trans (by omega)) _ ?_ ?_ ?_
      · intro j
        by_cases hj : j = i
        · subst j
          rw [Function.update_self]
          exact htdeg
        · rw [Function.update_of_ne hj]
          exact (hd j).up (by omega)
      · intro j hj
        by_cases hji : j = i
        · subst j
          simp only [Function.update_self]
          exact ht
        · simp only [Function.update_of_ne hji]
          exact hc j ((mem_insert.mp hj).resolve_left hji)
      · intro j hj A
        have hji : j ≠ i := fun h => hj (mem_insert.mpr (.inl h))
        rw [Function.update_of_ne hji]
        exact ho j (fun h => hj (mem_insert.mpr (.inr h))) A
    convert Expansion.add (Expansion.scale c h0) h1 using 1
    funext x
    rw [tensor_put, tensor_put]
    unfold tensor
    rw [← mul_prod_erase _ _ (mem_univ i)]
    dsimp only [u,t,z]
    split <;> ring

private theorem expand_mono (hm : ∑ A, w A = 1) (S : Finset (I × V)) (a : ℝ) :
    Expansion w S.card (fun x : I → Finset V => if S ⊆ pack x then a else 0) := by
  induction S using Finset.induction_on with
  | empty =>
    have e : Expansion w 0 (tensor (fun (_ : I) (_ : Finset V) => (1 : ℝ))) :=
      .pure ∅ (by simp) _ (fun _ => deg_const 1) (by simp) (by simp)
    simpa [tensor] using Expansion.scale a e
  | @insert p S hp ih =>
    obtain ⟨i,v⟩ := p
    rw [card_insert_of_notMem hp]
    convert Expansion.coord hm i v ih using 1
    funext x
    simp only [insert_subset_iff, mem_pack]
    by_cases h : v ∈ x i <;> simp [h]

private theorem Expansion.group {g : (I → Finset V) → ℝ} (hg : Expansion w D g) :
    ∃ F : Finset I → (I → Finset V) → ℝ, (∀ S, Part w D S (F S)) ∧
      (∀ S, D < S.card → ∀ x, F S x = 0) ∧ (∀ x, g x = ∑ S, F S x) := by
  induction hg with
  | pure S hs f hd hc ho =>
    refine ⟨fun T x => if T = S then tensor f x else 0, ?_, ?_, ?_⟩
    · intro T
      by_cases he : T = S
      · subst T
        simp only [ite_true]
        exact .pure f hd hc ho
      · simp only [ite_eq_right he]
        exact .zero
    · intro T hT x
      exact ite_eq_right (fun h => by subst T; omega)
    · intro x
      simp
  | add h k ih jh =>
    obtain ⟨F,hF,hD,hE⟩ := ih
    obtain ⟨G,hG,hB,hA⟩ := jh
    refine ⟨fun S x => F S x + G S x, fun S => .add (hF S) (hG S), ?_, ?_⟩
    · intro S hs x
      simp only [hD S hs, hB S hs, add_zero]
    · intro x
      simp only [sum_add_distrib, hE, hA]
  | scale c h ih =>
    obtain ⟨F,hF,hD,hE⟩ := ih
    refine ⟨fun S x => c * F S x, fun S => .scale c (hF S), ?_, ?_⟩
    · intro S hs x
      simp only [hD S hs, mul_zero]
    · intro x
      simp only [← mul_sum, hE]

/-- Group a polynomial into layers with centered factors exactly on S.
The bound is on the number of active blocks, including repeated coordinates. -/
theorem split_deg (hm : ∑ A, w A = 1) {g : Finset (I × V) → ℝ}
    (hg : Deg D g) :
    ∃ F : Finset I → (I → Finset V) → ℝ, (∀ S, Part w D S (F S)) ∧
      (∀ S, D < S.card → ∀ x, F S x = 0) ∧ (∀ x, g (pack x) = ∑ S, F S x) := by
  suffices e : Expansion w D (fun x => g (pack x)) from e.group
  induction hg with
  | mono S a => exact expand_mono hm S a
  | up _ he ih => exact ih.raise he
  | add _ _ ih jh => exact .add ih jh
  | scale c _ ih => exact .scale c ih
  | coord p _ ih =>
    obtain ⟨i,v⟩ := p
    simp only [mem_pack]
    exact ih.coord hm i v

#print axioms split_deg
end CopyProduct
