-- SPDX-License-Identifier: Apache-2.0
import CopyDefs
import Mathlib.Analysis.Matrix.Order

/-! Positivity on the full span of tensor products with bounded degree in every factor.
No sign assumption on the Boolean weights is used. -/

noncomputable section
open Finset ExactLayer Matrix
set_option autoImplicit false
namespace CopyProduct

private theorem as_sum {I V : Type} [DecidableEq V] [Fintype I] {D : ℕ}
    {g : (I → Finset V) → ℝ} (hg : Span D g) :
    ∃ (J : Type) (_ : Fintype J) (a : J → ℝ) (F : J → I → Finset V → ℝ),
      (∀ j i, Deg D (F j i)) ∧ ∀ x, g x = ∑ j, a j * tensor (F j) x := by
  induction hg with
  | pure f hf =>
    exact ⟨Unit, inferInstance, fun _ => 1, fun _ => f, fun _ => hf, by simp⟩
  | add _ _ ih ik =>
    obtain ⟨J, tJ, a, F, hF, h⟩ := ih
    obtain ⟨K, tK, b, G, hG, k⟩ := ik
    refine ⟨J ⊕ K, inferInstance, Sum.elim a b, Sum.elim F G, ?_, ?_⟩
    · rintro (j|j)
      · exact hF j
      · exact hG j
    · intro x
      rw [Fintype.sum_sum_type]
      exact congrArg₂ (· + ·) (h x) (k x)
  | scale c _ ih =>
    obtain ⟨J, tJ, a, F, hF, h⟩ := ih
    refine ⟨J, tJ, fun j => c * a j, F, hF, ?_⟩
    intro x
    simp only [h, mul_sum, mul_assoc]

private def blockGram {Y J : Type} [Fintype Y] (w : Y → ℝ) (F : J → Y → ℝ) :
    Matrix J J ℝ := Matrix.of fun j k => ∑ y, w y * F j y * F k y

private theorem gram_value {Y J : Type} [Fintype Y] [Fintype J] (w : Y → ℝ)
    (F : J → Y → ℝ) (a : J → ℝ) :
    star a ⬝ᵥ (blockGram w F *ᵥ a) = ∑ y, w y * (∑ j, a j * F j y)^2 := by
  simp only [blockGram, dotProduct, mulVec, Matrix.of_apply, Pi.star_apply, star_trivial]
  simp_rw [pow_two, sum_mul, mul_sum]
  rw [sum_comm (s := univ) (t := univ) (f := fun y j =>
    ∑ k, w y * (a j * F j y * (a k * F k y)))]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun k _ => ?_
  ring

private theorem schur_family {I J : Type} [Fintype J] (s : Finset I)
    (G : I → Matrix J J ℝ) (h : ∀ i, (G i).PosSemidef) :
    (Matrix.of fun j k => ∏ i ∈ s, G i j k).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · exact Matrix.IsHermitian.ext fun j k => by simp
    · intro a
      simp only [Matrix.of_apply, prod_empty, dotProduct, mulVec, Pi.star_apply,
        star_trivial, one_mul, ← sum_mul]
      exact mul_self_nonneg _
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i).hadamard ih

theorem span_psd {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V]
    {D : ℕ} {w : Finset V → ℝ}
    (hp : ∀ f, Deg D f → 0 ≤ ∑ A, w A * (f A)^2)
    {g : (I → Finset V) → ℝ} (hg : Span D g) :
    0 ≤ ev w (fun x => (g x)^2) := by
  obtain ⟨J, tJ, a, F, hF, hex⟩ := as_sum hg
  let G : I → Matrix J J ℝ := fun i => blockGram w (fun j => F j i)
  have hG (i : I) : (G i).PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · apply Matrix.IsHermitian.ext
      intro j k
      simp only [G, blockGram, Matrix.of_apply, star_trivial]
      exact sum_congr rfl fun A _ => by ring
    · intro b
      unfold G
      rw [gram_value]
      exact hp _ (Deg.sum univ (fun j A => b j * F j i A)
        fun j _ => Deg.scale _ (hF j i))
  have e : blockGram (wt w) (fun j => tensor (F j)) =
      Matrix.of (fun j k => ∏ i, G i j k) := by
    ext j k
    simp only [G, blockGram, Matrix.of_apply, wt, tensor, ← prod_mul_distrib]
    exact (Fintype.prod_sum (fun (i : I) (A : Finset V) => w A * F j i A * F k i A)).symm
  have hs : (blockGram (wt w) (fun j => tensor (F j))).PosSemidef :=
    e.symm ▸ schur_family univ G hG
  have hx := hs.dotProduct_mulVec_nonneg a
  rw [gram_value] at hx
  simpa only [ev, hex] using hx

#print axioms span_psd
end CopyProduct
