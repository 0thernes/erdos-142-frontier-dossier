-- SPDX-License-Identifier: Apache-2.0
import Basis
set_option autoImplicit false
open Finset
noncomputable section
namespace BernoulliLayers
variable {B : ℕ} {p : ℝ}

theorem dot_sum {ι : Type} (p : ℝ) (s : Finset ι) (f : ι → Cube B → ℝ) (g : Cube B → ℝ) :
    dot p (fun x => ∑ i ∈ s, f i x) g = ∑ i ∈ s, dot p (f i) g := by
  unfold dot
  simp only [mul_sum, sum_mul]
  rw [sum_comm]

theorem dot_add (p a b : ℝ) (f g h : Cube B → ℝ) :
    dot p (fun x => a*f x + b*g x) h = a * dot p f h + b * dot p g h := by
  unfold dot
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun x _ => by ring

theorem dot_scale (p a b : ℝ) (f g : Cube B → ℝ) :
    dot p (fun x => f x / a) (fun x => g x / b) = dot p f g / (a*b) := by
  unfold dot
  rw [div_eq_mul_inv, sum_mul]
  exact sum_congr rfl fun x _ => by ring

theorem orthogonal (hp : 0 < p) (hq : p < 1) {j : ℕ} (h : j ≤ B) (k : ℕ) :
    dot p (e B p j) (e B p k) = if j = k then 1 else 0 := by
  have hh : dot p (A B p j) (A B p k) = (B.choose j : ℝ) * (if j = k then 1 else 0) := by
    rw [show A B p j = (fun x => ∑ S ∈ layer B j, Z p S x) from rfl,
      dot_sum p _ (Z p), ← layers_card, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun S hS => ?_
    rw [proj hp hq, (mem_powersetCard.mp hS).2]
  unfold e
  rw [dot_scale, hh]
  by_cases he : j = k
  · subst k
    have hj : (0:ℝ) < B.choose j := by exact_mod_cast Nat.choose_pos h
    rw [ite_eq_left rfl, mul_one, Real.mul_self_sqrt hj.le, div_self hj.ne']
  · simp [he]

theorem raw (hp : 0 < p) (hq : p < 1) {j k : ℕ} (hjk : j ≤ k) :
    dot p (fun x => X x * A B p j x) (A B p k) =
      (B.choose j : ℝ) * (j*((1-p)*(if j = k then 1 else 0)) +
        ((B:ℝ)-j)*(p*(if j = k then 1 else 0) + σ p * (if j+1 = k then 1 else 0))) := by
  have h : (fun x => X x * A B p j x) =
      (fun x => ∑ S ∈ layer B j, ∑ i, bit (x i) * Z p S x) := by
    funext x
    simp only [X, A, mul_sum, sum_mul]
  rw [h, dot_sum p _ (fun S x => ∑ i, bit (x i) * Z p S x),
      ← layers_card, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun S hS => ?_
  have hj := (mem_powersetCard.mp hS).2
  let a := (1-p)*(if j = k then (1:ℝ) else 0)
  let b := p*(if j = k then (1:ℝ) else 0) + σ p * (if j+1 = k then 1 else 0)
  rw [dot_sum p _ (fun i x => bit (x i) * Z p S x)]
  trans ∑ i : Fin B, ((if i ∈ S then a-b else 0) + b)
  · refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · have hlt : (S.erase i).card ≠ k :=
        ne_of_lt ((card_erase_lt_of_mem hi).trans_le (hj ▸ hjk : S.card ≤ k))
      have hm : (fun x => bit (x i) * Z p S x) =
          (fun x => σ p * Z p (S.erase i) x + (1-p)*Z p S x) :=
        funext fun x => by rw [mul_move hp hq, ite_eq_left hi]
      rw [hm, dot_add, proj hp hq, proj hp hq, hj, ite_eq_right hlt, ite_eq_left hi]
      dsimp [a]
      ring
    · have hm : (fun x => bit (x i) * Z p S x) =
          (fun x => p * Z p S x + σ p * Z p (insert i S) x) :=
        funext fun x => by rw [mul_move hp hq, ite_eq_right hi]
      rw [hm, dot_add, proj hp hq, proj hp hq, card_insert_of_notMem hi, hj,
        ite_eq_right hi, zero_add]
  · rw [sum_add_distrib, sum_ite_mem _ _ (fun _ => a-b), univ_inter, sum_const,
      sum_const, hj, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
    change (j:ℝ)*(a-b) + B*b = j*a + ((B:ℝ)-j)*b
    ring

#print axioms orthogonal
#print axioms raw
end BernoulliLayers
