-- SPDX-License-Identifier: Apache-2.0
import Window
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic

set_option autoImplicit false
open Finset
noncomputable section
namespace BernoulliLayers

variable {B : ℕ} {p : ℝ}
abbrev Cube (B : ℕ) := Fin B → Bool
def bit (b : Bool) : ℝ := if b then 1 else 0
def mu (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p
def σ (p : ℝ) := Real.sqrt (p*(1-p))
def z (p : ℝ) (b : Bool) := (bit b - p)/σ p
def Z (p : ℝ) (S : Finset (Fin B)) (x : Cube B) := ∏ i ∈ S, z p (x i)
def mass (p : ℝ) (x : Cube B) := ∏ i, mu p (x i)
def X (x : Cube B) := ∑ i, bit (x i)
def dot (p : ℝ) (f g : Cube B → ℝ) := ∑ x, mass p x * f x * g x
def layer (B j : ℕ) := powersetCard j (univ : Finset (Fin B))
def A (B : ℕ) (p : ℝ) (j : ℕ) (x : Cube B) := ∑ S ∈ layer B j, Z p S x
def e (B : ℕ) (p : ℝ) (j : ℕ) (x : Cube B) := A B p j x / √(B.choose j : ℝ)

theorem variance (hp : 0 < p) (hq : p < 1) : 0 < σ p ∧ σ p ^ 2 = p*(1-p) :=
  ⟨Real.sqrt_pos.mpr (mul_pos hp (sub_pos.mpr hq)), Real.sq_sqrt (mul_pos hp (sub_pos.mpr hq)).le⟩

theorem moments (hp : 0 < p) (hq : p < 1) :
    (∑ b : Bool, mu p b) = 1 ∧ (∑ b : Bool, mu p b * z p b) = 0 ∧
    (∑ b : Bool, mu p b * z p b * z p b) = 1 := by
  obtain ⟨hs,hs2⟩ := variance hp hq
  simp only [Fintype.sum_bool, mu, z, bit, Bool.false_eq_true, ite_false, ite_true]
  refine ⟨by ring, by field_simp; ring, ?_⟩
  field_simp
  nlinarith only [hs2]

theorem local_mul (hp : 0 < p) (hq : p < 1) (b : Bool) :
    bit b = p + σ p * z p b ∧ bit b * z p b = σ p + (1-p)*z p b := by
  obtain ⟨hs,hs2⟩ := variance hp hq
  cases b <;> simp [z,bit] <;> constructor <;> field_simp <;> nlinarith only [hs2]

theorem gram (hp : 0 < p) (hq : p < 1) (S T : Finset (Fin B)) :
    dot p (Z p S) (Z p T) = if S = T then 1 else 0 := by
  obtain ⟨h0,h1,h2⟩ := moments hp hq
  let f (i : Fin B) (b : Bool) := mu p b * (if i ∈ S then z p b else 1) *
      (if i ∈ T then z p b else 1)
  have h : dot p (Z p S) (Z p T) = ∏ i, ∑ b : Bool, f i b := by
    rw [Fintype.prod_sum (κ := fun _ => Bool) f]
    simp only [dot, f, prod_mul_distrib, prod_ite_mem, univ_inter, Z, mass]
  rw [h]
  by_cases hST : S = T
  · subst T
    rw [ite_eq_left rfl]
    apply prod_eq_one
    intro i _
    by_cases hi : i ∈ S <;> simp only [f, hi, ite_true, ite_false, mul_one, h0, h2]
  · rw [ite_eq_right hST]
    have ex : ∃ i, ¬(i ∈ S ↔ i ∈ T) := by
      by_contra! hn
      exact hST (Finset.ext hn)
    obtain ⟨i, hi⟩ := ex
    apply prod_eq_zero (mem_univ i)
    by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp_all [f]

theorem proj (hp : 0 < p) (hq : p < 1) (S : Finset (Fin B)) (k : ℕ) :
    dot p (Z p S) (A B p k) = if S.card = k then 1 else 0 := by
  have h : dot p (Z p S) (A B p k) = ∑ T ∈ layer B k, dot p (Z p S) (Z p T) := by
    unfold dot A
    simp only [mul_sum]
    rw [sum_comm]
  rw [h]
  simp only [gram hp hq, sum_ite_eq, layer, mem_powersetCard, subset_univ, true_and]

theorem mul_move (hp : 0 < p) (hq : p < 1) (S : Finset (Fin B)) (i : Fin B) (x : Cube B) :
    bit (x i) * Z p S x =
    if i ∈ S then σ p * Z p (S.erase i) x + (1-p)*Z p S x
    else p*Z p S x + σ p*Z p (insert i S) x := by
  by_cases hi : i ∈ S
  · have hz : Z p S x = z p (x i) * Z p (S.erase i) x :=
      (mul_prod_erase S (fun j => z p (x j)) hi).symm
    rw [ite_eq_left hi, hz, ← mul_assoc, (local_mul hp hq (x i)).2]
    ring
  · have hz : Z p (insert i S) x = z p (x i) * Z p S x := prod_insert hi
    rw [ite_eq_right hi, hz, (local_mul hp hq (x i)).1]
    ring

theorem layers_card (B j : ℕ) : (layer B j).card = B.choose j := by
  simp [layer]

#print axioms gram
#print axioms local_mul
#print axioms mul_move
end BernoulliLayers
