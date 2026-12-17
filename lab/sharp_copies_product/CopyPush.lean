-- SPDX-License-Identifier: Apache-2.0
import CopyDefs
import CopyPair

/-! Push the tuple weights to the actual Boolean cube, retaining all forbidden sets. -/
noncomputable section
open Finset ExactLayer
set_option autoImplicit false
namespace CopyProduct
variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V]
variable {w : Finset V → ℝ} {D : ℕ} {S T : Finset I}
variable {g h : (I → Finset V) → ℝ}

def productWeight (w : Finset V → ℝ) (A : Finset (I × V)) : ℝ :=
  ∑ x : I → Finset V, if pack x = A then wt w x else 0

theorem push (f : Finset (I × V) → ℝ) :
    ∑ A, productWeight w A * f A = ev w (fun x => f (pack x)) := by
  simp only [productWeight, sum_mul]
  rw [sum_comm]
  unfold ev
  apply sum_congr rfl
  intro x _
  simp

theorem unit_mass (I : Type) [DecidableEq I] [Fintype I] (hm : ∑ A, w A = 1) :
    ∑ A : Finset (I × V), productWeight w A = 1 := by
  have h := push (w := w) (fun _ : Finset (I × V) => 1)
  simp only [mul_one, ev, wt] at h
  rw [h, ← Fintype.prod_sum (fun (_ : I) A => w A)]
  simp [hm]

omit [DecidableEq I] in
theorem card_count (x : I → Finset V) :
    ((pack x).card : ℝ) = ∑ i, count i x := by
  have he (y : Finset V) : (∑ v : V, if v ∈ y then (1:ℝ) else 0) = (y.card : ℝ) := by
    rw [← sum_filter, show univ.filter (fun v => v ∈ y) = y by ext; simp]
    simp
  have hh : ((pack x).card : ℝ) =
      ∑ t : I × V, if t.2 ∈ x t.1 then (1:ℝ) else 0 := by
    rw [← sum_filter]
    simp [pack]
  rw [hh, Fintype.sum_prod_type]
  exact sum_congr rfl (fun i _ => he (x i))

def sliceAt (S : Finset (I × V)) (i : I) : Finset V :=
  univ.filter fun v => (i,v) ∈ S

def unionBad (bad : Finset V → Prop) (S : Finset (I × V)) : Prop :=
  ∃ i, bad (sliceAt S i)

theorem forbidden {bad : Finset V → Prop}
    (hb : ∀ S, bad S → ∀ A, S ⊆ A → w A = 0)
    (S : Finset (I × V)) (hs : unionBad bad S) (A : Finset (I × V))
    (hsa : S ⊆ A) : productWeight w A = 0 := by
  obtain ⟨i,hi⟩ := hs
  apply sum_eq_zero
  intro x _
  split
  next h =>
    subst A
    apply prod_eq_zero (mem_univ i)
    apply hb _ hi
    intro v hv
    exact (mem_pack x i v).mp (hsa (mem_filter.mp hv).2)
  next => rfl

#print axioms push
#print axioms unit_mass
#print axioms forbidden
end CopyProduct
