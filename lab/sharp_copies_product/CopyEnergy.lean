-- SPDX-License-Identifier: Apache-2.0
import CopyOrth

/-! Summing the centered energies and recovering the block mean. -/
noncomputable section
open Finset ExactLayer
set_option autoImplicit false
namespace CopyProduct
variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V]
variable {w : Finset V → ℝ} {D : ℕ} {S T : Finset I}
variable {g h : (I → Finset V) → ℝ}

def blockSum (F : Finset I → (I → Finset V) → ℝ) (s : Finset (Finset I))
    (x : I → Finset V) : ℝ := ∑ S ∈ s, F S x

omit [DecidableEq V] in
theorem expand_cross (F : Finset I → (I → Finset V) → ℝ) (s t : Finset (Finset I))
    (k : (I → Finset V) → ℝ) :
    ev w (fun x => k x * blockSum F s x * blockSum F t x) =
    ∑ S ∈ s, ∑ T ∈ t, ev w (fun x => k x * F S x * F T x) := by
  simp only [ev, blockSum, mul_sum, sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]

variable (F : Finset I → (I → Finset V) → ℝ)
variable (hF : ∀ S, Part w D S (F S))
include hF

theorem pythagoras (s : Finset (Finset I)) :
    energy w (blockSum F s) = ∑ S ∈ s, energy w (F S) := by
  have eq := expand_cross (w := w) F s s (fun _ => 1)
  simp only [one_mul] at eq
  simp only [energy, sq]
  rw [eq]
  apply sum_congr rfl
  intro S hS
  exact sum_eq_single_of_mem S hS (fun T _ h => orth (hF S) (hF T) (Ne.symm h))

def away (i : I) : Finset (Finset I) := univ.filter (fun S => i ∉ S)
def near (i : I) : Finset (Finset I) := univ.filter (fun S => i ∈ S)

theorem parts_orth (i : I) :
    ev w (fun x => blockSum F (away i) x * blockSum F (near i) x) = 0 := by
  have eq := expand_cross (w := w) F (away i) (near i) (fun _ => 1)
  simp only [one_mul] at eq
  rw [eq]
  refine sum_eq_zero fun S hS => sum_eq_zero fun T hT => orth (hF S) (hF T) ?_
  rintro rfl
  exact (mem_filter.mp hS).2 (mem_filter.mp hT).2

theorem parts_mean (i : I) (hm : ∑ A, w A = 1) (μ : ℝ)
    (hμ : (∑ A, w A * (A.card : ℝ)) = μ) :
    ev w (fun x => ((x i).card : ℝ) * (blockSum F (away i) x)^2) =
      μ * energy w (blockSum F (away i)) := by
  have hzero : ev w (fun x => (((x i).card : ℝ) - μ) * blockSum F (away i) x *
        blockSum F (away i) x) = 0 := by
    rw [expand_cross]
    apply sum_eq_zero
    intro S hS
    apply sum_eq_zero
    intro T hT
    refine orth_core i (fun A => A.card - μ) ?_ (hF S) (hF T)
    intro f t _ hf ht
    simp only [hf (mem_filter.mp hS).2, ht (mem_filter.mp hT).2, mul_one,
      mul_sub, sum_sub_distrib, ← sum_mul, hμ, hm, one_mul, sub_self]
  apply sub_eq_zero.mp
  rw [← hzero]
  simp only [energy, ev, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intros
  ring

theorem pieces_energy (i : I) :
    energy w (blockSum F (away i)) + energy w (blockSum F (near i)) =
      energy w (blockSum F univ) := by
  rw [pythagoras F hF, pythagoras F hF, pythagoras F hF, add_comm]
  exact sum_filter_add_sum_filter_not _ (fun S => i ∈ S) _

theorem centered_bound
    (hs : ∀ S, D < S.card → ∀ x, F S x = 0)
    (hp : ∀ S, 0 ≤ energy w (F S)) :
    ∑ i : I, energy w (blockSum F (near i)) ≤ D * energy w (blockSum F univ) := by
  simp_rw [pythagoras F hF]
  unfold near
  simp_rw [sum_filter]
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro S _
  rw [← sum_filter, show univ.filter (fun i => i ∈ S) = S by ext; simp,
      sum_const, nsmul_eq_mul]
  by_cases h : S.card ≤ D
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (hp S)
  · simp [energy, ev, hs S (Nat.lt_of_not_ge h)]

omit hF [DecidableEq V] [Fintype V] in
theorem pieces_add (i : I) (x : I → Finset V) :
    blockSum F (away i) x + blockSum F (near i) x = blockSum F univ x := by
  rw [add_comm]
  exact sum_filter_add_sum_filter_not _ (fun S => i ∈ S) _

#print axioms parts_mean
#print axioms centered_bound
end CopyProduct
