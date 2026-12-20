import Transfer
import TraceSeven

/- Integer forms of the two estimates in the skew calculation.
   The character cancellation and the change of variables are paper lemmas. -/
namespace Erdos142.TraceForm
open Erdos142.M03_2D_AlmostPeriodMassTransfer
open Erdos142.M04_F7n_SkewSymmetryAnnihilation

private theorem pair_estimate (b c x y : Int)
    (h₁ : b ≤ c) (h₂ : -b ≤ c) :
    2 * (b * (x * y)) ≤ c * (x * x) + c * (y * y) := by
  have hc : 0 ≤ c := by omega
  rcases Int.le_total 0 (x*y) with h|h
  · have ha := Int.mul_le_mul_of_nonneg_right h₁ h
    have hb := Int.mul_nonneg hc (int_sq_nonneg (x-y))
    grind
  · have ha := Int.mul_le_mul_of_nonneg_right h₂ (show 0 ≤ -(x*y) by omega)
    have hb := Int.mul_nonneg hc (int_sq_nonneg (x+y))
    grind

/-- An absolute row bound for a symmetric majorant controls the quadratic form. -/
theorem row_bound (m : Nat) (v : Nat → Int) (G E : Nat → Nat → Int) (L : Int)
    (hs : ∀ i j, i < m → j < m → E i j = E j i)
    (hb : ∀ i j, i < m → j < m → G i j ≤ E i j ∧ -G i j ≤ E i j)
    (hr : ∀ i, i < m → intFinSum (E i) m ≤ L) :
    intFinSum (fun i => intFinSum (fun j => G i j * (v i * v j)) m) m ≤
      L * intFinSum (fun i => v i * v i) m := by
  let R := fun i j => E i j * (v i * v i)
  have h : 2 * intFinSum (fun i => intFinSum (fun j => G i j * (v i * v j)) m) m ≤
      intFinSum (fun i => intFinSum (fun j => R i j + R j i) m) m := by
    rw [← intFinSum_mul_left]
    apply intFinSum_mono
    intro i hi
    rw [← intFinSum_mul_left]
    apply intFinSum_mono
    intro j hj
    unfold R
    rw [← hs i j hi hj]
    exact pair_estimate _ _ _ _ (hb i j hi hj).1 (hb i j hi hj).2
  have u : intFinSum (fun i => intFinSum (R i) m) m ≤
      L * intFinSum (fun i => v i * v i) m := by
    rw [← intFinSum_mul_left]
    apply intFinSum_mono
    intro i hi
    unfold R
    rw [intFinSum_mul_right]
    exact Int.mul_le_mul_of_nonneg_right (hr i hi) (int_sq_nonneg _)
  simp only [intFinSum_add] at h
  rw [← intFinSum_swap R m m] at h
  have u' : intFinSum (fun i => intFinSum (fun j => R i j) m) m ≤
      L * intFinSum (fun i => v i * v i) m := u
  omega

/-- The seven-slot trace form. G is supplied by the orthogonality calculation.
    The matrix bound is required entry by entry, before inserting the weights. -/
theorem trace_form_seven (m : Nat) (v : Nat → Int) (u : Nat → Cyc7)
    (G E : Nat → Nat → Int) (L : Int)
    (hs : ∀ i j, i < m → j < m → E i j = E j i)
    (hb : ∀ i j, i < m → j < m → G i j ≤ E i j ∧ -G i j ≤ E i j)
    (hr : ∀ i, i < m → intFinSum (E i) m ≤ L)
    (he : intFinSum (fun i => gnorm7 (u i)) m =
      intFinSum (fun i => intFinSum (fun j => G i j * (v i * v j)) m) m) :
    let S := intFinSum (fun i => v i * c7Trace (u i)) m
    let V := intFinSum (fun i => v i * v i) m
    S * S ≤ 6 * L * (V * V) := by
  intro S V
  have cs := int_cs_2d (fun i _ => v i) (fun i _ => c7Trace (u i)) m 1
  simp only [intFinSum, Int.zero_add] at cs
  have ht : intFinSum (fun i => c7Trace (u i) * c7Trace (u i)) m ≤ 6 * (L * V) := by
    have h := intFinSum_mono m (fun i _ => cyc7_trace_sq_le_6_gnorm7 (u i))
    rw [intFinSum_mul_left, he] at h
    exact Int.le_trans h (Int.mul_le_mul_of_nonneg_left (row_bound m v G E L hs hb hr) (by decide))
  have hv : 0 ≤ V := intFinSum_nonneg m (fun _ _ => int_sq_nonneg _)
  exact Int.le_trans cs (Int.le_trans (Int.mul_le_mul_of_nonneg_left ht hv)
    (Int.le_of_eq (by ac_rfl)))

end Erdos142.TraceForm
#print axioms Erdos142.TraceForm.row_bound
#print axioms Erdos142.TraceForm.trace_form_seven
