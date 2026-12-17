-- SPDX-License-Identifier: Apache-2.0
import CopyDefs

/-! Complementary quadratic forms for the count in one block of a signed product. -/
noncomputable section
open Finset ExactLayer
set_option autoImplicit false
namespace CopyProduct

def count {I V : Type} (i : I) (x : I → Finset V) : ℝ := (x i).card

variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype I]
    {D : ℕ} {g : (I → Finset V) → ℝ}

omit [DecidableEq I] in
private theorem higherSpan (hg : Span D g) : Span (D+1) g := by
  induction hg with
  | pure f h => exact Span.pure f (fun j => (h j).up (Nat.le_succ D))
  | add _ _ ih ik => exact Span.add ih ik
  | scale c _ ih => exact Span.scale c ih

/-- Multiplication by a single Boolean bit costs one degree in its block. -/
private theorem bitSpan (hg : Span D g) (i : I) (v : V) :
    Span (D+1) (fun x => if v ∈ x i then g x else 0) := by
  induction hg with
  | pure f h =>
    let t := Function.update f i (fun A => if v ∈ A then f i A else 0)
    have ht : ∀ j, Deg (D+1) (t j) := by
      intro j
      by_cases e : j = i
      · subst j
        simp only [t, Function.update_self]
        exact Deg.coord v (h i)
      · simp only [t, Function.update_of_ne e]
        exact (h j).up (Nat.le_succ D)
    have he : (fun x => if v ∈ x i then tensor f x else 0) = tensor t := by
      funext x
      unfold tensor
      rw [← mul_prod_erase _ (fun j => f j (x j)) (mem_univ i),
          ← mul_prod_erase _ (fun j => t j (x j)) (mem_univ i)]
      have hr : (∏ j ∈ univ.erase i, t j (x j)) = ∏ j ∈ univ.erase i, f j (x j) := by
        apply prod_congr rfl
        intro j hj
        simp only [t, Function.update_of_ne (mem_erase.mp hj).1]
      rw [hr]
      by_cases hv : v ∈ x i <;> simp [t, hv]
    rw [he]
    exact Span.pure t ht
  | @add a b _ _ ih ik =>
    have he : (fun x => if v ∈ x i then a x + b x else 0) =
        fun x => (if v ∈ x i then a x else 0) + (if v ∈ x i then b x else 0) := by
      funext x
      by_cases hv : v ∈ x i <;> simp [hv]
    rw [he]
    exact Span.add ih ik
  | @scale a c _ ih =>
    have he : (fun x => if v ∈ x i then c * a x else 0) =
        fun x => c * (if v ∈ x i then a x else 0) := by
      funext x
      by_cases hv : v ∈ x i <;> simp [hv]
    rw [he]
    exact Span.scale c ih

variable [Fintype V] {w : Finset V → ℝ}

/-- Signed weights are permitted. Apply positivity to the two masked squares,
then sum the resulting bounds over the vertices of this block. -/
private theorem count_bounds
    (psd : ∀ h : (I → Finset V) → ℝ, Span (D+1) h → 0 ≤ ev w (fun x => (h x)^2))
    (i : I) (hg : Span D g) :
    0 ≤ ev w (fun x => count i x * (g x)^2) ∧
    ev w (fun x => count i x * (g x)^2) ≤
      (Fintype.card V : ℝ) * ev w (fun x => (g x)^2) := by
  let b (v : V) (x : I → Finset V) := if v ∈ x i then g x else 0
  have hb (v : V) : Span (D+1) (b v) := bitSpan hg i v
  have hle (v : V) : ev w (fun x => (b v x)^2) ≤ ev w (fun x => (g x)^2) := by
    apply sub_nonneg.mp
    refine (psd _ (Span.add (higherSpan hg) (Span.scale (-1) (hb v)))).trans (le_of_eq ?_)
    unfold ev
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    by_cases hv : v ∈ x i <;> simp [b, hv]
  have he : ev w (fun x => count i x * (g x)^2) =
      ∑ v, ev w (fun x => (b v x)^2) := by
    unfold ev
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [← mul_sum]
    have hsq (v : V) : (b v x)^2 = if v ∈ x i then (g x)^2 else 0 := by
      by_cases hv : v ∈ x i <;> simp [b, hv]
    simp_rw [hsq]
    rw [← sum_filter, show univ.filter (fun v => v ∈ x i) = x i by ext; simp,
        sum_const, nsmul_eq_mul]
    rfl
  rw [he]
  refine ⟨sum_nonneg (fun v _ => psd _ (hb v)), ?_⟩
  simpa only [sum_const, card_univ, nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun v _ => hle v)

omit [DecidableEq V] in
private theorem ev_expand (w : Finset V → ℝ) (z u v : (I → Finset V) → ℝ) (a b : ℝ) :
    ev w (fun x => z x * (a * u x + b * v x)^2) =
    a^2 * ev w (fun x => z x * (u x)^2) +
    2*a*b * ev w (fun x => z x * (u x * v x)) +
    b^2 * ev w (fun x => z x * (v x)^2) := by
  unfold ev
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  ring

/-- Compress the count divided by the block size and its complement onto
an orthogonal pair. No division by either component's squared norm is used. -/
theorem make_pair {p : ℝ} (hn : 0 < (Fintype.card V : ℝ))
    (psd : ∀ g : (I → Finset V) → ℝ, Span (D+1) g → 0 ≤ ev w (fun x => (g x)^2))
    (i : I) {u v : (I → Finset V) → ℝ} (hu : Span D u) (hv : Span D v)
    (orth : ev w (fun x => u x * v x) = 0)
    (ha : ev w (fun x => count i x * (u x)^2) =
          p * (Fintype.card V : ℝ) * ev w (fun x => (u x)^2)) :
    ∃ T C : ℝ, SharpCopies.Pair p (ev w (fun x => (u x)^2)) (ev w (fun x => (v x)^2)) T C ∧
      ev w (fun x => count i x * (u x + v x)^2) =
        (Fintype.card V : ℝ) * (p * ev w (fun x => (u x)^2) + 2*T + C) := by
  let n := (Fintype.card V : ℝ)
  let T := ev w (fun x => count i x * (u x * v x)) / n
  let C := ev w (fun x => count i x * (v x)^2) / n
  have ht : ev w (fun x => count i x * (u x * v x)) = T * n :=
    (div_eq_iff hn.ne').mp rfl
  have hc : ev w (fun x => count i x * (v x)^2) = C * n :=
    (div_eq_iff hn.ne').mp rfl
  have he (a b : ℝ) : ev w (fun x => count i x * (a * u x + b * v x)^2) =
      n * (p * ev w (fun x => (u x)^2) * a^2 + 2*T*a*b + C*b^2) := by
    rw [ev_expand w (count i) u v a b, ha, ht, hc]
    unfold n
    ring
  have hq (a b : ℝ) : ev w (fun x => (a * u x + b * v x)^2) =
      a^2 * ev w (fun x => (u x)^2) + b^2 * ev w (fun x => (v x)^2) := by
    simpa only [one_mul, orth, mul_zero, add_zero] using ev_expand w (fun _ => 1) u v a b
  have bounds (a b : ℝ) := count_bounds psd i (Span.add (Span.scale a hu) (Span.scale b hv))
  refine ⟨T, C, ⟨?_, ?_⟩, ?_⟩
  · intro a b
    apply nonneg_of_mul_nonneg_right _ hn
    exact (bounds a b).1.trans (he a b).le
  · intro a b
    apply nonneg_of_mul_nonneg_right _ hn
    refine (sub_nonneg.mpr (bounds a b).2).trans (le_of_eq ?_)
    rw [he, hq]
    unfold n
    ring
  · simpa [n] using he 1 1

#print axioms make_pair
end CopyProduct
