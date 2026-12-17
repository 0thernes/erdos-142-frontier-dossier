-- SPDX-License-Identifier: Apache-2.0
import CopyDefs

/-! Orthogonal decomposition by centered block support. All identities are finite,
and none requires dividing by the norm of a component. -/
noncomputable section
open Finset ExactLayer
set_option autoImplicit false
namespace CopyProduct
variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V]
variable {w : Finset V → ℝ} {D : ℕ} {S T : Finset I}
variable {g h : (I → Finset V) → ℝ}

def energy (w : Finset V → ℝ) (g : (I → Finset V) → ℝ) : ℝ :=
  ev w fun x => (g x)^2

omit [DecidableEq I] [Fintype V] in
theorem sp_zero (d : ℕ) : Span d (fun _ : I → Finset V => 0) := by
  have h₁ : Deg d (fun _ : Finset V => (1 : ℝ)) := by
    simpa using (Deg.mono (∅ : Finset V) 1).up (show (∅ : Finset V).card ≤ d by simp)
  simpa using Span.scale 0 (Span.pure (fun _ : I => fun _ : Finset V => 1) (fun _ => h₁))

omit [DecidableEq I] in
theorem part_span (hg : Part w D S g) : Span D g := by
  induction hg with
  | zero => exact sp_zero D
  | pure f hf _ _ => exact Span.pure f hf
  | add _ _ ih ik => exact Span.add ih ik
  | scale c _ ih => exact Span.scale c ih

theorem sp_sum (F : Finset I → (I → Finset V) → ℝ) (hF : ∀ S, Part w D S (F S))
    (s : Finset (Finset I)) : Span D (fun x => ∑ S ∈ s, F S x) := by
  induction s using Finset.induction_on with
  | empty => simpa using (sp_zero (I := I) (V := V) D)
  | @insert a s ha ih =>
    simp_rw [sum_insert ha]
    exact Span.add (part_span (hF a)) ih

omit [DecidableEq V] in
theorem ev_tensor (w : Finset V → ℝ) (f : I → Finset V → ℝ) :
    ev w (tensor f) = ∏ i, ∑ A, w A * f i A := by
  unfold ev tensor wt
  simp_rw [← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i A => w A * f i A)).symm

/-- Either a centered factor meets a constant, or both factors omit the
chosen block and the multiplier has mean zero there. -/
theorem orth_core (i : I) (k : Finset V → ℝ)
    (cancel : ∀ f t : Finset V → ℝ, (i ∈ S → ∑ A, w A * f A = 0) →
      (i ∉ S → ∀ A, f A = 1) → (i ∉ T → ∀ A, t A = 1) →
      ∑ A, w A * (k A * f A * t A) = 0)
    (hg : Part w D S g) (hh : Part w D T h) :
    ev w (fun x => k (x i) * g x * h x) = 0 := by
  induction hg with
  | zero => simp [ev]
  | add _ _ ha hb =>
    simp only [ev, mul_add, add_mul, sum_add_distrib] at ha hb ⊢
    exact (congrArg₂ (· + ·) ha hb).trans (zero_add _)
  | @scale g c _ ih =>
    have he : ev w (fun x => k (x i) * (c * g x) * h x) =
        c * ev w (fun x => k (x i) * g x * h x) := by
      simp only [ev, mul_sum]
      apply sum_congr rfl
      intros
      ring
    rw [he, ih, mul_zero]
  | pure f _ hc ho =>
    induction hh with
    | zero => simp [ev]
    | add _ _ ha hb =>
      simp only [ev, mul_add, sum_add_distrib] at ha hb ⊢
      exact (congrArg₂ (· + ·) ha hb).trans (zero_add _)
    | @scale t c _ ih =>
      have he : ev w (fun x => k (x i) * tensor f x * (c * t x)) =
          c * ev w (fun x => k (x i) * tensor f x * t x) := by
        simp only [ev, mul_sum]
        apply sum_congr rfl
        intros
        ring
      rw [he, ih, mul_zero]
    | pure t _ _ to' =>
      let z : I → Finset V → ℝ := fun j A =>
        (if j = i then k A else 1) * f j A * t j A
      have ez : (fun x => k (x i) * tensor f x * tensor t x) = tensor z := by
        funext x
        simp only [tensor, z, prod_mul_distrib]
        simp
      rw [ez, ev_tensor]
      apply prod_eq_zero (mem_univ i)
      simpa only [z, ite_true] using cancel (f i) (t i) (hc i) (ho i) (to' i)

theorem orth (hg : Part w D S g) (hh : Part w D T h) (ne : S ≠ T) :
    ev w (fun x => g x * h x) = 0 := by
  have side {s t : Finset I} {a b : (I → Finset V) → ℝ}
      (ha : Part w D s a) (hb : Part w D t b) (ns : ¬ s ⊆ t) :
      ev w (fun x => a x * b x) = 0 := by
    obtain ⟨i,hs,ht⟩ := Finset.not_subset.mp ns
    have q := orth_core i (fun _ => 1) (S := s) (T := t) (w := w) (by
      intro f u hc _ ho
      simp only [one_mul, ho ht, mul_one]
      exact hc hs) ha hb
    simpa only [one_mul] using q
  by_cases hs : S ⊆ T
  · simpa only [mul_comm] using side hh hg (fun ht => ne (Subset.antisymm hs ht))
  exact side hg hh hs

end CopyProduct
