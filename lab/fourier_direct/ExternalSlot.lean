import UnconditionalLasserre.MainBarrier

/-! The external variable is counted, while the multipliers are averaged.
    No independence of a kernel value and its external frequency is assumed. -/
open Finset
open UnconditionalLasserre

namespace FourierDirect

variable {q n d : ℕ} [Fact q.Prime]

noncomputable def freq (c : Fin d → ZMod q) (η : Fin d → Fin n → ZMod q) :
    Fin n → ZMod q := ∑ j, c j • η j

lemma shift_freq (c : Fin d → ZMod q) (e : Fin d) (τ : Fin n → ZMod q)
    (η : Fin d → Fin n → ZMod q) :
    freq c (η + Pi.single e τ) = freq c η + c e • τ := by
  classical
  simp only [freq, Pi.add_apply, smul_add, sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single e]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

private theorem average_shift {A T : Type} [Fintype A] [Fintype T] [Nonempty A] [Nonempty T]
    (H : A → ℝ) (shift : T → A ≃ A) (b : ℝ)
    (one : ∀ η, (Fintype.card T : ℝ)⁻¹ * ∑ τ, H (shift τ η) = b) :
    (Fintype.card A : ℝ)⁻¹ * ∑ η, H η = b := by
  have eq (τ : T) : ∑ η, H (shift τ η) = ∑ η, H η :=
    Fintype.sum_equiv (shift τ) _ H (fun _ => rfl)
  have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset A)) rfl (fun η _ => one η)
  rw [← mul_sum, sum_comm] at hs
  simp_rw [eq] at hs
  simp only [sum_const, card_univ, nsmul_eq_mul] at hs
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)] at hs
  rw [hs, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

theorem external_isometry (c : Fin d → ZMod q) (e : Fin d) (he : c e ≠ 0)
    (V : Finset (Fin n → ZMod q)) (g : (Fin n → ZMod q) → ℂ) :
    (Fintype.card (Fin d → Fin n → ZMod q) : ℝ)⁻¹ *
        ∑ η : Fin d → Fin n → ZMod q,
          ‖∑ i ∈ V, charG (freq c η) i * g i‖ ^ 2 =
      ∑ i ∈ V, ‖g i‖ ^ 2 := by
  classical
  let H := fun (η : Fin d → Fin n → ZMod q) => ‖∑ i ∈ V, charG (freq c η) i * g i‖ ^ 2
  refine average_shift H (fun τ : Fin n → ZMod q =>
    Equiv.addRight (Pi.single e τ)) _ ?_
  intro η
  simp only [H, Equiv.coe_addRight, shift_freq]
  exact parseval_single_slot he V (freq c η) g

noncomputable def inverseSlot (c : Fin d → ZMod q)
    (z : (Fin d → Fin n → ZMod q) → ℂ) (i : Fin n → ZMod q) : ℂ :=
  (Fintype.card (Fin d → Fin n → ZMod q) : ℂ)⁻¹ *
    ∑ η, charG (freq c η) i * z η

private theorem square_as_product (z : ℂ) : (‖z‖ : ℂ)^2 = z * star z := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

theorem external_bessel (c : Fin d → ZMod q) (e : Fin d) (he : c e ≠ 0)
    (V : Finset (Fin n → ZMod q)) (z : (Fin d → Fin n → ZMod q) → ℂ) :
    ∑ i ∈ V, ‖inverseSlot c z i‖ ^ 2 ≤
      (Fintype.card (Fin d → Fin n → ZMod q) : ℝ)⁻¹ * ∑ η, ‖z η‖ ^ 2 := by
  classical
  let P := inverseSlot c z
  let D := Fintype.card (Fin d → Fin n → ZMod q)
  let Y := fun (η : Fin d → Fin n → ZMod q) => ∑ i ∈ V, charG (freq c η) i * star (P i)
  have identity : ((∑ i ∈ V, ‖P i‖ ^ 2 : ℝ) : ℂ) =
      (D : ℂ)⁻¹ * ∑ η, Y η * z η := by
    push_cast
    simp_rw [square_as_product]
    have expand (i : Fin n → ZMod q) : P i * star (P i) =
        (D : ℂ)⁻¹ * ∑ η, charG (freq c η) i * star (P i) * z η := by
      calc P i * star (P i) =
          ((D : ℂ)⁻¹ * ∑ η, charG (freq c η) i * z η) * star (P i) := rfl
        _ = _ := by
          rw [mul_assoc, sum_mul]
          congr 1
          exact sum_congr rfl (fun _ _ => by ring)
    simp_rw [expand, ← mul_sum]
    rw [sum_comm]
    simp only [Y, sum_mul]
  have iso : (D : ℝ)⁻¹ * ∑ η, ‖Y η‖ ^ 2 = ∑ i ∈ V, ‖P i‖ ^ 2 := by
    simpa only [Y, D, norm_star] using external_isometry c e he V (fun i => star (P i))
  have nn : 0 ≤ ∑ i ∈ V, ‖P i‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have tri : ∑ i ∈ V, ‖P i‖ ^ 2 ≤ (D : ℝ)⁻¹ * ∑ η, ‖Y η‖ * ‖z η‖ := by
    calc ∑ i ∈ V, ‖P i‖ ^ 2 = ‖((∑ i ∈ V, ‖P i‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg nn]
      _ = _ := by rw [identity, norm_mul, norm_inv, Complex.norm_natCast]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [norm_mul] using norm_sum_le (univ : Finset (Fin d → Fin n → ZMod q)) (fun η => Y η * z η)
  have aux : 2 * (∑ η, ‖Y η‖ * ‖z η‖) ≤ (∑ η, ‖Y η‖^2) + ∑ η, ‖z η‖^2 := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun η _ => by nlinarith only [sq_nonneg (‖Y η‖ - ‖z η‖)]
  change ∑ i ∈ V, ‖P i‖ ^ 2 ≤ (D : ℝ)⁻¹ * _
  linarith only [tri, iso, mul_le_mul_of_nonneg_left aux (show 0 ≤ (D : ℝ)⁻¹ by positivity)]

#print axioms external_isometry
#print axioms external_bessel

end FourierDirect
