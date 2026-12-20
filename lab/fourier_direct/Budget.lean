import UnconditionalLasserre.Constants

open Finset UnconditionalLasserre
namespace FourierDirect

/-- The old density is unchanged. The stronger comparison allows m up to pN/4. -/
theorem quarter_budget {x R K m Q Qstar g z : ℝ}
    (hq : 0 ≤ Q) (hm : 0 ≤ m) (hr : 0 ≤ R)
    (hrx : 65536*R ≤ x) (hkx : 65536*K ≤ x)
    (size : 4*m ≤ x) (compare : Qstar ≤ 7/6*Q)
    (first : (93/256*x - 32*R)*Q ≤ g)
    (second : 5/6*(31/32*g - 31*K*Q) ≤ z) :
    (m+R)*Qstar ≤ z := by
  have loss : (m+R)*(7/6) ≤ 5/6*(31/32*(93/256*x - 32*R)-31*K) := by
    linarith only [hrx,hkx,size,hr]
  linarith only [mul_le_mul_of_nonneg_left compare (add_nonneg hm hr),
    mul_le_mul_of_nonneg_right loss hq, first, second]

/-- Uniform slack for the stated constants at all even orders starting at two. -/
theorem density_slack {R : ℕ} (hr : 2 ≤ R) :
    2048 * U_const R ≤ C_const R ∧ R ≤ U_const R := by
  have h1 : 1 ≤ R := by omega
  have ht : 27 ≤ (R+1)^3 := Nat.pow_le_pow_left (by omega : 3 ≤ R+1) 3
  have hp : 64 ≤ 2^(3*R) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ 3*R)
  have ha : 1 ≤ A_const R := A_const_pos h1
  have hd : 1 ≤ D_const R := D_const_pos h1
  constructor
  · unfold C_const
    calc
      _ ≤ 27 * U_const R * 64 * (2*1)*1 := by omega
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_right _ ht) hp) (Nat.mul_le_mul_left _ ha)) hd
  · have h : R ≤ (2*R)^3+1 := by
      have hu := Nat.pow_le_pow_right (by omega : 0 < 2*R) (show 1 ≤ 3 by decide)
      rw [pow_one] at hu
      omega
    unfold U_const B_const
    exact h.trans (by simpa only [pow_one] using
      Nat.pow_le_pow_right (by omega : 0 < (2*R)^3+1) (by omega : 1 ≤ 2*R))

theorem large_range {R : ℕ} {N : ℝ} (hr : 2 ≤ R)
    (hN : 8 ≤ (p_rat R : ℝ)^2 * N) :
    65536 * (R : ℝ) ≤ (p_rat R : ℝ)*N ∧
    65536 * ((U_const R : ℝ) * C_const R) ≤ (p_rat R : ℝ)*N := by
  have hp : 0 < (p_rat R : ℝ) := by exact_mod_cast p_rat_pos (by omega : 1 ≤ R)
  have hc : 1 ≤ (C_const R : ℝ) := by
    exact_mod_cast (show 1 ≤ C_const R from C_const_pos (by omega))
  have h := density_slack hr
  have hu : 2048 * (U_const R : ℝ) ≤ C_const R := by exact_mod_cast h.1
  have hur : (R : ℝ) ≤ U_const R := by exact_mod_cast h.2
  have hk : 65536 * ((U_const R : ℝ) * C_const R) ≤ (p_rat R : ℝ)*N := by
    apply le_of_mul_le_mul_left _ hp
    rw [← mul_assoc (p_rat R : ℝ) (p_rat R : ℝ), ← sq]
    refine le_trans ?_ hN
    rw [p_rat_real_eq]
    have hc0 : 0 < (C_const R : ℝ) := by linarith
    field_simp
    nlinarith only [hu, mul_le_mul_of_nonneg_right hu hc0.le]
  exact ⟨le_trans (mul_le_mul_of_nonneg_left
    (hur.trans (le_mul_of_one_le_right (by positivity) hc)) (by norm_num)) hk, hk⟩

/-- At the other sizes, the elementary greedy construction is applicable. -/
theorem greedy_range {R : ℕ} {N m : ℝ} (hr : 2 ≤ R) (hm : 0 ≤ m)
    (size : 4*m ≤ (p_rat R : ℝ)*N) (hN : 0 < N)
    (small : (p_rat R : ℝ)^2*N < 8 ∨ m < R) :
    2*m^2 < N := by
  by_cases ht : (p_rat R : ℝ)^2*N < 8
  · have h := mul_lt_mul_of_pos_right ht hN
    nlinarith only [h, pow_le_pow_left₀ (show 0 ≤ 4*m by positivity) size 2]
  have h := (large_range hr (le_of_not_gt ht)).1
  have hlow : 2048 * (R : ℝ) ≤ C_const R := by
    exact_mod_cast (Nat.mul_le_mul_left _ (density_slack hr).2).trans (density_slack hr).1
  have rpos : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hpr : (p_rat R : ℝ)*R ≤ 1 := by
    rw [p_rat_real_eq]
    have hc : 0 < (C_const R : ℝ) := by linarith
    have hc1 : 1 ≤ (C_const R : ℝ) := by exact_mod_cast (show 1 ≤ C_const R from C_const_pos (by omega))
    field_simp
    nlinarith only [hlow, hc1]
  have h2 := mul_le_mul_of_nonneg_right h rpos.le
  have h3 := mul_le_mul_of_nonneg_right hpr hN.le
  have h4 := pow_le_pow_left₀ hm (small.resolve_left ht).le 2
  nlinarith only [h2, h3, h4, rpos]

#print axioms quarter_budget
#print axioms density_slack
#print axioms large_range
#print axioms greedy_range
end FourierDirect
