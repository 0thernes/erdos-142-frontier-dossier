/- Copyright (c) 2026 Alexander Stephen Donahue and contributors.
SPDX-License-Identifier: Apache-2.0 -/
import BandFinite

/-! A pointwise discrepancy estimate throughout a band of flat density. -/
set_option autoImplicit false
namespace EdgeTransfer.Parity

private theorem band_algebra {n m b t x K c : ℝ} (mk : 0 < m) (kp : 0 < K)
    (tp : 0 < t) (hu : t ≤ b) (xp : 0 ≤ x)
    (lo : K*m ≤ n) (hi : n ≤ K^2*m)
    (hc : 1 < c) (large : 2*c ≤ (c-1)*K)
    (flat : n*x ≤ m*b + 2*m*x)
    (cost : (b-t)*m ≤ b*x + 16*x*x + 20*n) :
    n/t - n/b ≤ b/t * (c + 16*c^2/K + 20*K^2*(n/b^2)) := by
  have bp := tp.trans_le hu
  have np := lt_of_lt_of_le (mul_pos kp mk) lo
  have cp := zero_lt_one.trans hc
  have balance : n*x ≤ c*m*b := by
    have a := mul_le_mul_of_nonneg_right large (show 0 ≤ m*x by positivity)
    have d := mul_le_mul_of_nonneg_right lo (show 0 ≤ (c-1)*x by
      exact mul_nonneg (by linarith) xp)
    linarith only [a,d,mul_le_mul_of_nonneg_left flat cp.le]
  have square : n*K*x*x ≤ c^2*m*b^2 := by
    apply le_of_mul_le_mul_left _ mk
    have le := mul_le_mul_of_nonneg_right lo (show 0 ≤ n*x*x by positivity)
    linarith only [le,mul_self_le_mul_self (by positivity) balance]
  have total : n*K*(b-t) ≤ c*K*b^2 + 16*c^2*b^2 + 20*K^3*n := by
    apply le_of_mul_le_mul_left _ mk
    linarith only [mul_le_mul_of_nonneg_left cost (show 0 ≤ n*K by positivity),
      mul_le_mul_of_nonneg_left balance (show 0 ≤ K*b by positivity),
      square,mul_le_mul_of_nonneg_right hi (show 0 ≤ K*n by positivity)]
  field_simp
  linarith only [total]

theorem band_real {n m K : ℕ} {c : ℝ} (hk : 4 ≤ K) (hm : 2 ≤ m)
    (lo : K*m ≤ n) (hi : n ≤ K^2*m) (ht : 0 < cutoff 3 n)
    (hc : 1 < c) (large : 2*c ≤ (c-1)*K)
    (flat : (K^2-1)*size 3 m ≤ size 3 (K^2*m)) :
    (n : ℝ) / cutoff 3 n - (n : ℝ) / size 3 n ≤
      (size 3 n : ℝ)/cutoff 3 n *
        (c + 16*c^2/K + 20*(K : ℝ)^2*((n : ℝ)/(size 3 n : ℝ)^2)) := by
  have low : 4*m ≤ n := (Nat.mul_le_mul_right m hk).trans lo
  have hu := cutoff_upper 3 n
  apply band_algebra (m := (m : ℝ)) (x := (size 3 m : ℝ))
    (by exact_mod_cast (show 0 < m by omega)) (by exact_mod_cast (show 0 < K by omega))
    (by exact_mod_cast ht) (by exact_mod_cast hu) (by positivity)
    (by exact_mod_cast lo) (by exact_mod_cast hi) hc large
  · exact_mod_cast band_flat (by omega : 0 < m) hi flat
  rw [← Nat.cast_sub hu]
  exact_mod_cast band_end n m low hm

end EdgeTransfer.Parity
#print axioms EdgeTransfer.Parity.band_real
