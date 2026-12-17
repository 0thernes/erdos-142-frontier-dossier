/- Copyright (c) 2026 Alexander Stephen Donahue and contributors.
SPDX-License-Identifier: Apache-2.0 -/
import EdgeTransfer
import Mathlib.Combinatorics.Additive.AP.Three.Behrend

/-! Behrend's lower bound rules out geometric decay at every large scale. -/
set_option autoImplicit false
namespace EdgeTransfer.Parity
open Real

private theorem behrend_size (n : ℕ) :
    (n : ℝ) * exp (-4 * √(log n)) ≤ size 3 n := by
  refine Behrend.roth_lower_bound.trans ?_
  suffices h : rothNumberNat n ≤ size 3 n by exact_mod_cast h
  obtain ⟨t, ht, he, hf⟩ := rothNumberNat_spec n
  rw [← he]
  refine size_le ⟨ht, ?_⟩
  intro a d hd hp
  have h := hf (hp 0 (by decide)) (hp 1 (by decide)) (hp 2 (by decide)) (by omega)
  omega

private theorem gap (N : ℕ) (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    ∃ j : ℕ, 4 * √(((N + j : ℕ) : ℝ) * u) < (j : ℝ) * v := by
  obtain ⟨j, hj⟩ := exists_nat_gt (max (N : ℝ) (32 * u / v ^ 2))
  have hNj : (N : ℝ) < j := lt_of_le_of_lt (le_max_left _ _) hj
  have hj0 : (0 : ℝ) < j := lt_of_le_of_lt (Nat.cast_nonneg _) hNj
  have hbig : 32 * u < (j : ℝ) * v ^ 2 :=
    (div_lt_iff₀ (by positivity : 0 < v ^ 2)).mp (lt_of_le_of_lt (le_max_right _ _) hj)
  refine ⟨j, ?_⟩
  push_cast
  have hs := Real.sq_sqrt (show 0 ≤ ((N : ℝ) + j) * u by positivity)
  have sq : (4 * √(((N : ℝ) + j) * u)) ^ 2 < ((j : ℝ) * v) ^ 2 := by
    linarith only [hs, mul_lt_mul_of_pos_right hNj hu, mul_lt_mul_of_pos_left hbig hj0]
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) sq

/-- At arbitrarily large scales the density loses at most a factor of c
when the interval length is multiplied by K. -/
theorem good_powers (K : ℕ) (hk : 2 ≤ K) (c : ℝ) (hc : 1 < c) (N : ℕ) :
    ∃ m : ℕ, N ≤ m ∧ (K : ℝ) * size 3 m ≤ c * size 3 (K*m) := by
  have hk1 : (1 : ℝ) < K := by exact_mod_cast (show 1 < K by omega)
  have hk0 : (0 : ℝ) < K := zero_lt_one.trans hk1
  have hc0 : 0 < c := zero_lt_one.trans hc
  by_contra! bad
  have hdecay (j : ℕ) : c ^ j * size 3 (K ^ (N+j)) ≤ (K : ℝ) ^ (N+j) := by
    induction j with
    | zero =>
      rw [add_zero, pow_zero, one_mul, ← Nat.cast_pow]
      obtain ⟨t, ht, he⟩ := size_attained 3 (K ^ N) (by decide)
      rw [← he]
      exact_mod_cast (Finset.card_le_card ht.1).trans_eq (Finset.card_range _)
    | succ j ih =>
      have hm : N ≤ K ^ (N+j) :=
        (Nat.le_add_right N j).trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hk _))
      rw [← Nat.add_assoc, pow_succ c, pow_succ' K, pow_succ' (K : ℝ)]
      calc
        _ = c ^ j * (c * size 3 (K * K ^ (N+j))) := mul_assoc _ _ _
        _ ≤ c ^ j * ((K : ℝ) * size 3 (K ^ (N+j))) :=
          mul_le_mul_of_nonneg_left (bad _ hm).le (by positivity)
        _ = (K : ℝ) * (c ^ j * size 3 (K ^ (N+j))) := mul_left_comm _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left ih hk0.le
  obtain ⟨j, hj⟩ := gap N _ _ (log_pos hk1) (log_pos hc)
  have hb := behrend_size (K ^ (N+j))
  rw [Nat.cast_pow, log_pow] at hb
  have hh : c ^ j * exp (-4 * √(((N+j : ℕ) : ℝ) * log K)) ≤ 1 := by
    apply le_of_mul_le_mul_right _ (show 0 < (K : ℝ) ^ (N+j) by positivity)
    rw [one_mul, mul_assoc, mul_comm (exp _)]
    exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ c ^ j)).trans (hdecay j)
  have hl := Real.log_le_log (by positivity) hh
  rw [log_mul (by positivity) (by positivity), log_pow, log_exp, log_one] at hl
  linarith only [hl, hj]

end EdgeTransfer.Parity
#print axioms EdgeTransfer.Parity.good_powers
