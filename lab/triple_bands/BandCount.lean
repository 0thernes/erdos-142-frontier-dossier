/- Copyright (c) 2026 Alexander Stephen Donahue and contributors.
SPDX-License-Identifier: Apache-2.0 -/
import BandFinite
import Mathlib.Combinatorics.Additive.AP.Three.Behrend

/-! Count exceptional geometric bands by telescoping two adjacent log losses. -/
set_option autoImplicit false
namespace EdgeTransfer.Parity
open Finset Real
noncomputable section

def dips (K J : ℕ) := (range J).filter fun j =>
  size 3 (K^2*K^j) < (K^2-1)*size 3 (K^j)

def price (K : ℕ) : ℝ := log ((K : ℝ)^2) - log ((K : ℝ)^2-1)

private def deficit (K j : ℕ) : ℝ :=
  log ((K : ℝ)^j) - log (size 3 (K^j))

private theorem behrend_local (n : ℕ) :
    (n : ℝ) * exp (-4 * √(log n)) ≤ size 3 n := by
  refine Behrend.roth_lower_bound.trans ?_
  suffices h : rothNumberNat n ≤ size 3 n by exact_mod_cast h
  obtain ⟨t, ht, he, hf⟩ := rothNumberNat_spec n
  rw [← he]
  refine size_le ⟨ht, ?_⟩
  intro a d hd hp
  have h := hf (hp 0 (by decide)) (hp 1 (by decide)) (hp 2 (by decide)) (by omega)
  omega

variable {K : ℕ}

private theorem bpos (hk : 4 ≤ K) (j : ℕ) : (0 : ℝ) < size 3 (K^j) := by
  have kp : 0 < K := by omega
  exact lt_of_lt_of_le (by positivity) (behrend_local (K^j))

theorem price_pos (hk : 4 ≤ K) : 0 < price K := by
  have h : 4 ≤ (K : ℝ) := by exact_mod_cast hk
  exact sub_pos.mpr (Real.log_lt_log (by nlinarith) (by linarith))

private theorem bounds_deficit (hk : 4 ≤ K) (j : ℕ) :
    0 ≤ deficit K j ∧ deficit K j ≤ 4 * √((j : ℝ)*log K) := by
  have kp : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have u := behrend_local (K^j)
  rw [Nat.cast_pow] at u
  have v := Real.log_le_log (by positivity) u
  rw [log_mul (by positivity) (by positivity), log_exp, log_pow] at v
  unfold deficit
  constructor
  · apply sub_nonneg.mpr
    apply Real.log_le_log (bpos hk j)
    rw [← Nat.cast_pow]
    obtain ⟨X,hX,e⟩ := size_attained 3 (K^j) (by decide)
    rw [← e]
    exact_mod_cast (card_le_card hX.1).trans_eq (card_range _)
  rw [log_pow]
  linarith

private theorem step_deficit (hk : 4 ≤ K) (j : ℕ) (c : ℝ) (hc : 0 < c)
    (le : (size 3 (K^2*K^j) : ℝ) ≤ c*size 3 (K^j)) :
    deficit K j + (log ((K : ℝ)^2) - log c) ≤ deficit K (j+2) := by
  have kp : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  rw [← pow_add, Nat.add_comm 2 j] at le
  have h := Real.log_le_log (bpos hk (j+2)) le
  rw [log_mul hc.ne' (bpos hk j).ne'] at h
  unfold deficit
  rw [pow_add,log_mul (by positivity) (by positivity)]
  linarith

theorem dips_count (hk : 4 ≤ K) (J : ℕ) :
    ((dips K J).card : ℝ) * price K ≤ 8 * √(((J : ℝ)+1)*log K) := by
  have kp : (4 : ℝ) ≤ K := by exact_mod_cast hk
  have aux (j : ℕ) : ((dips K j).card : ℝ) * price K ≤
      deficit K j + deficit K (j+1) := by
    induction j with
    | zero =>
      simpa [dips] using add_nonneg (bounds_deficit hk 0).1 (bounds_deficit hk 1).1
    | succ j ih =>
      have base : dips K (j+1) =
          if size 3 (K^2*K^j) < (K^2-1)*size 3 (K^j)
          then insert j (dips K j) else dips K j := by
        unfold dips
        rw [range_add_one,filter_insert]
      rw [base]
      split
      next h =>
        have a := step_deficit hk j ((K : ℝ)^2-1) (by nlinarith) (by
          have h' := h.le
          have hh : 1 ≤ K^2 := by nlinarith
          exact_mod_cast (show (size 3 (K^2*K^j) : ℝ) ≤ ((K : ℝ)^2-1)*size 3 (K^j) by
            simpa only [Nat.cast_mul,Nat.cast_sub hh,Nat.cast_pow,Nat.cast_one] using
              (Nat.cast_le (α := ℝ)).mpr h'))
        rw [card_insert_of_notMem (by simp [dips]), Nat.cast_add, Nat.cast_one]
        unfold price at *
        linarith only [ih,a]
      next =>
        have cov := cover_tail (K^2*K^j) 0 (K^j) (K^2) (by simp)
        have ze : size 3 0 = 0 := by
          obtain ⟨X,hX,e⟩ := size_attained 3 0 (by decide)
          have cap := card_le_card hX.1
          rw [card_range] at cap
          omega
        rw [ze,zero_add] at cov
        have a := step_deficit hk j ((K : ℝ)^2) (by nlinarith) (by exact_mod_cast cov)
        linarith only [ih,a]
  have a := (bounds_deficit hk J).2
  have b := (bounds_deficit hk (J+1)).2
  rw [Nat.cast_add,Nat.cast_one] at b
  have w : √((J : ℝ)*log K) ≤ √(((J : ℝ)+1)*log K) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg (by linarith)))
  linarith only [aux J,a,b,w]

end
end EdgeTransfer.Parity
#print axioms EdgeTransfer.Parity.price_pos
#print axioms EdgeTransfer.Parity.dips_count
