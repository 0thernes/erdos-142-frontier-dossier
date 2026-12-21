-- SPDX-License-Identifier: Apache-2.0
-- Alexander Stephen Donahue, 2026
import Internal
import Endpoint
import Remainder

/-!
The ratios range over every positive length. The upper endpoint is witnessed
at (k+1)/2. The lower endpoint need not be attained.
-/
set_option autoImplicit false
namespace HalfPrime
open IntervalGrowth

def ratios (k : ℕ) : Set ℝ :=
  {x | ∃ n : ℕ, 0 < n ∧ x = (r k (2*n) : ℝ) / (r k n : ℝ)}

noncomputable def doublingInfimum (k : ℕ) : ℝ := sInf (ratios k)

private theorem coefficient {k A B : ℕ} (hk : 3 ≤ k) (hb : 0 < B)
    (h : ∀ n, A * r k n ≤ B * r k (2*n)) :
    (A : ℝ) / B ≤ doublingInfimum k := by
  apply le_csInf
  · exact ⟨_, 1, by decide, rfl⟩
  · rintro x ⟨n, hn, rfl⟩
    have h1 : r k 1 ≤ r k n := IntervalGrowth.mono hn
    rw [short hk (by omega : 1 < k)] at h1
    have hr : 0 < (r k n : ℝ) := by exact_mod_cast (h1 : 0 < r k n)
    apply (div_le_div_iff₀ (by exact_mod_cast hb : (0 : ℝ) < B) hr).2
    rw [mul_comm _ (B : ℝ)]
    exact_mod_cast h n

theorem lowerReal {k : ℕ} (hk : 4 ≤ k) :
    2 - 1 / ((k / 2 : ℕ) - 1 : ℝ) ≤ doublingInfimum k := by
  have h : 2 ≤ k / 2 := by omega
  have hb : (0 : ℝ) < (↑(k / 2 : ℕ) - 1 : ℝ) := by
    have h' : (1 : ℝ) < ↑(k / 2 : ℕ) := by exact_mod_cast (show 1 < k/2 by omega)
    exact sub_pos.mpr h'
  have b := coefficient (by omega : 3 ≤ k) (by omega : 0 < k/2 - 1) (uniform hk)
  rw [Nat.cast_sub (by omega : 3 ≤ 2*(k/2)), Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ k/2), Nat.cast_one, Nat.cast_ofNat, Nat.cast_ofNat] at b
  refine le_trans (le_of_eq ?_) b
  rw [eq_div_iff hb.ne', sub_mul, div_mul_cancel₀ _ hb.ne']
  ring

theorem upperReal {k : ℕ} (hk : 3 ≤ k) :
    doublingInfimum k ≤ 2 - 1 / (↑((k+1)/2 : ℕ) : ℝ) := by
  let n := (k+1)/2
  have hn : 0 < n := by unfold n; omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨a,b⟩ := endpoint (n := n) hk rfl
  have below : BddBelow (ratios k) := by
    refine ⟨0, ?_⟩
    rintro x ⟨m, _, rfl⟩
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  apply csInf_le below
  refine ⟨n, hn, ?_⟩
  rw [a, b, Nat.cast_sub (by omega : 1 ≤ 2*n), Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one, eq_div_iff hn'.ne', sub_mul, div_mul_cancel₀ _ hn'.ne']

theorem sandwich {k : ℕ} (hk : 4 ≤ k) :
    2 - 1 / ((k / 2 : ℕ) - 1 : ℝ) ≤ doublingInfimum k ∧
    doublingInfimum k ≤ 2 - 1 / (↑((k+1)/2 : ℕ) : ℝ) :=
  ⟨lowerReal hk, upperReal (by omega)⟩

theorem refinedReal {k h p a t : ℕ} (hh : 2 ≤ h) (hk : 2*h ≤ k)
    (hp : IsPrime p) (hs : p+a+1 = 2*h) (ht : 0 < t) (fit : t*a ≤ p) :
    2 - 2 / (2*(h : ℝ) - 1 - 1/(t : ℝ)) ≤ doublingInfimum k := by
  let m := t*(2*h-2)-1
  have hm : m+1 = t*(2*h-2) := by
    have hp' := Nat.mul_pos ht (by omega : 0 < 2*h-2)
    unfold m
    omega
  have hmt : 0 < m+t := by omega
  have hmt' : (0 : ℝ) < (m : ℝ) + ↑t := by exact_mod_cast hmt
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have b := coefficient (by omega : 3 ≤ k) hmt (remainder hh hk hp hs fit hm)
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add] at b
  have hm' : (m : ℝ)+1 = (t : ℝ)*(2*(h : ℝ)-2) := by
    have e := congrArg (fun z : ℕ => (z : ℝ)) hm
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ 2*h),
      Nat.cast_mul, Nat.cast_ofNat] at e
    exact e
  have eq : 2*(h : ℝ)-1-1/(t : ℝ) = ((m : ℝ)+↑t)/↑t := by
    rw [eq_div_iff ht'.ne', sub_mul, div_mul_cancel₀ _ ht'.ne']
    calc
      _ = (t : ℝ)*(2*(h : ℝ)-2) - 1 + ↑t := by ring
      _ = _ := by rw [← hm']; ring
  refine le_trans (le_of_eq ?_) b
  rw [eq, div_div_eq_mul_div, eq_div_iff hmt'.ne', sub_mul, div_mul_cancel₀ _ hmt'.ne']
  ring

#print axioms lowerReal
#print axioms upperReal
#print axioms sandwich
#print axioms refinedReal
end HalfPrime
