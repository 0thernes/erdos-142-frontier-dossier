/- Copyright (c) 2026 Alexander Stephen Donahue and contributors.
SPDX-License-Identifier: Apache-2.0 -/
import PairCharge
import EdgeTransfer

set_option autoImplicit false
namespace EdgeTransfer.PairCharge
open Filter Topology

private theorem cost_le (k b : ℕ) :
    2 * cost k b ≤ 3 * k * b * b + 6 * k * b := by
  have h : 2 * b.choose 2 ≤ b*b := by
    rw [Nat.choose_two_right]
    have := Nat.div_mul_le_self (b*(b-1)) 2
    have := Nat.mul_le_mul_left b (show b-1 ≤ b by omega)
    omega
  have h₁ := Nat.mul_le_mul_right k h
  have h₂ := Nat.mul_le_mul_left b (show 3*k-1 ≤ 3*k by omega)
  unfold cost
  nlinarith only [h₁,h₂]

theorem estimate (b t n k : ℕ) (ht : 0 < t) (hu : t ≤ b) (hn : k ≤ n)
    (hl : b ≤ t + cost k b / (n-k+1)) :
    0 ≤ (n : ℝ) / t - (n : ℝ) / b ∧
    (n : ℝ) / t - (n : ℝ) / b ≤
      ((b : ℝ)/t) * ((n : ℝ)/((n : ℝ)-k+1)) * (3*(k : ℝ)/2 + 3*(k : ℝ)/b) := by
  have hp : 0 < (t : ℝ) := by exact_mod_cast ht
  have hb : 0 < (b : ℝ) := by exact_mod_cast (ht.trans_le hu)
  have hk : (k : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < (n : ℝ)-k+1 := by linarith
  refine ⟨sub_nonneg.mpr (div_le_div_of_nonneg_left (by positivity) hp
    (by exact_mod_cast hu)),?_⟩
  have h := Nat.mul_le_mul_right (n-k+1) hl
  rw [Nat.add_mul] at h
  have bd : 2*(b*(n-k+1)) ≤ 2*(t*(n-k+1)) + (3*k*b*b+6*k*b) := by
    have := Nat.div_mul_le_self (cost k b) (n-k+1)
    have := cost_le k b
    omega
  have realbd : 2*((b : ℝ)*((n : ℝ)-k+1)) ≤
      2*((t : ℝ)*((n : ℝ)-k+1)) + (3*(k : ℝ)*b*b+6*(k : ℝ)*b) := by
    rw [← Nat.cast_sub hn]
    exact_mod_cast bd
  field_simp
  linarith only [mul_le_mul_of_nonneg_left realbd (Nat.cast_nonneg (α := ℝ) n)]

private theorem shift (k : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) - k + 1)) atTop (𝓝 1) := by
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hd : Tendsto (fun n : ℕ => 1 - k * (n : ℝ)⁻¹ + (n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hi.const_mul (k : ℝ))).add hi
  have hh := hd.inv₀ one_ne_zero
  rw [inv_one] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  change (1 - k * (n : ℝ)⁻¹ + (n : ℝ)⁻¹)⁻¹ = _
  rw [← inv_div]
  congr 1
  field_simp

/-- Only the density hypothesis is supplied externally. -/
theorem pair_limsup (k : ℕ) (hk : 3 ≤ k)
    (density : Tendsto (fun n => (size k n : ℝ) / n) atTop (𝓝 0)) :
    limsup (fun n : ℕ => (n : ℝ) / cutoff k n - (n : ℝ) / size k n) atTop ≤
      3*(k : ℝ)/2 := by
  have hr := cutoff_ratio k hk density
  have hi : Tendsto (fun n => (size k n : ℝ) / cutoff k n) atTop (𝓝 1) := by
    simpa only [inv_div,inv_one] using hr.inv₀ one_ne_zero
  have hb : Tendsto (fun n => (size k n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (grows k hk))
  have hm : Tendsto (fun n : ℕ => ((size k n : ℝ) / cutoff k n) *
      ((n : ℝ) / ((n : ℝ)-k+1)) * (3*(k : ℝ)/2 + 3*(k : ℝ)/size k n))
      atTop (𝓝 (3*(k : ℝ)/2)) := by
    simpa only [div_eq_mul_inv,mul_one,mul_zero,add_zero,one_mul] using
      (hi.mul (shift k)).mul ((tendsto_const_nhds (x := 3*(k : ℝ)/2)).add
        (hb.const_mul (3*(k : ℝ))))
  have ht : ∀ᶠ n in atTop, 0 < cutoff k n := by
    filter_upwards [hr.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
    by_contra h0
    have hz : cutoff k n = 0 := by omega
    simp [hz] at hn
  have hf := (ht.and (eventually_ge_atTop k)).mono fun n h =>
    estimate (size k n) (cutoff k n) n k h.1 (cutoff_upper k n) h.2 (pair_sandwich hk h.2).2
  exact (limsup_le_limsup (hf.mono fun _ h => h.2)
    (isCoboundedUnder_le_of_eventually_le _ (hf.mono fun _ h => h.1))
    hm.isBoundedUnder_le).trans hm.limsup_eq.le

end EdgeTransfer.PairCharge
#print axioms EdgeTransfer.PairCharge.estimate
#print axioms EdgeTransfer.PairCharge.pair_limsup
