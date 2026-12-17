/- Copyright (c) 2026 Alexander Stephen Donahue and contributors.
SPDX-License-Identifier: Apache-2.0 -/
import EdgeTransfer
import Squared
import RothBridge

set_option autoImplicit false
namespace EdgeTransfer.Parity
open Filter Topology

private theorem estimate (b t n : ℕ) (ht : 0 < t) (hu : t ≤ b)
    (hl : 8*(b-t)*n ≤ 17*b*b+176*n) :
    0 ≤ (n : ℝ) / t - (n : ℝ) / b ∧
    (n : ℝ) / t - (n : ℝ) / b ≤ (b : ℝ)/t * (17/8 + 22*((n : ℝ)/b^2)) := by
  have hp : 0 < (t : ℝ) := by exact_mod_cast ht
  have hb : 0 < (b : ℝ) := by exact_mod_cast (ht.trans_le hu)
  refine ⟨sub_nonneg.mpr (div_le_div_of_nonneg_left (by positivity) hp
    (by exact_mod_cast hu)),?_⟩
  have h : 8*((b : ℝ)-t)*n ≤ 17*(b : ℝ)*b+176*n := by
    rw [← Nat.cast_sub hu]
    exact_mod_cast hl
  field_simp
  linarith only [h]

theorem from_cost
    (hl : ∀ n, 12 ≤ n → 8*(size 3 n - cutoff 3 n)*n ≤ 17*size 3 n*size 3 n+176*n) :
    limsup (fun n : ℕ => (n : ℝ) / cutoff 3 n - (n : ℝ) / size 3 n) atTop ≤ 17/8 := by
  have hr := cutoff_ratio 3 (by decide) triple_density
  have hi : Tendsto (fun n => (size 3 n : ℝ) / cutoff 3 n) atTop (𝓝 1) := by
    simpa only [inv_div,inv_one] using hr.inv₀ one_ne_zero
  have hm : Tendsto (fun n : ℕ => ((size 3 n : ℝ) / cutoff 3 n) *
      (17/8 + 22*((n : ℝ)/(size 3 n : ℝ)^2))) atTop (𝓝 (17/8)) := by
    simpa only [mul_zero,add_zero,one_mul] using
      hi.mul ((tendsto_const_nhds (x := (17:ℝ)/8)).add
        ((squared 3 (by decide)).const_mul (22 : ℝ)))
  have ht : ∀ᶠ n in atTop, 0 < cutoff 3 n := by
    filter_upwards [hr.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
    by_contra h0
    have hz : cutoff 3 n = 0 := by omega
    simp [hz] at hn
  have hf := (ht.and (eventually_ge_atTop 12)).mono fun n h =>
    estimate (size 3 n) (cutoff 3 n) n h.1 (cutoff_upper 3 n) (hl n h.2)
  exact (limsup_le_limsup (hf.mono fun _ h => h.2)
    (isCoboundedUnder_le_of_eventually_le _ (hf.mono fun _ h => h.1))
    hm.isBoundedUnder_le).trans hm.limsup_eq.le

end EdgeTransfer.Parity
#print axioms EdgeTransfer.Parity.from_cost
