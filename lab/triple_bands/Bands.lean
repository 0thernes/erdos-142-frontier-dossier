/- Copyright (c) 2026 Alexander Stephen Donahue and contributors.
SPDX-License-Identifier: Apache-2.0 -/
import BandCount
import BandReal
import MatchLimit

/-! For every tolerance above one, only O(sqrt J) of the first J geometric
bands can contain an exception, with a fixed base chosen for that tolerance. -/
set_option autoImplicit false
namespace EdgeTransfer.Parity
open Filter Topology Finset Real

theorem choose_band {z : ℝ} (hz : 1 < z) :
    ∃ (K : ℕ) (c : ℝ), 4 ≤ K ∧ 1 < c ∧ 2*c ≤ (c-1)*K ∧ c + 16*c^2/K < z := by
  obtain ⟨c,hc,hu⟩ := exists_between hz
  obtain ⟨K,g⟩ := exists_nat_gt (max 4 (max (2*c/(c-1)) (16*c^2/(z-c))))
  have kp : (4 : ℝ) < K := (le_max_left _ _).trans_lt g
  have both := (le_max_right _ _).trans_lt g
  have a := (div_lt_iff₀ (by linarith : 0 < c-1)).mp ((le_max_left _ _).trans_lt both)
  have b := (div_lt_iff₀ (by linarith : 0 < z-c)).mp ((le_max_right _ _).trans_lt both)
  refine ⟨K,c,by exact_mod_cast kp.le,hc,by linarith,?_⟩
  rw [add_comm,← lt_sub_iff_add_lt]
  exact (div_lt_iff₀ (by linarith : 0 < (K : ℝ))).mpr (by linarith)

theorem bands (z : ℝ) (hz : 1 < z) :
    ∃ K j₀ : ℕ, 4 ≤ K ∧ 0 < price K ∧
      ∀ J : ℕ, ((dips K J).card : ℝ)*price K ≤ 8 * √(((J : ℝ)+1)*log K) ∧
        ∀ j : ℕ, j₀ ≤ j → j < J → j ∉ dips K J →
          ∀ n : ℕ, K^(j+1) ≤ n → n ≤ K^(j+2) →
            (n : ℝ) / cutoff 3 n - (n : ℝ) / size 3 n < z := by
  obtain ⟨K,c,hk,hc,large,good⟩ := choose_band hz
  have hr := cutoff_ratio 3 (by decide) triple_density
  have hi : Tendsto (fun n => (size 3 n : ℝ) / cutoff 3 n) atTop (𝓝 1) := by
    simpa only [inv_div,inv_one] using hr.inv₀ one_ne_zero
  have ht : ∀ᶠ n in atTop, 0 < cutoff 3 n := by
    filter_upwards [hr.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
    by_contra h0
    have h : cutoff 3 n = 0 := by omega
    simp [h] at hn
  let a := c + 16*c^2/K
  let g (n : ℕ) := (size 3 n : ℝ)/cutoff 3 n *
    (a + 20*(K : ℝ)^2*((n : ℝ)/(size 3 n : ℝ)^2))
  have hg : Tendsto g atTop (𝓝 a) := by
    simpa only [mul_zero,add_zero,one_mul] using hi.mul
      ((tendsto_const_nhds (x := a)).add ((squared 3 (by decide)).const_mul (20*(K : ℝ)^2)))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.and (hg.eventually (gt_mem_nhds good)))
  refine ⟨K,N+2,hk,price_pos hk,fun J => ⟨dips_count hk J,?_⟩⟩
  intro j hj hJ keep n lo up
  have flat : (K^2-1)*size 3 (K^j) ≤ size 3 (K^2*K^j) := by
    by_contra! h
    exact keep (mem_filter.mpr ⟨mem_range.mpr hJ,h⟩)
  have grow : j ≤ K^j :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  rw [pow_succ'] at lo
  rw [Nat.add_comm j 2,pow_add] at up
  have ge : K^j ≤ K*K^j := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨pt,hg'⟩ := hN n (by omega)
  exact lt_of_le_of_lt (band_real hk (by omega) lo up pt hc large flat) hg'

end EdgeTransfer.Parity
#print axioms EdgeTransfer.Parity.choose_band
#print axioms EdgeTransfer.Parity.bands
