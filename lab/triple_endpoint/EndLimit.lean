/- Copyright (c) 2026 Alexander Stephen Donahue and contributors.
SPDX-License-Identifier: Apache-2.0 -/
import MatchLimit

/-! A comparison along scales where the extremal density changes little. -/
set_option autoImplicit false
namespace EdgeTransfer.Parity
open Filter Topology

private theorem end_real (K m b t x : ℕ) (c : ℝ) (hk : 4 ≤ K)
    (ht : 0 < t) (hu : t ≤ b)
    (good : (K : ℝ)*x ≤ c*b)
    (hl : (b-t)*m ≤ b*x+16*x*x+20*(K*m)) :
    ((K*m : ℕ) : ℝ)/t - ((K*m : ℕ) : ℝ)/b ≤
    (b : ℝ)/t * (c + 16*c^2/K + 20*K*(((K*m : ℕ) : ℝ)/b^2)) := by
  have kp : 0 < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have tp : 0 < (t : ℝ) := by exact_mod_cast ht
  have bp : 0 < (b : ℝ) := by exact_mod_cast (ht.trans_le hu)
  have lh : ((b : ℝ)-t)*m ≤ (b : ℝ)*x+16*x*x+20*(K*m) := by
    rw [← Nat.cast_sub hu]
    exact_mod_cast hl
  have s := mul_self_le_mul_self (by positivity) good
  have u := mul_le_mul_of_nonneg_left good (show (0:ℝ) ≤ K*b by positivity)
  have v := mul_le_mul_of_nonneg_left lh (sq_nonneg (K : ℝ))
  rw [Nat.cast_mul]
  field_simp
  linarith only [u,v,s]

theorem end_liminf
    (fin : ∀ K m : ℕ, 4 ≤ K → 2 ≤ m →
      (size 3 (K*m) - cutoff 3 (K*m)) * m ≤ size 3 (K*m)*size 3 m +
        16*size 3 m*size 3 m + 20*(K*m))
    (good : ∀ K : ℕ, 2 ≤ K → ∀ c : ℝ, 1 < c → ∀ N : ℕ,
      ∃ m : ℕ, N ≤ m ∧ (K : ℝ) * size 3 m ≤ c * size 3 (K*m)) :
    liminf (fun n : ℕ => (n : ℝ) / cutoff 3 n - (n : ℝ) / size 3 n) atTop ≤ 1 := by
  let f (n : ℕ) := (n : ℝ) / cutoff 3 n - (n : ℝ) / size 3 n
  have hr := cutoff_ratio 3 (by decide) triple_density
  have hi : Tendsto (fun n => (size 3 n : ℝ) / cutoff 3 n) atTop (𝓝 1) := by
    simpa only [inv_div,inv_one] using hr.inv₀ one_ne_zero
  have ht : ∀ᶠ n in atTop, 0 < cutoff 3 n := by
    filter_upwards [hr.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
    by_contra h0
    have hz : cutoff 3 n = 0 := by omega
    simp [hz] at hn
  have bd : IsBoundedUnder (· ≥ ·) atTop f := by
    refine ⟨0,?_⟩
    change ∀ᶠ n in atTop, 0 ≤ f n
    filter_upwards [ht] with n hn
    exact sub_nonneg.mpr (div_le_div_of_nonneg_left (by positivity)
      (by exact_mod_cast hn) (by exact_mod_cast cutoff_upper 3 n))
  have cmp (c : ℝ) (hc : 1 < c) (K : ℕ) (hk : 4 ≤ K) :
      liminf f atTop ≤ c + 16*c^2/K := by
    let a := c + 16*c^2/K
    let g (n : ℕ) := (size 3 n : ℝ)/cutoff 3 n * (a + 20*K*((n : ℝ)/(size 3 n : ℝ)^2))
    have hg : Tendsto g atTop (𝓝 a) := by
      simpa only [mul_zero,add_zero,one_mul] using hi.mul
        ((tendsto_const_nhds (x := a)).add ((squared 3 (by decide)).const_mul (20*(K : ℝ))))
    by_contra! hn
    obtain ⟨d,lo,up⟩ := exists_between hn
    have both := ht.and ((eventually_lt_of_lt_liminf up bd).and
      (hg.eventually (gt_mem_nhds lo)))
    obtain ⟨N,hN⟩ := eventually_atTop.1 both
    obtain ⟨m,hm,gm⟩ := good K (by omega) c hc (N+2)
    have ge := Nat.mul_le_mul_right m hk
    obtain ⟨pt,lower,upper⟩ := hN (K*m) (by omega)
    have bound : f (K*m) ≤ g (K*m) :=
      end_real K m _ _ _ c hk pt (cutoff_upper 3 _) gm (fin K m hk (by omega))
    exact (not_lt_of_ge bound) (upper.trans lower)
  change liminf f atTop ≤ 1
  apply le_of_forall_gt
  intro z hz
  obtain ⟨c,hc,hz'⟩ := exists_between hz
  refine lt_of_le_of_lt ?_ hz'
  have hinv : Tendsto (fun K : ℕ => (K : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun K : ℕ => c + 16*c^2/K) atTop (𝓝 c) := by
    simpa only [div_eq_mul_inv,mul_zero,add_zero] using
      ((tendsto_const_nhds (x := c)).add (hinv.const_mul (16*c^2)))
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop 4] with K hk
  exact cmp c hc K hk

end EdgeTransfer.Parity
#print axioms EdgeTransfer.Parity.end_liminf
