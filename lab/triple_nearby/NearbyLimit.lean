/- Copyright (c) 2026 Alexander Stephen Donahue and contributors.
SPDX-License-Identifier: Apache-2.0 -/
import Nearby
import MatchLimit

/-! A necessary and sufficient condition for the zero-limit problem,
stated solely with two local gaps in near-maximal sets. -/
set_option autoImplicit false
namespace EdgeTransfer.Parity
open Filter Topology
noncomputable section

def scale (n : ℕ) : ℝ := (n : ℝ) / (size 3 n : ℝ)^2

private theorem scale_zero : Tendsto scale atTop (𝓝 0) := squared 3 (by decide)

private theorem scale_ge (n : ℕ) : 0 ≤ scale n := by unfold scale; positivity

/-- The width can oscillate, including returning to bounded values. -/
theorem strip_decay (w : ℕ → ℕ) (C : ℝ) (hc : 1 ≤ C)
    (width : ∀ᶠ n in atTop, w n * scale n ≤ C) :
    Tendsto (fun n => size 3 (w n) * scale n) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have cp : 0 < C := by linarith
  obtain ⟨m,hm⟩ := eventually_atTop.mp
    (triple_density.eventually (gt_mem_nhds (by positivity : 0 < ε/C)))
  have tiny : Tendsto (fun n => (m : ℝ) * scale n) atTop (𝓝 0) := by
    simpa using scale_zero.const_mul (m : ℝ)
  filter_upwards [width,tiny.eventually (gt_mem_nhds he)] with n cap sm
  have sg := scale_ge n
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  by_cases lt : w n ≤ m
  · obtain ⟨B,hB,eq⟩ := size_attained 3 (w n) (by decide)
    have le := Finset.card_le_card hB.1
    rw [eq,Finset.card_range] at le
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (show (size 3 (w n) : ℝ) ≤ m by exact_mod_cast le.trans lt) sg) sm
  have wp : (0:ℝ) < w n := by exact_mod_cast (show 0 < w n by omega)
  have rat : (size 3 (w n) : ℝ) / w n < ε/C := hm _ (by omega)
  calc
    _ = ((size 3 (w n) : ℝ)/w n) * ((w n : ℝ) * scale n) := by field_simp
    _ ≤ ((size 3 (w n) : ℝ)/w n) * C :=
      mul_le_mul_of_nonneg_left cap (by positivity)
    _ < ε := (lt_div_iff₀ cp).mp rat

theorem discrepancy_iff :
    Tendsto (fun n : ℕ => (n : ℝ) / cutoff 3 n - (n : ℝ) / size 3 n) atTop (𝓝 0) ↔
    Tendsto (fun n => ((size 3 n - cutoff 3 n : ℕ) : ℝ) * scale n) atTop (𝓝 0) := by
  have hr := cutoff_ratio 3 (by decide) triple_density
  have ht : ∀ᶠ n in atTop, 0 < cutoff 3 n := by
    filter_upwards [hr.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
    by_contra h0
    have hz : cutoff 3 n = 0 := by omega
    simp [hz] at hn
  have hi : Tendsto (fun n => (size 3 n : ℝ) / cutoff 3 n) atTop (𝓝 1) := by
    simpa only [inv_div,inv_one] using hr.inv₀ one_ne_zero
  constructor
  · intro h
    have p := hr.mul h
    rw [mul_zero] at p
    apply p.congr'
    filter_upwards [ht] with n hn
    have hp : (0:ℝ) < cutoff 3 n := by exact_mod_cast hn
    have hb : (0:ℝ) < size 3 n := by exact_mod_cast hn.trans_le (cutoff_upper 3 n)
    dsimp only [scale]
    rw [Nat.cast_sub (cutoff_upper 3 n)]
    field_simp
  · intro h
    have p := hi.mul h
    rw [mul_zero] at p
    apply p.congr'
    filter_upwards [ht] with n hn
    have hp : (0:ℝ) < cutoff 3 n := by exact_mod_cast hn
    have hb : (0:ℝ) < size 3 n := by exact_mod_cast hn.trans_le (cutoff_upper 3 n)
    dsimp only [scale]
    rw [Nat.cast_sub (cutoff_upper 3 n)]
    field_simp

/-- The criterion quantifies over free sets, with no degree or transfer
condition. The two short gaps may come from different sets. -/
theorem nearby_iff :
    Tendsto (fun n : ℕ => (n : ℝ) / cutoff 3 n - (n : ℝ) / size 3 n) atTop (𝓝 0) ↔
    ∃ (C : ℝ) (h w : ℕ → ℕ), 1 ≤ C ∧
      Tendsto (fun n => w n * scale n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, (h n + 1 : ℕ) * scale n ≤ C ∧
        ∃ t, size 3 n ≤ t + w n ∧ Nearby n t (h n) := by
  rw [discrepancy_iff]
  constructor
  · intro h
    refine ⟨1,fun _ => 0,fun n => size 3 n - cutoff 3 n,le_rfl,h,?_⟩
    filter_upwards [eventually_ge_atTop 3,
      scale_zero.eventually (gt_mem_nhds zero_lt_one)] with n hn hc
    exact ⟨by simpa using hc.le, cutoff 3 n + 2,by omega,nearby_attain hn⟩
  · rintro ⟨C,h,w,hc,small,ok⟩
    have decay := strip_decay (fun n => h n + 1) C hc (ok.mono (fun _ a => a.1))
    have lim := (small.add (scale_zero.const_mul (2:ℝ))).add decay
    rw [mul_zero,add_zero,add_zero] at lim
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    · filter_upwards with n
      exact mul_nonneg (Nat.cast_nonneg _) (scale_ge _)
    filter_upwards [ok] with n hn
    obtain ⟨t,hw,near⟩ := hn.2
    have upper := nearby_upper near
    have le : size 3 n - cutoff 3 n ≤ w n + 2 + size 3 (h n+1) := by omega
    have real : ((size 3 n - cutoff 3 n : ℕ) : ℝ) ≤
        (w n : ℝ) + 2 + size 3 (h n+1) := by exact_mod_cast le
    simpa only [add_mul] using mul_le_mul_of_nonneg_right real (scale_ge n)

end
end EdgeTransfer.Parity
#print axioms EdgeTransfer.Parity.strip_decay
#print axioms EdgeTransfer.Parity.discrepancy_iff
#print axioms EdgeTransfer.Parity.nearby_iff
