import Comparison

/-!
# Sharp growing windows under the linear logarithmic condition

This extends the two-prime growing-windows argument. The PNT supply
and the passage to the supremum adapt Growing.lean from the frontier
dossier. The intermediate comparison uses the recursive prime grid.
-/
open Filter Topology
open scoped Chebyshev
noncomputable section
namespace ScaleGrowth.Wide
set_option maxHeartbeats 1600000

private theorem enough_primes (d : ℕ) (hd : 0 < d) :
    ∀ᶠ y : ℕ in atTop, ∀ k : ℕ, (d+1)*y ≤ k →
      (y:ℝ)/2 < (Nat.primesLE ((d+1)*y) \ Nat.primesLE (d*y)).card * Real.log k := by
  have ha := theta_scaled chebyshev_asymptotic d hd
  have hb := theta_scaled chebyshev_asymptotic (d+1) (by omega)
  have delta : (1/2 : ℝ) < (↑(d+1) : ℝ) - d := by push_cast; linarith
  filter_upwards [(hb.sub ha).eventually (Ioi_mem_nhds delta), eventually_gt_atTop 0] with y h hy
  intro k hk
  let S := Nat.primesLE ((d+1)*y) \ Nat.primesLE (d*y)
  have sub : Nat.primesLE (d*y) ⊆ Nat.primesLE ((d+1)*y) := by
    intro p hp
    rw [Nat.mem_primesLE] at hp ⊢
    exact ⟨hp.1.trans (Nat.mul_le_mul_right _ (Nat.le_succ d)),hp.2⟩
  have compare_sum : (y : ℝ)/2 < ∑ p ∈ S, Real.log p := by
    change (1/2 : ℝ) < θ (↑((d+1)*y) : ℝ) / (y : ℝ) - θ (↑(d*y) : ℝ) / (y : ℝ) at h
    rw [← sub_div, lt_div_iff₀ (Nat.cast_pos.mpr hy),
        Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log] at h
    have hsum := Finset.sum_sdiff sub (f := fun p : ℕ => Real.log p)
    dsimp [S]
    linarith
  have ub : (∑ p ∈ S, Real.log p) ≤ S.card * Real.log (k : ℝ) := by
    calc
      _ ≤ ∑ _p ∈ S, Real.log (k : ℝ) := by
        refine Finset.sum_le_sum ?_
        intro p hp
        obtain ⟨le, prime⟩ := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1
        exact Real.log_le_log (Nat.cast_pos.mpr prime.pos) (Nat.cast_le.mpr (le.trans hk))
      _ = _ := by simp
  exact compare_sum.trans_le ub

/-- A real window need not be monotone or integer valued. -/
def LinearWindow (C : ℕ → ℝ) : Prop :=
  (∀ᶠ k in atTop, 2 ≤ C k) ∧
  Tendsto (fun k : ℕ => C k * Real.log k / k) atTop (𝓝 0)

theorem uniform_comparison {C : ℕ → ℝ} (hc : LinearWindow C) (t : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ N X : ℕ, 0 < X → (X:ℝ) ≤ C k*N →
      (t:ℝ)*k*X*r k N ≤ ((t:ℝ)*k+t+1)*N*r k X := by
  let d := 4*t+2
  let M := 40+32*((d:ℝ)+2)
  have hd : 0 < d := by unfold d; omega
  have pm : 0 < M := by unfold M; positivity
  obtain ⟨Y,hY⟩ := eventually_atTop.mp (enough_primes d hd)
  have eps : (0 : ℝ) < 1/((4*(t:ℝ)+1)*M) := by positivity
  filter_upwards [hc.1, hc.2.eventually (Iio_mem_nhds eps),
    eventually_ge_atTop ((Y+d+1)*(d+1)),eventually_gt_atTop 0] with k ck small hk pos
  let y := k/(d+1)
  have big : Y+d+1 ≤ y := (Nat.le_div_iff_mul_le (by omega)).2 hk
  have low : (d+1)*y ≤ k := Nat.mul_div_le k (d+1)
  have high : k ≤ (d+2)*y := by
    have rm := Nat.mod_lt k (show 0 < d+1 by omega)
    have a : (d+1)*y + k%(d+1) = k := Nat.div_add_mod k (d+1)
    grind only
  have many := hY y (by omega) k low
  let S := Nat.primesLE ((d+1)*y) \ Nat.primesLE (d*y)
  have spec : ∀ p ∈ S, IsPrime p ∧ d*y < p ∧ p ≤ (d+1)*y := by
    intro p hp
    obtain ⟨mem,out⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨ub,pr⟩ := Nat.mem_primesLE.mp mem
    exact ⟨Nat.prime_def.mp pr,lt_of_not_ge fun le => out (Nat.mem_primesLE.mpr ⟨le,pr⟩),ub⟩
  have g : Grid k (d*y+1) (M*Real.log k) (M*Real.log k/k) :=
    interval_grid pos low high (by unfold d; omega) spec many
  have q2 : 2 ≤ d*y+1 := Nat.succ_le_succ (Nat.mul_pos hd (by omega))
  have qk : d*y+1 ≤ k := by rw [Nat.succ_mul] at low; omega
  have near : (2*(t:ℝ)+1)*k ≤ (2*(t:ℝ)+2)*(((d*y+1:ℕ):ℝ)-1) := by
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    have hnear : (2*t+1)*(d+2) ≤ (2*t+2)*d := by unfold d; grind only
    have u := Nat.mul_le_mul_left (2*t+1) high
    have w := Nat.mul_le_mul_right y hnear
    exact_mod_cast (show (2*t+1)*k ≤ (2*t+2)*(d*y) by grind only)
  change C k * Real.log k / k < 1/((4*(t:ℝ)+1)*M) at small
  have pk : (0:ℝ) < k := by positivity
  have lim := (div_lt_div_iff₀ pk (by positivity)).mp small
  have hl : 0 ≤ Real.log k := Real.log_nonneg (Nat.one_le_cast.mpr pos)
  have pc : 0 ≤ C k := by linarith
  have res : M*Real.log k*C k ≤ k := by
    linarith [show 0 ≤ (t:ℝ)*M*Real.log k*C k by positivity]
  have mesh : 4*(t:ℝ)*(M*Real.log k/k)*C k ≤ 1 := by
    field_simp
    linarith [show 0 ≤ M*Real.log k*C k by positivity]
  intro N X hx span
  exact comparison pos q2 qk hx (Nat.cast_nonneg t) (by positivity)
    (by positivity) near res mesh g span

/-- Sharp first-order density loss, uniform across the entire window. -/
theorem sharp_real_windows {C : ℕ → ℝ} (hc : LinearWindow C) :
    Tendsto (fun k : ℕ => (k:ℝ)*W k (C k)) atTop (𝓝 1) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    filter_upwards [hc.1, W_lower (show (1 : ℝ) < 2 by norm_num),
      eventually_ge_atTop 3] with k ck lo hk
    have mono : W k 2 ≤ W k (C k) := by
      apply csSup_le (windows_nonempty k (by norm_num : (1 : ℝ) < 2))
      rintro x ⟨N,X,hn,hx,h,rfl⟩
      exact le_csSup (windows_bounded hk _) ⟨N,X,hn,hx,
        h.trans (mul_le_mul_of_nonneg_right ck (Nat.cast_nonneg _)),rfl⟩
    exact ha.trans_le (lo.trans (mul_le_mul_of_nonneg_left mono (Nat.cast_nonneg k)))
  · intro B hB
    obtain ⟨u, hu⟩ := exists_nat_one_div_lt (sub_pos.mpr hB)
    let t := u+1
    have ht : (0 : ℝ) < t := Nat.cast_pos.mpr (by unfold t; omega)
    have tB : 1 + 1 / (t : ℝ) < B := by unfold t; push_cast; linarith
    filter_upwards [hc.1, uniform_comparison hc t, eventually_ge_atTop 3] with k ck payAll hk
    have pk : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    apply lt_of_le_of_lt _ tB
    rw [mul_comm, ← le_div_iff₀ pk]
    apply csSup_le (windows_nonempty k (show (1 : ℝ) < C k by linarith))
    rintro x ⟨N, X, hn, hx, hxN, rfl⟩
    have pay := payAll N X hx hxN
    have hn' : (0 : ℝ) < N := Nat.cast_pos.mpr hn
    have rx := r_cast_pos hk hx
    rw [density_ratio]
    field_simp
    linarith

/-- The integer multiplier case. -/
theorem sharp_linear_windows {C : ℕ → ℕ}
    (hc : ∀ᶠ k in atTop, 2 ≤ C k)
    (hlim : Tendsto (fun k : ℕ => (C k:ℝ)*Real.log k/k) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => (k:ℝ)*W k (C k:ℝ)) atTop (𝓝 1) := by
  apply sharp_real_windows (C:= fun k => (C k:ℝ))
  refine ⟨?_,hlim⟩
  filter_upwards [hc] with k h
  exact_mod_cast h

#print axioms uniform_comparison
#print axioms sharp_real_windows
#print axioms sharp_linear_windows
end ScaleGrowth.Wide
