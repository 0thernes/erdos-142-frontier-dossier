import Sharp
import WindowCost

/-! Sharp density variation throughout C(k) log k = o(k). -/
open Filter Topology
open scoped Chebyshev
noncomputable section
namespace ScaleGrowth
set_option maxHeartbeats 1200000

private theorem enough_primes (d : ℕ) (hd : 0 < d) :
    ∀ᶠ y : ℕ in atTop, ∀ k : ℕ, (d+1)*y ≤ k →
      (y : ℝ)/2 < ((Nat.primesLE ((d+1)*y) \ Nat.primesLE (d*y)).card : ℝ) * Real.log k := by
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

def lossConstant (d t : ℕ) : ℝ :=
  16 * (Real.log 2)⁻¹ + 40 * (2*((d:ℝ)+2)) + 32*(t:ℝ)*(2*((d:ℝ)+2))

lemma grid_sizes {d t n C : ℕ} {K L y : ℝ} (hk : 0 < K) (hl : 0 ≤ L)
    (ck : 2 ≤ C) (upper : K ≤ ((d:ℝ)+2)*y)
    (mass : y/2 < (n : ℝ)*L) (small : (C:ℝ)*L*lossConstant d t < K) :
    2 ≤ n ∧ (16*(L/Real.log 2)+40*(K/n))*C ≤ K ∧ 32*(t:ℝ)*(K/n)*C ≤ K := by
  let A := 2*((d:ℝ)+2)
  have hA : 0 < A := by unfold A; positivity
  have e : K < A*L*n := by
    have b := mul_lt_mul_of_pos_left mass (show (0:ℝ) < (d:ℝ)+2 by positivity)
    unfold A
    linarith only [upper,b]
  have log2 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have c : (2:ℝ) ≤ C := by exact_mod_cast ck
  change (C:ℝ)*L*(16 * (Real.log 2)⁻¹ + 40*A + 32*(t:ℝ)*A) < K at small
  have first : 0 ≤ (C:ℝ)*L*(16 * (Real.log 2)⁻¹) := by positivity
  have second : 0 ≤ (C:ℝ)*L*(40*A) := by positivity
  have third : 0 ≤ (C:ℝ)*L*(32*(t:ℝ)*A) := by positivity
  have big : 2 ≤ n := by
    by_contra! h
    have ne : (n:ℝ) ≤ 1 := by exact_mod_cast (show n ≤ 1 by omega)
    have ne' := mul_le_mul_of_nonneg_left ne (mul_nonneg hA.le hl)
    have ce := mul_le_mul_of_nonneg_left c (mul_nonneg hA.le hl)
    linarith only [ne',ce,e,first,third,small,hk]
  have bound : K/n ≤ A*L := (div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < n))).mpr e.le
  refine ⟨big,?_,?_⟩
  · rw [div_eq_mul_inv L]
    linarith only [mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg C), small, third]
  · have v := mul_le_mul_of_nonneg_right bound (show 0 ≤ (t:ℝ)*C by positivity)
    linarith only [v,small,first,second]

/-- This is the only growth restriction on the integer range. -/
def WideWindow (C : ℕ → ℕ) : Prop :=
  (∀ᶠ k in atTop, 2 ≤ C k) ∧
  Tendsto (fun k : ℕ => (C k : ℝ) * Real.log k / k) atTop (𝓝 0)

theorem wide_comparison {C : ℕ → ℕ} (hc : WideWindow C) (t : ℕ) :
    ∀ᶠ k in atTop, ∀ N X, 0 < X → X ≤ C k*N →
      (t*k)*X*r k N ≤ (t*k+t+1)*N*r k X := by
  let d := 4*t+2
  have hd : 0 < d := by unfold d; omega
  obtain ⟨Y,hY⟩ := eventually_atTop.mp (enough_primes d hd)
  have log2 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have eps : (0:ℝ) < 1/lossConstant d t := by unfold lossConstant; positivity
  filter_upwards [hc.1, hc.2.eventually (Iio_mem_nhds eps),
    eventually_ge_atTop ((Y+d+1)*(d+1)),eventually_gt_atTop 0] with k ck small hk pos
  let y := k/(d+1)
  have big : Y+d+1 ≤ y := (Nat.le_div_iff_mul_le (by omega)).2 hk
  have low : (d+1)*y ≤ k := Nat.mul_div_le k (d+1)
  have high : k ≤ (d+2)*y := by
    have rm := Nat.mod_lt k (show 0 < d+1 by omega)
    have a : (d+1)*y + k%(d+1) = k := Nat.div_add_mod k (d+1)
    grind only
  have mass := hY y (by omega) k low
  change (C k : ℝ)*Real.log k/k < 1/lossConstant d t at small
  have loss : 0 < lossConstant d t := by unfold lossConstant; positivity
  have lt := (div_lt_div_iff₀ (Nat.cast_pos.mpr pos) loss).mp small
  rw [one_mul] at lt
  have hi : (k : ℝ) ≤ ((d : ℝ)+2)*y := by exact_mod_cast high
  have logk := Real.log_nonneg (show (1:ℝ) ≤ k by exact_mod_cast pos)
  obtain ⟨many,coarse,fine⟩ := grid_sizes (Nat.cast_pos.mpr pos) logk ck hi mass lt
  let S := Nat.primesLE ((d+1)*y) \ Nat.primesLE (d*y)
  have spec : ∀ p ∈ S, IsPrime p ∧ d*y < p ∧ p ≤ (d+1)*y := by
    intro p hp
    obtain ⟨mem,out⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨ub,pr⟩ := Nat.mem_primesLE.mp mem
    exact ⟨Nat.prime_def.mp pr,lt_of_not_ge fun le => out (Nat.mem_primesLE.mpr ⟨le,pr⟩),ub⟩
  have near : (2*t+1)*k ≤ (2*t+2)*(d*y+1-1) := by
    have hnear : (2*t+1)*(d+2) ≤ (2*t+2)*d := by unfold d; grind only
    have u := Nat.mul_le_mul_left (2*t+1) high
    have w := Nat.mul_le_mul_right y hnear
    rw [Nat.add_sub_cancel]
    grind only
  intro N X hx hxN
  refine net_comparison (S:=S) pos (by have := Nat.mul_pos hd (show 0 < y by omega); omega)
    many ?_ near coarse fine hx hxN
  intro p hp
  obtain ⟨prime,l,u⟩ := spec p hp
  refine ⟨prime,l,u.trans low,?_⟩
  have hh := Nat.mul_le_mul_right y (show d+2 ≤ 2*d by unfold d; omega)
  grind only

/-- The sharp leading constant persists for these growing windows. -/
theorem sharp_wide_windows {C : ℕ → ℕ} (hc : WideWindow C) :
    Tendsto (fun k : ℕ => (k : ℝ) * W k (C k : ℝ)) atTop (𝓝 1) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    filter_upwards [hc.1, W_lower (show (1 : ℝ) < 2 by norm_num),
      eventually_ge_atTop 3] with k ck lo hk
    have ck' : (2 : ℝ) ≤ C k := by exact_mod_cast ck
    have mono : W k 2 ≤ W k (C k) := by
      apply csSup_le (windows_nonempty k (by norm_num : (1 : ℝ) < 2))
      rintro x ⟨N,X,hn,hx,h,rfl⟩
      exact le_csSup (windows_bounded hk _) ⟨N,X,hn,hx,
        h.trans (mul_le_mul_of_nonneg_right ck' (Nat.cast_nonneg _)),rfl⟩
    exact ha.trans_le (lo.trans (mul_le_mul_of_nonneg_left mono (Nat.cast_nonneg k)))
  · intro B hB
    obtain ⟨u, hu⟩ := exists_nat_one_div_lt (sub_pos.mpr hB)
    let t := u+1
    have ht : (0 : ℝ) < t := Nat.cast_pos.mpr (by unfold t; omega)
    have tB : 1 + 1 / (t : ℝ) < B := by unfold t; push_cast; linarith
    filter_upwards [hc.1, wide_comparison hc t, eventually_ge_atTop 3] with k ck payAll hk
    have pk : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    apply lt_of_le_of_lt _ tB
    rw [mul_comm, ← le_div_iff₀ pk]
    apply csSup_le (windows_nonempty k (show (1 : ℝ) < C k by exact_mod_cast (show 1 < C k by omega)))
    rintro x ⟨N, X, hn, hx, hxN, rfl⟩
    have span : X ≤ C k * N := by exact_mod_cast hxN
    have pay : (t : ℝ) * k * X * r k N ≤ ((t : ℝ) * k + t + 1) * N * r k X := by
      exact_mod_cast payAll N X hx span
    have hn' : (0 : ℝ) < N := Nat.cast_pos.mpr hn
    have rx := r_cast_pos hk hx
    rw [density_ratio]
    field_simp
    linarith

#print axioms wide_comparison
#print axioms sharp_wide_windows
end ScaleGrowth
