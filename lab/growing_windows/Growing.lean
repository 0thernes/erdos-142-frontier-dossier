import Sharp

/-!
# Sharp density loss over growing ranges

The two-prime argument in Mesh gives a limit, with no prime gap
hypothesis, for integer C(k) ≥ 2 with C(k)^2 log k = o(k).
Type check with the same pins as scale_limits.
-/

open Filter Topology
open scoped Chebyshev
noncomputable section
namespace ScaleGrowth

private theorem close_pair {a y C : ℕ} {S : Finset ℕ}
    (hc : 0 < C) (hy : 0 < y)
    (bounds : ∀ p ∈ S, a < p ∧ p ≤ a + y)
    (many : C*C < S.card) :
    ∃ p ∈ S, ∃ q ∈ S, q+C ≤ p ∧ C*(p-q) ≤ y := by
  let f := fun p : ℕ => ((p-(a+1))*C / y, p%C)
  let T := Finset.range C ×ˢ Finset.range C
  have maps : ∀ p ∈ S, f p ∈ T := by
    intro p hp
    obtain ⟨lb,ub⟩ := bounds p hp
    apply Finset.mem_product.mpr
    constructor
    · apply Finset.mem_range.mpr
      change (p-(a+1))*C/y < C
      rw [Nat.div_lt_iff_lt_mul hy, Nat.mul_comm C y]
      exact Nat.mul_lt_mul_of_pos_right (by omega) hc
    · exact Finset.mem_range.mpr (Nat.mod_lt _ hc)
  have hcard : T.card < S.card := by simpa [T] using many
  obtain ⟨u,hu,v,hv,ne,eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (f := f) (fun {_} h => maps _ h)
  have step : ∀ p ∈ S, ∀ q ∈ S, q < p → f p = f q →
      q+C ≤ p ∧ C*(p-q) ≤ y := by
    intro p _hp q hq hlt same
    have ab := (bounds q hq).1
    obtain ⟨bin,rem⟩ := Prod.mk.inj same
    have pq := Nat.mod_add_div p C
    have qq := Nat.mod_add_div q C
    have l : C*(q/C) < C*(p/C) := by omega
    have l' : q/C + 1 ≤ p/C := Nat.lt_of_mul_lt_mul_left l
    have l'' := Nat.mul_le_mul_left C l'
    rw [Nat.mul_add, Nat.mul_one] at l''
    refine ⟨by omega, ?_⟩
    have top := Nat.lt_div_mul_add (a := (p-(a+1))*C) hy
    rw [bin] at top
    have bottom := Nat.div_mul_le_self ((q-(a+1))*C) y
    have split : (p-(a+1))*C = C*(p-q) + (q-(a+1))*C := by
      rw [Nat.mul_comm C, ← Nat.add_mul]
      congr 1
      omega
    omega
  rcases lt_or_gt_of_ne ne with h | h
  · exact ⟨v,hv,u,hu,step v hv u hu h eq.symm⟩
  · exact ⟨u,hu,v,hv,step u hu v hv h eq⟩

private theorem enough_primes (d : ℕ) (hd : 0 < d) :
    ∀ᶠ y : ℕ in atTop, ∀ k C : ℕ, (d+1)*y ≤ k →
      (C : ℝ)^2 * Real.log k ≤ (y : ℝ)/2 →
      C*C < (Nat.primesLE ((d+1)*y) \ Nat.primesLE (d*y)).card := by
  have ha := theta_scaled chebyshev_asymptotic d hd
  have hb := theta_scaled chebyshev_asymptotic (d+1) (by omega)
  have delta : (1/2 : ℝ) < (↑(d+1) : ℝ) - d := by push_cast; linarith
  filter_upwards [(hb.sub ha).eventually (Ioi_mem_nhds delta), eventually_gt_atTop 0] with y h hy
  intro k C hk hC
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
  have kl : 1 ≤ k := le_trans (Nat.mul_pos (Nat.succ_pos d) hy) hk
  by_contra! bad
  have lim : (S.card : ℝ) ≤ (C : ℝ)^2 := by
    rw [sq]
    exact_mod_cast bad
  have := mul_le_mul_of_nonneg_right lim (Real.log_nonneg (Nat.one_le_cast.mpr kl))
  exact (not_lt_of_ge (ub.trans (this.trans hC))) compare_sum

/-- This is the only growth restriction on the integer range. -/
def SlowWindow (C : ℕ → ℕ) : Prop :=
  (∀ᶠ k in atTop, 2 ≤ C k) ∧
  Tendsto (fun k : ℕ => (C k : ℝ)^2 * Real.log k / k) atTop (𝓝 0)

theorem growing_comparison {C : ℕ → ℕ} (hc : SlowWindow C) (t : ℕ) :
    ∀ᶠ k in atTop, ∀ N X, 0 < X → X ≤ C k*N →
      (t*k)*X*r k N ≤ (t*k+t+1)*N*r k X := by
  let d := 4*t+2
  have hd : 0 < d := by unfold d; omega
  obtain ⟨Y,hY⟩ := eventually_atTop.mp (enough_primes d hd)
  have eps : (0 : ℝ) < 1/(2*((d : ℝ)+2)) := by positivity
  filter_upwards [hc.1, hc.2.eventually (Iio_mem_nhds eps),
    eventually_ge_atTop ((Y+d+1)*(d+1)),eventually_gt_atTop 0] with k ck small hk pos
  let y := k/(d+1)
  have big : Y+d+1 ≤ y := (Nat.le_div_iff_mul_le (by omega)).2 hk
  have low : (d+1)*y ≤ k := Nat.mul_div_le k (d+1)
  have high : k ≤ (d+2)*y := by
    have rm := Nat.mod_lt k (show 0 < d+1 by omega)
    have a : (d+1)*y + k%(d+1) = k := Nat.div_add_mod k (d+1)
    grind only
  have bound : (C k : ℝ)^2 * Real.log k ≤ (y : ℝ)/2 := by
    change (C k : ℝ)^2 * Real.log k / k < 1/(2*((d : ℝ)+2)) at small
    have h := (div_lt_div_iff₀ (Nat.cast_pos.mpr pos) (by positivity)).mp small
    have up : (k : ℝ) ≤ ((d : ℝ)+2)*y := by exact_mod_cast high
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < d+2 by positivity)
    linarith
  have many := hY y (by omega) k (C k) low bound
  let S := Nat.primesLE ((d+1)*y) \ Nat.primesLE (d*y)
  have spec : ∀ p ∈ S, IsPrime p ∧ d*y < p ∧ p ≤ (d+1)*y := by
    intro p hp
    obtain ⟨mem,out⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨ub,pr⟩ := Nat.mem_primesLE.mp mem
    exact ⟨Nat.prime_def.mp pr,lt_of_not_ge fun le => out (Nat.mem_primesLE.mpr ⟨le,pr⟩),ub⟩
  have bounds : ∀ p ∈ S, d*y < p ∧ p ≤ d*y + y := by
    intro p hp
    simpa only [Nat.succ_mul] using (spec p hp).2
  obtain ⟨p,mp,q,mq,gap,meshSize⟩ := close_pair (by omega) (by omega) bounds many
  obtain ⟨hp,lp,up⟩ := spec p mp
  obtain ⟨hq,lq,_⟩ := spec q mq
  intro N X hx hxN
  apply error_bound hp hq (by omega) (up.trans low) hx
  · exact hxN.trans (Nat.mul_le_mul_right N (by omega))
  · have hnear : (2*t+1)*(d+2) ≤ (2*t+2)*d := by unfold d; grind only
    have u := Nat.mul_le_mul_left (2*t+1) high
    have v := Nat.mul_le_mul_left (2*t+2) (show d*y ≤ q-1 by omega)
    have w := Nat.mul_le_mul_right y hnear
    grind only
  · have fine : (2*t+2)*(p-q)*C k ≤ p := by
      have a := Nat.mul_le_mul_left (2*t+2) meshSize
      have b := Nat.mul_le_mul_right y (show 2*t+2 ≤ d by unfold d; omega)
      grind only
    have a := Nat.mul_le_mul_left ((2*t+2)*(p-q)) hxN
    have b := Nat.mul_le_mul_right N fine
    grind only

/-- The sharp leading constant persists for these growing windows. -/
theorem sharp_growing_windows {C : ℕ → ℕ} (hc : SlowWindow C) :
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
    filter_upwards [hc.1, growing_comparison hc t, eventually_ge_atTop 3] with k ck payAll hk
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

#print axioms growing_comparison
#print axioms sharp_growing_windows
end ScaleGrowth
