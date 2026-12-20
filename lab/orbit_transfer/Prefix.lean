import Signed
/- Local oscillation adapted from Order142.Smooth in the Frontier Dossier. -/

open Filter Topology
namespace Order142.Transfer

private theorem quotient_estimate {x y u v M e : ℝ}
    (hx : 0 < x) (hu : 0 < u) (hM : 0 ≤ M)
    (hr : |y/x| ≤ M) (hs : |v/u| ≤ M)
    (h1 : |x-u| ≤ e) (h2 : |y-v| ≤ e) :
    |y^2/x - v^2/u| ≤ (M+M)*e + (M*M)*e := by
  have id : y^2/x - v^2/u = (y/x+v/u)*(y-v) - (y/x)*(v/u)*(x-u) := by
    field_simp
    ring
  have sum : |y/x+v/u| ≤ M+M :=
    (abs_add_le _ _).trans (add_le_add hr hs)
  have prod : |(y/x)*(v/u)| ≤ M*M := by
    rw [abs_mul]
    exact mul_le_mul hr hs (abs_nonneg _) hM
  rw [id]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul ((y/x)*(v/u))]
  exact add_le_add (mul_le_mul sum h2 (abs_nonneg _) (by positivity))
    (mul_le_mul prod h1 (abs_nonneg _) (by positivity))

/-- Bounded power ratios preserve local oscillation for the nonlinear
curvature, so signed Cesàro convergence detects its pointwise limit. -/
theorem local_osc (f : ℕ → ℝ) (p : ℕ) (hp : 2 ≤ p) (hf : Tendsto f atTop atTop)
    (hb : ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ n in atTop, f (n^p) ≤ M * f n)
    (hs : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ m n : ℕ, 2 ≤ m → m ≤ n →
      (n : ℝ) ≤ (1+δ)*m → |f n - f m| ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ m n : ℕ, 2 ≤ m → m ≤ n →
      (n : ℝ) ≤ (1+δ)*m → |curvature f p n - curvature f p m| ≤ ε := by
  obtain ⟨M,hM,hb⟩ := hb
  have mp : 0 < M := by linarith
  have pp : p ≠ 0 := by omega
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hf.eventually_gt_atTop 0).and hb)
  have ratio (m : ℕ) (hm : N ≤ m) : |f (m^p) / f m| ≤ M := by
    have a := (hN m hm).1
    have b := (hN (m^p) (hm.trans (Nat.le_self_pow pp m))).1
    rw [abs_of_pos (div_pos b a)]
    exact (div_le_iff₀ a).mpr (hN m hm).2

  intro ε hε
  let e := ε / (1+(M+M)+M*M)
  have ep : 0 < e := by unfold e; positivity
  obtain ⟨δ,hδ,osc⟩ := hs e ep
  have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have good (j : ℕ) : ∀ᶠ x : ℝ in 𝓝[>] 0, (1+x)^j < 1+δ := by
    have lim : Tendsto (fun x : ℝ => (1+x)^j) (𝓝[>] 0) (𝓝 1) := by
      simpa only [add_zero, one_pow] using (hid.const_add (1:ℝ)).pow j
    exact lim.eventually (gt_mem_nhds (by linarith))
  have pos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have small : ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1/((N:ℝ)+1) :=
    hid.eventually (gt_mem_nhds (by positivity))
  obtain ⟨x,hx,small,e1,ep1,ep2⟩ :=
    (pos.and (small.and ((good 1).and ((good p).and (good (p^2)))))).exists
  refine ⟨x,hx,?_⟩
  intro m n hm hmn h
  by_cases hn : N ≤ m
  · have aux (j : ℕ) (hj : j ≠ 0) (he : (1+x)^j < 1+δ) :
        |f (n^j) - f (m^j)| ≤ e := by
      apply osc _ _ (hm.trans (Nat.le_self_pow hj _)) (Nat.pow_le_pow_left hmn j)
      rw [Nat.cast_pow, Nat.cast_pow]
      calc
        (n : ℝ)^j ≤ ((1+x)*m)^j := pow_le_pow_left₀ (by positivity) h j
        _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right he.le (by positivity)
    have a := aux 1 (by decide) e1
    simp only [pow_one] at a
    have b := aux p pp ep1
    have c := aux (p^2) (by positivity) ep2
    have nn := hn.trans hmn
    have d := quotient_estimate (hN n nn).1 (hN m hn).1 mp.le (ratio n nn) (ratio m hn) a b
    unfold curvature
    rw [sub_sub_sub_comm]
    apply (abs_sub _ _).trans
    refine (add_le_add c d).trans ?_
    have eq : (1+(M+M)+M*M) * e = ε := mul_div_cancel₀ _ (by positivity)
    linarith only [eq]
  · have s := (lt_div_iff₀ (by positivity : 0 < (N:ℝ)+1)).mp small
    have l : (m:ℝ) ≤ N := by exact_mod_cast (show m ≤ N by omega)
    have u : (n:ℝ) < m+1 := by linarith [mul_le_mul_of_nonneg_left l hx.le]
    have u' : n < m+1 := by exact_mod_cast u
    have eq : m = n := by omega
    rw [eq, sub_self, abs_zero]
    exact hε.le

open Defect142 Finset

/-- The most recent fixed fraction of a prefix controls the discrepancy
between its last observation and its signed arithmetic mean. -/
theorem prefix_gap (g : ℕ → ℝ)
    (ho : ∃ δ : ℝ, 0 < δ ∧ ∀ m n : ℕ, 2 ≤ m → m ≤ n →
      (n : ℝ) ≤ (1+δ)*m → |g n - g m| ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → |means g n - g n| ≤ C := by
  obtain ⟨δ,hδ,osc⟩ := ho
  let r := min (δ/4) (1/4)
  have rp : 0 < r := by unfold r; positivity
  have r1 : r ≤ 1/4 := min_le_right _ _
  have r2 : r ≤ δ/4 := min_le_left _ _
  obtain ⟨N,hN⟩ := exists_nat_gt (2/r)
  let B := ∑ i ∈ range (N+1), |means g i - g i|
  have hB (n : ℕ) (hn : n ≤ N) : |means g n - g n| ≤ B :=
    single_le_sum (f := fun i => |means g i - g i|) (fun _ _ => abs_nonneg _)
      (mem_range.mpr (by omega))
  let C := max B (2/r)
  have cp : 0 < C := lt_of_lt_of_le (by positivity : 0 < 2/r) (le_max_right _ _)
  have cr : 2 ≤ C*r := (div_le_iff₀ rp).mp (le_max_right B (2/r))
  refine ⟨C,cp,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hn' : n ≤ N
    · exact le_trans (hB n hn') (le_max_left _ _)
    have p : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hnr : 2 < (n:ℝ)*r :=
      (div_lt_iff₀ rp).mp (hN.trans (by exact_mod_cast (show N < n by omega)))
    let k := ⌊(n:ℝ)*r⌋₊
    have kl : (k:ℝ) ≤ n*r := Nat.floor_le (by positivity)
    have ku : (n:ℝ)*r < k+1 := Nat.lt_floor_add_one _
    have kn' : (k:ℝ) < n := by nlinarith
    have kn : k < n := by exact_mod_cast kn'
    have kp : 1 < (k:ℝ) := by linarith
    have kp' : 1 < k := by exact_mod_cast kp
    let m := n-k
    have eq : m+k = n := Nat.sub_add_cancel kn.le
    have eq' : (m:ℝ)+k=n := by exact_mod_cast eq
    have mk : (k:ℝ) ≤ m := by nlinarith
    have m2 : 2 ≤ m := by
      have : k ≤ m := by exact_mod_cast mk
      omega
    have ml : m < n := by omega
    have mn : (n:ℝ) ≤ (1+δ)*m := by nlinarith
    have iv := ih m ml (by omega)
    have mp : 0 < (m:ℝ) := by positivity
    unfold means at iv ⊢
    rw [← mul_le_mul_iff_right₀ mp, ← abs_of_pos mp, ← abs_mul, abs_of_pos mp,
      mul_sub,mul_div_cancel₀ _ mp.ne'] at iv
    have mid := osc m n m2 ml.le mn
    have head : |(∑ i ∈ range m, g i) - m*g n| ≤ m*C + m := by
      have e := mul_le_mul_of_nonneg_left mid mp.le
      rw [← abs_of_pos mp, ← abs_mul, abs_of_pos mp, mul_one] at e
      apply (abs_sub_le _ ((m:ℝ)*g m) _).trans
      rw [abs_sub_comm ((m:ℝ)*g m), ← mul_sub]
      exact add_le_add iv e
    have tail : |(∑ i ∈ range k, g (m+i)) - k*g n| ≤ k := by
      have su := Finset.abs_sum_le_sum_abs (fun i => g (m+i) - g n) (range k)
      have le : (∑ i ∈ range k, |g (m+i)-g n|) ≤ ∑ _i ∈ range k, (1:ℝ) := by
        apply sum_le_sum
        intro i hi
        have := mem_range.mp hi
        rw [abs_sub_comm]
        exact osc (m+i) n (by omega) (by omega)
          (mn.trans (mul_le_mul_of_nonneg_left (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) i])
            (by positivity)))
      simpa only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one] using su.trans le
    rw [← mul_le_mul_iff_right₀ p, ← abs_of_pos p, ← abs_mul, abs_of_pos p,
      mul_sub,mul_div_cancel₀ _ p.ne']
    have sum := sum_range_add g m k
    rw [eq] at sum
    rw [sum,← eq',add_mul,add_sub_add_comm,add_mul]
    apply (abs_add_le _ _).trans
    apply (add_le_add head tail).trans
    have kC : (n:ℝ) ≤ k*C := by
      nlinarith [mul_le_mul_of_nonneg_left cr p.le,
        mul_le_mul_of_nonneg_right (show (n:ℝ)*r ≤ 2*k by linarith) cp.le]
    linarith

#print axioms local_osc
#print axioms prefix_gap
end Order142.Transfer

