import Signed
import Transfer

open Filter Topology Real Defect142
namespace Order142.Transfer
noncomputable section

theorem mixed_loss (k : ℕ) (hk : 3 ≤ k) (d B : ℝ) (hd : 0 ≤ d)
    (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    loss k d B (m*n) ≤ loss k d B m + loss k d B n +
      (log 2 + B + d * log (2 / log 2)) := by
  have half : rk k n ≤ 2 * rk k ((n+1)/2) :=
    (rk_mono k (show n ≤ 2*((n+1)/2) by omega)).trans (rk_blocks k _ 2)
  have prod : rk k m * rk k n ≤ 2 * rk k (m*n) := by
    refine (Nat.mul_le_mul_left _ half).trans ?_
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (padded_product k hk m n hn)
  have mp : 0 < (m:ℝ) := by positivity
  have np : 0 < (n:ℝ) := by positivity
  have pm : 0 < (rk k m:ℝ) := by exact_mod_cast rk_pos k hk m (by omega)
  have pn : 0 < (rk k n:ℝ) := by exact_mod_cast rk_pos k hk n (by omega)
  have pmn : 0 < (rk k (m*n):ℝ) := by exact_mod_cast rk_pos k hk (m*n) (by positivity)
  have l := log_le_log (mul_pos pm pn)
    (show (rk k m:ℝ)*rk k n ≤ 2*rk k (m*n) by exact_mod_cast prod)
  rw [log_mul pm.ne' pn.ne',log_mul (by norm_num) pmn.ne'] at l
  have gm : G k (m*n) ≤ G k m + G k n + log 2 := by
    unfold G
    rw [Nat.cast_mul,log_div (by positivity) pmn.ne',log_mul mp.ne' np.ne',
      log_div mp.ne' pm.ne',log_div np.ne' pn.ne']
    linarith
  have p2 : 0 < log 2 := log_pos (by norm_num)
  have lm := log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ m by exact_mod_cast hm)
  have ln := log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ n by exact_mod_cast hn)
  have pm' := p2.trans_le lm
  have pn' := p2.trans_le ln
  have ll : log (m:ℝ)+log (n:ℝ) ≤ log (m:ℝ)*log (n:ℝ)*(2/log 2) := by
    rw [← mul_div_assoc, le_div_iff₀ p2]
    nlinarith [mul_le_mul_of_nonneg_left lm pn'.le, mul_le_mul_of_nonneg_left ln pm'.le]
  have lll := log_le_log (add_pos pm' pn') ll
  rw [log_mul (by positivity) (by positivity),log_mul pm'.ne' pn'.ne'] at lll
  unfold loss shifted
  rw [Nat.cast_mul,log_mul mp.ne' np.ne']
  linarith [mul_le_mul_of_nonneg_left lll hd]

/-- The padding cost and the two fitted lower-order corrections disappear
    in any exact square representative of the interval loss. -/
theorem exact_product (k : ℕ) (hk : 3 ≤ k) (d B : ℝ) (hd : 0 ≤ d)
    {v : ℕ → ℝ} {A : ℝ} (ha : 1 < A)
    (hs : ∀ n, v (n^2) = A * v n)
    (he : Tendsto (fun n => loss k d B n - v n) atTop (𝓝 0)) :
    MultiplicativeBound v := by
  obtain ⟨e,be⟩ := he.abs.bddAbove_range
  have be' (n : ℕ) : |loss k d B n - v n| ≤ e := be ⟨n,rfl⟩
  let D := log 2+B+d*log (2/log 2)+3*e
  have upper (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
      v (m*n) ≤ v m + v n + D := by
    unfold D
    linarith [mixed_loss k hk d B hd m n hm hn, (abs_le.mp (be' (m*n))).1,
      (abs_le.mp (be' m)).2,(abs_le.mp (be' n)).2]
  intro m n hm hn
  have hp : 0 < A := by linarith
  have h0 : Tendsto (fun j : ℕ => D / A^j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt ha)
  have h : v (m*n) - (v m + v n) ≤ 0 := by
    refine ge_of_tendsto h0 (Eventually.of_forall fun j => ?_)
    have u := upper (m^(2^j)) (n^(2^j))
      (hm.trans (Nat.le_self_pow (by positivity) m))
      (hn.trans (Nat.le_self_pow (by positivity) n))
    rw [← mul_pow,iterate hs,iterate hs,iterate hs] at u
    rw [le_div_iff₀ (by positivity)]
    linarith
  linarith

theorem exclude_staircase {v : ℕ → ℝ} (hmul : MultiplicativeBound v)
    (a : v 2 = 1) (b : v 8 = 2) : v 16 ≠ 4 := by
  have h : v 16 ≤ v 8 + v 2 := hmul 8 2 (by decide) (by decide)
  linarith

#print axioms mixed_loss
#print axioms exact_product
#print axioms exclude_staircase
end
end Order142.Transfer
