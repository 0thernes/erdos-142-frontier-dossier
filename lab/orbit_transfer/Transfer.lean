import Phases
import GeneralRigid

open Filter Topology
namespace Order142.Transfer
noncomputable section

def MultiplicativeBound (v : ℕ → ℝ) : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 2 ≤ n → v (m*n) ≤ v m + v n

theorem iterate {v : ℕ → ℝ} {A : ℝ} (hs : ∀ n, v (n^2) = A * v n) (m j : ℕ) :
    v (m^(2^j)) = A^j * v m := by
  induction j with
  | zero => simp
  | succ j hj =>
    rw [pow_succ, pow_mul, hs, hj, pow_succ]
    ring

private theorem big {m : ℕ} (hm : 2 ≤ m) (j : ℕ) : 2 ≤ m^(2^j) :=
  hm.trans (Nat.le_self_pow (by positivity) m)

/-- An exact modulus on the log scale. -/
theorem squeeze {v : ℕ → ℝ} {A : ℝ} (ha : 1 < A) (hv : Monotone v)
    (hs : ∀ n, v (n^2) = A * v n) (hmul : MultiplicativeBound v)
    (m n s : ℕ) (hm : 2 ≤ m) (l : m ≤ n) (h : n^(2^s) ≤ m^(2^s+1)) :
    v m ≤ v n ∧ v n ≤ (1+(A⁻¹)^s)*v m := by
  have hp : 0 < A := by linarith
  rw [pow_succ] at h
  have c := (hv h).trans (hmul _ _ (big hm s) hm)
  rw [iterate hs,iterate hs] at c
  refine ⟨hv l, ?_⟩
  rw [add_mul, one_mul, inv_pow, inv_mul_eq_div, ← sub_le_iff_le_add',
      le_div_iff₀ (by positivity)]
  linarith

theorem scaled {f v : ℕ → ℝ} {A : ℝ} (ha : 1 < A) (hv : Monotone v)
    (hs : ∀ n, v (n^2) = A * v n) (hmul : MultiplicativeBound v)
    (he : Tendsto (fun n => f n - v n) atTop (𝓝 0))
    (m : ℕ) (hm : 2 ≤ m) (n j : ℕ → ℕ)
    (hj : Tendsto j atTop atTop) (hn : Tendsto n atTop atTop)
    (hlo : ∀ s, m^(2^j s) ≤ n s)
    (hhi : ∀ s, (n s)^(2^s) ≤ (m^(2^j s))^(2^s+1)) :
    Tendsto (fun s => f (n s) / A^(j s)) atTop (𝓝 (v m)) := by
  have hA : 0 < A := by linarith
  have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hA.le)
    (inv_lt_one_of_one_lt₀ ha)
  have hup : Tendsto (fun s : ℕ => (1+(A⁻¹)^s)*v m) atTop (𝓝 (v m)) := by
    simpa using (h0.const_add 1).mul_const (v m)
  have hvn : Tendsto (fun s => v (n s) / A^(j s)) atTop (𝓝 (v m)) := by
    have bound (s : ℕ) := squeeze ha hv hs hmul _ _ _ (big hm (j s)) (hlo s) (hhi s)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    · intro s
      rw [le_div_iff₀ (by positivity), mul_comm, ← iterate hs]
      exact (bound s).1
    · intro s
      rw [div_le_iff₀ (by positivity), mul_assoc, mul_comm (v m), ← iterate hs]
      exact (bound s).2
  have hz := (he.comp hn).div_atTop ((tendsto_pow_atTop_atTop_of_one_lt ha).comp hj)
  have sumlim := hz.add hvn
  rw [zero_add] at sumlim
  apply sumlim.congr'
  filter_upwards with s
  simp only [Function.comp_apply, sub_div, sub_add_cancel]

theorem chain_growth : Tendsto chain atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2:ℕ) by decide)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (3:ℕ) by decide))

/-- A single cubing chain determines the dilation at every integer. -/
theorem recover {f v : ℕ → ℝ} {A b : ℝ} (ha : 1 < A) (hv : Monotone v)
    (hs : ∀ n, v (n^2) = A * v n) (hmul : MultiplicativeBound v)
    (he : Tendsto (fun n => f n - v n) atTop (𝓝 0)) (hf : Tendsto f atTop atTop)
    (hr : Tendsto (fun i => f ((chain i)^3) / f (chain i)) atTop (𝓝 b))
    (m : ℕ) (hm : 2 ≤ m) : v (m^3) = b*v m := by
  choose i j hi hj hlo hhi using sandwich m hm
  have ti : Tendsto i atTop atTop := tendsto_atTop_mono hi tendsto_id
  have tj : Tendsto j atTop atTop := tendsto_atTop_mono hj tendsto_id
  let n := chain ∘ i
  have hn : Tendsto n atTop atTop := chain_growth.comp ti
  have hn3 : Tendsto (fun s => (n s)^3) atTop atTop :=
    (tendsto_pow_atTop (α := ℕ) (show 3 ≠ 0 by decide)).comp hn
  have h1 := scaled ha hv hs hmul he m hm n j tj hn hlo hhi
  have h2 := scaled ha hv hs hmul he (m^3) (hm.trans (Nat.le_self_pow (by decide) _))
    _ j tj hn3 (by
      intro s
      rw [← pow_mul,Nat.mul_comm 3,pow_mul]
      exact Nat.pow_le_pow_left (hlo s) 3) (by
      intro s
      rw [← pow_mul, Nat.mul_comm 3, pow_mul, ← pow_mul m 3, Nat.mul_comm 3, pow_mul,
        ← pow_mul (m^(2^j s)) 3, Nat.mul_comm 3, pow_mul]
      exact Nat.pow_le_pow_left (hhi s) 3)
  refine tendsto_nhds_unique h2 (((hr.comp ti).mul h1).congr' ?_)
  filter_upwards [(hf.comp hn).eventually_gt_atTop 0] with s hpos
  change 0 < f (n s) at hpos
  change f ((n s)^3) / f (n s) * (f (n s) / A^(j s)) = _
  rw [← mul_div_assoc, div_mul_cancel₀ _ hpos.ne']

#print axioms iterate
#print axioms squeeze
#print axioms scaled
#print axioms chain_growth
#print axioms recover
end
end Order142.Transfer
