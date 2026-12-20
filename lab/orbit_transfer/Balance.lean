import Prefix
import OneChain

open Filter Topology Real Defect142
noncomputable section
namespace Order142.Transfer

def q (f : ℕ → ℝ) (n : ℕ) := f (n^2) / f n
def avg (f : ℕ → ℝ) := means (curvature f 2)

/-- Weighted sum of the actual signed means on j successive squarings. -/
def total (f : ℕ → ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | j+1 => avg f n / f (n^2) + total f (n^2) j

/-- No convergence assumption on the curvature or on either ratio. -/
theorem interval_gap (k : ℕ) (hk : 3 ≤ k) (d B : ℝ) (hd : 0 ≤ d)
    (hf : Tendsto (loss k d B) atTop atTop) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      |avg (loss k d B) n - curvature (loss k d B) 2 n| ≤ C := by
  have hs : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ m n : ℕ, 2 ≤ m → m ≤ n →
      (n : ℝ) ≤ (1+δ)*m → |loss k d B n - loss k d B m| ≤ ε := by
    intro ε hε
    obtain ⟨δ,hδ,he⟩ := slow_shift k hk d hd ε hε
    refine ⟨δ,hδ,fun m n hm hmn' hh => ?_⟩
    simpa only [loss, sub_sub_sub_cancel_right] using he m n hm hmn' hh
  exact prefix_gap _ (local_osc _ 2 (by decide) hf
    (ratio_bound k hk d B hd 2 (by decide) hf) hs 1 zero_lt_one)

private theorem step_bound (f : ℕ → ℝ) (c a C : ℝ) (hc : 0 < c) (ha : 0 < a) (hC : 0 < C)
    (n : ℕ) (hn : 2 ≤ n) (hl : c * log ((n^2 : ℕ):ℝ) ^ a ≤ f (n^2))
    (he : |avg f n - curvature f 2 n| ≤ C) :
    let D := C/(c*((2:ℝ)^a-1))
    |avg f n / f (n^2) - (q f (n^2) - q f n)| ≤
      D / log (n:ℝ) ^ a - D / log ((n^2:ℕ):ℝ) ^ a := by
  have lp : 0 < log (n:ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
  have v : log ((n^2:ℕ):ℝ) ^ a = (2:ℝ)^a * log (n:ℝ)^a := by
    rw [Nat.cast_pow, log_pow, mul_rpow (by positivity) lp.le]
    norm_num
  have hp : 0 < log ((n^2:ℕ):ℝ)^a := by rw [v]; positivity
  have p : 0 < f (n^2) := (mul_pos hc hp).trans_le hl
  have h : q f (n^2) - q f n = curvature f 2 n / f (n^2) := by
    unfold q curvature
    rw [← pow_mul, ← sq, sub_div]
    congr 1
    rw [div_right_comm, sq (f (n^2)), mul_div_cancel_right₀ _ p.ne']
  rw [h, ← sub_div, abs_div, abs_of_pos p]
  dsimp only
  calc
    _ ≤ C / (c * log ((n^2:ℕ):ℝ)^a) :=
      (div_le_div_of_nonneg_right he p.le).trans
        (div_le_div_of_nonneg_left hC.le (by positivity) hl)
    _ = _ := by
      have hp2 := sub_pos.mpr (one_lt_rpow (by norm_num : (1:ℝ)<2) ha)
      rw [v]
      field_simp

/-- The accumulated comparison error stays small independently of how
    many times the interval length is squared. -/
theorem balance (k : ℕ) (hk : 3 ≤ k) (d B : ℝ) (hd : 0 ≤ d)
    (c a : ℝ) (hc : 0 < c) (ha : 0 < a)
    (hl : ∀ᶠ n : ℕ in atTop, c * log (n:ℝ)^a ≤ loss k d B n) :
    let f := loss k d B
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop, ∀ j : ℕ,
      |total f n j - (q f (n^(2^j)) - q f n)| ≤
        D / log (n:ℝ)^a - D / log ((n^(2^j):ℕ):ℝ)^a := by
  let f := loss k d B
  have hf := (of_lower f ⟨c,a,hc,ha,hl⟩).1
  obtain ⟨C,hC,he⟩ := interval_gap k hk d B hd hf
  let D := C/(c*((2:ℝ)^a-1))
  have hp2 := sub_pos.mpr (one_lt_rpow (by norm_num : (1:ℝ)<2) ha)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_ge_atTop 2).and hl)
  refine ⟨D,by unfold D; positivity,eventually_atTop.mpr ⟨N,?_⟩⟩
  intro n hn j
  induction j generalizing n with
  | zero => simp [total]
  | succ j ih =>
    have hn' := (hN n hn).1
    have hn2 := hn.trans (Nat.le_self_pow (by decide : 2 ≠ 0) n)
    have h1 := step_bound f c a C hc ha hC n hn' (hN _ hn2).2 (he n (by omega))
    have h2 := ih _ hn2
    rw [total,pow_succ' (2:ℕ) j,pow_mul n 2]
    have w := (abs_add_le _ _).trans (add_le_add h1 h2)
    dsimp only [D, f] at w ⊢
    convert w using 1 <;> ring_nf

#print axioms interval_gap
#print axioms balance
end Order142.Transfer

