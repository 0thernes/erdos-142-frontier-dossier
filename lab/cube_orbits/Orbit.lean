import Corollary

open Filter Topology
noncomputable section
namespace Order142
open Defect142

/-- At each integer starting point only an arbitrarily sparse sequence of
successive squarings is needed. The cluster value must be common to all starts. -/
def CommonCube (f : ℕ → ℝ) : Prop :=
  ∃ b : ℝ, ∀ m : ℕ, 2 ≤ m → ∃ s : ℕ → ℕ, Tendsto s atTop atTop ∧
    Tendsto (fun j => f ((m ^ (2 ^ s j)) ^ 3) / f (m ^ (2 ^ s j))) atTop (𝓝 b)

theorem cube_orbit (f v : ℕ → ℝ) (A : ℝ) (hA : 1 < A)
    (hs : ∀ n, v (n^2) = A * v n)
    (hv : Tendsto (fun n => f n - v n) atTop (𝓝 0))
    (hf : Tendsto f atTop atTop) (b : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (s : ℕ → ℕ) (ht : Tendsto s atTop atTop)
    (hb : Tendsto (fun j => f ((m ^ (2 ^ s j)) ^ 3) / f (m ^ (2 ^ s j))) atTop (𝓝 b)) :
    v (m^3) = b * v m := by
  have hp : 0 < A := by linarith
  have it (n j : ℕ) : v (n^(2^j)) = A^j * v n := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, pow_mul, hs, ih, pow_succ]
      ring
  have tend (n : ℕ) (hn : 2 ≤ n) : Tendsto (fun j => n^(2^s j)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (show 1 < n by omega)).comp
      ((tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).comp ht)
  have scaled (n : ℕ) (hn : 2 ≤ n) :
      Tendsto (fun j => f (n^(2^s j)) / A^(s j)) atTop (𝓝 (v n)) := by
    have h := ((hv.comp (tend n hn)).div_atTop
      ((tendsto_pow_atTop_atTop_of_one_lt hA).comp ht)).add_const (v n)
    rw [zero_add] at h
    apply h.congr'
    filter_upwards with j
    simp only [Function.comp_apply, it]
    field_simp
    ring
  have hc : 2 ≤ m^3 := hm.trans (Nat.le_self_pow (by decide : 3 ≠ 0) _)
  refine tendsto_nhds_unique (scaled (m^3) hc) ((hb.mul (scaled m hm)).congr' ?_)
  filter_upwards [(hf.comp (tend m hm)).eventually_gt_atTop 0] with j hj
  change 0 < f (m^(2^s j)) at hj
  rw [← pow_mul, ← pow_mul m 3, Nat.mul_comm 3 (2^s j)]
  rw [pow_mul m (2^s j) 3]
  field_simp

/-- The common cluster condition can replace the entire cubic curvature test. -/
theorem orbit_criterion (k : ℕ) (hk : 3 ≤ k) (d B : ℝ) (hd : 0 ≤ d)
    (hl : ∃ c a : ℝ, 0 < c ∧ 0 < a ∧ ∀ᶠ n : ℕ in atTop,
      c * Real.log (n : ℝ) ^ a ≤ loss k d B n) :
    (Tendsto (means (curvature (loss k d B) 2)) atTop (𝓝 0) ∧
      CommonCube (loss k d B)) ↔
    ∃ C t : ℝ, 0 < C ∧ 0 < t ∧
      Tendsto (fun n => (rk k n : ℝ) / model d B C t n) atTop (𝓝 1) := by
  let f := loss k d B
  obtain ⟨hf,hg⟩ := of_lower f hl
  obtain ⟨w,hw⟩ := shifted_almost k hk d hd
  have ha : ∃ b : ℝ, ∀ m n : ℕ, 2 ≤ m → m ≤ n → f m ≤ f n + b :=
    ⟨w, fun m n hm hmn => by unfold f loss; linarith [hw m n hm hmn]⟩
  constructor
  · rintro ⟨hmn,b,hb⟩
    have hs : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ m n : ℕ, 2 ≤ m → m ≤ n →
        (n : ℝ) ≤ (1+δ)*m → |f n - f m| ≤ ε := by
      intro ε hε
      obtain ⟨δ,hδ,h⟩ := slow_shift k hk d hd ε hε
      refine ⟨δ,hδ,fun m n hm hmn' hh => ?_⟩
      simpa only [f, loss, sub_sub_sub_cancel_right] using h m n hm hmn' hh
    have h2 := (smooth f 2 (by decide) hf (ratio_bound k hk d B hd 2 (by decide) hf) hs).mp hmn
    have hg2 := sparse_growth f 2 (by decide) hf ha hg h2
    obtain ⟨A,hA,hp⟩ := ratio_stability f 2 (by decide) hf ha hg2 h2
    obtain ⟨v,hm,h4,hv⟩ := linear f 2 (by decide) A hA ha hp
    have h9 (n : ℕ) : v (n^3) = b * v n := by
      by_cases hn : 2 ≤ n
      · obtain ⟨s,ht,hr⟩ := hb n hn
        exact cube_orbit f v A hA h4 hv hf b n hn s ht hr
      · have h : n^2 = n ∧ n^3 = n := by
          rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> norm_num
        have he := h4 n
        rw [h.1] at he
        have hz := (mul_eq_zero.mp (show (A-1)*v n = 0 by linarith)).resolve_left (by linarith)
        rw [h.2, hz, mul_zero]
    obtain ⟨m,hM,hfM,hvM⟩ := ((eventually_ge_atTop (2:ℕ)).and
      ((hf.eventually_gt_atTop 1).and (hv.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))))).exists
    have mp : 0 < v m := by linarith
    have hB : 1 < b := by
      have cmp := hm (show m^2 ≤ m^3 by
        rw [show 3 = 2+1 by decide, pow_succ]
        exact Nat.le_mul_of_pos_right _ (by omega))
      rw [h4,h9] at cmp
      exact hA.trans_le (le_of_mul_le_mul_right cmp mp)
    obtain ⟨t,ht,pa,pb⟩ := calibrate v hm m hM mp A b hA hB h4 h9
    obtain ⟨C,hC,form⟩ := rigid t ht v hm
      (by rw [pa]; exact h4) (by rw [pb]; exact h9)
    have cp : 0 < C := by
      by_contra! hc
      rw [form m hM, le_antisymm hc hC, zero_mul] at mp
      exact lt_irrefl _ mp
    refine ⟨C,t,cp,ht,(relative k hk d B C t).mpr (hv.congr' ?_)⟩
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [form n hn]
  · intro hr
    obtain ⟨_,_,h2,h3⟩ := (order_criterion k hk d B hd).mpr hr
    have hg2 := sparse_growth f 2 (by decide) hf ha hg h2
    obtain ⟨b,_,he⟩ := ratio_stability f 3 (by decide) hf ha (cube_growth f hf ha hg2) h3
    have hratio : Tendsto (fun n => f (n^3) / f n) atTop (𝓝 b) := by
      have lim := (he.div_atTop hf).add_const b
      rw [zero_add] at lim
      apply lim.congr'
      filter_upwards [hf.eventually_gt_atTop 0] with n hn
      field_simp
      ring
    refine ⟨means_of_tendsto _ _ h2,b,fun m hm => ⟨id,tendsto_id,?_⟩⟩
    exact hratio.comp ((tendsto_pow_atTop_atTop_of_one_lt (show 1 < m by omega)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))))

#print axioms cube_orbit
#print axioms orbit_criterion
end Order142
