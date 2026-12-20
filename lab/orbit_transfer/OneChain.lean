import Mixed
import Orbit

open Filter Topology Defect142
namespace Order142.Transfer
noncomputable section

def Square (f : ℕ → ℝ) : Prop :=
  Tendsto (means (curvature f 2)) atTop (𝓝 0)

def Growth (f : ℕ → ℝ) : Prop :=
  ∃ c a : ℝ, 0 < c ∧ 0 < a ∧ ∀ᶠ n : ℕ in atTop,
    c * Real.log (n : ℝ) ^ a ≤ f n

def ChainLimit (f : ℕ → ℝ) (b : ℝ) : Prop :=
  Tendsto (fun i => f ((chain i)^3) / f (chain i)) atTop (𝓝 b)

theorem representative (k : ℕ) (hk : 3 ≤ k) (d B : ℝ) (hd : 0 ≤ d)
    (hl : Growth (loss k d B)) (h : Square (loss k d B)) :
    ∃ A : ℝ, 1 < A ∧ ∃ v : ℕ → ℝ, Monotone v ∧ (∀ n, v (n^2) = A * v n) ∧
      MultiplicativeBound v ∧ Tendsto (fun n => loss k d B n - v n) atTop (𝓝 0) := by
  let f := loss k d B
  obtain ⟨hf,hg⟩ := of_lower f hl
  obtain ⟨w,hw⟩ := shifted_almost k hk d hd
  have ha : ∃ b : ℝ, ∀ m n : ℕ, 2 ≤ m → m ≤ n → f m ≤ f n + b :=
    ⟨w, fun m n hm hmn => by unfold f loss; linarith [hw m n hm hmn]⟩
  have hs : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ m n : ℕ, 2 ≤ m → m ≤ n →
      (n : ℝ) ≤ (1+δ)*m → |f n - f m| ≤ ε := by
    intro ε hε
    obtain ⟨δ,hδ,he⟩ := slow_shift k hk d hd ε hε
    refine ⟨δ,hδ,fun m n hm hmn' hh => ?_⟩
    simpa only [f, loss, sub_sub_sub_cancel_right] using he m n hm hmn' hh
  have h2 := (smooth f 2 (by decide) hf (ratio_bound k hk d B hd 2 (by decide) hf) hs).mp h
  have hg2 := sparse_growth f 2 (by decide) hf ha hg h2
  obtain ⟨A,hA,hp⟩ := ratio_stability f 2 (by decide) hf ha hg2 h2
  obtain ⟨v,hm,h4,hv⟩ := linear f 2 (by decide) A hA ha hp
  exact ⟨A,hA,v,hm,h4,exact_product k hk d B hd hA h4 hv,hv⟩

/-- A scalar limit on a single cubing chain yields the same limit on all integers. -/
theorem chain_to_all (k : ℕ) (hk : 3 ≤ k) (d B : ℝ) (hd : 0 ≤ d)
    (hl : Growth (loss k d B)) (h : Square (loss k d B))
    (b : ℝ) (hb : ChainLimit (loss k d B) b) :
    Tendsto (fun n => loss k d B (n^3) / loss k d B n) atTop (𝓝 b) := by
  let f := loss k d B
  have hf := (of_lower f hl).1
  obtain ⟨A,hA,v,hm,hs,hp,he⟩ := representative k hk d B hd hl h
  have eq := recover hA hm hs hp he hf (b := b) hb
  have err := (he.comp (tendsto_pow_atTop (α := ℕ) (by decide : 3 ≠ 0))).sub
    (he.const_mul b)
  rw [mul_zero, sub_zero] at err
  have hr := (err.div_atTop hf).add_const b
  rw [zero_add] at hr
  apply hr.congr'
  filter_upwards [eventually_ge_atTop 2, hf.eventually_gt_atTop 0] with n hn hpos
  change 0 < loss k d B n at hpos
  simp only [Function.comp_apply,eq n hn, f]
  field_simp
  ring

theorem chain_criterion (k : ℕ) (hk : 3 ≤ k) (d B : ℝ) (hd : 0 ≤ d)
    (hl : Growth (loss k d B)) :
    (Square (loss k d B) ∧ ∃ b, ChainLimit (loss k d B) b) ↔
    ∃ C t : ℝ, 0 < C ∧ 0 < t ∧
      Tendsto (fun n => (rk k n : ℝ) / model d B C t n) atTop (𝓝 1) := by
  let f := loss k d B
  obtain ⟨hf,hg⟩ := of_lower f hl
  constructor
  · rintro ⟨hs,b,hb⟩
    have hr := chain_to_all k hk d B hd hl hs b hb
    apply (orbit_criterion k hk d B hd hl).mp
    refine ⟨hs,b,fun m hm => ⟨id,tendsto_id,?_⟩⟩
    exact hr.comp ((tendsto_pow_atTop_atTop_of_one_lt (show 1 < m by omega)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))))
  · intro h
    obtain ⟨_,_,h2,h3⟩ := (order_criterion k hk d B hd).mpr h
    obtain ⟨w,hw⟩ := shifted_almost k hk d hd
    have ha : ∃ b : ℝ, ∀ m n : ℕ, 2 ≤ m → m ≤ n → f m ≤ f n + b :=
      ⟨w, fun m n hm hmn => by unfold f loss; linarith [hw m n hm hmn]⟩
    have hg2 := sparse_growth f 2 (by decide) hf ha hg h2
    obtain ⟨b,_,he⟩ := ratio_stability f 3 (by decide) hf ha (cube_growth f hf ha hg2) h3
    have hr : Tendsto (fun n => f (n^3) / f n) atTop (𝓝 b) := by
      have lim := (he.div_atTop hf).add_const b
      rw [zero_add] at lim
      apply lim.congr'
      filter_upwards [hf.eventually_gt_atTop 0] with n hn
      field_simp
      ring
    exact ⟨means_of_tendsto _ _ h2,b,hr.comp chain_growth⟩

#print axioms representative
#print axioms chain_to_all
#print axioms chain_criterion
end
end Order142.Transfer
