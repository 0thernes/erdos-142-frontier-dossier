import Endpoint
import MeshCut

/-!
# Simultaneous rounded cuts for the actual interval maximum
The interval and telescoping arguments build on Triple.Gluing, Ratios, BlockSeven
and Endpoint. The maximum, shells and logarithm are those of Energy.
-/
set_option autoImplicit false
namespace TwoCuts
open Finset Extremal Triple
variable {k : ℕ}

theorem laws (hk : 3 ≤ k) : MeshCut.Laws (r k) where
  mono := Extremal.mono k
  sub := Extremal.sub k
  pack := by
    intro a b n ba h
    have ht := glue_tight hk (n-a-b) a b (by omega) (by omega)
    rwa [show n-a-b+a+b = n by omega] at ht

theorem interval (hk : 3 ≤ k) (x y : ℕ) :
    25 * (r k x + r k y) ≤ 43 * r k (x+y) :=
  MeshCut.cut (laws hk) x y

theorem shell (hk : 3 ≤ k) (j : ℕ) : Energy.L k j ≤ 18/25 := by
  obtain ⟨x,y,lo,_,eq⟩ := Energy.attains k j
  have hn : 0 < (r k (x+y) : ℝ) :=
    Nat.cast_pos.mpr (Extremal.positive hk _ (lt_of_lt_of_le (by positivity) lo))
  have h : 25 * ((r k x : ℝ) + r k y) ≤ 43 * (r k (x+y) : ℝ) := by
    exact_mod_cast interval hk x y
  rw [eq, sub_le_iff_le_add, div_le_iff₀ hn]
  linarith only [h]

/-- Keep the cap in the linear charge. The two ranges meet at d = 16/25. -/
theorem local_bound {b c d l : ℝ} (hd : 0 ≤ d) (hd2 : d < 2) (hc : c ≤ 1)
    (hr : (2-d)*c ≤ b+2*d) (hl : l ≤ 18/25) (hf : l ≤ b+d) :
    l ≤ 2*(b-c) + (168/25)*(2*d/(4-d)) := by
  have hp : 0 < 4-d := by linarith only [hd2]
  rw [← sub_le_iff_le_add', ← mul_div_assoc, le_div_iff₀ hp]
  by_cases hs : d ≤ 16/25
  · have hu : (2-d)*(l-2*(b-c)) ≤ (168/25-2*d)*d := by
      linarith only [hr, mul_le_mul_of_nonneg_left hl hd,
        mul_le_mul_of_nonneg_left hf (show 0 ≤ 1-d by linarith only [hs])]
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hd2)
    linarith only [mul_le_mul_of_nonneg_right hu hp.le,
      mul_nonneg (sq_nonneg d) (show 0 ≤ 32/25-2*d by linarith only [hs])]
  · have hu : l-2*(b-c) ≤ 4*d := by
      linarith only [hr, hf, mul_le_mul_of_nonneg_left hc hd]
    linarith only [mul_le_mul_of_nonneg_right hu hp.le,
      mul_nonneg hd (show 0 ≤ 2*d-32/25 by linarith only [hs])]

theorem step (hk : 3 ≤ k) (j : ℕ) :
    Energy.L k j ≤ 2 * (b hk j - b hk (j+1)) + (168/25) * ell k j := by
  have h := local_bound (Moment.d_nonneg hk j) (d_lt hk j) (b_bounds hk (j+1)).2
    (normalized hk j) (shell hk j) (envelope hk j).2
  linarith only [h, log_lower hk j]

theorem tail_bound (hk : 3 ≤ k) (a h : ℕ) :
    ∑ i ∈ range h, Energy.L k (a+i) ≤
      2 * (b hk a - b hk (a+h)) + (168/25) * Energy.delta k a h := by
  unfold Energy.delta
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ, Nat.cast_succ, ← Nat.add_assoc]
    have p := step hk (a+h)
    unfold ell at p
    linarith only [ih,p]

theorem start (hk : 3 ≤ k) (j : ℕ) :
    2 * b hk (j+1) ≤ 1 + (168/25) * ell k j := by
  have hd := Moment.d_nonneg hk j
  have hp := d_lt hk j
  have u : 2 * b hk (j+1) ≤ 1 + 3 * Moment.d k j := by
    linarith only [normalized hk j, (b_bounds hk j).2,
      mul_le_mul_of_nonneg_left (b_bounds hk (j+1)).2 hd]
  have v : 3 * Moment.d k j ≤ (168/25) * (2 * Moment.d k j / (4 - Moment.d k j)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by linarith only [hp] : 0 < 4 - Moment.d k j)]
    linarith only [hd, sq_nonneg (Moment.d k j)]
  linarith only [u,v,log_lower hk j]

theorem block (hk : 3 ≤ k) (a h : ℕ) :
    Energy.delta k a h ≤ ∑ i ∈ range h, Energy.L k (a+i) ∧
    ∑ i ∈ range h, Energy.L k (a+i) ≤ 43/25 + (168/25) * Energy.delta k a h := by
  refine ⟨Energy.lower hk a h, ?_⟩
  cases h with
  | zero => norm_num [Energy.delta]
  | succ h =>
    have t := tail_bound hk (a+1) h
    have u := start hk a
    have z := (b_bounds hk (a+1+h)).1
    unfold ell at u
    unfold Energy.delta at t ⊢
    rw [sum_range_succ', Nat.cast_add, Nat.cast_one, Nat.add_zero]
    have change_sum : ∑ i ∈ range h, Energy.L k (a+(i+1)) =
        ∑ i ∈ range h, Energy.L k (a+1+i) := by
      apply sum_congr rfl
      intro i _
      rw [show a+(i+1)=a+1+i by omega]
    rw [change_sum, show a+(h+1)=a+1+h by omega]
    linarith only [t, u, z, shell hk a]

theorem slope14 (hk : 3 ≤ k) (a h : ℕ) :
    ∑ i ∈ range h, Energy.L k (a+i) ≤ 43/25 + 14 * Energy.delta k a h := by
  linarith only [(block hk a h).2, Triple.nonneg hk a h]

#print axioms interval
#print axioms shell
#print axioms local_bound
#print axioms block
#print axioms slope14
end TwoCuts
