import Balance
open Filter Topology Defect142
noncomputable section
namespace Order142.Transfer

/-- Exact effect of adding h, h+u, h+2u to three consecutive samples. -/
theorem shift_law (x y z h u : ℝ) (hx : 0 < x) (hh : 0 < x+h) :
    z+(h+2*u) - (y+(h+u))^2/(x+h) =
    z-y^2/x + (y/x-1)^2*h - 2*(y/x-1)*u - ((1-y/x)*h+u)^2/(x+h) := by
  field_simp
  ring

theorem shifted_curvature (k : ℕ) (d B : ℝ) (n : ℕ) (hn : 2 ≤ n)
    (hx : 0 < G k n) (hf : 0 < loss k d B n) :
    let h := d * Real.log (Real.log (n:ℝ)) - B
    let u := d * Real.log 2
    let r := q (G k) n
    curvature (loss k d B) 2 n =
      curvature (G k) 2 n + (r-1)^2*h - 2*(r-1)*u -
      ((1-r)*h+u)^2 / loss k d B n := by
  let h := d * Real.log (Real.log (n:ℝ)) - B
  let u := d * Real.log 2
  have h0 : loss k d B n = G k n + h := by unfold loss shifted h; ring
  have step (m : ℕ) (hm : 2 ≤ m) :
      Real.log (Real.log ((m^2:ℕ):ℝ)) = Real.log 2 + Real.log (Real.log (m:ℝ)) := by
    have mp := Real.log_pos (by exact_mod_cast (show 1 < m by omega) : (1:ℝ)<m)
    rw [Nat.cast_pow,Real.log_pow,Real.log_mul (by positivity) mp.ne']
    norm_num
  have h1 : loss k d B (n^2) = G k (n^2) + (h+u) := by
    unfold loss shifted h u
    rw [step n hn]
    ring
  have h2 : loss k d B (n^(2^2)) = G k (n^(2^2)) + (h+2*u) := by
    unfold loss shifted h u
    rw [show (2:ℕ)^2 = 2*2 by decide, pow_mul,
      step (n^2) (hn.trans (Nat.le_self_pow (by decide) _)),step n hn]
    ring
  rw [h0] at hf
  dsimp only [curvature,q]
  rw [h2,h1,h0]
  exact shift_law _ _ _ _ _ hx hf

/-- Relative order of the first three levels of a small periodic modulation. -/
theorem three_levels (a : ℝ) (ha : a < -(1/2)) (h1 : -1 ≤ a) :
    let P := fun z : ℝ => 1 + z/1000
    0 < P a ∧ P a < P 1 ∧ P a < P (2*a^2-1) ∧
    0 < P (2*a^2-1) - (P a)^2/P 1 := by
  let P := fun z : ℝ => 1 + z/1000
  have h : 0 < P a := by unfold P; linarith
  have u : P a < P 1 := by unfold P; linarith
  have v : P a < P (2*a^2-1) := by
    unfold P
    nlinarith [mul_pos (show 0 < -1-2*a by linarith) (show 0 < 1-a by linarith)]
  refine ⟨h,u,v,sub_pos.mpr ?_⟩
  have p : 0 < P 1 := h.trans u
  apply lt_trans _ v
  exact (div_lt_iff₀ p).mpr (by rw [sq]; exact mul_lt_mul_of_pos_left u h)

/-- The integer padded product follows already from these relaxed bounds
on a real-valued model, for m >= 3 and n >= 5. -/
theorem padding_tail {x y z w a b c : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b)
    (h1 : a ≤ (7/5)*x) (h2 : b ≤ (7/5)*y)
    (h3 : (29/20)*y ≤ z) (h4 : (36/25)*x*z ≤ w) (h5 : w ≤ c) :
    a*b ≤ c := by
  have h6 := mul_le_mul h1 h2 hb (by positivity)
  have h7 := mul_le_mul_of_nonneg_left h3 hx
  nlinarith [mul_nonneg hx hy]

#print axioms shift_law
#print axioms shifted_curvature
#print axioms three_levels
#print axioms padding_tail
end Order142.Transfer


