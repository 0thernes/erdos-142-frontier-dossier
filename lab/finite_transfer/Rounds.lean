/- Iteration 131, module 126. A numerical bound on a sequence of successful
   density increments. The existence and codimension of such steps are inputs. -/
namespace Erdos142.Iter131MasterVault

theorem m03_quasipoly_multiround_halting_exact (n c_r T : Nat) (K : Nat)
    (A V : Nat → Nat)
    (hV0 : V 0 = 5 ^ n)
    (hV_pos : ∀ t, t <= T → 0 < V t)
    (hinit : 5 ^ n <= K * A 0)
    (hjump : ∀ t, t < T → 6 * A t * V (t + 1) <= 5 * A (t + 1) * V t)
    (hcod : ∀ t, t < T → V t <= 5 ^ c_r * V (t + 1))
    (hvalid : A T <= V T) :
    6 ^ T <= 5 ^ T * K ∧ 5 ^ n <= 5 ^ (T * c_r) * V T := by

  have hind : ∀ t, t <= T → 6 ^ t * A 0 * V t <= 5 ^ t * A t * V 0 ∧ V 0 <= 5 ^ (t * c_r) * V t := by
    intro t; induction t with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      have ih' := ih (by omega)
      have hj := hjump r (by omega)
      have hc := hcod r (by omega)
      have hVr_pos : 0 < V r := hV_pos r (by omega)
      refine ⟨?_, ?_⟩
      · -- Multiply `ih'.1` by `6 * V (r + 1)` and `hj` by `5^r * V 0`, then cancel `V r > 0`!
        have h1 : (6 ^ (r + 1) * A 0 * V (r + 1)) * V r <= (5 ^ (r + 1) * A (r + 1) * V 0) * V r := by
          have m1 := Nat.mul_le_mul_right (6 * V (r + 1)) ih'.1
          have m2 := Nat.mul_le_mul_left (5 ^ r * V 0) hj
          rw [Nat.pow_succ 6 r, Nat.pow_succ 5 r]; grind
        exact Nat.le_of_mul_le_mul_right h1 hVr_pos
      · have m1 := Nat.mul_le_mul_left (5 ^ (r * c_r)) hc
        have h2 := Nat.le_trans ih'.2 m1
        have hp : 5 ^ ((r + 1) * c_r) = 5 ^ (r * c_r) * 5 ^ c_r := by
          rw [← Nat.pow_add]; congr 1; grind
        rw [hp]; grind
  have hT := hind T (Nat.le_refl T)
  refine ⟨?_, by rw [← hV0]; exact hT.2⟩

  have hVT_pos : 0 < V T := hV_pos T (Nat.le_refl T)
  have hV0_pos : 0 < V 0 := by rw [hV0]; exact Nat.pow_pos (by omega)
  have hstep1 : 6 ^ T * A 0 * V T <= 5 ^ T * V T * V 0 :=
    Nat.le_trans hT.1 (by have := Nat.mul_le_mul_left (5 ^ T) (Nat.mul_le_mul_right (V 0) hvalid); grind)
  have hstep2 : 6 ^ T * A 0 <= 5 ^ T * V 0 := Nat.le_of_mul_le_mul_right (by grind : 6 ^ T * A 0 * V T <= (5 ^ T * V 0) * V T) hVT_pos
  have hstep3 : 6 ^ T * V 0 <= (5 ^ T * K) * V 0 := by
    have m1 := Nat.mul_le_mul_left (6 ^ T) (by rw [hV0]; exact hinit : V 0 <= K * A 0)
    have m2 := Nat.mul_le_mul_left K hstep2
    grind
  exact Nat.le_of_mul_le_mul_right hstep3 hV0_pos

end Erdos142.Iter131MasterVault
#print axioms Erdos142.Iter131MasterVault.m03_quasipoly_multiround_halting_exact
