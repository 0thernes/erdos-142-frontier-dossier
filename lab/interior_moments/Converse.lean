import Base

/- Inverse implication for a sequence of prescribed cardinalities.
   The final grid argument adapts Triangle.doubleFromGrid in
   lab/triangle_criterion/Triangle.lean to a lower bound on grid size. -/
set_option autoImplicit false

namespace Interior
open Triangle

/-- A moment estimate at one length bounds the relative density
    on each shorter interval in the indicated range. -/
theorem densityStep {k C a q h p : Nat} (hk : 3 ≤ k) (hc : 0 < C)
    (hq : C*q ≤ a) (hf : Fits k C (a+q) h)
    (ht : p*((a+q)*h*h) ≤ (p+1)*(rank k (a+q) * moment k (a+q) h)) :
    p*((a+q)*rank k a) ≤ (p+1)*(a*rank k (a+q)) := by
  by_cases hs : h ≤ rank k a
  · have bound := upper (q:=q) hk hs
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hf.1 hf.1)
    calc
      _ = rank k a * (p*((a+q)*h*h)) := by ac_rfl
      _ ≤ rank k a * ((p+1)*(rank k (a+q) * moment k (a+q) h)) :=
        Nat.mul_le_mul_left _ ht
      _ = (p+1)*rank k (a+q) * (rank k a * moment k (a+q) h) := by ac_rfl
      _ ≤ (p+1)*rank k (a+q) * (a*h*h) := Nat.mul_le_mul_left _ bound
      _ = _ := by ac_rfl
  · -- The prescribed size is infeasible at a. Use its distance from full rank.
    have he : (a+q)*rank k a ≤ a*rank k (a+q) := by
      apply Nat.le_of_mul_le_mul_left _ hc
      have hsmall := Nat.mul_le_mul_left C (show rank k a ≤ h by omega)
      have hhi := hf.2.2.2
      have hprod := Nat.mul_le_mul_right (rank k (a+q)) hq
      have hcap := Nat.mul_le_mul_left (a+q)
        (show C*rank k a + rank k (a+q) ≤ C*rank k (a+q) by omega)
      grind
    exact Nat.mul_le_mul (Nat.le_succ _) he

/-- The density comparison implies the triangular grid comparison. -/
private theorem toGrid {k a q p : Nat} (ha : 0 < a)
    (h : p*((a+q)*rank k a) ≤ (p+1)*(a*rank k (a+q))) :
    p*((a+2*q)*rank k a) ≤ (p+1)*((a+q)*rank k (a+q)) := by
  have sq : a*(a+2*q) ≤ (a+q)*(a+q) := by
    rw [show (a+q)*(a+q) = a*(a+2*q) + q*q by grind]
    exact Nat.le_add_right _ _
  apply Nat.le_of_mul_le_mul_left _ ha
  calc
    _ = p*rank k a * (a*(a+2*q)) := by ac_rfl
    _ ≤ p*rank k a * ((a+q)*(a+q)) := Nat.mul_le_mul_left _ sq
    _ = (a+q)*(p*((a+q)*rank k a)) := by ac_rfl
    _ ≤ (a+q)*((p+1)*(a*rank k (a+q))) := Nat.mul_le_mul_left _ h
    _ = _ := by ac_rfl

theorem converse {k C : Nat} (hk : 3 ≤ k) (hc : 0 < C) (h : Nat → Nat)
    (active : ∃ B, ∀ n, B ≤ n → Fits k C n (h n))
    (test : ∀ p : Nat, ∃ B : Nat, ∀ n, B ≤ n →
      p*(n*h n*h n) ≤ (p+1)*(rank k n * moment k n (h n))) : Double k := by
  intro p
  let m := C+4*p+4
  let c := m*m-1
  have hm : 0 < m := by unfold m; omega
  have hcm : C ≤ m := by unfold m; omega
  have he : m*m = c+1 := by
    have hpos := Nat.mul_pos hm hm
    unfold c
    omega
  have hcp : 0 < c := by
    have hm4 := Nat.mul_self_le_mul_self (show 4 ≤ m by unfold m; omega)
    omega
  have hfac : (p+1)*(5*m) ≤ 2*c := by
    have e : (p+1)*(5*m)+(12*p*p+24*p+12+2*C*C+11*C*p+11*C) = 2*(m*m) := by
      unfold m
      grind
    omega
  obtain ⟨A,hA⟩ := active
  obtain ⟨B,hB⟩ := test (m*m)
  refine ⟨A+B+m*m,?_⟩
  intro n hn
  have gr : Grid k n m := by
    intro i _
    let q := n/m
    let a := n+i*q
    have hna : n ≤ a := Nat.le_add_right _ _
    have hq : C*q ≤ a :=
      Nat.le_trans (Nat.mul_le_mul_right q hcm) (Nat.le_trans (Nat.mul_div_le n m) hna)
    have ha : A ≤ a+q := Nat.le_trans (show A ≤ a by omega) (Nat.le_add_right a q)
    have hb : B ≤ a+q := Nat.le_trans (show B ≤ a by omega) (Nat.le_add_right a q)
    exact toGrid (a:=a) (q:=q) (by omega)
      (densityStep hk hc hq (hA (a+q) ha) (hB (a+q) hb))
  have hfin := finiteRectConverse hk hm he (by omega) gr
  apply Nat.le_of_mul_le_mul_left _ hcp
  apply Nat.le_of_add_le_add_right (b:=2*c*rank k n)
  calc
    _ = (p+1)*(c*(2*rank k n)) := by grind
    _ ≤ (p+1)*(c*rank k (2*n)+5*m*rank k n) := Nat.mul_le_mul_left _ hfin
    _ = c*((p+1)*rank k (2*n)) + (p+1)*(5*m)*rank k n := by grind
    _ ≤ _ := Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right _ hfac)

end Interior
