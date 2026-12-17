import Std

/-!
A left-to-right packing argument for bad interval starts in SP-46.
All slopes and counts are in common integer units.
-/
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace PrefixPacking

open Classical in
noncomputable def badCount (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | i+1 => badCount P i + (if P i then 1 else 0)

theorem badCount_step (P : Nat → Prop) (i : Nat) :
    badCount P (i+1) ≤ badCount P i + 1 := by
  rw [badCount]
  split <;> omega

theorem badCount_lip (P : Nat → Prop) {i k : Nat} (h : i ≤ k) :
    badCount P k + i ≤ badCount P i + k := by
  induction k with
  | zero =>
    rw [show i = 0 by omega]
    omega
  | succ k ih =>
    by_cases hi : i ≤ k
    · have := ih hi
      have := badCount_step P k
      omega
    rw [show i = k+1 by omega]
    omega

/-- Global charge. Each selected witness pays the error of the preceding
complementary component and c for each site it skips. -/
theorem packing (n a e c : Nat) (C : Nat → Nat) (P : Nat → Prop)
    (slope : ∀ j i : Nat, j ≤ i → i ≤ n → C i + a*j ≤ C j + a*i + e)
    (witness : ∀ i : Nat, i < n → P i →
      ∃ k : Nat, i < k ∧ k ≤ n ∧ C k + a*i + c*k + e ≤ C i + a*k + c*i) :
    C n + c*badCount P n ≤ C 0 + a*n + e := by
  classical
  have aux : ∀ r i : Nat, i+r=n → ∀ j : Nat, j ≤ i →
      badCount P j = badCount P i →
      C n + a*j + c*badCount P n ≤ C j + a*n + c*badCount P j + e := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro i hsum j hji hb
      by_cases hi : i < n
      · by_cases hp : P i
        · obtain ⟨k, hik, hkn, hw⟩ := witness i hi hp
          have tail := ih (n-k) (by omega) k (by omega) k (by omega) rfl
          have gap := slope j i hji (by omega)
          have jump := Nat.mul_le_mul_left c (badCount_lip P (Nat.le_of_lt hik))
          rw [Nat.mul_add, Nat.mul_add, ← hb] at jump
          omega
        · apply ih (n-(i+1)) (by omega) (i+1) (by omega) j (by omega)
          rw [badCount, ite_eq_right hp, Nat.add_zero, hb]
      · have h : i = n := by omega
        subst i
        have g := slope j n hji (by omega)
        rw [hb]
        omega
  have answer := aux n 0 (by omega) 0 (by omega) rfl
  simpa only [badCount, Nat.mul_zero, Nat.add_zero] using answer

/-- Numerical form for a scaled prefix count C(x) = 100000 M N(x).
Here R is r(M), w = Q U and e = M U. -/
theorem scaled (n R w e : Nat) (C : Nat → Nat) (P : Nat → Prop)
    (slope : ∀ j i : Nat, j ≤ i → i ≤ n →
      C i + 100000*(R+w)*j ≤ C j + 100000*(R+w)*i + e)
    (witness : ∀ i : Nat, i < n → P i →
      ∃ k : Nat, i < k ∧ k ≤ n ∧
        e+1000*R*i ≤ 1000*R*k ∧ C k+50000*R*i ≤ C i+50000*R*k) :
    C n + 49000*R*badCount P n ≤ C 0 + 100000*(R+w)*n + e := by
  apply packing n (100000*(R+w)) e (49000*R) C P slope
  intro i hi hp
  obtain ⟨k,hik,hkn,hl,hs⟩ := witness i hi hp
  refine ⟨k,hik,hkn,?_⟩
  have hw := Nat.mul_le_mul_left w (Nat.le_of_lt hik)
  simp only [Nat.mul_assoc,Nat.add_mul] at hl hs ⊢
  omega

#print axioms packing
#print axioms scaled
end PrefixPacking
