/-
Alexander Stephen Donahue • Independent Researcher, Spokane, Washington
Concrete interval exclusions for the positive Lasserre target.
-/
import Block
import Steps

set_option autoImplicit false
namespace IntervalColors

theorem level1024 {n : Nat} (hn : 0 < n) (ht : Target 1024 n 1 1) :
    262144 < n :=
  length_needed (b := 4) (d := 6) (by decide) hn (by decide) ht

theorem level4096 {n : Nat} (hn : 0 < n) (ht : Target 4096 n 1 1) :
    10000000 < n :=
  length_needed (b := 5) (d := 7) (by decide) hn (by decide) ht

theorem squareRoot {n : Nat} (hn : 0 < n) (ht : Target (2^32) n 1 2) :
    110075314176 < n :=
  length_needed (b := 12) (d := 8) (by decide) hn (by decide) ht

theorem six_sites {A : List Nat → Nat} {D : Nat} (h : Positive 3 6 D A) :
    (objective 6 A : Int) ≤ 4 * (D : Int) := by
  have cap (a : Nat) (J : List Nat) (sub : J.Sublist [a,a+1,a+2]) (free : Free J) :
      J.length ≤ 2 := by
    by_cases hl : J.length ≤ 2
    · exact hl
    have e := sub.eq_of_length_le (by simp; omega)
    subst J
    exact False.elim (free ⟨a,a+1,a+2,by simp,by simp,by simp,by omega,by omega,by omega⟩)
  have hs := partition_bound h [[0,1,2],[3,4,5]] 2 (by decide) (by simp) (by
    intro B mem J sub free
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact cap 0 J sub free
    · exact cap 3 J sub free)
  exact hs

theorem step4096 {n m : Nat} (hn : 0 < n) (ht : TruncatedTarget 4096 n m 1 1) :
    2097152 < m :=
  step_needed (b := 4) (d := 7) (by decide) hn (by decide) ht

theorem endpoint : count 2 3 = 8 ∧ count 5 7 = 3712 ∧ count 12 8 = 61696 := by decide

theorem no_tag_failure : score 2 2 0 = score 2 2 1 ∧
    score 2 2 1 = score 2 2 2 ∧ color 2 2 0 ≠ color 2 2 2 := by decide

theorem no_score_failure : tag 3 1 0 = tag 3 1 1 ∧ tag 3 1 1 = tag 3 1 2 ∧
    color 3 1 0 ≠ color 3 1 1 := by decide

theorem too_long : color 2 1 0 = color 2 1 4 ∧ color 2 1 4 = color 2 1 8 := by decide

#print axioms mono_constant
#print axioms color_lt
#print axioms pigeonhole
#print axioms rank_one
#print axioms feasible
#print axioms uniform_witness
#print axioms length_needed
#print axioms dyadic_count
#print axioms dyadic_length
#print axioms level1024
#print axioms level4096
#print axioms squareRoot
#print axioms indicator_product
#print axioms mass_nonneg
#print axioms block_bound
#print axioms partition_bound
#print axioms six_sites
#print axioms shade_lt
#print axioms short_step
#print axioms every_length
#print axioms step_needed
#print axioms step4096
#print axioms endpoint
#print axioms no_tag_failure
#print axioms no_score_failure
#print axioms too_long

end IntervalColors
