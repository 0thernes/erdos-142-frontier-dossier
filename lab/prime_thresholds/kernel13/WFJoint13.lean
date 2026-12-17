-- SPDX-License-Identifier: Apache-2.0
import WFAggregate
import WFFinal13

namespace MRST.Wide

theorem prime13 : IsPrimeNat 13 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hle : d ≤ 13 := Nat.le_of_dvd (by decide) hd
  have hmod : 13 % d = 0 := Nat.mod_eq_zero_of_dvd hd
  rcases (show d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 ∨ d=8 ∨ d=9 ∨ d=10 ∨ d=11 ∨ d=12 ∨ d=13 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem threshold13 :
    (∃ H, IsAPTransversal 13 158 H ∧ countIcc 158 H = 14) ∧
    (∀ H, IsAPTransversal 13 159 H → 15 ≤ countIcc 159 H) :=
  ⟨⟨canonWitness 13 2, canonWitness_isTransversal (s:=2) prime13 (by decide),
    canonWitness_count (p:=13) (s:=2) (by decide) (by decide)⟩, P13.upper⟩

theorem exact13 (s : Nat) (hs : s ≤ 3) :
    (∃ H, IsAPTransversal 13 (156+s) H ∧ countIcc (156+s) H = 12+s) ∧
    (∀ H, IsAPTransversal 13 (156+s) H → 12+s ≤ countIcc (156+s) H) ∧
    (∃ A, IsAPFree 13 (156+s) A ∧ countIcc (156+s) A = 144) ∧
    (∀ A, IsAPFree 13 (156+s) A → countIcc (156+s) A ≤ 144) :=
  exact_of_upper prime13 (by decide) P13.upper s hs

theorem established_range {p : Nat} (hp : IsPrimeNat p) (h5 : 5 ≤ p)
    (h17 : p ≠ 17) (h19 : p ≠ 19) (h23 : p ≠ 23) : Upper p ∧ Exact p := by
  suffices hu : Upper p from ⟨hu, exact_of_upper hp h5 hu⟩
  rcases prime_cases hp h5 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|h
  · exact mrst_p5_exact.2
  · exact mrst_p7_exact.2
  · exact Eleven.upper
  · exact P13.upper
  · exact False.elim (h17 rfl)
  · exact False.elim (h19 rfl)
  · exact False.elim (h23 rfl)
  · exact (mrst_conjecture_4_2_all_prime_ge_29 hp h).2.1

theorem remaining (u17 : Upper 17) (u19 : Upper 19) (u23 : Upper 23)
    {p : Nat} (hp : IsPrimeNat p) (h5 : 5 ≤ p) : Upper p ∧ Exact p :=
  range_reduction P13.upper u17 u19 u23 hp h5

#print axioms threshold13
#print axioms exact13
#print axioms established_range
#print axioms remaining
end MRST.Wide
