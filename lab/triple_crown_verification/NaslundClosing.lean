/- SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
-/
import Lean
set_option autoImplicit false
set_option warningAsError true
namespace TripleCrown

/-- Naslund's outward Table 13 entries in units 10^-12. This is a
scalar replay, NOT verification of the 72-slot construction or literature. -/
def closingNumer : Int :=
  63*(507024733+785417906625)+64*(264252164235+41043577)
    +(1000000000000-1529526120248)+64*70807
    -64*(7949257298+13289595166+6920381923+788314597+716967431)

theorem closing_exact : closingNumer = 63999985336362 := by decide
theorem closing_below_one : closingNumer < 64000000000000 := by decide
theorem closing_negative_control : ¬ (closingNumer + 14663638 < 64000000000000) := by decide
theorem exponent_identity :
    (1814179 : Nat)*2000000000*(72*1000000-1014587) =
    1814179*1000000*141970826000 := by decide
/-- Holding all other analytic quantities fixed, slot reduction to 16 cannot
alone give even 5x saving. The hypothesis of fixed quantities is hypothetical. -/
theorem slot16_lt_five : (72*1000000-1014587 : Nat) < 5*(16*1000000-1014587) := by decide
theorem slot12_lt_seven : (72*1000000-1014587 : Nat) < 7*(12*1000000-1014587) := by decide
theorem slot8_gt_ten : (72*1000000-1014587 : Nat) > 10*(8*1000000-1014587) := by decide

#print axioms closing_exact
#print axioms closing_below_one
#print axioms closing_negative_control
#print axioms exponent_identity
#print axioms slot16_lt_five
#print axioms slot12_lt_seven
#print axioms slot8_gt_ten
end TripleCrown
