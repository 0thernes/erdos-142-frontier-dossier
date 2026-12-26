import MultibandAsymptotic

/-!
# Explicit starting shell for the multiband bounds

For every natural number `u ≥ 6`, both parameter choices meet the growth
conditions in `MultibandAsymptotic`. The four corollaries retain the original
integer factors and apply throughout the closed shell from `2^(u^3)` to
`2^((u+1)^3)`.
-/

namespace MultibandAsymptotic
open MultibandBounds

private theorem triple_le_pow {u : Nat} (hu : 8 ≤ u) : 3 * u ≤ 2 ^ u := by
  induction hu with
  | refl => decide
  | @step n hn ih =>
    have hh : 8 ≤ n := hn
    rw [Nat.pow_succ]
    omega

/-- A common estimate for both parameter choices on shells starting at eight. -/
private theorem growth_from_eight {A d u : Nat} (hu : 8 ≤ u)
    (hA : A ≤ 84) (hd : d ≤ 3 * u) :
    d ≤ 2 ^ u ∧ (A * (4 * d + 1) + 1) ^ d ≤ 2 ^ (u ^ 3) := by
  have hp := triple_le_pow hu
  have hb : A * (4 * d + 1) + 1 ≤ 2 ^ (11 + u) := by
    have h := Nat.mul_le_mul_right (4 * d + 1) hA
    rw [Nat.pow_add]
    change A * (4 * d + 1) + 1 ≤ 2048 * 2 ^ u
    omega
  have hs : (11 + u) * 3 ≤ u * u := by
    have h := Nat.mul_le_mul_right u hu
    omega
  refine ⟨Nat.le_trans hd hp, ?_⟩
  calc
    _ ≤ (2 ^ (11 + u)) ^ d := Nat.pow_le_pow_left hb d
    _ = 2 ^ ((11 + u) * d) := (Nat.pow_mul _ _ _).symm
    _ ≤ 2 ^ (u ^ 3) := by
      apply Nat.pow_le_pow_right (by decide)
      calc
        _ ≤ (11 + u) * (3 * u) := Nat.mul_le_mul_left _ hd
        _ = (11 + u) * 3 * u := (Nat.mul_assoc _ _ _).symm
        _ ≤ u * u * u := Nat.mul_le_mul_right u hs
        _ = u ^ 3 := by rw [Nat.pow_succ, Nat.pow_two]

/-- Growth hypotheses for the density `17/28` construction. -/
theorem three_band_growth {u : Nat} (hu : 6 ≤ u) :
    (2 * 100000 * 100000 * u) / (89624 * 89624) + 1 ≤ 2 ^ u ∧
    (84 * (4 * ((2 * 100000 * 100000 * u) / (89624 * 89624) + 1) + 1) + 1) ^
        ((2 * 100000 * 100000 * u) / (89624 * 89624) + 1) ≤ 2 ^ (u ^ 3) := by
  by_cases h : u = 6
  · subst u
    decide +kernel
  by_cases h : u = 7
  · subst u
    decide +kernel
  exact growth_from_eight (by omega) (by decide) (by omega)

/-- Growth hypotheses for the density `31/48` construction. -/
theorem two_band_growth {u : Nat} (hu : 6 ≤ u) :
    (2 * 1000000 * 1000000 * u) / (857611 * 857611) + 1 ≤ 2 ^ u ∧
    (48 * (4 * ((2 * 1000000 * 1000000 * u) / (857611 * 857611) + 1) + 1) + 1) ^
        ((2 * 1000000 * 1000000 * u) / (857611 * 857611) + 1) ≤ 2 ^ (u ^ 3) := by
  by_cases h : u = 6
  · subst u
    decide +kernel
  by_cases h : u = 7
  · subst u
    decide +kernel
  exact growth_from_eight (by omega) (by decide) (by omega)

set_option exponentiation.threshold 512 in
/-- The five-term bound on every cube-root shell of index at least six. -/
theorem three_band_five_shell {u N : Nat} (hu : 6 ≤ u)
    (hN_lo : 2 ^ (u ^ 3) ≤ N) (hN_hi : N ≤ 2 ^ ((u + 1) ^ 3)) :
    N ≤ (24 * 28 ^ 382 * 2 ^ (29 + 275 / 382) * (2 * 100000 * 100000 / (89624 * 89624) + 2) ^ 2) *
        (u + 1) ^ 3 * 2 ^ ((6 * 89624 * u) / 100000) * r 5 N := by
  obtain ⟨hd, hs⟩ := three_band_growth hu
  exact three_band_five_asymptotic_537744 (Nat.le_trans (by decide : 4 ≤ 6) hu) hN_lo hN_hi hd hs

set_option exponentiation.threshold 512 in
/-- The six-term bound on every cube-root shell of index at least six. -/
theorem three_band_six_shell {u N : Nat} (hu : 6 ≤ u)
    (hN_lo : 2 ^ (u ^ 3) ≤ N) (hN_hi : N ≤ 2 ^ ((u + 1) ^ 3)) :
    N ≤ (24 * 28 ^ 382 * 2 ^ (29 + 275 / 382) * (2 * 100000 * 100000 / (89624 * 89624) + 2) ^ 2) *
        (u + 1) ^ 3 * 2 ^ ((6 * 89624 * u) / 100000) * r 6 N := by
  obtain ⟨hd, hs⟩ := three_band_growth hu
  exact three_band_six_asymptotic_537744 (Nat.le_trans (by decide : 4 ≤ 6) hu) hN_lo hN_hi hd hs

/-- The seven-term bound on every cube-root shell of index at least six. -/
theorem two_band_seven_shell {u N : Nat} (hu : 6 ≤ u)
    (hN_lo : 2 ^ (u ^ 3) ≤ N) (hN_hi : N ≤ 2 ^ ((u + 1) ^ 3)) :
    N ≤ (24 * 48 ^ 65 * 2 ^ (29 + 41 / 65) * (2 * 1000000 * 1000000 / (857611 * 857611) + 2)) *
        (u + 1) ^ 2 * 2 ^ ((6 * 857611 * u) / 1000000) * r 7 N := by
  obtain ⟨hd, hs⟩ := two_band_growth hu
  exact two_band_seven_asymptotic_5145666 (Nat.le_trans (by decide : 4 ≤ 6) hu) hN_lo hN_hi hd hs

/-- The eight-term bound on every cube-root shell of index at least six. -/
theorem two_band_eight_shell {u N : Nat} (hu : 6 ≤ u)
    (hN_lo : 2 ^ (u ^ 3) ≤ N) (hN_hi : N ≤ 2 ^ ((u + 1) ^ 3)) :
    N ≤ (24 * 48 ^ 65 * 2 ^ (29 + 41 / 65)) *
        (u + 1) * 2 ^ ((6 * 857611 * u) / 1000000) * r 8 N := by
  obtain ⟨hd, hs⟩ := two_band_growth hu
  exact two_band_eight_asymptotic_5145666 (Nat.le_trans (by decide : 4 ≤ 6) hu) hN_lo hN_hi hd hs

/-- At index five, the required base-size test fails for both choices. -/
theorem fifth_shell_obstruction :
    2 ^ (5 ^ 3) < 4453 ^ 13 ∧ 2 ^ (5 ^ 3) < 2737 ^ 14 := by
  decide +kernel

/-- Consecutive powers leave no gaps. The upper endpoint belongs to the next shell. -/
theorem shell_exists {N : Nat} (hN : 2 ^ (6 ^ 3) ≤ N) :
    ∃ u : Nat, 6 ≤ u ∧ 2 ^ (u ^ 3) ≤ N ∧ N < 2 ^ ((u + 1) ^ 3) := by
  induction hN with
  | refl =>
    exact ⟨6, Nat.le_refl _, Nat.le_refl _, by decide +kernel⟩
  | @step n _ ih =>
    obtain ⟨u, hu, hlo, hhi⟩ := ih
    by_cases ht : n + 1 < 2 ^ ((u + 1) ^ 3)
    · exact ⟨u, hu, by omega, ht⟩
    · refine ⟨u + 1, by omega, by omega, ?_⟩
      have h : (u + 1) ^ 3 < (u + 1 + 1) ^ 3 :=
        Nat.pow_lt_pow_left (by omega) (by decide)
      exact Nat.lt_of_le_of_lt hhi (Nat.pow_lt_pow_right (by decide) h)

set_option exponentiation.threshold 512 in
/-- One common index gives all four integer bounds for every N at least 2^216. -/
theorem simultaneous_bounds {N : Nat} (hN : 2 ^ (6 ^ 3) ≤ N) :
    ∃ u : Nat, 6 ≤ u ∧ 2 ^ (u ^ 3) ≤ N ∧ N < 2 ^ ((u + 1) ^ 3) ∧
      N ≤ (24 * 28 ^ 382 * 2 ^ (29 + 275 / 382) * (2 * 100000 * 100000 / (89624 * 89624) + 2) ^ 2) *
        (u + 1) ^ 3 * 2 ^ ((6 * 89624 * u) / 100000) * r 5 N ∧
      N ≤ (24 * 28 ^ 382 * 2 ^ (29 + 275 / 382) * (2 * 100000 * 100000 / (89624 * 89624) + 2) ^ 2) *
        (u + 1) ^ 3 * 2 ^ ((6 * 89624 * u) / 100000) * r 6 N ∧
      N ≤ (24 * 48 ^ 65 * 2 ^ (29 + 41 / 65) * (2 * 1000000 * 1000000 / (857611 * 857611) + 2)) *
        (u + 1) ^ 2 * 2 ^ ((6 * 857611 * u) / 1000000) * r 7 N ∧
      N ≤ (24 * 48 ^ 65 * 2 ^ (29 + 41 / 65)) *
        (u + 1) * 2 ^ ((6 * 857611 * u) / 1000000) * r 8 N := by
  obtain ⟨u, hu, hlo, hhi⟩ := shell_exists hN
  exact ⟨u, hu, hlo, hhi,
    three_band_five_shell hu hlo (Nat.le_of_lt hhi),
    three_band_six_shell hu hlo (Nat.le_of_lt hhi),
    two_band_seven_shell hu hlo (Nat.le_of_lt hhi),
    two_band_eight_shell hu hlo (Nat.le_of_lt hhi)⟩

#print axioms fifth_shell_obstruction
#print axioms shell_exists
#print axioms simultaneous_bounds

#print axioms three_band_growth
#print axioms two_band_growth
#print axioms three_band_five_shell
#print axioms three_band_six_shell
#print axioms two_band_seven_shell
#print axioms two_band_eight_shell

end MultibandAsymptotic
