/- Two integer implications from the iteration 136 draft. The factors labelled
   as kernel size and rank are inputs. No matrix or density increment is inferred. -/
namespace Erdos142.Iter136MasterVault

private theorem square_mono {a b : Int} (ha : 0 ≤ a) (h : a ≤ b) : a * a ≤ b * b :=
  Int.le_trans (Int.mul_le_mul_of_nonneg_left h ha)
    (Int.mul_le_mul_of_nonneg_right h (Int.le_trans ha h))

/-- A common cancellation argument. Only the threshold Δ must be strictly positive. -/
theorem rank_budget (R N K B Δ D : Int)
    (hR : 0 ≤ R) (hN : 0 ≤ N) (hB : 0 ≤ B) (hΔ : 0 < Δ)
    (hK : R * K ≤ N) (hc : Δ * Δ ≤ B * B * N * K) (hs : B * N ≤ D * Δ) :
    R ≤ D * D := by
  have h : R * (Δ * Δ) ≤ D * D * (Δ * Δ) := calc
    R * (Δ * Δ) ≤ R * (B * B * N * K) := Int.mul_le_mul_of_nonneg_left hc hR
    _ = B * B * N * (R * K) := by ac_rfl
    _ ≤ B * B * N * N := Int.mul_le_mul_of_nonneg_left hK
      (Int.mul_nonneg (Int.mul_nonneg hB hB) hN)
    _ = B * N * (B * N) := by ac_rfl
    _ ≤ D * Δ * (D * Δ) := square_mono (Int.mul_nonneg hB hN) hs
    _ = D * D * (Δ * Δ) := by ac_rfl
  exact Int.le_of_mul_le_mul_right h (Int.mul_pos hΔ hΔ)

theorem m04_f7n_rank_cap_power7_budget_exact (n r : Nat) (kerSkew7 Δ L2 D : Int)
    (_hker_nn : 0 <= kerSkew7) (hΔ_pos : 0 < Δ) (hL2_pos : 0 < L2) (_hD_nn : 0 <= D)
    (hrank : ((7 ^ r : Nat) : Int) * kerSkew7 <= ((7 ^ n : Nat) : Int))
    (hannih : Δ * Δ <= 36 * ((7 ^ n : Nat) : Int) * kerSkew7 * ((L2 * L2) * (L2 * L2)))
    (hstrong : 6 * ((7 ^ n : Nat) : Int) * (L2 * L2) <= D * Δ) :
    ((7 ^ r : Nat) : Int) <= D * D := by
  apply rank_budget _ _ kerSkew7 (6 * (L2 * L2)) Δ D
    (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.mul_nonneg (by decide) (Int.le_of_lt (Int.mul_pos hL2_pos hL2_pos))) hΔ_pos hrank
  · apply Int.le_trans hannih
    apply Int.le_of_eq
    rw [show (36 : Int) = 6 * 6 by decide]
    ac_rfl
  · exact Int.le_trans (Int.le_of_eq (by ac_rfl)) hstrong

theorem m03_coset_mass_to_rank_cap_bridge (n r : Nat) (MF S_coset C0 kerSkew Δ L2 D : Int)
    (hMF_pos : 0 < MF) (hC0_pos : 0 < C0) (_hker_nn : 0 <= kerSkew) (hΔ_pos : 0 < Δ) (hL2_pos : 0 < L2) (_hD_nn : 0 <= D)
    (h127_coset : Δ <= MF * S_coset)
    (h128_ceil : S_coset * S_coset <= 16 * (C0 * C0) * ((5 ^ n : Nat) : Int) * kerSkew * ((L2 * L2) * (L2 * L2)))
    (hrank : ((5 ^ r : Nat) : Int) * kerSkew <= ((5 ^ n : Nat) : Int))
    (hstrong : 4 * MF * C0 * ((5 ^ n : Nat) : Int) * (L2 * L2) <= D * Δ) :
    ((5 ^ r : Nat) : Int) <= D * D := by
  have hL := Int.le_of_lt (Int.mul_pos hL2_pos hL2_pos)
  have hm := Int.le_of_lt hMF_pos
  have hb := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg
    (show (0 : Int) ≤ 4 by decide) hm) (Int.le_of_lt hC0_pos)) hL
  apply rank_budget _ _ kerSkew _ Δ D
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) hb hΔ_pos hrank
  · apply Int.le_trans (square_mono (Int.le_of_lt hΔ_pos) h127_coset)
    have h := Int.mul_le_mul_of_nonneg_left h128_ceil (Int.mul_nonneg hm hm)
    rw [show (16 : Int) = 4 * 4 by decide] at h
    exact Int.le_trans (Int.le_of_eq (by ac_rfl)) (Int.le_trans h (Int.le_of_eq (by ac_rfl)))
  · exact Int.le_trans (Int.le_of_eq (by ac_rfl)) hstrong

end Erdos142.Iter136MasterVault

#print axioms Erdos142.Iter136MasterVault.rank_budget
#print axioms Erdos142.Iter136MasterVault.m04_f7n_rank_cap_power7_budget_exact
#print axioms Erdos142.Iter136MasterVault.m03_coset_mass_to_rank_cap_bridge
