import Bogolyubov
import GraphRank

namespace Erdos142.Fibres

open Erdos142.M03_2D_AlmostPeriodMassTransfer
open Erdos142.M03_2DSubspaceFiberGraph hiding card2D
open Erdos142.M03_2D_Bogolyubov hiding card2D

/-- Apply graph transfer with the actual annihilator of the large spectrum
of the set P. The graph ceiling, rank inequality and numerical budgets
are hypotheses. -/
theorem spectral_to_rank (n r : Nat) (P : Nat → Nat → Bool)
    (W F : Nat → Nat → Int) (η Δ D : Int) (s : Nat → Nat) (M K L R : Int)
    (hη : 0 ≤ η) (hC : 0 < card2D n P)
    (hcut : η * volume n < 2 * (card2D n P * card2D n P) * card2D n P)
    (hP : ∀ h g, h < 5 ^ n → g < 5 ^ n → P h g = true → L2_defect2D n F h g ≤ D)
    (hΔ : 0 < Δ)
    (hF : ∀ x y, x < 5 ^ n → y < 5 ^ n → 0 ≤ F x y)
    (hm : 0 < M) (hk : 0 ≤ K) (hl : 0 < L) (hr : 0 ≤ R)
    (hmass : intFinSum (fun x => intFinSum (fun y => F x y) (5 ^ n)) (5 ^ n) = M)
    (hrank : ((5 ^ r : Nat) : Int) * K ≤ ((5 ^ n : Nat) : Int)) :
    let H := annihilator n P η
    2 * Δ ≤ card2D n H * inner2D n W F →
    inner2D n W W * (card2D n H * (card2D n H * (16 * D))) ≤ Δ * Δ →
    (∀ h, h < 5 ^ n → projH n H h = true → s h < 5 ^ n ∧ H h (s h) = true) →
    (∀ x y, x < 5 ^ n → y < 5 ^ n → ∀ i, i < 5 ^ n → H 0 i = true →
      graphSum n H s W x y i * graphSum n H s W x y i ≤
      16 * ((5 ^ n : Nat) : Int) * K * ((L * L) * (L * L))) →
    4 * M * count (H 0) (5 ^ n) * ((5 ^ n : Nat) : Int) * (L * L) ≤ R * Δ →
    ((5 ^ r : Nat) : Int) ≤ R * R := by
  intro H hcorr hbudget hsec hceil hstrong
  have hH : Subgroup2D n H := annihilator_subgroup n P η
  have hcover := annihilator_fourfold n P η hη hC hcut
  have ha : 0 < count (H 0) (5 ^ n) := by
    have hz := intFinSum_indicator (fun _ => (1 : Int)) 0 (5^n) (Nat.pow_pos (by omega))
    have hpos : (1 : Int) ≤ count (H 0) (5^n) := by
      apply Int.le_trans (Int.le_of_eq hz.symm)
      apply intFinSum_mono
      intro i _
      by_cases he : i = 0
      · rw [he]
        simp [hH.zero]
      · cases H 0 i <;> simp [he]
    omega
  exact graph_to_rank n r H P W F Δ D hH hcover hP hΔ hF hcorr hbudget
    s M K L R hm ha hk hl hr hmass hsec hceil hrank hstrong

end Erdos142.Fibres

#print axioms Erdos142.Fibres.spectral_to_rank
