import Transfer
import RankBudget

/- The coset decomposition and single-fibre estimates are explicit inputs.
   This file does not equate an arbitrary subgroup with a graph. -/
namespace Erdos142.Fibres
open Erdos142.M03_2D_AlmostPeriodMassTransfer
open Erdos142.Iter136MasterVault

def selected (A : Nat → Bool) (t : Nat → Int) (m : Nat) :=
  intFinSum (fun i => if A i then t i else 0) m

def count (A : Nat → Bool) (m : Nat) :=
  intFinSum (fun i => if A i then (1 : Int) else 0) m

/-- Sum a uniform squared bound over an arbitrary selection. -/
theorem fibre_ceiling (A : Nat → Bool) (t : Nat → Int) (m : Nat) (B : Int)
    (h : ∀ i, i < m → A i = true → t i * t i ≤ B) :
    selected A t m * selected A t m ≤ count A m * count A m * B := by
  have cs := int_cs_2d (fun i _ => if A i then (1 : Int) else 0)
    (fun i _ => if A i then t i else 0) m 1
  have ind (b : Bool) (z : Int) :
      (if b then (1 : Int) else 0) * (if b then z else 0) = (if b then z else 0) := by
    cases b <;> simp
  simp only [intFinSum, Int.zero_add, ind] at cs
  have hc : 0 ≤ count A m := by
    apply intFinSum_nonneg
    intro i _
    cases A i <;> decide
  have hs : intFinSum (fun i => (if A i then t i else 0) * (if A i then t i else 0)) m
      ≤ count A m * B := by
    unfold count
    rw [← intFinSum_mul_right]
    apply intFinSum_mono
    intro i hi
    cases he : A i with
    | false => simp
    | true => simpa using h i hi he
  rw [Int.mul_assoc]
  apply Int.le_trans _ (Int.mul_le_mul_of_nonneg_left hs hc)
  unfold count selected
  exact cs

/-- The rank test with the transfer step and fibre summation discharged. -/
theorem transfer_to_rank (n r : Nat) (H P : Nat → Nat → Bool)
    (W F : Nat → Nat → Int) (Δ D : Int)
    (hH : Subgroup2D n H)
    (hcover : ∀ h g, h < 5 ^ n → g < 5 ^ n → H h g = true → fourfold n P h g)
    (hP : ∀ h g, h < 5 ^ n → g < 5 ^ n → P h g = true → L2_defect2D n F h g ≤ D)
    (hΔ : 0 < Δ)
    (hF : ∀ x y, x < 5 ^ n → y < 5 ^ n → 0 ≤ F x y)
    (hcorr : 2 * Δ ≤ card2D n H * inner2D n W F)
    (hbudget : inner2D n W W * (card2D n H * (card2D n H * (16 * D))) ≤ Δ * Δ)
    (A : Nat → Bool) (t : Nat → Nat → Nat → Int) (m : Nat)
    (M K L R : Int) (hm : 0 < M) (ha : 0 < count A m)
    (hk : 0 ≤ K) (hl : 0 < L) (hr : 0 ≤ R)
    (hmass : intFinSum (fun x => intFinSum (fun y => F x y) (5 ^ n)) (5 ^ n) = M)
    (hdecomp : ∀ x y, x < 5 ^ n → y < 5 ^ n → smoothH n H W x y = selected A (t x y) m)
    (hceil : ∀ x y, x < 5 ^ n → y < 5 ^ n → ∀ i, i < m → A i = true →
      t x y i * t x y i ≤ 16 * ((5 ^ n : Nat) : Int) * K * ((L * L) * (L * L)))
    (hrank : ((5 ^ r : Nat) : Int) * K ≤ ((5 ^ n : Nat) : Int))
    (hstrong : 4 * M * count A m * ((5 ^ n : Nat) : Int) * (L * L) ≤ R * Δ) :
    ((5 ^ r : Nat) : Int) ≤ R * R := by
  obtain ⟨_, x, y, hx, hy, hc⟩ := coset_transfer_from_fourfold n H P W F Δ D
    hH hcover hP (Int.le_of_lt hΔ) hF hcorr hbudget
  rw [hmass, hdecomp x y hx hy] at hc
  apply m03_coset_mass_to_rank_cap_bridge n r M _ (count A m) K Δ L R
    hm ha hk hΔ hl hr hc _ hrank hstrong
  apply Int.le_trans (fibre_ceiling A (t x y) m _ (hceil x y hx hy))
  apply Int.le_of_eq
  ac_rfl

end Erdos142.Fibres

#print axioms Erdos142.Fibres.fibre_ceiling
#print axioms Erdos142.Fibres.transfer_to_rank
