import Fibres
import Graph

namespace Erdos142.Fibres
open Erdos142.M03_2D_AlmostPeriodMassTransfer
open Erdos142.M03_2DSubspaceFiberGraph hiding card2D

def graphSum (n : Nat) (H : Nat → Nat → Bool) (s : Nat → Nat)
    (W : Nat → Nat → Int) (x y k : Nat) : Int :=
  intFinSum (fun h => if projH n H h then
    W (f5Add n x h) (f5Add n y (f5Add n (s h) k)) else 0) (5 ^ n)

/-- The graph ceiling must hold for the chosen section on the projection.
    Existence of a set-theoretic section alone does not give the ceiling. -/
theorem graph_to_rank (n r : Nat) (H P : Nat → Nat → Bool)
    (W F : Nat → Nat → Int) (Δ D : Int)
    (hH : Subgroup2D n H)
    (hcover : ∀ h g, h < 5 ^ n → g < 5 ^ n → H h g = true → fourfold n P h g)
    (hP : ∀ h g, h < 5 ^ n → g < 5 ^ n → P h g = true → L2_defect2D n F h g ≤ D)
    (hΔ : 0 < Δ)
    (hF : ∀ x y, x < 5 ^ n → y < 5 ^ n → 0 ≤ F x y)
    (hcorr : 2 * Δ ≤ card2D n H * inner2D n W F)
    (hbudget : inner2D n W W * (card2D n H * (card2D n H * (16 * D))) ≤ Δ * Δ)
    (s : Nat → Nat) (M K L R : Int) (hm : 0 < M) (ha : 0 < count (H 0) (5 ^ n))
    (hk : 0 ≤ K) (hl : 0 < L) (hr : 0 ≤ R)
    (hmass : intFinSum (fun x => intFinSum (fun y => F x y) (5 ^ n)) (5 ^ n) = M)
    (hsec : ∀ h, h < 5 ^ n → projH n H h = true → s h < 5 ^ n ∧ H h (s h) = true)
    (hceil : ∀ x y, x < 5 ^ n → y < 5 ^ n → ∀ i, i < 5 ^ n → H 0 i = true →
      graphSum n H s W x y i * graphSum n H s W x y i ≤
      16 * ((5 ^ n : Nat) : Int) * K * ((L * L) * (L * L)))
    (hrank : ((5 ^ r : Nat) : Int) * K ≤ ((5 ^ n : Nat) : Int))
    (hstrong : 4 * M * count (H 0) (5 ^ n) * ((5 ^ n : Nat) : Int) * (L * L) ≤ R * Δ) :
    ((5 ^ r : Nat) : Int) ≤ R * R := by
  apply transfer_to_rank n r H P W F Δ D hH hcover hP hΔ hF hcorr hbudget
    (H 0) (graphSum n H s W) (5 ^ n) M K L R hm ha hk hl hr hmass _ hceil hrank hstrong
  intro x y _ _
  exact m03_2d_subgroup_graph_lift_sum_exact n H ⟨hH.zero, hH.add, hH.neg⟩ s
    (fun h g => W (f5Add n x h) (f5Add n y g)) hsec

end Erdos142.Fibres
#print axioms Erdos142.Fibres.graph_to_rank
