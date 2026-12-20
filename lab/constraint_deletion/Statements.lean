import Layers

/- Check the layer inequality with both weights expanded. Progressions
   are sets of k points with strictly positive step in the zero-based interval. -/
set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section
namespace DeletionStatement

def progressionEdges (k n : ℕ) : Finset (Finset ℕ) :=
  (range n).powerset.filter (fun E => ∃ a d : ℕ, 0 < d ∧
    E = (range k).image (fun j => a + j*d))

def freeWeight (H : Finset (Finset ℕ)) (V : Finset ℕ) (z : ℝ) :=
  ∑ S ∈ V.powerset.filter (fun S => ∀ E ∈ H, ¬ E ⊆ S), z ^ S.card

def jointWeight (H : Finset (Finset ℕ)) (V : Finset ℕ) (z q : ℝ) :=
  ∑ S ∈ V.powerset, z ^ S.card * q ^ (H.filter (fun E => E ⊆ S)).card

-- The two filters can use different instances for deciding membership.
-- Show that they select exactly the same subsets before comparing sums.
private theorem freeEq (H : Finset (Finset ℕ)) (V : Finset ℕ) (z : ℝ) :
    freeWeight H V z = APPressure.hard H V z := by
  unfold freeWeight APPressure.hard
  apply Finset.sum_congr
  · ext S
    simp only [APPressure.good, APPressure.safe, Finset.mem_filter]
  · intro S _
    rfl

example (H : Finset (Finset ℕ)) (V : Finset ℕ) (z q : ℝ)
    (edges : ∀ E ∈ H, 2 ≤ E.card) (hz : 0 ≤ z) (hq : 0 ≤ q) (h1 : q ≤ 1) :
    jointWeight H V z q ≤ ∏ j ∈ range V.card, freeWeight H V (z*q^j) := by
  simp only [freeEq]
  exact APPressure.partition (H := H) edges V hz hq h1

example (k n : ℕ) (z q : ℝ) (hk : 3 ≤ k)
    (hz : 0 ≤ z) (hq : 0 ≤ q) (h1 : q ≤ 1) :
    freeWeight (progressionEdges k n) (range n) z ≤
      jointWeight (progressionEdges k n) (range n) z q ∧
    jointWeight (progressionEdges k n) (range n) z q ≤
      ∏ j ∈ range n, freeWeight (progressionEdges k n) (range n) (z*q^j) := by
  simp only [freeEq]
  exact APPressure.interval k n hk hz hq h1

end DeletionStatement
end
