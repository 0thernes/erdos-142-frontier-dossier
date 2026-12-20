-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Alexander Stephen Donahue, 2026. Integer certificates for the realisation.
import Std
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

namespace NineGeometry

def slots : List Int := [-3,-2,-1,0,2,3,4,5]
def tags : List Int := (slots ++ slots.map (fun i => 31*i)).map (fun j => j%1009)

/-- A nine-term progression supported on the tags has a constant tag. -/
theorem noLine :
    tags.all (fun x => tags.all (fun y =>
      decide (x=y) || !(List.range 9).all (fun i =>
        tags.contains ((x+(i:Int)*(y-x))%1009)))) = true := by
  decide +kernel

theorem absent : 1 ∉ tags ∧ 31 ∉ tags := by decide +kernel

theorem tagPairs :
    [1,2,3].all (fun i : Int => tags.all (fun x => tags.all (fun y =>
      decide ((x-y-32*i)%1009 ≠ 0 ∨
        (i≠1 ∧ ((x=i ∧ y=(-31*i)%1009) ∨ (x=31*i ∧ y=(-i)%1009))))))) = true := by
  decide +kernel

theorem floorExact {u v d i : Int} (lo : 1 ≤ i) (hi : i ≤ 3)
    (h : (4*u-4*v)/i=4*d) : u-v=i*d := by
  have casesI : i=1 ∨ i=2 ∨ i=3 := by omega
  rcases casesI with rfl|rfl|rfl <;> omega

theorem moment {x y z : Int} (ap : x+z=2*y) :
    x*x + z*z - 2*(y*y) = 2*((x-y)*(x-y)) := by
  have h : z=2*y-x := by omega
  rw [h]
  grind

/-- Each scalar identity is applied to a tuple of fixed length. -/
theorem separate {x y z q : Int} (hx : -q ≤ x) (ux : x ≤ q)
    (hy : -q ≤ y) (uy : y ≤ q) (hz : -q ≤ z) (uz : z ≤ q)
    {m t : Int} (hm : 4*q < m) (ht : x+z-2*y=m*t) : x+z=2*y := by
  by_cases h : t=0
  · rw [h, Int.mul_zero] at ht
    omega
  by_cases pos : 0 < t
  · have u := Int.mul_le_mul_of_nonneg_left (show 1 ≤ t by omega) (show 0 ≤ m by omega)
    omega
  have u := Int.mul_le_mul_of_nonneg_left (show t ≤ -1 by omega) (show 0 ≤ m by omega)
  omega

theorem cost {r m t : Nat} (hr : 0 < r) (hm : 2*r ≤ m) (h : t ≤ 2*m) :
    (4*r)*t ≤ 3*(m*m)*(2*r) := by
  have k : 4*m ≤ 3*(m*m) := by
    have := Nat.mul_le_mul_right m (show 4 ≤ 3*m by omega)
    rwa [Nat.mul_assoc] at this
  apply Nat.le_trans (Nat.mul_le_mul_left (4*r) h)
  apply Nat.le_trans _ (Nat.mul_le_mul_right (2*r) k)
  exact Nat.le_of_eq (by ac_rfl)

theorem pivot {x y u v : Int} (e : 10*y-2*x=10*v-2*u) :
    x-5*y=u-5*v := by omega

end NineGeometry
#print axioms NineGeometry.noLine
#print axioms NineGeometry.absent
#print axioms NineGeometry.tagPairs
#print axioms NineGeometry.floorExact
#print axioms NineGeometry.moment
#print axioms NineGeometry.separate
#print axioms NineGeometry.cost
#print axioms NineGeometry.pivot
