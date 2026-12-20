-- SPDX-License-Identifier: Apache-2.0
import NormalizedCatalogue
import JoinCheck
namespace TorusReducible.Plane.Join

/-- Ordered index in the 78-mask list. Missing masks have index 78.
    The coverage hypotheses below must account for every required membership. -/
def index (B : Board) (a b : Nat) : Nat := forms.idxOf (canonCode (sliceAt B a b))

def sz (B : Board) (a b : Nat) : Nat := planeFibreCount (readBoard B) a b

/-- Every normalized reducible cross projects to an actual supplied row. -/
def CrossCoverage : Prop :=
  ∀ B : Board,
    Listed 9 (sliceAt B 0 0) → Listed 9 (sliceAt B 0 1) → Listed 8 (sliceAt B 2 2) →
    sz B 0 0 = 9 → sz B 0 1 = 9 → sz B 1 0 = 9 → sz B 1 1 = 9 → sz B 2 2 = 8 →
    locPeels (readBoard B) [0,1,3,4,8] = true →
    Row (index B 0 0) (index B 0 1) (index B 1 0) (index B 1 1)

/-- The two supplied incidence matrices contain every required extendible side.
    Each assertion concerns a single line in isolation. -/
def SideCoverage : Prop :=
  ∀ B : Board, ∀ t : Nat, t < 2 →
    (sz B t 0 = 9 → sz B t 1 = 9 → sz B t 2 = 8 →
      locPeels (readBoard B) [3*t,3*t+1,3*t+2] = true →
      edge horizontal (index B t 0) (index B t 1) = true) ∧
    (sz B 0 t = 9 → sz B 1 t = 9 → sz B 2 t = 8 →
      locPeels (readBoard B) [t,3+t,6+t] = true →
      edge vertical (index B 0 t) (index B 1 t) = true)

theorem exclusion_of_coverage (cross : CrossCoverage) (side : SideCoverage) :
    NormalizedExclusion Listed := by
  intro B h r0 r1 r8
  simp only [passes, Bool.and_eq_true, decide_eq_true_eq, sizes, List.cons.injEq,
    List.all_eq_true] at h
  obtain ⟨⟨s0,s1,s2,s3,s4,s5,s6,s7,s8,_⟩,hp⟩ := h
  have row := cross B r0 r1 r8 s0 s1 s3 s4 s8 (hp _ (by decide))
  have x := (side B 0 (by decide)).1 s0 s1 s2 (hp _ (by decide))
  have y := (side B 0 (by decide)).2 s0 s3 s6 (hp _ (by decide))
  have z := (side B 1 (by decide)).1 s3 s4 s5 (hp _ (by decide))
  have w := (side B 1 (by decide)).2 s1 s4 s7 (hp _ (by decide))
  have hj := no_join row
  simp only [allSides,x,y,z,w] at hj
  cases hj

theorem local_of_coverage (cross : CrossCoverage) (side : SideCoverage) : LocalExclusion :=
  local_of_normalized listed_reps (exclusion_of_coverage cross side)

theorem noPlane76_of_coverage (cross : CrossCoverage) (side : SideCoverage) : NoPlane76 :=
  noPlane76_of_local (local_of_coverage cross side)

theorem cube_of_coverage (cross : CrossCoverage) (side : SideCoverage)
    (S : Pt3 → Bool) (h : IsMidpointReducible (torus3Space 9) S) : count3 9 S ≤ 222 :=
  shatter222_of_local (local_of_coverage cross side) S h

theorem lifted_of_coverage (cross : CrossCoverage) (side : SideCoverage)
    (m : Nat) (hm : 1 ≤ m) (S : Pt3 → Bool) (h : IsMidpointReducible (torus3Space (9*m)) S) :
    243 * count3 (9*m) S ≤ 74 * (9*m)^3 :=
  lift74_of_local (local_of_coverage cross side) m hm S h

#print axioms exclusion_of_coverage
#print axioms local_of_coverage
#print axioms noPlane76_of_coverage
#print axioms cube_of_coverage
#print axioms lifted_of_coverage
end TorusReducible.Plane.Join
