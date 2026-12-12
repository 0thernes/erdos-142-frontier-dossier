import Doubling
import Envelope
import IntervalGrowth

/-!
# One extremum for the three SP-34 developments

The Boolean function can have arbitrary values beyond the interval.
The predicate representing it therefore explicitly intersects with [0,n).
All arguments allow n = 0. The length guard 2 ≤ k excludes the different
conventions for singletons, which are tested below.
-/

set_option autoImplicit false

namespace SP34

variable {k n : Nat}

/-- Agreement on the finite interval suffices to identify the two counts. -/
theorem counts {A : Nat → Bool} {S : Nat → Prop}
    (h : ∀ x, x < n → (A x = true ↔ S x)) :
    UniformDoubling.count A n = IntervalGrowth.count S n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have prev := ih (fun x hx => h x (Nat.lt_succ_of_lt hx))
    rw [UniformDoubling.count, IntervalGrowth.count, prev]
    by_cases ha : A n = true
    · rw [ite_eq_left ha, ite_eq_left ((h n (Nat.lt_succ_self n)).mp ha)]
    · rw [ite_eq_right ha, ite_eq_right (mt (h n (Nat.lt_succ_self n)).mpr ha)]

/-- The two predicate implementations use the same recursion. -/
theorem predicateCounts (S : Nat → Prop) (n : Nat) :
    RationalGrowth.count S n = IntervalGrowth.count S n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [RationalGrowth.count, IntervalGrowth.count, ih]

/-- Restriction and Boolean encoding preserve the entire set of feasible sizes. -/
theorem feasible (hk : 2 ≤ k) (n v : Nat) :
    (∃ A, UniformDoubling.FreeOn k n A ∧ UniformDoubling.count A n = v) ↔
      IntervalGrowth.Attained k n v := by
  classical
  constructor
  · rintro ⟨A, hf, rfl⟩
    let S := fun x => x < n ∧ A x = true
    refine ⟨S, fun _ hx => hx.1, ?_, ?_⟩
    · intro _ a d hd hall
      exact hf (by omega) a d hd hall
    · exact (counts (A := A) (S := S)
        (fun _ hx => ⟨fun h => ⟨hx,h⟩, fun h => h.2⟩)).symm
  · rintro ⟨S, _, hf, rfl⟩
    let A := fun x => decide (S x)
    refine ⟨A, ?_, ?_⟩
    · intro _ a d hd hall
      exact hf hk a d hd (fun i hi => of_decide_eq_true (hall i hi).2)
    · exact counts (A := A) (S := S) (fun _ _ => decide_eq_true_iff)

/-- Extrema agree even when the interval is empty. -/
theorem boolean_eq (hk : 2 ≤ k) (n : Nat) :
    UniformDoubling.r k n = IntervalGrowth.r k n := by
  apply Nat.le_antisymm
  · obtain ⟨S, _, hf, he⟩ := (feasible hk n _).mp (UniformDoubling.attains k n)
    exact he ▸ IntervalGrowth.upper (n := n) hf
  · obtain ⟨A, hf, he⟩ := (feasible hk n _).mpr (IntervalGrowth.maximizer k n)
    exact he ▸ UniformDoubling.upper hf

theorem predicate_eq (k n : Nat) :
    RationalGrowth.r k n = IntervalGrowth.r k n := by
  apply Nat.le_antisymm
  · obtain ⟨S, _, hf, he⟩ := RationalGrowth.maximizer k n
    rw [← he, predicateCounts]
    exact IntervalGrowth.upper hf
  · obtain ⟨S, _, hf, he⟩ := IntervalGrowth.maximizer k n
    rw [← he, ← predicateCounts]
    exact RationalGrowth.upper hf

theorem agree (hk : 3 ≤ k) (n : Nat) :
    UniformDoubling.r k n = RationalGrowth.r k n ∧
    RationalGrowth.r k n = IntervalGrowth.r k n := by
  have h := predicate_eq k n
  exact ⟨(boolean_eq (by omega) n).trans h.symm, h⟩

/-- At k = 1 the Boolean definition excludes every selected point. -/
theorem singleton : UniformDoubling.r 1 1 = 0 ∧ IntervalGrowth.r 1 1 = 1 := by
  obtain ⟨A, hf, he⟩ := UniformDoubling.attains 1 1
  have h : A 0 ≠ true := by
    intro h0
    apply hf (by decide) 0 1 (by decide)
    intro i hi
    have : i = 0 := by omega
    subst i
    exact ⟨by decide, h0⟩
  constructor
  · rw [← he]
    simp [UniformDoubling.count, h]
  · have hfree : IntervalGrowth.Free 1 (fun x => x = 0) := by
      intro h1
      omega
    have lo := IntervalGrowth.upper (n := 1) hfree
    simp [IntervalGrowth.count] at lo
    obtain ⟨S, _, _, hS⟩ := IntervalGrowth.maximizer 1 1
    have := IntervalGrowth.count_le S 1
    omega

open IntervalGrowth in
/-- All nine entries of the original SP-34 comparison table for a single r. -/
theorem comparisons (hk : 3 ≤ k) (N X : Nat) :
    (5*N ≤ 3*X → 133*r k N ≤ 132*r k X) ∧
    (525*N ≤ 271*X → 42*r k N ≤ 41*r k X) ∧
    (777*N ≤ 391*X → 15*r k N ≤ 14*r k X) ∧
    (160*r k N ≤ 137*r k (2*N)) ∧
    (4 ≤ k → 15*N ≤ 8*X → 6*r k N ≤ 5*r k X) ∧
    (5 ≤ k → 15*N ≤ 8*X → 4*r k N ≤ 3*r k X) ∧
    (5 ≤ k → 45*N ≤ 23*X → 10*r k N ≤ 7*r k X) ∧
    (7 ≤ k → 35*N ≤ 19*X → 3*r k N ≤ 2*r k X) ∧
    (7 ≤ k → 91*N ≤ 46*X → 18*r k N ≤ 11*r k X) := by
  refine ⟨?_, ?_, ?_, doubling hk N, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← predicate_eq, ← predicate_eq k X]
    exact RationalGrowth.five_thirds hk
  all_goals rw [← boolean_eq (k := k) (by omega) N, ← boolean_eq (k := k) (by omega) X]
  · exact UniformDoubling.near hk
  · exact UniformDoubling.dilation hk
  · exact UniformDoubling.dilation4
  · exact UniformDoubling.dilation5
  · exact UniformDoubling.growth5
  · exact UniformDoubling.dilation7
  · exact UniformDoubling.growth7

end SP34

#print axioms SP34.counts
#print axioms SP34.predicateCounts
#print axioms SP34.feasible
#print axioms SP34.boolean_eq
#print axioms SP34.predicate_eq
#print axioms SP34.agree
#print axioms SP34.singleton
#print axioms SP34.comparisons
