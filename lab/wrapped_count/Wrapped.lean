import Crossing
import Mathlib.Tactic.Ring

/-!
Finite part of the entropy obstruction for a family of reorientations.
The arithmetic construction of that family and its average loss are
given in Wrapped.tex. All inequalities here use exact natural numbers.
-/
open Finset
namespace Wrapped

variable {V : Type} [DecidableEq V]

/-- Deleting fixed vertex labels loses at most one bit per label. -/
theorem forget (U W : Finset V) (F : Finset (Finset V)) :
    (E1.free U F).card ≤ (E1.free (U \ W) F).card * 2^W.card := by
  let code := fun s : Finset V => (s \ W, s ∩ W)
  rw [← card_powerset, ← card_product]
  apply card_le_card_of_injOn code
  · intro s hs
    obtain ⟨hsub, hfree⟩ := E1.mem_free.mp hs
    refine mem_product.mpr ⟨E1.mem_free.mpr ⟨?_,?_⟩,mem_powerset.mpr inter_subset_right⟩
    · intro x hx
      exact mem_sdiff.mpr ⟨hsub (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
    · exact fun e he h => hfree e he (Subset.trans h sdiff_subset)
  · intro s _ t _ h
    have h1 : s \ W = t \ W := congrArg Prod.fst h
    have h2 : s ∩ W = t ∩ W := congrArg Prod.snd h
    ext x
    by_cases hx : x ∈ W
    · simpa only [mem_inter,hx,and_true] using (show x ∈ s ∩ W ↔ x ∈ t ∩ W by rw [h2])
    · simpa only [mem_sdiff,hx,not_false_eq_true,and_true] using
        (show x ∈ s \ W ↔ x ∈ t \ W by rw [h1])

/-- One orientation. F are retained constraints, C are erased constraints,
W contains the wrapped transversal and the points mapped outside the interval. -/
theorem one (U W : Finset V) (F C : Finset (Finset V)) (b : ℕ)
    (cert : ∀ e ∈ C, e ⊆ U ∧ ∃ X : Finset V, e ⊆ X ∧ X.card ≤ b ∧
      ∀ f ∈ F ∪ C, f ≠ e → (f ∩ e).Nonempty → ∃ v ∈ f, v ∈ X ∧ v ∉ e)
    (dis : Disjoint F C)
    (maximal : (E1.free (U \ W) F).card ≤ (E1.free U (F ∪ C)).card)
    (positive : 0 < (E1.free U (F ∪ C)).card) :
    (2^b)^C.card ≤ 2^W.card * (2^b-1)^C.card := by
  apply Nat.le_of_mul_le_mul_left _ positive
  have h := E1.crossing U F C b cert dis
  refine h.trans ?_
  rw [← Nat.mul_assoc (E1.free U (F ∪ C)).card]
  exact Nat.mul_le_mul_right _ ((forget U W F).trans (Nat.mul_le_mul_right _ maximal))

/-- Multiplying all orientations avoids a real logarithm or any rounding loss. -/
theorem aggregate {G : Type} (A : Finset G) (b : ℕ) (J W : G → ℕ)
    (each : ∀ g ∈ A, (2^b)^J g ≤ 2^W g * (2^b-1)^J g) :
    (2^b)^(∑ g ∈ A, J g) ≤ 2^(∑ g ∈ A, W g) * (2^b-1)^(∑ g ∈ A, J g) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    have h := Nat.mul_le_mul (each a (mem_insert_self _ _))
      (ih (fun g hg => each g (mem_insert_of_mem hg)))
    simp only [sum_insert ha, pow_add]
    exact h.trans_eq (by ac_rfl)

/-- If at least one third of the ordinary edges disappear in the mean,
the aggregate inequality forces a lower bound on the total labels lost. -/
theorem third {G : Type} (A : Finset G) (b e : ℕ) (J W : G → ℕ)
    (each : ∀ g ∈ A, (2^b)^J g ≤ 2^W g * (2^b-1)^J g)
    (hb : 0 < b) (loss : A.card * e ≤ 3 * ∑ g ∈ A, J g) :
    (2^b)^(A.card*e) ≤ 2^(3 * ∑ g ∈ A, W g) * (2^b-1)^(A.card*e) := by
  let a := 2^b
  let L := A.card * e
  let S := ∑ g ∈ A, J g
  let X := ∑ g ∈ A, W g
  let d := 3*S-L
  have hd : L+d = 3*S := Nat.add_sub_of_le loss
  have hp : 0 < (a-1)^d := by
    have h2 : 2 ≤ a := Nat.pow_le_pow_right (by decide : (2 : ℕ) > 0) hb
    exact Nat.pow_pos (by omega)
  have h : a^(3*S) ≤ 2^(3*X)*(a-1)^(3*S) := by
    have hh := Nat.pow_le_pow_left (aggregate A b J W each) 3
    rw [Nat.mul_comm 3 S, Nat.mul_comm 3 X, pow_mul, pow_mul, pow_mul, ← mul_pow]
    exact hh
  rw [← hd, pow_add, pow_add (a-1), ← Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left (a^L) (Nat.pow_le_pow_left (Nat.sub_le a 1) d)).trans h) hp

/-- A nonzero integer second difference in absolute value is below 2n.
Hence among moduli at least n it selects at most one. -/
theorem jump_modulus {n a M : ℕ} (ha : 0 < a) (upper : a < 2*n)
    (large : n ≤ M) (dvd : M ∣ a) : M = a := by
  obtain ⟨q,hq⟩ := dvd
  rcases Nat.lt_or_ge q 2 with h|h
  · have h1 : q = 1 := by
      by_cases hz : q = 0
      · simp [hz] at hq
        omega
      omega
    simpa [h1] using hq.symm
  · have bad : M*2 ≤ a := hq.symm ▸ Nat.mul_le_mul_left M h
    omega

/-- A full coset of k points from a positive ordinary step d must
use modulus k*d. The strict span bound is ensured by the interval. -/
theorem full_coset {k d n M : ℕ} (hk : 2 ≤ k) (hd : 0 < d)
    (span : (k-1)*d < n) (large : n ≤ M) (dvd : M ∣ k*d) : M = k*d := by
  have h1 : k*d = (k-1)*d+d := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have h2 : d ≤ (k-1)*d := by
    have h := Nat.mul_le_mul_right d (by omega : 1 ≤ k-1)
    simpa using h
  exact jump_modulus (Nat.mul_pos (by omega) hd) (by omega) large dvd

/-- Two different large moduli have disjoint full-coset exceptions.
The edge label may include any further information beyond the step. -/
theorem exceptional_sum {E : Type} (A : Finset E) (d : E → ℕ)
    {n k M N : ℕ} (hk : 2 ≤ k) (hm : n ≤ M) (hn : n ≤ N) (ne : M ≠ N)
    (valid : ∀ e ∈ A, 0 < d e ∧ (k-1)*d e < n) :
    (A.filter (fun e => M ∣ k*d e)).card +
    (A.filter (fun e => N ∣ k*d e)).card ≤ A.card := by
  classical
  have hdis : Disjoint (A.filter (fun e => M ∣ k*d e))
      (A.filter (fun e => N ∣ k*d e)) := by
    rw [Finset.disjoint_left]
    intro e he hf
    obtain ⟨ha,hM⟩ := mem_filter.mp he
    obtain ⟨hd,hspan⟩ := valid e ha
    exact ne ((full_coset hk hd hspan hm hM).trans
      (full_coset hk hd hspan hn (mem_filter.mp hf).2).symm)
  rw [← card_union_of_disjoint hdis]
  exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))

#print axioms Wrapped.jump_modulus
#print axioms Wrapped.full_coset
#print axioms Wrapped.exceptional_sum
#print axioms Wrapped.forget
#print axioms Wrapped.one
#print axioms Wrapped.aggregate
#print axioms Wrapped.third
end Wrapped
