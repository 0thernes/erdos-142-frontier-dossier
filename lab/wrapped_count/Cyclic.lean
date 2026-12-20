import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
Cyclic projection for the all-length counting problem.
The finite bound counts ordered modular progressions with multiplicity.
No additional assumptions about the asymptotics of progression-free sets.
-/

open Finset
open scoped Classical
noncomputable section
namespace Cyclic

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

abbrev Grid (F : Type) [Field F] := F × {d : F // d ≠ 0}

def point (g : Grid F) (i : ℕ) : F := g.1 + g.2.val * i

def full (U : Finset F) (k : ℕ) (g : Grid F) : Prop :=
  ∀ j : ℕ, j < k → point g j ∈ U

def directed (U : Finset F) (k : ℕ) : ℕ :=
  (univ.filter (full U k)).card

def hit (U : Finset F) (m : ℕ) (g : Grid F) : Finset ℕ :=
  (range m).filter fun i => point g i ∈ U

def large (P : Finset (ℕ × ℕ)) (k m r : ℕ) : Prop :=
  ∀ S : Finset ℕ, S ⊆ range m →
    (∀ t ∈ P, ¬∀ j : ℕ, j < k → t.1 + t.2 * j ∈ S) → S.card ≤ r

def nested (g : Grid F) (t : ℕ × ℕ) (ht : (t.2 : F) ≠ 0) : Grid F :=
  (point g t.1, ⟨g.2.val * t.2, mul_ne_zero g.2.property ht⟩)

omit [Fintype F] [DecidableEq F] in
theorem composition (g : Grid F) (t : ℕ × ℕ) (ht : (t.2 : F) ≠ 0) (j : ℕ) :
    point (nested g t ht) j = point g (t.1 + t.2 * j) := by
  simp only [point, nested, Nat.cast_add, Nat.cast_mul]
  ring

def regrid (t : ℕ × ℕ) (ht : (t.2 : F) ≠ 0) : Grid F ≃ Grid F where
  toFun g := nested g t ht
  invFun g := (g.1 - g.2.val / t.2 * t.1,
    ⟨g.2.val / t.2, div_ne_zero g.2.property ht⟩)
  left_inv g := by
    apply Prod.ext
    · simp [nested, point, mul_div_cancel_right₀ _ ht]
    · apply Subtype.ext
      simp [nested, mul_div_cancel_right₀ _ ht]
  right_inv g := by
    apply Prod.ext
    · simp [nested, point]
    · apply Subtype.ext
      simp [nested, div_mul_cancel₀ _ ht]

def bad (U : Finset F) (k : ℕ) (g : Grid F) (t : ℕ × ℕ) : Prop :=
  ∀ j : ℕ, j < k → point g (t.1 + t.2 * j) ∈ U

omit [Fintype F] in
theorem deletion (U : Finset F) (P : Finset (ℕ × ℕ)) (k m r : ℕ)
    (hk : 0 < k) (hr : large P k m r) (g : Grid F) :
    (hit U m g).card ≤ r + (P.filter (bad U k g)).card := by
  let S := hit U m g
  let B := P.filter (bad U k g)
  let X := B.image Prod.fst
  have hf : (S \ X).card ≤ r := by
    apply hr
    · exact fun _ hi => (mem_filter.mp (mem_sdiff.mp hi).1).1
    intro t ht hall
    have hB : t ∈ B := mem_filter.mpr ⟨ht, fun j hj =>
      (mem_filter.mp (mem_sdiff.mp (hall j hj)).1).2⟩
    have h0 : t.1 ∈ S \ X := by simpa using hall 0 hk
    exact (mem_sdiff.mp h0).2 (mem_image.mpr ⟨t,hB,rfl⟩)
  have hc : S ⊆ (S \ X) ∪ X := by
    intro i hi
    by_cases h : i ∈ X
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩)
  exact (card_le_card hc).trans
    ((card_union_le _ _).trans (Nat.add_le_add hf card_image_le))

theorem edge_sum (U : Finset F) (P : Finset (ℕ × ℕ)) (k : ℕ)
    (hp : ∀ t ∈ P, (t.2 : F) ≠ 0) :
    (∑ g : Grid F, (P.filter (bad U k g)).card) = P.card * directed U k := by
  have h : ∀ t ∈ P, (∑ g : Grid F, if bad U k g t then 1 else 0) = directed U k := by
    intro t ht
    let e := regrid t (hp t ht)
    have he : ∀ g : Grid F, bad U k g t ↔ full U k (e g) := by
      intro g
      change _ ↔ full U k (nested g t (hp t ht))
      simp only [bad, full, composition]
    simp_rw [he]
    rw [Equiv.sum_comp e (fun g => if full U k g then 1 else 0)]
    simp only [directed, card_filter]
  simp_rw [card_filter]
  rw [sum_comm]
  calc
    _ = ∑ _t ∈ P, directed U k := sum_congr rfl h
    _ = _ := by simp

theorem vertex_sum (U : Finset F) (m : ℕ) :
    (∑ g : Grid F, (hit U m g).card) =
      m * (Fintype.card {d : F // d ≠ 0} * U.card) := by
  have h : ∀ i : ℕ, (∑ g : Grid F, if point g i ∈ U then 1 else 0) =
      Fintype.card {d : F // d ≠ 0} * U.card := by
    intro i
    rw [Fintype.sum_prod_type, sum_comm]
    have hh : ∀ d : {d : F // d ≠ 0}, (∑ x : F, if point (x,d) i ∈ U then 1 else 0) =
        U.card := by
      intro d
      let e := Equiv.addRight (d.val * (i : F))
      change (∑ x : F, if e x ∈ U then 1 else 0) = U.card
      rw [Equiv.sum_comp e (fun x => if x ∈ U then 1 else 0)]
      simp
    simp_rw [hh]
    simp
  unfold hit
  simp_rw [card_filter]
  rw [sum_comm]
  simp_rw [h]
  simp

private theorem add_up {A : Type} (s : Finset A) (f h : A → ℕ)
    (hf : ∀ a, f a ≤ h a) : (∑ i ∈ s, f i) ≤ ∑ i ∈ s, h i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact Nat.add_le_add (hf a) ih

theorem projection (U : Finset F) (P : Finset (ℕ × ℕ)) (k m r : ℕ)
    (hk : 0 < k) (hr : large P k m r) (hp : ∀ t ∈ P, (t.2 : F) ≠ 0) :
    m * (Fintype.card {d : F // d ≠ 0} * U.card) ≤
      Fintype.card F * Fintype.card {d : F // d ≠ 0} * r + P.card * directed U k := by
  have h := add_up (univ : Finset (Grid F)) (fun g => (hit U m g).card)
    (fun g => r + (P.filter (bad U k g)).card) (deletion U P k m r hk hr)
  rw [vertex_sum, sum_add_distrib, edge_sum U P k hp] at h
  simpa [Grid] using h

#print axioms Cyclic.projection

end Cyclic
