/- Copyright (c) 2026 Alexander Stephen Donahue and contributors.
SPDX-License-Identifier: Apache-2.0 -/
import Frontier
import Mathlib.Data.Finset.Sort

/-! Pairing points at half-rank distance improves the count of valid extrapolations.
The diagonal is retained. This allows all charges to be bounded from above. -/
set_option autoImplicit false
namespace EdgeTransfer.Parity
open Finset

def extPairs (n : ℕ) (B : Finset ℕ) :=
  (B ×ˢ B).filter fun p => p.2 ≤ 2*p.1 ∧ 2*p.1 < n+p.2

/-- Pack two translates of any segment of a maximizer into disjoint thirds. -/
theorem free_window {n : ℕ} {A : Finset ℕ} (hA : Free 3 A)
    (l : ℕ)
    (bound : ∀ x ∈ A, l ≤ x ∧ x < l+n/3) :
    2 * A.card ≤ size 3 n := by
  let U := A.image fun x => x-l
  let V := A.image fun x => x-l+2*(n/3)
  have rep (y : ℕ) (hy : y ∈ U ∪ V) :
      ∃ x ∈ A, l ≤ x ∧ x < l+n/3 ∧ (y = x-l ∨ y = x-l+2*(n/3)) := by
    rcases mem_union.mp hy with hu | hv
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
      exact ⟨x,hx,(bound x hx).1,(bound x hx).2,Or.inl rfl⟩
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      exact ⟨x,hx,(bound x hx).1,(bound x hx).2,Or.inr rfl⟩
  have allow : Allowed 3 n (U ∪ V) := by
    constructor
    · intro y hy
      obtain ⟨x,_,_,_,_⟩ := rep y hy
      apply mem_range.mpr
      omega
    · intro a d hd hap
      obtain ⟨x,hx,_,_,_⟩ := rep a (by simpa using hap 0 (by decide))
      obtain ⟨y,hy,_,_,_⟩ := rep (a+d) (by simpa using hap 1 (by decide))
      obtain ⟨z,hz,_,_,_⟩ := rep (a+2*d) (hap 2 (by decide))
      have xy : x + d = y := by omega
      have xz : x + 2*d = z := by omega
      apply hA x d hd
      intro i hi
      rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl | rfl | rfl
      · simpa using hx
      · simpa [xy] using hy
      · rw [xz]
        exact hz
  have dis : Disjoint U V := by
    apply disjoint_left.mpr
    intro y hu hv
    obtain ⟨x,hx,h⟩ := mem_image.mp hu
    obtain ⟨z,hz,h'⟩ := mem_image.mp hv
    have := bound x hx
    have := bound z hz
    omega
  have cu : U.card = A.card := by
    apply card_image_iff.mpr
    intro x hx y hy e
    have := bound x hx
    have := bound y hy
    dsimp at e
    omega
  have cv : V.card = A.card := by
    apply card_image_iff.mpr
    intro x hx y hy e
    have := bound x hx
    have := bound y hy
    dsimp at e
    omega
  have le := size_le allow
  rw [card_union_of_disjoint dis,cu,cv] at le
  omega

theorem third_window {n : ℕ} {B A : Finset ℕ} (hB : Allowed 3 n B)
    (eq : B.card = size 3 n) (sub : A ⊆ B) (l : ℕ)
    (bound : ∀ x ∈ A, l ≤ x ∧ x < l+n/3) :
    2 * A.card ≤ B.card := by
  rw [eq]
  exact free_window (fun x d hd h => hB.2 x d hd (fun i hi => sub (h i hi))) l bound

def centers (n : ℕ) (B : Finset ℕ) (y : ℕ) :=
  B.filter fun x => y ≤ 2*x ∧ 2*x < n+y

private theorem row_pair {n : ℕ} {B : Finset ℕ} (hB : Allowed 3 n B)
    (eq : B.card = size 3 n) (y z : ℕ) (gap : y+n/3 ≤ z) :
    2*((centers n B y).card + (centers n B z).card) ≤ 3*B.card + 2 := by
  let I := centers n B y ∩ centers n B z
  let l := (z+1)/2
  have sub : I ⊆ B := fun _ hx => (mem_filter.mp (mem_inter.mp hx).1).1
  have narrow (x : ℕ) (hx : x ∈ I) : l ≤ x ∧ x ≤ l+n/3 := by
    have := (mem_filter.mp (mem_inter.mp hx).1).2
    have := (mem_filter.mp (mem_inter.mp hx).2).2
    unfold l
    omega
  have half := third_window hB eq (A := I.erase l) ((erase_subset _ _).trans sub)
    (l+1) (by
      intro x hx
      have ⟨ne, inI⟩ := mem_erase.mp hx
      have := narrow x inI
      omega)
  have hcard : I.card ≤ (I.erase l).card + 1 := by
    by_cases h : l ∈ I
    · rw [card_erase_of_mem h]
      omega
    · rw [erase_eq_of_notMem h]
      omega
  have cap : (centers n B y ∪ centers n B z).card ≤ B.card :=
    card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have sum := card_union_add_card_inter (centers n B y) (centers n B z)
  change _ + I.card = _ at sum
  omega

private theorem list_bound {n : ℕ} {B : Finset ℕ} (hB : Allowed 3 n B)
    (eq : B.card = size 3 n) (f : ℕ → ℕ)
    (mem : ∀ i < B.card, f i ∈ B)
    (strict : ∀ i j, i < j → j < B.card → f i < f j) :
    4*(∑ i ∈ range B.card, (centers n B (f i)).card) ≤
      3*B.card*B.card+8*B.card := by
  let m := B.card/2
  let w := fun i => (centers n B (f i)).card
  have b : m+m ≤ B.card ∧ B.card ≤ m+m+1 := by unfold m; omega
  have pair (i : ℕ) (hi : i ∈ range m) :
      2 * (w i + w (m+i)) ≤ 3*B.card+2 := by
    apply row_pair hB eq
    have bi := mem_range.mp hi
    by_contra! hg
    let A := (range (m+1)).image fun j => f (i+j)
    have sub : A ⊆ B := by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      have := mem_range.mp hj
      apply mem
      omega
    have small := third_window hB eq sub (f i) (by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      have := mem_range.mp hj
      have le (u v : ℕ) (hu : u ≤ v) (hv : v < B.card) : f u ≤ f v := by
        rcases hu.eq_or_lt with e|lt
        · rw [e]
        exact (strict _ _ lt hv).le
      exact ⟨le _ _ (by omega) (by omega),
        (le _ (m+i) (by omega) (by omega)).trans_lt hg⟩)
    have c : A.card = m+1 := by
      unfold A
      rw [card_image_iff.mpr _, card_range]
      intro x hx y hy e
      have := mem_range.mp hx
      have := mem_range.mp hy
      dsimp at e
      rcases lt_trichotomy x y with lt|rfl|gt
      · exact False.elim ((strict (i+x) (i+y) (by omega) (by omega)).ne e)
      · rfl
      · exact False.elim ((strict (i+y) (i+x) (by omega) (by omega)).ne e.symm)
    omega
  have bd := sum_le_sum pair
  rw [← mul_sum, sum_add_distrib,sum_const,card_range,smul_eq_mul,← sum_range_add] at bd
  have cap : (∑ i ∈ range B.card, w i) ≤ (∑ i ∈ range (m+m), w i) + B.card := by
    rcases b.1.eq_or_lt with e|lt
    · rw [← e]
      exact Nat.le_add_right _ _
    · rw [show B.card = m+m+1 by omega,sum_range_succ]
      have h : w (m+m) ≤ B.card := card_filter_le _ _
      omega
  change 4*(∑ i ∈ range B.card, w i) ≤ _
  have le := Nat.mul_le_mul_right (3*B.card+2) b.1
  nlinarith only [le, bd, cap, Nat.zero_le B.card]

/-- At most three quarters of the ordered pairs give an in-range extrapolation,
up to a linear rounding term. -/
theorem spacing {n : ℕ} (_h : 3 ≤ n) {B : Finset ℕ} (hB : Allowed 3 n B)
    (eq : B.card = size 3 n) :
    4 * (extPairs n B).card ≤ 3 * B.card * B.card + 8 * B.card := by
  have rows : (extPairs n B).card = ∑ y ∈ B, (centers n B y).card := by
    unfold extPairs centers
    rw [← Nat.cast_id ((B ×ˢ B).filter _).card, ← sum_boole, sum_product, sum_comm]
    simp only [sum_boole, Nat.cast_id]
  let f := fun i : ℕ => if hi : i < B.card then B.orderEmbOfFin rfl ⟨i,hi⟩ else 0
  have mem (i : ℕ) (hi : i < B.card) : f i ∈ B := by
    simp only [f,dite_eq_left hi]
    exact orderEmbOfFin_mem B rfl _
  have strict (i j : ℕ) (lt : i < j) (hj : j < B.card) : f i < f j := by
    simp only [f,dite_eq_left (lt.trans hj),dite_eq_left hj]
    exact (B.orderEmbOfFin rfl).strictMono lt
  have inj : Set.InjOn f ↑(range B.card) := by
    intro i hi j hj e
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact False.elim ((strict i j lt (mem_range.mp hj)).ne e)
    · rfl
    · exact False.elim ((strict j i gt (mem_range.mp hi)).ne e.symm)
  have cover : (range B.card).image f = B := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact mem i (mem_range.mp hi)
    · rw [card_image_iff.mpr inj,card_range]
  have reorder := sum_image (f := fun y => (centers n B y).card) inj
  rw [cover] at reorder
  rw [rows,reorder]
  exact list_bound hB eq f mem strict

end EdgeTransfer.Parity
#print axioms EdgeTransfer.Parity.third_window
#print axioms EdgeTransfer.Parity.spacing
