/- Copyright (c) 2026 Alexander Stephen Donahue and contributors.
SPDX-License-Identifier: Apache-2.0 -/
import PairMarks
import Spacing

/-! Parity bounds for the total number of deletion charges. -/
set_option autoImplicit false
namespace EdgeTransfer.Parity
open Finset

private def residue (B : Site) (r : ℕ) := B.filter fun x => x % 2 = r

private theorem partition_card (B : Site) :
    (residue B 0).card + (residue B 1).card = B.card := by
  have cover : residue B 0 ∪ residue B 1 = B := by
    ext x
    simp only [residue,mem_union,mem_filter]
    constructor
    · rintro (⟨hx,_⟩|⟨hx,_⟩) <;> exact hx
    · intro hx
      rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with h|h
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr ⟨hx,h⟩
  have dis : Disjoint (residue B 0) (residue B 1) := by
    apply disjoint_left.mpr
    intro x hx hy
    have := (mem_filter.mp hx).2
    have := (mem_filter.mp hy).2
    omega
  rw [← card_union_of_disjoint dis,cover]

variable {n : ℕ} {B : Site}

/-- Halving a fixed parity class preserves progressions in both directions.
The compressed centers fit into a window of length ⌊n/3⌋. -/
private theorem compressed (hn : 12 ≤ n) (hB : Allowed 3 n B)
    (eq : B.card = size 3 n) (y r : ℕ) :
    2 * (residue (centers n B y) r).card ≤ B.card := by
  let C := residue (centers n B y) r
  let A := C.image fun x => x/2
  have reassemble (x : ℕ) (hx : x ∈ C) : 2*(x/2) + r = x := by
    have := (mem_filter.mp hx).2
    omega
  have ca : A.card = C.card := by
    apply card_image_iff.mpr
    intro x hx z hz h
    have := reassemble x hx
    have := reassemble z hz
    dsimp at h
    omega
  have free : Free 3 A := by
    intro a d hd run
    apply hB.2 (2*a+r) (2*d) (by omega)
    intro i hi
    obtain ⟨x,hx,h⟩ := mem_image.mp (run i hi)
    have hr := reassemble x hx
    rw [show 2*a+r+i*(2*d) = x by
      rw [show i*(2*d) = 2*(i*d) by ring]
      omega]
    exact (mem_filter.mp (mem_filter.mp hx).1).1
  change 2 * C.card ≤ B.card
  rw [← ca,eq]
  apply free_window free ((y+1)/4)
  intro i hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  have := (mem_filter.mp (mem_filter.mp hx).1).2
  omega

private theorem extrapolations (hn : 12 ≤ n) (hB : Allowed 3 n B)
    (eq : B.card = size 3 n) :
    2 * (ends n B).card ≤ B.card * (B.card +
      2 * min (residue B 0).card (residue B 1).card) := by
  have rows : (ends n B).card = ∑ y ∈ B, (centers n B y).card := by
    unfold ends centers
    rw [← Nat.cast_id ((B ×ˢ B).filter _).card, ← sum_boole, sum_product, sum_comm]
    simp only [sum_boole, Nat.cast_id]
  have row (y : ℕ) (_ : y ∈ B) : 2 * (centers n B y).card ≤ B.card +
      2 * min (residue B 0).card (residue B 1).card := by
    have sub (r : ℕ) : (residue (centers n B y) r).card ≤ (residue B r).card := by
      apply card_le_card
      intro x hx
      obtain ⟨hx,hr⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1,hr⟩
    have := partition_card (centers n B y)
    have := sub 0
    have := sub 1
    have := compressed hn hB eq y 0
    have := compressed hn hB eq y 1
    omega
  rw [rows,mul_sum]
  simpa only [sum_const,smul_eq_mul] using sum_le_sum row

private def increasing (A : Site) : Links := (A ×ˢ A).filter fun p => p.1 < p.2

private theorem midpoints (B : Site) :
    2 * (mids B).card ≤ (residue B 0).card * (residue B 0).card +
      (residue B 1).card * (residue B 1).card := by
  have bound (A : Site) : 2 * (increasing A).card ≤ A.card * A.card := by
    rw [increasing,card_product_filter_lt,Nat.choose_two_right]
    have := Nat.mul_le_mul_left A.card (Nat.sub_le A.card 1)
    omega
  have sub : mids B ⊆ increasing (residue B 0) ∪ increasing (residue B 1) := by
    rintro ⟨x,y⟩ h
    simp only [increasing,residue,mids,mem_union,mem_filter,mem_product] at h ⊢
    obtain ⟨⟨hx,hy⟩,lt,eq⟩ := h
    rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with h|h
    · exact Or.inl ⟨⟨⟨hx,h⟩,hy,eq.symm.trans h⟩,lt⟩
    · exact Or.inr ⟨⟨⟨hx,h⟩,hy,eq.symm.trans h⟩,lt⟩
  have := (card_le_card sub).trans (card_union_le _ _)
  have := bound (residue B 0)
  have := bound (residue B 1)
  omega

/-- Below the quarter threshold compression controls the sum. Above it
the spacing estimate suffices because the two classes are more balanced. -/
private theorem combine (b m w E M : ℕ) (part : m+w = b) (order : m ≤ w)
    (rows : 2*E ≤ b*(b+2*m)) (space : 4*E ≤ 3*b*b+8*b)
    (mid : 2*M ≤ m*m+w*w) : 16*(E+M) ≤ 17*b*b + 32*b := by
  subst b
  by_cases h : 4*m ≤ m+w
  · nlinarith only [rows,mid,Nat.mul_le_mul h h,Nat.zero_le (m+w)]
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le order
    have u : 2*d ≤ m+(m+d) := by omega
    nlinarith only [space,mid,Nat.mul_le_mul u u]

theorem bill {n : ℕ} (hn : 12 ≤ n) {B : Site} (hB : Allowed 3 n B)
    (eq : B.card = size 3 n) :
    16 * (marks n B).card ≤ 17 * B.card * B.card + 112 * B.card := by
  have rows := extrapolations hn hB eq
  have space : 4 * (ends n B).card ≤ 3 * B.card * B.card + 8 * B.card :=
    spacing (by omega) hB eq
  have part := partition_card B
  have mid := midpoints B
  have total : 16*((ends n B).card + (mids B).card) ≤
      17*B.card*B.card+32*B.card := by
    rcases le_total (residue B 0).card (residue B 1).card with h|h
    · rw [min_eq_left h] at rows
      exact combine _ _ _ _ _ part h rows space mid
    · rw [min_eq_right h] at rows
      rw [Nat.add_comm] at part
      rw [Nat.add_comm] at mid
      exact combine _ _ _ _ _ part h rows space mid
  have cover : (marks n B).card ≤ (ends n B).card + (mids B).card +
      (B ×ˢ range 5).card := by
    unfold marks
    exact (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) card_image_le)
  rw [card_product,card_range] at cover
  omega

end EdgeTransfer.Parity
#print axioms EdgeTransfer.Parity.bill
