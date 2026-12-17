/- Copyright (c) 2026 Alexander Stephen Donahue and contributors.
SPDX-License-Identifier: Apache-2.0 -/
import Frontier

/-! Charge each unordered pair once per completion type. Average the buffer too.
The existing sharp transfer theorem is used on a host fixed by the old filter. -/
set_option autoImplicit false
namespace EdgeTransfer.PairCharge
open Finset

def pairs (B : Finset ℕ) : Finset (ℕ × ℕ) :=
  (B ×ˢ B).filter fun p => p.1 < p.2

def cost (k b : ℕ) := 3 * (b.choose 2 * k) + b * (3*k-1)

/-- The first coordinate is a starting position and the second is a deleted
site. Rounding and truncated subtraction can only add surplus charges. -/
def charges (k : ℕ) (B : Finset ℕ) : Finset (ℕ × ℕ) :=
  let D := pairs B ×ˢ range k
  ((D.image (fun p => (2*p.1.1-p.1.2-p.2, p.1.1)) ∪
    D.image (fun p => (2*p.1.2-p.1.1-p.2, p.1.1))) ∪
    D.image (fun p => ((p.1.1+p.1.2)/2-p.2, p.1.1))) ∪
    (B ×ˢ range (3*k-1)).image (fun p => (p.1+k-1-p.2, p.1))

theorem bill (k : ℕ) (B : Finset ℕ) : (charges k B).card ≤ cost k B.card := by
  unfold charges
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add (card_union_le _ _) card_image_le).trans
  apply (Nat.add_le_add_right (Nat.add_le_add (card_union_le _ _) card_image_le) _).trans
  apply (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add card_image_le card_image_le) _) _).trans
  simp only [card_product, card_range, pairs, card_product_filter_lt, cost]
  omega

def removed (k a : ℕ) (B : Finset ℕ) : Finset ℕ :=
  B.filter fun x => (a,x) ∈ charges k B

theorem cheap (k r : ℕ) (hr : 0 < r) (B : Finset ℕ) :
    ∃ a < r, (removed k a B).card ≤ cost k B.card / r := by
  let C := charges k B
  have per (a : ℕ) : (removed k a B).card ≤ (C.filter (fun z => z.1 = a)).card := by
    apply card_le_card_of_injOn (fun x => (a,x))
    · intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).2, rfl⟩
    · exact fun x _ y _ h => congrArg Prod.snd h
  by_contra hn
  have h (a : ℕ) (_ha : a ∈ range r) :
      cost k B.card / r + 1 ≤ (C.filter (fun z => z.1 = a)).card :=
    (Nat.lt_of_not_ge (fun hle => hn ⟨a, mem_range.mp _ha, hle⟩)).trans_le (per a)
  have le := Finset.sum_le_sum h
  rw [sum_const, card_range, smul_eq_mul, Nat.mul_comm,
    sum_card_fiberwise_eq_card_filter C (range r) Prod.fst] at le
  exact Nat.not_lt_of_ge (le.trans ((card_filter_le _ _).trans (bill k B)))
    ((Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self _))

variable {k a x y : ℕ} {B : Finset ℕ}

private theorem safe (hx : x ∈ B \ removed k a B) :
    x ∈ B ∧ (a,x) ∉ charges k B ∧ (x+k ≤ a ∨ a+2*k ≤ x) := by
  obtain ⟨u,v⟩ := mem_sdiff.mp hx
  have h : (a,x) ∉ charges k B := fun w => v (mem_filter.mpr ⟨u,w⟩)
  refine ⟨u,h,?_⟩
  by_contra hn
  apply h
  apply mem_union_right
  exact mem_image.mpr ⟨(x,x+k-1-a), mem_product.mpr ⟨u,mem_range.mpr (by omega)⟩,
    Prod.ext (show x+k-1-(x+k-1-a) = a by omega) rfl⟩

private theorem distinct (hx : x ∈ B \ removed k a B) (hy : y ∈ B \ removed k a B)
    (lt : x < y) (i : ℕ) (hi : i < k) :
    2*x-y-i ≠ a ∧ 2*y-x-i ≠ a ∧ (x+y)/2-i ≠ a := by
  have P : ((x,y),i) ∈ pairs B ×ˢ range k :=
    mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨(safe hx).1,(safe hy).1⟩,lt⟩,
      mem_range.mpr hi⟩
  have h := (safe hx).2.1
  refine ⟨fun e => h ?_, fun e => h ?_, fun e => h ?_⟩
  · exact mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_image.mpr ⟨((x,y),i),P,Prod.ext e rfl⟩)))
  · exact mem_union_left _ (mem_union_left _ (mem_union_right _
      (mem_image.mpr ⟨((x,y),i),P,Prod.ext e rfl⟩)))
  · exact mem_union_left _ (mem_union_right _
      (mem_image.mpr ⟨((x,y),i),P,Prod.ext e rfl⟩))

private theorem clear (hx : x ∈ B \ removed k a B) (hy : y ∈ B \ removed k a B)
    (i : ℕ) (hi : i < k) : 2*x-y-i ≠ a ∧ (x+y)/2-i ≠ a := by
  rcases lt_trichotomy x y with lt|eq|gt
  · have h := distinct hx hy lt i hi
    exact ⟨h.1,h.2.2⟩
  · have := (safe hx).2.2
    omega
  · have h := distinct hy hx gt i hi
    rw [Nat.add_comm x y]
    exact ⟨h.2.1,h.2.2⟩

theorem fixed (k a : ℕ) (B : Finset ℕ) :
    keep k a (B \ removed k a B) = B \ removed k a B := by
  apply Subset.antisymm
  · exact fun _ hx => (keep_spec hx).1
  intro x hx
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx,?_⟩,(safe hx).2.2⟩
  intro badx
  rcases mem_union.mp (mem_filter.mp badx).2 with h|h
  · obtain ⟨⟨⟨v,w⟩,i⟩,hvw,e⟩ := mem_image.mp h
    obtain ⟨hp,hi⟩ := mem_product.mp hvw
    exact (clear (mem_product.mp hp).1 (mem_product.mp hp).2 i (mem_range.mp hi)).1
      (congrArg Prod.fst e)
  · obtain ⟨⟨⟨v,w⟩,i⟩,hvw,e⟩ := mem_image.mp h
    obtain ⟨hp,hi⟩ := mem_product.mp hvw
    exact (clear (mem_product.mp hp).1 (mem_product.mp hp).2 i (mem_range.mp hi)).2
      (congrArg Prod.fst e)

theorem pair_sandwich {k n : ℕ} (hk : 3 ≤ k) (hn : k ≤ n) :
    cutoff k n + (k+1)/2 ≤ size k n ∧
    size k n ≤ cutoff k n + cost k (size k n) / (n-k+1) := by
  obtain ⟨B,hB,eq⟩ := size_attained k n hk
  obtain ⟨a,ha,fee⟩ := cheap k (n-k+1) (by omega) B
  let Y := B \ removed k a B
  have sub : Y ⊆ B := sdiff_subset
  have hy : Free k Y := fun u d hd h => hB.2 u d hd (fun i hi => sub (h i hi))
  have dis : Disjoint (block k a) Y := by
    apply disjoint_left.mpr
    intro x hx h
    have := mem_block.mp hx
    have := (safe h).2.2
    omega
  have inside : block k a ∪ Y ⊆ range n := by
    intro x hx
    rcases mem_union.mp hx with e|y
    · have := mem_block.mp e
      exact mem_range.mpr (by omega)
    · exact hB.1 (sub y)
  have iso (S : Site) (hs : S ⊆ block k a ∪ Y) : Free k S ↔ ¬ block k a ⊆ S := by
    apply isolated (B := Y) hk hy
    rw [show keep k a Y = Y from fixed k a B]
    exact hs
  have he : 3 ≤ (block k a).card := by rwa [card_block]
  have fail : Fails k n Y.card := by
    refine ⟨a,by omega,fun h => ?_⟩
    have law := isolated_iff he (avoids_block k n a) dis
      (restricted inside dis iso) Y.card (Y.card+(k+1)/2-1) le_rfl
    rw [card_block] at law
    have := law.mp h
    omega
  have spec := cutoff_is_max hk hn
  have mx := spec.2 _ fail
  have loss : B.card ≤ Y.card + (removed k a B).card := by
    have ss : B ⊆ Y ∪ removed k a B := by
      intro x hx
      by_cases h : x ∈ removed k a B
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
    exact (card_le_card ss).trans (card_union_le _ _)
  rw [eq] at fee
  exact ⟨failure_bound spec.1,by omega⟩

end EdgeTransfer.PairCharge
#print axioms EdgeTransfer.PairCharge.pair_sandwich
