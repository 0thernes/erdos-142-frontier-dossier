/- Copyright (c) 2026 Alexander Stephen Donahue and contributors.
SPDX-License-Identifier: Apache-2.0 -/
import Frontier

/-! Insert a pair using only genuine completions. A charge
records the inserted site and one old site. Multiplicities may collapse. -/
set_option autoImplicit false
namespace EdgeTransfer.Parity
open Finset

abbrev Links := Finset (ℕ × ℕ)

def ends (n : ℕ) (B : Site) : Links :=
  (B ×ˢ B).filter fun p => p.2 ≤ 2*p.1 ∧ 2*p.1 < n+p.2

def mids (B : Site) : Links :=
  (B ×ˢ B).filter fun p => p.1 < p.2 ∧ p.1 % 2 = p.2 % 2

def marks (n : ℕ) (B : Site) : Links :=
  ((ends n B).image (fun p => (2*p.1-p.2,p.1)) ∪
    (mids B).image (fun p => ((p.1+p.2)/2,p.1))) ∪
    (B ×ˢ range 5).image (fun p => (p.1+2-p.2,p.1))

def avoid (C : Links) (E : Site) (B : Site) : Site :=
  B.filter fun x => ∀ z ∈ E, (z,x) ∉ C

variable {n a d x y z : ℕ} {B E : Site}

private theorem gap (hx : x ∈ avoid (marks n B) E B) (hz : z ∈ E) :
    x+2 < z ∨ z+2 < x := by
  obtain ⟨h,h'⟩ := mem_filter.mp hx
  by_contra hn
  apply h' z hz
  apply mem_union_right
  exact mem_image.mpr ⟨(x,x+2-z),mem_product.mpr ⟨h,mem_range.mpr (by omega)⟩,
    Prod.ext (show x+2-(x+2-z) = z by omega) rfl⟩

private theorem end_bad (ha : E ⊆ range n) (hx : x ∈ avoid (marks n B) E B)
    (hy : y ∈ avoid (marks n B) E B) (hz : z ∈ E) (he : 2*x = y+z) : False := by
  obtain ⟨h,h'⟩ := mem_filter.mp hx
  have := mem_range.mp (ha hz)
  have hxy : (x,y) ∈ ends n B := mem_filter.mpr
    ⟨mem_product.mpr ⟨h,(mem_filter.mp hy).1⟩, by dsimp; omega⟩
  apply h' z hz
  exact mem_union_left _ (mem_union_left _ (mem_image.mpr
    ⟨(x,y),hxy,Prod.ext (show 2*x-y = z by omega) rfl⟩))

private theorem mid_bad (hx : x ∈ avoid (marks n B) E B)
    (hy : y ∈ avoid (marks n B) E B) (hz : z ∈ E)
    (hlt : x < y) (he : x+y = 2*z) : False := by
  obtain ⟨h,h'⟩ := mem_filter.mp hx
  have hxy : (x,y) ∈ mids B := mem_filter.mpr
    ⟨mem_product.mpr ⟨h,(mem_filter.mp hy).1⟩,hlt,by dsimp; omega⟩
  apply h' z hz
  exact mem_union_left _ (mem_union_right _ (mem_image.mpr
    ⟨(x,y),hxy,Prod.ext (show (x+y)/2 = z by omega) rfl⟩))

private theorem pure (ha : E ⊆ range n) (hd : d ≤ 2) (eq : E = {a,a+d}) (hB : Allowed 3 n B)
    (hx : x ∈ E ∪ avoid (marks n B) E B)
    (hy : y ∈ E ∪ avoid (marks n B) E B)
    (hz : z ∈ E ∪ avoid (marks n B) E B)
    (hlt : x < y) (he : x+z = 2*y) :
    False := by
  have loc {i : ℕ} (h : i ∈ E) : i = a ∨ i = a+d := by simpa [eq] using h
  rcases mem_union.mp hx with u|u <;> rcases mem_union.mp hy with v|v <;>
    rcases mem_union.mp hz with w|w
  · have := loc u
    have := loc v
    have := loc w
    omega
  · have := loc u
    have := loc v
    have := gap w v
    omega
  · have := loc u
    have := loc w
    have := gap v w
    omega
  · exact (end_bad ha v w u (by omega)).elim
  · have := loc v
    have := loc w
    have := gap u v
    omega
  · exact (mid_bad u w v (by omega) he).elim
  · exact (end_bad ha v u w (by omega)).elim
  · apply hB.2 x (y-x) (by omega)
    intro i hi
    have hx' := (mem_filter.mp u).1
    have hy' := (mem_filter.mp v).1
    have hz' := (mem_filter.mp w).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · simpa using hx'
    · rwa [one_mul, show x+(y-x) = y by omega]
    · rwa [show x+2*(y-x) = z by omega]

def fibre (C : Links) (z : ℕ) := C.filter (fun p => p.1 = z)

def HasPair (n t a d : ℕ) : Prop :=
  ∃ U : Site, Allowed 3 n U ∧ a ∈ U ∧ a+d ∈ U ∧ t ≤ U.card

def load (n : ℕ) (B : Site) (i : ℕ) := (fibre (marks n B) i).card

theorem insert_pair (ha : a+d < n) (hd : d ≤ 2) (hB : Allowed 3 n B) :
    HasPair n (B.card - (load n B a + load n B (a+d))) a d := by
  let P : Site := {a,a+d}
  let C := marks n B
  let Y := avoid C P B
  have sub : P ⊆ range n := by simp [P,insert_subset_iff]; omega
  have cover : B ⊆ Y ∪ ((fibre C a).image Prod.snd ∪ (fibre C (a+d)).image Prod.snd) := by
    intro x hx
    by_cases h : ∀ z ∈ P, (z,x) ∉ C
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    push Not at h
    obtain ⟨z,hz,hzx⟩ := h
    have lab : x ∈ (fibre C z).image Prod.snd := mem_image.mpr
      ⟨(z,x),mem_filter.mpr ⟨hzx,rfl⟩,rfl⟩
    apply mem_union_right
    rcases (show z = a ∨ z = a+d by simpa [P] using hz) with rfl|rfl
    · exact mem_union_left _ lab
    · exact mem_union_right _ lab
  have fee := (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) Y.card))
  have cy : Y.card ≤ (P ∪ Y).card := card_le_card subset_union_right
  refine ⟨P ∪ Y,⟨union_subset sub (Subset.trans (filter_subset _ _) hB.1),?_⟩,
    mem_union_left _ (by simp [P]),mem_union_left _ (by simp [P]),?_⟩
  · intro x v hv run
    apply pure sub hd rfl hB (x := x) (y := x+v) (z := x+2*v)
    · simpa using run 0 (by decide)
    · simpa using run 1 (by decide)
    · exact run 2 (by decide)
    · omega
    · omega
  · change B.card - ((fibre C a).card + (fibre C (a+d)).card) ≤ _
    omega

/-- Translate a witness by at most two. At most two sites fall outside. -/
theorem slide {t u : ℕ} (h : HasPair n t a d) (hu : u+d < n)
    (lo : a ≤ u+2) (hi : u ≤ a+2) : HasPair n (t-2) u d := by
  obtain ⟨X,hX,x,y,c⟩ := h
  let L := X.filter (fun i => a ≤ i+u ∧ i+u < n+a)
  let Y := L.image (fun i => i+u-a)
  have mem (i : ℕ) (e : i ∈ Y) : ∃ j ∈ X, i+a = j+u ∧ i < n := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp e
    obtain ⟨b,g⟩ := mem_filter.mp hj
    exact ⟨j,b,by omega,by omega⟩
  have inj : Y.card = L.card := by
    apply card_image_iff.mpr
    intro i h j g eq
    have := (mem_filter.mp h).2
    have := (mem_filter.mp g).2
    dsimp at eq
    omega
  have rem : X.card ≤ L.card+2 := by
    let V := if u ≤ a then range 2 else block 2 (n-2)
    have cv : V.card = 2 := by unfold V; split <;> simp [card_block]
    have sub : X ⊆ L ∪ V := by
      intro i h
      have := mem_range.mp (hX.1 h)
      have := mem_range.mp (hX.1 x)
      by_cases b : a ≤ i+u ∧ i+u < n+a
      · exact mem_union_left _ (mem_filter.mpr ⟨h,b⟩)
      apply mem_union_right
      unfold V
      split
      · exact mem_range.mpr (by omega)
      · exact mem_block.mpr (by omega)
    exact (card_le_card sub).trans ((card_union_le _ _).trans (by rw [cv]))
  refine ⟨Y,⟨?_,?_⟩,?_,?_,by omega⟩
  · intro i h
    obtain ⟨j,_,_,h⟩ := mem i h
    exact mem_range.mpr h
  · intro s v hv run
    obtain ⟨i,hi,hi',_⟩ := mem s (by simpa using run 0 (by decide))
    apply hX.2 i v hv
    intro j hj
    obtain ⟨l,hl,e,_⟩ := mem _ (run j hj)
    rwa [show i+j*v = l by omega]
  · exact mem_image.mpr ⟨a,mem_filter.mpr ⟨x,by omega⟩,by omega⟩
  · exact mem_image.mpr ⟨a+d,mem_filter.mpr ⟨y,by omega⟩,by omega⟩

end EdgeTransfer.Parity
#print axioms EdgeTransfer.Parity.insert_pair
#print axioms EdgeTransfer.Parity.slide
