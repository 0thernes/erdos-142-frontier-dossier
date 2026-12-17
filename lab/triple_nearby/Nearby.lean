/- Copyright (c) 2026 Alexander Stephen Donahue and contributors.
SPDX-License-Identifier: Apache-2.0 -/
import EndFinite

/-! Short gaps in possibly different free sets certify a high cutoff.
The price of translation is the extremal size of the strip lost. -/
set_option autoImplicit false
namespace EdgeTransfer.Parity
open Finset

def Nearby (n t h : ℕ) : Prop :=
  ∃ a u, HasPair n t a 1 ∧ HasPair n t u 2 ∧ a ≤ u+h ∧ u ≤ a+h

variable {t n a d u h : ℕ}

theorem move_pair (w : HasPair n t a d) (hu : u+d < n)
    (lo : a ≤ u+h) (hi : u ≤ a+h) : HasPair n (t-size 3 h) u d := by
  obtain ⟨X,hX,x,y,c⟩ := w
  let L := X.filter (fun i => a ≤ i+u ∧ i+u < n+a)
  let Y := L.image (fun i => i+u-a)
  have mem (i : ℕ) (e : i ∈ Y) : ∃ j ∈ X, i+a = j+u ∧ i < n := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp e
    obtain ⟨b,g⟩ := mem_filter.mp hj
    exact ⟨j,b,by omega,by omega⟩
  have inj : Y.card = L.card := by
    apply card_image_iff.mpr
    intro i r j g eq
    have := (mem_filter.mp r).2
    have := (mem_filter.mp g).2
    dsimp at eq
    omega
  have rem : X.card ≤ L.card + size 3 h := by
    let v := if u ≤ a then 0 else n-h
    have sub : X ⊆ L ∪ X.filter (fun i => v ≤ i ∧ i < v+h) := by
      intro i z
      have := mem_range.mp (hX.1 z)
      by_cases b : a ≤ i+u ∧ i+u < n+a
      · exact mem_union_left _ (mem_filter.mpr ⟨z,b⟩)
      apply mem_union_right
      refine mem_filter.mpr ⟨z,?_⟩
      unfold v
      split <;> omega
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (window_cap hX v h) _))
  refine ⟨Y,⟨?_,?_⟩,?_,?_,by omega⟩
  · intro i r
    obtain ⟨j,_,_,lt⟩ := mem i r
    exact mem_range.mpr lt
  · intro s v hv run
    obtain ⟨i,hi,hi',_⟩ := mem s (by simpa using run 0 (by decide))
    apply hX.2 i v hv
    intro j hj
    obtain ⟨l,hl,e,_⟩ := mem _ (run j hj)
    rwa [show i+j*v = l by omega]
  · exact mem_image.mpr ⟨a,mem_filter.mpr ⟨x,by omega⟩,by omega⟩
  · exact mem_image.mpr ⟨a+d,mem_filter.mpr ⟨y,by omega⟩,by omega⟩

theorem midpoint_bound {g : ℕ} (hg : h/2+1 ≤ g) (w : Nearby n t h) :
    t ≤ cutoff 3 n + 2 + size 3 g := by
  obtain ⟨a,u,p,q,l,r⟩ := w
  have inbounds {x k : ℕ} (hp : HasPair n t x k) : x+k < n := by
    obtain ⟨X,hX,_,hx,_⟩ := hp
    exact mem_range.mp (hX.1 hx)
  have ra := inbounds p
  have ru := inbounds q
  let v := (a+u)/2
  have hv : v+3 ≤ n ∧ u ≤ v+g ∧ v ≤ u+g ∧ a ≤ v+g ∧ v+1 ≤ a+g := by
    unfold v
    omega
  by_contra! small
  suffices cutoff 3 n + 1 ≤ cutoff 3 n by omega
  apply (cutoff_iff (by omega : 3 ≤ n)).mpr
  refine ⟨v,hv.1,?_⟩
  intro S hs hc
  obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp hc
  have hi := mem_block.mp (hs.1 (by simp : i ∈ ({i,j} : Site)))
  have hj := mem_block.mp (hs.1 (by simp : j ∈ ({i,j} : Site)))
  rw [show ({i,j} : Site) = {min i j, max i j} by
    rcases le_total i j with a|a
    · simp [min_eq_left a,max_eq_right a]
    · rw [min_eq_right a,max_eq_left a]
      ext x
      simp only [mem_insert,mem_singleton]
      exact or_comm]
  by_cases long : max i j = min i j + 2
  · obtain ⟨V,hV,z,z',sv⟩ := move_pair (h := g) (u := v) q
      (by omega) hv.2.1 hv.2.2.1
    refine ⟨V,hV,?_,by omega⟩
    rw [show min i j = v by omega,show max i j = v+2 by omega]
    exact insert_subset_iff.mpr ⟨z,singleton_subset_iff.mpr z'⟩
  obtain ⟨U,hu,y,y',su⟩ := move_pair (h := g) (u := min i j) p
    (by omega) (by omega) (by omega)
  refine ⟨U,hu,?_,by omega⟩
  rw [show max i j = min i j+1 by omega]
  exact insert_subset_iff.mpr ⟨y,singleton_subset_iff.mpr y'⟩

theorem nearby_upper (w : Nearby n t h) :
    t ≤ cutoff 3 n + 2 + size 3 (h+1) :=
  midpoint_bound (by omega) w

theorem nearby_attain (hn : 3 ≤ n) : Nearby n (cutoff 3 n + 2) 0 := by
  obtain ⟨a,_,exts⟩ := (cutoff_iff (t := cutoff 3 n) hn).mp le_rfl
  have get (d : ℕ) (hd : d = 1 ∨ d = 2) : HasPair n (cutoff 3 n + 2) a d := by
    let P : Site := {a,a+d}
    have e : P.card = 2 := card_eq_two.mpr ⟨a,a+d,by omega,rfl⟩
    have sub : P ⊆ block 3 a := by
      rw [show P = {a,a+d} by rfl,insert_subset_iff,singleton_subset_iff,mem_block,mem_block]
      omega
    have strict : P ⊂ block 3 a := by
      refine ⟨sub,fun back => ?_⟩
      have := card_le_card back
      rw [card_block,e] at this
      omega
    obtain ⟨U,hu,ps,sz⟩ := exts P strict e
    exact ⟨U,hu,ps (by simp [P]),ps (by simp [P]),sz⟩
  exact ⟨a,a,get 1 (by decide),get 2 (by decide),le_rfl,le_rfl⟩

end EdgeTransfer.Parity
#print axioms EdgeTransfer.Parity.move_pair
#print axioms EdgeTransfer.Parity.midpoint_bound
#print axioms EdgeTransfer.Parity.nearby_upper
#print axioms EdgeTransfer.Parity.nearby_attain
