/- Copyright (c) 2026 Alexander Stephen Donahue and contributors.
SPDX-License-Identifier: Apache-2.0 -/
import Matching
import EdgeTransfer

/-! Average the pair-extension cost only over starts close to the left
endpoint. Valid extrapolations then place their centers in short windows. -/
set_option autoImplicit false
namespace EdgeTransfer.Parity
open Finset

variable {n m : ℕ} {B : Site}

theorem window_cap (hB : Allowed 3 n B) (u m : ℕ) :
    (B.filter (fun x => u ≤ x ∧ x < u+m)).card ≤ size 3 m := by
  let C := (range m).filter (fun i => u+i ∈ B)
  have hc : Allowed 3 m C := by
    refine ⟨filter_subset _ _,?_⟩
    intro a d hd h
    apply hB.2 (u+a) d hd
    intro i hi
    rw [Nat.add_assoc]
    exact (mem_filter.mp (h i hi)).2
  refine Nat.le_trans (card_le_card_of_injOn (fun x => x-u) ?_ ?_) (size_le hc)
  · intro x hx
    obtain ⟨h,hp⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_range.mpr (by change x-u < m; omega), by rwa [Nat.add_sub_of_le hp.1]⟩
  · intro x hx z hz e
    have := (mem_filter.mp hx).2
    have := (mem_filter.mp hz).2
    change x-u = z-u at e
    omega

private theorem initial_cap (hB : Allowed 3 n B) (k m : ℕ) :
    (B.filter (fun x => x < k*m)).card ≤ k*size 3 m := by
  induction k with
  | zero => simp
  | succ k ih =>
    have sub : B.filter (fun x => x < (k+1)*m) ⊆
        B.filter (fun x => x < k*m) ∪ B.filter (fun x => k*m ≤ x ∧ x < k*m+m) := by
      intro x h
      rw [Nat.succ_mul] at h
      obtain ⟨hx,lt⟩ := mem_filter.mp h
      rcases lt_or_ge x (k*m) with a|a
      · exact mem_union_left _ (mem_filter.mpr ⟨hx,a⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hx,a,lt⟩)
    rw [Nat.succ_mul k (size 3 m)]
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add ih (window_cap hB _ _)))

def early (n m : ℕ) (B : Site) :=
  (ends n B).filter fun p => 2*p.1-p.2 < 2*m

theorem early_cap (m : ℕ) (hB : Allowed 3 n B) :
    (early n m B).card ≤ B.card * size 3 m := by
  let D := early n m B
  have per (y : ℕ) : (D.filter (fun p => p.2 = y)).card ≤ size 3 m := by
    apply Nat.le_trans _ (window_cap hB ((y+1)/2) m)
    apply card_le_card_of_injOn Prod.fst
    · rintro ⟨x,z⟩ h
      change (x,z) ∈ D.filter (fun p => p.2 = y) at h
      obtain ⟨q,eq⟩ := mem_filter.mp h
      obtain ⟨p,lt⟩ := mem_filter.mp q
      obtain ⟨v,bound⟩ := mem_filter.mp p
      change z = y at eq
      change 2*x-z < 2*m at lt
      change z ≤ 2*x ∧ 2*x < n+z at bound
      exact mem_filter.mpr ⟨(mem_product.mp v).1,by change (y+1)/2 ≤ x ∧ x < (y+1)/2+m; omega⟩
    · rintro ⟨x,z⟩ h ⟨x',z'⟩ h' e
      exact Prod.ext e ((mem_filter.mp h).2.trans (mem_filter.mp h').2.symm)
  have s := sum_le_sum (s := B) (fun y _ => per y)
  rw [sum_card_fiberwise_eq_card_filter D B Prod.snd,sum_const,smul_eq_mul] at s
  have eq : D.filter (fun p => p.2 ∈ B) = D := by
    apply filter_true_of_mem
    intro p hp
    exact (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
  rw [eq] at s
  exact s

def nearMarks (n m : ℕ) (B : Site) := (marks n B).filter (fun p => p.1 < 2*m)

theorem near_bill (m : ℕ) (hB : Allowed 3 n B) :
    (nearMarks n m B).card ≤ B.card * size 3 m + 16*size 3 m*size 3 m + 5*B.card := by
  let A := B.filter (fun x => x < 4*m)
  have sub : nearMarks n m B ⊆
      ((early n m B).image (fun p => (2*p.1-p.2,p.1)) ∪
        (A ×ˢ A).image (fun p => ((p.1+p.2)/2,p.1))) ∪
        (B ×ˢ range 5).image (fun p => (p.1+2-p.2,p.1)) := by
    intro p hp
    obtain ⟨h,lt⟩ := mem_filter.mp hp
    rcases mem_union.mp h with h|h
    · apply mem_union_left
      rcases mem_union.mp h with h|h
      · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
        exact mem_union_left _ (mem_image.mpr ⟨q,mem_filter.mpr ⟨hq,lt⟩,rfl⟩)
      · obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp h
        obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hxy).1
        change (x+y)/2 < 2*m at lt
        have ha : (x,y) ∈ A ×ˢ A := mem_product.mpr
          ⟨mem_filter.mpr ⟨hx,by omega⟩,mem_filter.mpr ⟨hy,by omega⟩⟩
        exact mem_union_right _ (mem_image.mpr ⟨(x,y),ha,rfl⟩)
    · exact mem_union_right _ h
  have cnt := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add card_image_le
      card_image_le)) card_image_le))
  rw [card_product,card_product,card_range] at cnt
  have hA : A.card ≤ 4*size 3 m := initial_cap hB 4 m
  nlinarith only [cnt,early_cap m hB,Nat.mul_le_mul hA hA]

theorem near_cost (hm : 2*m ≤ n) (hB : Allowed 3 n B) :
    2 * (B.card - cutoff 3 n) * (2*m-3) ≤ 4 * (nearMarks n m B).card + 9 * (2*m-3) := by
  let C := marks n B
  have per (i : ℕ) (hi : i ∈ range 4) :
      ∑ a ∈ range (2*m-3), load n B (a+i) ≤ (nearMarks n m B).card := by
    let R := (range (2*m-3)).image (fun a => a+i)
    have h := sum_card_fiberwise_eq_card_filter C R Prod.fst
    unfold R at h
    rw [sum_image (by intro x _ y _ hxy; exact Nat.add_right_cancel hxy)] at h
    apply h.le.trans
    apply card_le_card
    intro p hp
    obtain ⟨hC,hR⟩ := mem_filter.mp hp
    obtain ⟨a,ha,eq⟩ := mem_image.mp hR
    exact mem_filter.mpr ⟨hC,by have := mem_range.mp ha; have := mem_range.mp hi; omega⟩
  have le := sum_le_sum (s := range (2*m-3)) (fun a ha => local_match
    (a := a) (by have := mem_range.mp ha; omega) hB)
  unfold four at le
  rw [sum_add_distrib,sum_const,sum_const,card_range,smul_eq_mul,smul_eq_mul,
    Nat.mul_comm (2*m-3),Nat.mul_comm (2*m-3),sum_comm] at le
  have bound := sum_le_sum per
  rw [sum_const,card_range,smul_eq_mul] at bound
  exact le.trans (Nat.add_le_add_right bound _)

theorem end_finite (K m : ℕ) (hk : 4 ≤ K) (hm : 2 ≤ m) :
    (size 3 (K*m) - cutoff 3 (K*m)) * m ≤ size 3 (K*m)*size 3 m +
      16*size 3 m*size 3 m + 20*(K*m) := by
  obtain ⟨B,hB,eq⟩ := size_attained 3 (K*m) (by decide)
  have h := Nat.mul_le_mul_right m hk
  have cost := near_cost (by omega : 2*m ≤ K*m) hB
  have bill := near_bill m hB
  have cap := card_le_card hB.1
  rw [card_range] at cap
  rw [← eq]
  let d := B.card - cutoff 3 (K*m)
  have hd : d ≤ K*m := le_trans (Nat.sub_le _ _) cap
  have e : 2*d*(2*m-3) + 2*d*3 = 2*d*(2*m) := by
    rw [← Nat.mul_add,Nat.sub_add_cancel (by omega : 3 ≤ 2*m)]
  change 2*d*(2*m-3) ≤ _ at cost
  change d*m ≤ _
  nlinarith only [cost,bill,cap,e,hd,Nat.sub_le (2*m) 3,h,Nat.zero_le m]

end EdgeTransfer.Parity
#print axioms EdgeTransfer.Parity.early_cap
#print axioms EdgeTransfer.Parity.near_cost
#print axioms EdgeTransfer.Parity.end_finite
