/- Copyright (c) 2026 Alexander Stephen Donahue and contributors.
SPDX-License-Identifier: Apache-2.0 -/
import PairUpper
import FaceTransfer
import PairMarks

/-! Different pairs may use different extensions. A four-site window has
perfect matchings of both required lengths. -/
set_option autoImplicit false
namespace EdgeTransfer.Parity
open Finset

theorem exact_triple {n a t : ℕ} :
    (¬ Transfer (Allowed 3 n) (block 3 a) t (t+1)) ↔
      ∀ S : Site, S ⊂ block 3 a → S.card = 2 →
        ∃ U : Site, Allowed 3 n U ∧ S ⊆ U ∧ t+2 ≤ U.card ∧ ¬ block 3 a ⊆ U :=
  ⟨face_upper (card_block 3 a) (avoids_block 3 n a),face_lower (card_block 3 a)⟩

/-- A purely combinatorial decision criterion for each level of the actual cutoff. -/
theorem cutoff_iff {n t : ℕ} (hn : 3 ≤ n) :
    t ≤ cutoff 3 n ↔ ∃ a, a+3 ≤ n ∧
      ∀ S : Site, S ⊂ block 3 a → S.card = 2 →
        ∃ U : Site, Allowed 3 n U ∧ S ⊆ U ∧ t+2 ≤ U.card := by
  have h := cutoff_is_max (k := 3) (by decide) hn
  constructor
  · intro ht
    obtain ⟨a,ha,hf⟩ := h.1
    rw [show cutoff 3 n + (3+1)/2 - 1 = cutoff 3 n + 1 by omega] at hf
    refine ⟨a,ha,?_⟩
    intro S hs hc
    obtain ⟨U,hu,sub,bd,_⟩ := exact_triple.mp hf S hs hc
    exact ⟨U,hu,sub,by omega⟩
  · rintro ⟨a,ha,hf⟩
    apply h.2
    refine ⟨a,ha,?_⟩
    rw [show t + (3+1)/2 - 1 = t + 1 by omega]
    apply exact_triple.mpr
    intro S hs hc
    obtain ⟨U,hu,sub,bd⟩ := hf S hs hc
    exact ⟨U,hu,sub,bd,avoids_block 3 n a U hu⟩

def four (n : ℕ) (B : Site) (a : ℕ) := ∑ i ∈ range 4, load n B (a+i)

private theorem cheap (f : ℕ → ℕ) (a d : ℕ) (hd : d = 1 ∨ d = 2) :
    ∃ v, a ≤ v ∧ v+d ≤ a+3 ∧
      2*(f v + f (v+d)) ≤ ∑ i ∈ range 4, f (a+i) := by
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.add_zero]
  rcases hd with rfl|rfl
  · by_cases h : f a + f (a+1) ≤ f (a+2) + f (a+3)
    · exact ⟨a,by omega,by omega,by omega⟩
    · exact ⟨a+2,by omega,by omega,by rw [show a+2+1 = a+3 by omega]; omega⟩
  · by_cases h : f a + f (a+2) ≤ f (a+1) + f (a+3)
    · exact ⟨a,by omega,by omega,by omega⟩
    · exact ⟨a+1,by omega,by omega,by rw [show a+1+2 = a+3 by omega]; omega⟩

theorem local_match {n a : ℕ} {B : Site} (ha : a+4 ≤ n) (hB : Allowed 3 n B) :
    2 * (B.card - cutoff 3 n) ≤ four n B a + 9 := by
  by_contra! bad
  suffices cutoff 3 n + 1 ≤ cutoff 3 n by omega
  apply (cutoff_iff (by omega : 3 ≤ n)).mpr
  refine ⟨a,by omega,?_⟩
  intro S hs hc
  obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp hc
  have hi := mem_block.mp (hs.1 (by simp : i ∈ ({i,j} : Site)))
  have hj := mem_block.mp (hs.1 (by simp : j ∈ ({i,j} : Site)))
  let u := min i j
  let d := max i j - u
  have small : d = 1 ∨ d = 2 := by unfold d u; omega
  obtain ⟨v,hv,hvd,fee⟩ := cheap (load n B) a d small
  change 2 * _ ≤ four n B a at fee
  have pair := insert_pair (a := v) (d := d) (by omega : v+d < n) (by omega) hB
  obtain ⟨U,hU,hu,hu',sz⟩ := slide pair (u := u)
    (by unfold d u; omega) (by unfold u; omega) (by unfold u; omega)
  refine ⟨U,hU,?_,by omega⟩
  rw [insert_subset_iff,singleton_subset_iff]
  unfold d at hu'
  unfold u at hu hu'
  rcases lt_or_gt_of_ne ne with h|h
  · rw [min_eq_left h.le] at hu hu'
    rw [max_eq_right h.le,Nat.add_sub_of_le h.le] at hu'
    exact ⟨hu,hu'⟩
  · rw [min_eq_right h.le] at hu hu'
    rw [max_eq_left h.le,Nat.add_sub_of_le h.le] at hu'
    exact ⟨hu',hu⟩

theorem match_cost {n : ℕ} {B : Site} (hB : Allowed 3 n B) :
    2 * (B.card - cutoff 3 n) * (n-3) ≤ 4 * (marks n B).card + 9 * (n-3) := by
  let C := marks n B
  have per (i : ℕ) : ∑ a ∈ range (n-3), load n B (a+i) ≤ C.card := by
    let R := (range (n-3)).image (fun a => a+i)
    have h := sum_card_fiberwise_eq_card_filter C R Prod.fst
    unfold R at h
    rw [sum_image (by intro x _ y _ hxy; exact Nat.add_right_cancel hxy)] at h
    exact h.le.trans (card_filter_le _ _)
  have le := sum_le_sum (s := range (n-3)) (fun a ha => local_match
    (a := a) (by have := mem_range.mp ha; omega) hB)
  unfold four at le
  rw [sum_add_distrib,sum_const,sum_const,card_range,smul_eq_mul,smul_eq_mul,
    Nat.mul_comm (n-3),Nat.mul_comm (n-3),sum_comm] at le
  have bound := sum_le_sum (s := range 4) (fun i _ => per i)
  rw [sum_const,card_range,smul_eq_mul] at bound
  exact le.trans (Nat.add_le_add_right bound _)

end EdgeTransfer.Parity
#print axioms EdgeTransfer.Parity.exact_triple
#print axioms EdgeTransfer.Parity.cutoff_iff
#print axioms EdgeTransfer.Parity.match_cost
