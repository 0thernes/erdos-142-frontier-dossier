/- Copyright (c) 2026 Alexander Stephen Donahue and contributors.
SPDX-License-Identifier: Apache-2.0 -/
import EndFinite

/-! A single two-step density comparison controls every intermediate length. -/
set_option autoImplicit false
namespace EdgeTransfer.Parity
open Finset

theorem band_end (n m : ℕ) (h : 4*m ≤ n) (hm : 2 ≤ m) :
    (size 3 n - cutoff 3 n) * m ≤ size 3 n*size 3 m +
      16*size 3 m*size 3 m + 20*n := by
  obtain ⟨B,hB,eq⟩ := size_attained 3 n (by decide)
  have cost := near_cost (by omega : 2*m ≤ n) hB
  have bill := near_bill m hB
  have cap := card_le_card hB.1
  rw [card_range] at cap
  rw [← eq]
  let d := B.card - cutoff 3 n
  have hd : d ≤ n := le_trans (Nat.sub_le _ _) cap
  have e : 2*d*(2*m-3) + 2*d*3 = 2*d*(2*m) := by
    rw [← Nat.mul_add,Nat.sub_add_cancel (by omega : 3 ≤ 2*m)]
  change 2*d*(2*m-3) ≤ _ at cost
  change d*m ≤ _
  nlinarith only [cost,bill,cap,e,hd,Nat.sub_le (2*m) 3,h,Nat.zero_le m]

theorem cover_tail (N n m k : ℕ) (h : N ≤ n+k*m) :
    size 3 N ≤ size 3 n + k*size 3 m := by
  obtain ⟨B,hB,eq⟩ := size_attained 3 N (by decide)
  have aux (r : ℕ) :
      (B.filter (fun x => x < n+r*m)).card ≤ size 3 n + r*size 3 m := by
    induction r with
    | zero => simpa using window_cap hB 0 n
    | succ r ih =>
      rw [Nat.succ_mul,Nat.succ_mul,← Nat.add_assoc,← Nat.add_assoc]
      refine le_trans ?_ (Nat.add_le_add ih (window_cap hB (n+r*m) m))
      refine le_trans (card_le_card ?_) (card_union_le _ _)
      intro i hi
      obtain ⟨hi,lt⟩ := mem_filter.mp hi
      by_cases b : i < n+r*m
      · exact mem_union_left _ (mem_filter.mpr ⟨hi,b⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hi,by omega⟩)
  rw [← eq]
  apply le_trans _ (aux k)
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨hi,(mem_range.mp (hB.1 hi)).trans_le h⟩

theorem band_flat {K n m : ℕ} (hm : 0 < m) (hi : n ≤ K^2*m)
    (flat : (K^2-1)*size 3 m ≤ size 3 (K^2*m)) :
    n*size 3 m ≤ m*size 3 n + 2*m*size 3 m := by
  let q := n/m
  have hq : q ≤ K^2 := le_of_mul_le_mul_right ((Nat.div_mul_le_self n m).trans hi) hm
  have cut : K^2*m ≤ n+(K^2-q)*m := by
    rw [Nat.sub_mul]
    have := Nat.div_mul_le_self n m
    unfold q
    omega
  have t := flat.trans (cover_tail _ _ _ _ cut)
  rw [Nat.sub_mul,Nat.sub_mul] at t
  have qle := Nat.mul_le_mul_right (size 3 m) hq
  have v : q*size 3 m ≤ size 3 n + size 3 m := by omega
  have u : n ≤ (q+1)*m := by
    have e := Nat.div_add_mod n m
    have := Nat.mod_lt n hm
    rw [Nat.add_mul,one_mul, Nat.mul_comm q m]
    unfold q
    omega
  nlinarith only [Nat.mul_le_mul_right (size 3 m) u,Nat.mul_le_mul_left m v]

end EdgeTransfer.Parity
#print axioms EdgeTransfer.Parity.band_end
#print axioms EdgeTransfer.Parity.cover_tail
#print axioms EdgeTransfer.Parity.band_flat
