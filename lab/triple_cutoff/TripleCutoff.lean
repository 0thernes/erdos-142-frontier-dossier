/- Copyright (c) 2026 Alexander Stephen Donahue and contributors.
SPDX-License-Identifier: Apache-2.0 -/
import Bill
import Matching
import MatchLimit

/-! An unconditional reciprocal-density bound for the actual triple cutoff. -/
set_option autoImplicit false
namespace EdgeTransfer.Parity
open Filter Topology

theorem finite (n : ℕ) (hn : 12 ≤ n) :
    8*(size 3 n - cutoff 3 n)*n ≤ 17*size 3 n*size 3 n+176*n := by
  obtain ⟨B,hB,eq⟩ := size_attained 3 n (by decide)
  have cost := bill hn hB eq
  have loss := match_cost hB
  have cap := Finset.card_le_card hB.1
  rw [Finset.card_range] at cap
  rw [← eq]
  set d := B.card - cutoff 3 n
  have de : d ≤ n := le_trans (Nat.sub_le _ _) cap
  have idem : d*n = d*(n-3)+3*d := by
    rw [Nat.mul_comm 3 d,← Nat.mul_add,Nat.sub_add_cancel (by omega : 3 ≤ n)]
  nlinarith only [cap,cost,loss,idem,de,Nat.sub_le n 3,Nat.zero_le n]

theorem triple_limsup :
    limsup (fun n : ℕ => (n : ℝ) / cutoff 3 n - (n : ℝ) / size 3 n) atTop ≤ 17/8 :=
  from_cost finite

theorem requested_bound :
    limsup (fun n : ℕ => (n : ℝ) / cutoff 3 n - (n : ℝ) / size 3 n) atTop ≤ 341/100 :=
  triple_limsup.trans (by norm_num)

end EdgeTransfer.Parity
#print axioms EdgeTransfer.Parity.finite
#print axioms EdgeTransfer.Parity.triple_limsup
#print axioms EdgeTransfer.Parity.requested_bound
