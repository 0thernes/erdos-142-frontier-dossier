import Blocks
/- Sufficient lifting test and its finite contrapositive with a deletion budget. -/
set_option autoImplicit false
namespace Insertion
open Triangle

def remainder (n b : Nat) := min (n%b) (b-n%b)

theorem budget {k b n loss : Nat} {A : Seq} (hk : 3 ≤ k) (hb : 0 < b)
    (h : clean k b A) (hsize : rank k n ≤ count A n + loss) :
    2*rank k n ≤ rank k (2*n) + (2*loss + rank k (remainder n b)) := by
  have le := repeat_bound hk hb h n
  unfold remainder
  omega

theorem forced {k b n loss : Nat} {A : Seq} (hk : 3 ≤ k) (hb : 0 < b)
    (hsize : rank k n ≤ count A n + loss)
    (bad : rank k (2*n) + (2*loss + rank k (remainder n b)) < 2*rank k n) :
    ∃ v, pattern k b v ∧ ∀ i, i < k → A (v i) = true := by
  apply Classical.byContradiction
  intro h
  have hc : clean k b A := by
    intro v hv hall
    exact h ⟨v,hv,hall⟩
  exact Nat.not_lt_of_ge (budget hk hb hc hsize) bad

def candidates (k : Nat) : Prop :=
  ∀ p : Nat, ∃ B : Nat, ∀ n, B ≤ n →
    ∃ b loss : Nat, ∃ A : Seq, 0 < b ∧ clean k b A ∧
      rank k n ≤ count A n + loss ∧
      p * (2*loss + rank k (remainder n b)) ≤ rank k n

theorem sufficient {k : Nat} (hk : 3 ≤ k) (h : candidates k) : Double k := by
  intro p
  obtain ⟨B,all⟩ := h p
  refine ⟨B,?_⟩
  intro n hn
  obtain ⟨b,loss,A,hb,hc,hs,err⟩ := all n hn
  have est := Nat.mul_le_mul_left p (budget hk hb hc hs)
  have le : rank k n ≤ rank k (2*n) := rankMono hk (by omega)
  rw [Nat.mul_add] at est
  rw [Nat.succ_mul p (rank k (2*n))]
  omega

end Insertion
#print axioms Insertion.budget
#print axioms Insertion.forced
#print axioms Insertion.sufficient
