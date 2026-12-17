import Forward
import Converse

set_option autoImplicit false
namespace Interior
open Triangle

/-- Natural-number reciprocal tolerances for the scaled moment. The
    upper bound holds at all feasible cardinalities including full rank. -/
def Saturates (k : Nat) (h : Nat → Nat) : Prop :=
  ∀ p : Nat, ∃ B : Nat, ∀ n, B ≤ n →
    p*(n*h n*h n) ≤ (p+1)*(rank k n * moment k n (h n)) ∧
    rank k n * moment k n (h n) ≤ n*h n*h n

/-- No convergence hypothesis on the cardinality fraction is required. -/
theorem criterion {k C : Nat} (hk : 3 ≤ k) (hc : 0 < C) (h : Nat → Nat)
    (active : ∃ B, ∀ n, B ≤ n → Fits k C n (h n)) :
    Double k ↔ Saturates k h := by
  constructor
  · intro hd p
    obtain ⟨b,hb⟩ := active
    obtain ⟨a,ha⟩ := uniform hk hd C p
    refine ⟨a+b,?_⟩
    intro n hn
    obtain ⟨pos,feas,lo,_⟩ := hb n (by omega)
    exact ⟨ha n (by omega) _ pos feas lo,upper (q:=0) hk feas⟩
  · intro hs
    apply converse hk hc h active
    intro p
    obtain ⟨b,hb⟩ := hs p
    exact ⟨b,fun n hn => (hb n hn).1⟩

/-- The odd moment as an explicit sum over selected sites below n. -/
def oddSum (A : Seq) : Nat → Nat
  | 0 => 0
  | n+1 => oddSum A n + (2*n+1)*bit (A n)

theorem pair (A : Seq) (n : Nat) :
    oddSum A n + wt A n = 2*n*count A n := by
  induction n with
  | zero => simp [oddSum,wt]
  | succ n ih => rw [oddSum,wt,count]; grind

/-- Attainment and minimality, including the degenerate cardinality zero. -/
theorem minimum {k n h : Nat} (hk : 3 ≤ k) (hle : h ≤ rank k n) :
    (∃ A, Good k A ∧ count A n = h ∧ oddSum A n = moment k n h) ∧
    (∀ A, Good k A → count A n = h → moment k n h ≤ oddSum A n) := by
  have e := complement k n h
  constructor
  · suffices ∃ A, Good k A ∧ count A n = h ∧ wt A n = score k n h by
      obtain ⟨A,ha,he,hw⟩ := this
      have c := pair A n
      rw [he,hw] at c
      exact ⟨A,ha,he,by omega⟩
    rcases scoreSpec k n h with hz|w
    · obtain ⟨B,hb,he⟩ := (rankSpec hk n).1
      change count B n = rank k n at he
      have cnt := (Half.counts B h n).1
      rw [he,Nat.min_eq_right hle] at cnt
      have sub := Half.frontGood hb h
      have b := cap _ sub cnt
      exact ⟨_,sub,cnt,by omega⟩
    · exact w
  · intro A ha he
    have u := pair A n
    rw [he] at u
    have b := cap _ ha he
    omega

#print axioms minimum
#print axioms complement
#print axioms upper
#print axioms finiteForward
#print axioms uniform
#print axioms densityStep
#print axioms converse
#print axioms criterion
end Interior
