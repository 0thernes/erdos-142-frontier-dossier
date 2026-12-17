-- SPDX-License-Identifier: Apache-2.0
-- Backward extension adapted from Alexander Stephen Donahue's Exact11.lean.
import MRST.MainTheorem
import MRST.SmallPrimes
import Final11

namespace MRST.Wide

def Upper (p : Nat) : Prop :=
  ∀ H, IsAPTransversal p (p*(p-1)+3) H → p+2 ≤ countIcc (p*(p-1)+3) H

def Exact (p : Nat) : Prop :=
  ∀ s, s ≤ 3 →
    (∃ H, IsAPTransversal p (p*(p-1)+s) H ∧ countIcc (p*(p-1)+s) H = p-1+s) ∧
    (∀ H, IsAPTransversal p (p*(p-1)+s) H → p-1+s ≤ countIcc (p*(p-1)+s) H) ∧
    (∃ A, IsAPFree p (p*(p-1)+s) A ∧ countIcc (p*(p-1)+s) A = (p-1)*(p-1)) ∧
    (∀ A, IsAPFree p (p*(p-1)+s) A → countIcc (p*(p-1)+s) A ≤ (p-1)*(p-1))

private theorem backward {p n k : Nat} (hp : 1 ≤ p)
    (h : ∀ H, IsAPTransversal p (n+1) H → k+1 ≤ countIcc (n+1) H) :
    ∀ H, IsAPTransversal p n H → k ≤ countIcc n H := by
  intro H ht
  let F : Nat → Bool := fun x => if x = n+1 then true else H x
  have hf : IsAPTransversal p (n+1) F := by
    intro a d hd ha hend
    by_cases hle : a + (p-1)*d ≤ n
    · obtain ⟨i,hi,hit⟩ := ht a d hd ha hle
      exact ⟨i,hi,by simp [F,hit]⟩
    · have heq : a + (p-1)*d = n+1 := by omega
      exact ⟨p-1,by omega,by simp [F,heq]⟩
  have hc : countIcc (n+1) F = countIcc n H + 1 := by
    unfold countIcc
    rw [listSum_range_succ]
    have hsame : listSum (List.range n) (fun i => if F (i+1) then 1 else 0) =
        listSum (List.range n) (fun i => if H (i+1) then 1 else 0) := by
      apply listSum_congr
      intro i hi
      have hlt := List.mem_range.mp hi
      simp [F, Nat.ne_of_lt hlt]
    simp only [hsame]
    simp [F]
  have := h F hf
  omega

theorem exact_of_upper {p : Nat} (hp : IsPrimeNat p) (h5 : 5 ≤ p)
    (hu : Upper p) : Exact p := by
  intro s hs
  let m := p*(p-1)
  have h3 : ∀ H, IsAPTransversal p (m+3) H → p-1+3 ≤ countIcc (m+3) H := by
    rw [show p-1+3=p+2 by omega]
    exact hu
  have h2 := backward (p:=p) (n:=m+2) (k:=p-1+2) (by omega) h3
  have h1 := backward (p:=p) (n:=m+1) (k:=p-1+1) (by omega) h2
  have h0 := backward (p:=p) (n:=m) (k:=p-1) (by omega) h1
  have hl : ∀ H, IsAPTransversal p (m+s) H → p-1+s ≤ countIcc (m+s) H := by
    rcases (show s=0 ∨ s=1 ∨ s=2 ∨ s=3 by omega) with rfl|rfl|rfl|rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  let H := canonWitness p s
  have htr : IsAPTransversal p (m+s) H :=
    canonWitness_isTransversal (s:=s) hp (by omega)
  have hsize : countIcc (m+s) H = p-1+s :=
    canonWitness_count (p:=p) (s:=s) hp.1 (by omega)
  have hm : m = (p-1)*(p-1)+(p-1) := by
    have h := Nat.succ_mul (p-1) (p-1)
    rw [show (p-1).succ = p by omega] at h
    exact h
  refine ⟨⟨H,htr,hsize⟩,hl,⟨fun x => !H x,?_,?_⟩,?_⟩
  · intro a d hd ha he
    obtain ⟨i,hi,hit⟩ := htr a d hd ha he
    exact ⟨i,hi,by simp [hit]⟩
  · have := countIcc_compl_add (m+s) H
    dsimp [m] at *
    omega
  · intro A hA
    have := hl _ ((isAPFree_iff_compl_transversal p (m+s) A).mp hA)
    have := countIcc_compl_add (m+s) A
    dsimp [m] at *
    omega

theorem prime_cases {p : Nat} (hp : IsPrimeNat p) (h5 : 5 ≤ p) :
    p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 ∨ 29 ≤ p := by
  have h2 : p % 2 ≠ 0 := by
    intro h
    have := hp.2 2 (Nat.dvd_of_mod_eq_zero h)
    omega
  have h3 : p % 3 ≠ 0 := by
    intro h
    have := hp.2 3 (Nat.dvd_of_mod_eq_zero h)
    omega
  have hh : p % 5 = 0 → p = 5 := by
    intro h
    have := hp.2 5 (Nat.dvd_of_mod_eq_zero h)
    omega
  by_cases hh29 : 29 ≤ p
  · omega
  rcases (show p=5 ∨ p=6 ∨ p=7 ∨ p=8 ∨ p=9 ∨ p=10 ∨ p=11 ∨ p=12 ∨ p=13 ∨ p=14 ∨ p=15 ∨ p=16 ∨ p=17 ∨ p=18 ∨ p=19 ∨ p=20 ∨ p=21 ∨ p=22 ∨ p=23 ∨ p=24 ∨ p=25 ∨ p=26 ∨ p=27 ∨ p=28 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem range_reduction (u13 : Upper 13) (u17 : Upper 17) (u19 : Upper 19) (u23 : Upper 23)
    {p : Nat} (hp : IsPrimeNat p) (h5 : 5 ≤ p) : Upper p ∧ Exact p := by
  suffices hu : Upper p from ⟨hu, exact_of_upper hp h5 hu⟩
  rcases prime_cases hp h5 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|h
  · exact mrst_p5_exact.2
  · exact mrst_p7_exact.2
  · exact Eleven.upper
  · exact u13
  · exact u17
  · exact u19
  · exact u23
  · exact (mrst_conjecture_4_2_all_prime_ge_29 hp h).2.1

#print axioms exact_of_upper
#print axioms prime_cases
#print axioms range_reduction
end MRST.Wide
