-- SPDX-License-Identifier: Apache-2.0
-- Prefix extension for the MRST finite checker. Adapted in part from Words11.lean.
import MRST.SmallPrimesCore
namespace MRST.Wide

def canPrepend (p x : Nat) (w : List Nat) : Bool :=
  (List.range w.length).all fun i =>
    let y := w.getD i 0
    decide (y ≤ x) &&
    decide ((x-y) % (i+1) = 0) &&
    (List.range (w.length+2)).all fun d =>
      i+1 >= d || ((i+1)*p + y - x) % d != 0

def extend (p : Nat) (w : List Nat) : List (List Nat) :=
  (((List.range p).filter (fun x => canPrepend p (x+1) w)).map
      (fun x => (x+1)::w)).filter (isLocalValidWord p)

def completeStep (p : Nat) (tab : Nat → List (List Nat)) (k : Nat) : Bool :=
  (tab k).all fun w => (extend p w).all fun t => (tab (k+1)).contains t

private theorem tailStep {p x : Nat} {w : List Nat}
    (hv : isLocalValidWord p (x::w) = true) :
    isLocalValidWord p w = true ∧ canPrepend p x w = true := by
  simp only [isLocalValidWord, List.all_eq_true, List.mem_range,
    List.length_cons] at hv
  constructor
  · simp only [isLocalValidWord, List.all_eq_true, List.mem_range]
    intro j hj i hi
    have h := hv (j+1) (by omega) (i+1) (by omega)
    by_cases hji : j < i
    · simp only [Nat.succ_lt_succ_iff, hji, decide_true, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.succ_sub_succ_eq_sub] at h ⊢
      refine ⟨h.1, ?_⟩
      intro d hd
      by_cases hlt : i-j < d
      · have hh := h.2 d (by omega)
        simp [hlt, show d ≤ w.length by omega, show d ≤ w.length + 1 by omega,
          List.getD] at hh ⊢
        exact hh
      · simp [hlt]
    · simp [hji]
  · simp only [canPrepend, List.all_eq_true, List.mem_range]
    intro i hi
    have h := hv 0 (by omega) (i+1) (by omega)
    simp only [Nat.zero_lt_succ, decide_true, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.sub_zero] at h ⊢
    refine ⟨h.1, ?_⟩
    intro d hd
    by_cases hlt : i+1 < d
    · simpa [hlt, show d ≤ w.length+1 by omega, List.getD, Nat.not_le.mpr hlt] using h.2 d (by omega)
    · simp [Nat.le_of_not_lt hlt]

theorem complete {p : Nat} {tab : Nat → List (List Nat)}
    (base : [] ∈ tab 0)
    (step : ∀ k, k+1 < p → completeStep p tab k = true)
    (u : Nat) (_hl : 1 ≤ u) (hu : u < p) :
    checkSinglesComplete p u (tab u) = true := by
  have cover : ∀ w : List Nat, w.length < p → (∀ x ∈ w, 1 ≤ x ∧ x ≤ p) →
      isLocalValidWord p w = true → w ∈ tab w.length := by
    intro w
    induction w with
    | nil => intros; exact base
    | cons x w ih =>
      intro hlen hb hv
      have h := tailStep hv
      have hx := hb x (List.mem_cons_self ..)
      have hw := ih (by simp at hlen; omega)
        (fun y hy => hb y (List.mem_cons_of_mem _ hy)) h.1
      have hm : x::w ∈ extend p w := by
        refine List.mem_filter.mpr ⟨?_, hv⟩
        apply List.mem_map.mpr
        refine ⟨x-1, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),?_⟩,?_⟩
        · simpa [Nat.sub_add_cancel hx.1] using h.2
        · simp [Nat.sub_add_cancel hx.1]
      exact List.contains_iff_mem.mp (List.all_eq_true.mp
        (List.all_eq_true.mp (step w.length hlen) w hw) _ hm)
  unfold checkSinglesComplete
  suffices aux : ∀ m n (acc : List Nat), m ≤ p → acc.length+n=u →
      (∀ x ∈ acc, 1 ≤ x ∧ x ≤ p) →
      allNoninc m n acc (fun w => !isLocalValidWord p w || (tab u).contains w) = true by
    exact aux p u [] (by omega) (by simp) (by simp)
  intro m n
  induction n generalizing m with
  | zero =>
    intro acc _ ha hb
    simp only [allNoninc]
    cases hv : isLocalValidWord p acc.reverse
    · simp
    have le : acc.reverse.length = u := by simp; omega
    have hc := cover _ (by rw [le]; exact hu) (by simpa using hb) hv
    rw [le] at hc
    simp [hc]
  | succ n ih =>
    intro acc hm ha hb
    rw [allNoninc, List.all_eq_true]
    intro i hi
    have hi' := List.mem_range.mp hi
    apply ih (i+1) ((i+1) :: acc) (by omega) (by simp; omega)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · omega
    · exact hb x hx'

#print axioms complete
end MRST.Wide
