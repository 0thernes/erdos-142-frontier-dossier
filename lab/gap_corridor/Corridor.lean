import Window

/-!
Uniform bounds on the lower envelope of the 3-to-4 additive gap.
The two external imports are the pinned Adjacent.Gap and Adjacent.Window
studies of 17 December. No analytic estimate is used in this module.
-/
set_option autoImplicit false
noncomputable section
namespace Adjacent.Corridor
open Adjacent.Window

def gap (n : Nat) : Nat := r 4 n - r 3 n

/-- Minimum on the *closed* interval [n,n+s]. -/
def trough (n : Nat) : Nat → Nat
  | 0 => gap n
  | s+1 => min (trough n s) (gap (n+s+1))

theorem trough_le (n s j : Nat) (hj : j ≤ s) :
    trough n s ≤ gap (n+j) := by
  induction s with
  | zero => simp [trough, show j=0 by omega]
  | succ s ih =>
    rw [trough]
    by_cases h : j ≤ s
    · exact Nat.le_trans (Nat.min_le_left _ _) (ih h)
    · rw [show j=s+1 by omega, ← Nat.add_assoc]
      exact Nat.min_le_right _ _

theorem trough_attained (n s : Nat) :
    ∃ j ≤ s, trough n s = gap (n+j) := by
  induction s with
  | zero => exact ⟨0,by omega, rfl⟩
  | succ s ih =>
    obtain ⟨j,hj,he⟩ := ih
    rw [trough]
    by_cases h : trough n s ≤ gap (n+s+1)
    · exact ⟨j,by omega, (Nat.min_eq_left h).trans he⟩
    · exact ⟨s+1,Nat.le_refl _,by rw [Nat.min_eq_right (by omega),Nat.add_assoc]⟩

def debt (m s n : Nat) := r 4 m - trough n s

def total (m s n : Nat) : Nat → Nat
  | 0 => 0
  | h+1 => total m s n h + debt m s (n+h)

def count (b s n : Nat) : Nat → Nat
  | 0 => 0
  | h+1 => count b s n h + if trough (n+h) s ≤ b then 1 else 0

/-- Cover all small-gap witnesses in the corridor by a single increment. -/
theorem debit (x m s : Nat) :
    debt m s (x+(2*m-1)) ≤ r 3 (x+(2*m-1)+s) - r 3 x := by
  obtain ⟨j,hj,he⟩ := trough_attained (x+(2*m-1)) s
  have h := buffered 3 x m (by decide)
  rw [show x+(m-1)+m = x+(2*m-1) by omega] at h
  have h₁ := mono 4 (show x+(2*m-1) ≤ x+(2*m-1)+j by omega)
  have h₂ := mono 3 (show x+(2*m-1)+j ≤ x+(2*m-1)+s by omega)
  change r 3 x + r 4 m ≤ r 4 (x+(2*m-1)) at h
  unfold debt
  rw [he]
  unfold gap
  omega

/-- Dual increment extending to the right of the moving minimum. -/
theorem credit (x m s : Nat) :
    debt m s x ≤ r 4 (x+s+(2*m-1)) - r 4 x := by
  obtain ⟨j,hj,he⟩ := trough_attained x s
  have h := buffered 3 (x+j) m (by decide)
  rw [show x+j+(m-1)+m = x+j+(2*m-1) by omega] at h
  change r 3 (x+j) + r 4 m ≤ r 4 (x+j+(2*m-1)) at h
  have h₁ := mono 4 (show x+j+(2*m-1) ≤ x+s+(2*m-1) by omega)
  have h₂ := mono 4 (show x ≤ x+j by omega)
  unfold debt
  rw [he]
  unfold gap
  omega

theorem sum_debit (x m s h : Nat) :
    total m s (x+(2*m-1)) h ≤ (2*m-1+s)*r 3 h := by
  apply Nat.le_trans _ (bound_cost 3 x (2*m-1+s) h)
  induction h with
  | zero => exact Nat.le_refl _
  | succ h ih =>
    rw [total, cost]
    apply Nat.add_le_add ih
    rw [show x+(2*m-1)+h = (x+h)+(2*m-1) by omega,
        show x+(2*m-1+s)+h = x+h+(2*m-1)+s by omega]
    exact debit (x+h) m s

theorem sum_credit (x m s h : Nat) :
    total m s x h ≤ (2*m-1+s)*r 4 h := by
  apply Nat.le_trans _ (bound_cost 4 x (2*m-1+s) h)
  induction h with
  | zero => exact Nat.le_refl _
  | succ h ih =>
    rw [total, cost]
    apply Nat.add_le_add ih
    rw [show x+(2*m-1+s)+h = x+h+s+(2*m-1) by omega]
    exact credit (x+h) m s

theorem small (b m s n h : Nat) :
    count b s n h * (r 4 m - b) ≤ total m s n h := by
  induction h with
  | zero => simp [count,total]
  | succ h ih =>
    rw [count,Nat.add_mul,total]
    apply Nat.add_le_add ih
    unfold debt
    split
    · rw [Nat.one_mul]; omega
    · rw [Nat.zero_mul]; exact Nat.zero_le _

theorem corridor (x b m s h : Nat) :
    count b s (x+(2*m-1)) h * (r 4 m - b) ≤ (2*m-1+s)*r 3 h :=
  Nat.le_trans (small _ _ _ _ _) (sum_debit _ _ _ _)

theorem exists_corridor (x b m s h : Nat)
    (hgap : (2*m-1+s)*r 3 h < h * (r 4 m - b)) :
    ∃ i < h, ∀ j ≤ s, b < gap (x+(2*m-1)+i+j) := by
  by_cases hex : ∃ i < h, b < trough (x+(2*m-1)+i) s
  · obtain ⟨i,hi,ht⟩ := hex
    exact ⟨i,hi,fun j hj => Nat.lt_of_lt_of_le ht (trough_le _ _ _ hj)⟩
  have all : ∀ i < h, trough (x+(2*m-1)+i) s ≤ b :=
    fun i hi => Nat.le_of_not_lt (fun p => hex ⟨i,hi,p⟩)
  have eq : ∀ u ≤ h, count b s (x+(2*m-1)) u = u := by
    intro u
    induction u with
    | zero => intro _; rfl
    | succ u ih =>
      intro hu
      rw [count,ih (by omega),ite_eq_left (all u (by omega))]
  have c := corridor x b m s h
  rw [eq h (Nat.le_refl _)] at c
  exact False.elim ((Nat.not_le_of_lt hgap) c)

#print axioms trough_le
#print axioms trough_attained
#print axioms debit
#print axioms credit
#print axioms sum_debit
#print axioms sum_credit
#print axioms small
#print axioms corridor
#print axioms exists_corridor
end Adjacent.Corridor
