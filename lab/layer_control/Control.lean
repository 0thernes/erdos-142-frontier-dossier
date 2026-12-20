import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Deterministic incidence and second moment estimates for the layered construction. -/
set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section
namespace LayerControl

abbrev Edge := Finset ℕ
abbrev Graph := Finset Edge

def hit (y : ℕ) (e : Edge) : ℝ := if y ∈ e then 1 else 0
def degree (F : Graph) (y : ℕ) : ℝ := ∑ e ∈ F, hit y e

theorem incidence (F : Graph) (S : Edge) :
    (∑ y ∈ S, degree F y) = ∑ e ∈ F, ((S ∩ e).card : ℝ) := by
  unfold degree
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  unfold hit
  rw [← sum_filter]
  have eq : S.filter (fun y => y ∈ e) = S ∩ e := by ext; simp
  rw [eq]
  simp

theorem compare (F : Graph) (X U : Edge)
    (hx : ∀ e ∈ F, (X ∩ e).card = 1)
    (hu : ∀ e ∈ F, 1 ≤ (U ∩ e).card) :
    (∑ y ∈ X, degree F y) ≤ ∑ y ∈ U, degree F y := by
  rw [incidence, incidence]
  apply sum_le_sum
  intro e he
  rw [hx e he]
  exact Nat.cast_le.mpr (hu e he)

theorem packing (F : Graph) (V X U : Edge) (L T : ℝ) (err : ℕ → ℝ)
    (hx : ∀ e ∈ F, (X ∩ e).card = 1)
    (hu : ∀ e ∈ F, 1 ≤ (U ∩ e).card)
    (sx : X ⊆ V) (su : U ⊆ V)
    (pos : ∀ y ∈ V, 0 ≤ err y)
    (lower : ∀ y ∈ X, L ≤ degree F y + err y)
    (upper : ∀ y ∈ U, degree F y ≤ T + err y) :
    X.card * L ≤ U.card * T + 2 * (∑ y ∈ V, err y) := by
  have a := sum_le_sum lower
  have b := sum_le_sum upper
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at a b
  have c := compare F X U hx hu
  have d : (∑ y ∈ X, err y) ≤ ∑ y ∈ V, err y :=
    sum_le_sum_of_subset_of_nonneg sx (fun y hy _ => pos y hy)
  have e : (∑ y ∈ U, err y) ≤ ∑ y ∈ V, err y :=
    sum_le_sum_of_subset_of_nonneg su (fun y hy _ => pos y hy)
  linarith

theorem secondMoment {I W : Type} (R : Finset I) (Ω : Finset W)
    (Z : I → W → ℝ) (q : ℝ)
    (diag : ∀ i ∈ R, (∑ w ∈ Ω, Z i w * Z i w) ≤ q)
    (cross : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → (∑ w ∈ Ω, Z i w * Z j w) ≤ 0) :
    (∑ w ∈ Ω, (∑ i ∈ R, Z i w)^2) ≤ R.card * q := by
  calc
    _ = ∑ i ∈ R, ∑ j ∈ R, ∑ w ∈ Ω, Z i w * Z j w := by
      simp_rw [pow_two, sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl (fun i _ => sum_comm)
    _ ≤ ∑ _i ∈ R, q := by
      apply sum_le_sum
      intro i hi
      calc
        _ ≤ ∑ j ∈ R, if i = j then q else 0 := by
          apply sum_le_sum
          intro j hj
          split
          · subst j; exact diag i hi
          · exact cross i hi j hj (by assumption)
        _ = q := by simp [hi]
    _ = _ := by rw [sum_const, nsmul_eq_mul]

def fold (b z : ℕ) := z - b*((z+b)/(2*b))

theorem foldAt (b z t r : ℕ) (hb : 0 < b) (hr : r < 2*b)
    (hz : z+b = r + 2*b*t) : fold b z = z - b*t := by
  unfold fold
  rw [hz, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add]

theorem oddBlock (b u r : ℕ) (hr : r < b) :
    fold b ((2*u+1)*b+r) = u*b+r := by
  rw [foldAt b _ (u+1) r (by omega) (by omega) (by ring)]
  have eq : (2*u+1)*b+r = u*b+r + b*(u+1) := by ring
  rw [eq, Nat.add_sub_cancel]

theorem evenBlock (b u r : ℕ) (hr : r < b) :
    fold b (2*u*b+r) = u*b+r := by
  rw [foldAt b _ u (r+b) (by omega) (by omega) (by ring)]
  have eq : 2*u*b+r = u*b+r + b*u := by ring
  rw [eq, Nat.add_sub_cancel]

end LayerControl
#print axioms LayerControl.oddBlock
#print axioms LayerControl.evenBlock
#print axioms LayerControl.incidence
#print axioms LayerControl.compare
#print axioms LayerControl.packing
#print axioms LayerControl.secondMoment
