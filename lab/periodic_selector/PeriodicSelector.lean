import FormalConjecturesForMathlib.Analysis.SpecialFunctions.ExpLogExpr
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-!
A companion to the review of formal-conjectures #10614.
All statements are about the exact total evaluator at the reviewed revision,
except the final implication, which is independent of the answer language.
-/
set_option autoImplicit false
open Real Filter Asymptotics

namespace Review142

/-- Total exponentiation at the negative base produces a sine after translation. -/
def wave (q a : ℕ) : ExpLogExpr :=
  .rpow (.rat (-1))
    (.sub (.div (.sub .var (.rat a)) (.rat q)) (.rat (1/2)))

/-- Total division maps zero divided by itself to zero. -/
def selector (q a : ℕ) : ExpLogExpr :=
  .sub (.rat 1) (.div (wave q a) (wave q a))

theorem wave_eval (q a : ℕ) (x : ℝ) :
    (wave q a).eval x = Real.sin ((x - a) / q * π) := by
  simp only [wave, ExpLogExpr.eval, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast,
    Rat.cast_div, Rat.cast_ofNat]
  rw [Real.rpow_def_of_neg (by norm_num : (-1 : ℝ) < 0)]
  simp only [Real.log_neg_eq_log, Real.log_one, zero_mul, Real.exp_zero, one_mul]
  rw [show ((x - a) / q - 1 / 2) * π = (x - a) / q * π - π / 2 by ring,
    Real.cos_sub_pi_div_two]

theorem wave_zero (q a : ℕ) (hq : 0 < q) (x : ℝ) :
    (wave q a).eval x = 0 ↔ ∃ z : ℤ, x - a = q * (z : ℝ) := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [wave_eval, Real.sin_eq_zero_iff]
  apply exists_congr
  intro z
  rw [mul_left_inj' Real.pi_ne_zero, eq_div_iff hq', mul_comm, eq_comm]

theorem wave_nat (q a n : ℕ) (hq : 0 < q) :
    (wave q a).eval n = 0 ↔ a ≡ n [MOD q] := by
  rw [wave_zero _ _ hq, Nat.modEq_iff_dvd]
  unfold Dvd.dvd
  refine ⟨?_, ?_⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, by exact_mod_cast hz⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, by exact_mod_cast hz⟩

theorem selector_if (q a : ℕ) (x : ℝ) :
    (selector q a).eval x = if (wave q a).eval x = 0 then 1 else 0 := by
  by_cases hz : (wave q a).eval x = 0
  · simp [selector, ExpLogExpr.eval, hz]
  · simp [selector, ExpLogExpr.eval, hz]

theorem selector_nat (q a n : ℕ) (hq : 0 < q) :
    (selector q a).eval n = if n % q = a % q then 1 else 0 := by
  rw [selector_if]
  apply if_congr _ rfl rfl
  rw [wave_nat _ _ _ hq, Nat.ModEq]
  exact eq_comm

/-- Assemble terms on distinct residue classes using only the original grammar. -/
def table (q : ℕ) (terms : ℕ → ExpLogExpr) : ℕ → ExpLogExpr
  | 0 => .rat 0
  | k + 1 => .add (table q terms k) (.mul (selector q k) (terms k))

theorem table_partial (q n : ℕ) (hq : 0 < q) (terms : ℕ → ExpLogExpr) (k : ℕ)
    (hk : k ≤ q) : (table q terms k).eval n =
      if n % q < k then (terms (n % q)).eval n else 0 := by
  induction k with
  | zero => simp [table, ExpLogExpr.eval]
  | succ k ih =>
    rw [table, ExpLogExpr.eval, ih (by omega), ExpLogExpr.eval,
      selector_nat _ _ _ hq, Nat.mod_eq_of_lt (show k < q by omega)]
    by_cases h : n % q = k
    · simp [h]
    · rw [ite_eq_right h, zero_mul, add_zero]
      exact if_congr (by omega) rfl rfl

theorem table_eval (q n : ℕ) (hq : 0 < q) (terms : ℕ → ExpLogExpr) :
    (table q terms q).eval n = (terms (n % q)).eval n := by
  rw [table_partial _ _ hq _ _ le_rfl, ite_eq_left (Nat.mod_lt n hq)]

theorem periodic_rat (q : ℕ) (hq : 0 < q) (f : ℕ → ℚ) :
    ∃ t : ExpLogExpr, ∀ n : ℕ, t.eval n = (f (n % q) : ℝ) := by
  refine ⟨table q (fun i => .rat (f i)) q, fun n => ?_⟩
  rw [table_eval q n hq, ExpLogExpr.eval]

theorem idempotent (q a : ℕ) (x : ℝ) :
    (selector q a).eval x * (selector q a).eval x = (selector q a).eval x := by
  rw [selector_if]
  split <;> norm_num

theorem unbounded_witnesses (b : ℝ) :
    (∃ x : ℝ, b ≤ x ∧ (selector 2 0).eval x = 1) ∧
    (∃ x : ℝ, b ≤ x ∧ (selector 2 0).eval x = 0) := by
  obtain ⟨n, hn⟩ := exists_nat_gt b
  constructor
  · refine ⟨((2 * n : ℕ) : ℝ), hn.le.trans ?_, ?_⟩
    · exact_mod_cast (show n ≤ 2 * n by omega)
    rw [selector_nat 2 0 _ (by decide), ite_eq_left (by omega)]
  · refine ⟨((2 * n + 1 : ℕ) : ℝ), hn.le.trans ?_, ?_⟩
    · exact_mod_cast (show n ≤ 2 * n + 1 by omega)
    rw [selector_nat 2 0 _ (by decide), ite_eq_right (by omega)]

/-- A nonzero germ represented by this grammar has no eventual reciprocal,
even if one allows an arbitrary real function for the proposed reciprocal. -/
theorem nonunit :
    (¬ ∀ᶠ x : ℝ in atTop, (selector 2 0).eval x = 0) ∧
    (¬ ∃ g : ℝ → ℝ, ∀ᶠ x : ℝ in atTop, (selector 2 0).eval x * g x = 1) := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := eventually_atTop.1 h
    obtain ⟨x, hx, hv⟩ := (unbounded_witnesses b).1
    exact one_ne_zero (hv.symm.trans (hb x hx))
  · rintro ⟨g, h⟩
    obtain ⟨b, hb⟩ := eventually_atTop.1 h
    obtain ⟨x, hx, hv⟩ := (unbounded_witnesses b).2
    simpa [hv] using hb x hx

/-- The analytic input is a hypothesis. This does not prove the source bound. -/
theorem drop_one_log (A : ℕ) (f : ℕ → ℝ)
    (h : f =O[atTop] fun n : ℕ => (n : ℝ) / Real.log n ^ (A + 1)) :
    f =o[atTop] fun n : ℕ => (n : ℝ) / Real.log n ^ A := by
  apply h.trans_isLittleO
  apply isLittleO_iff.2
  intro c hc
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (1 / c))] with n hn
  have hp : 0 < Real.log n := (one_div_pos.mpr hc).trans_le hn
  have h1 : 1 ≤ c * Real.log n := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).1 hn
  rw [pow_succ, div_mul_eq_div_div, norm_div, Real.norm_of_nonneg hp.le, div_le_iff₀ hp]
  calc
    _ = ‖(n : ℝ) / Real.log n ^ A‖ * 1 := by ring
    _ ≤ ‖(n : ℝ) / Real.log n ^ A‖ * (c * Real.log n) :=
      mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = _ := by ring

#print axioms selector_nat
#print axioms periodic_rat
#print axioms table_eval
#print axioms idempotent
#print axioms nonunit
#print axioms drop_one_log
end Review142
