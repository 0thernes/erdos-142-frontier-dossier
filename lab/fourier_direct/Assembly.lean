import Rejection
import MaskComparison

open Finset UnconditionalLasserre
namespace FourierDirect
noncomputable section
open scoped Classical
set_option maxHeartbeats 900000
variable {q n R : ℕ} [Fact q.Prime]

abbrev Point (q n : ℕ) := Fin n → ZMod q

def rejected (a : Finset (Point q n) → ℝ) (i : Point q n) (I : Finset (Point q n)) : ℝ :=
  if has3AP (insert i I) then a I else 0

def coeff (V : Finset (Point q n)) (R : ℕ) (a : Finset (Point q n) → ℝ)
    (f : Point q n → ℝ) (i : Point q n) (H : Finset (Point q n)) : ℝ :=
  ∑ I ∈ (V.powerset.filter (fun I => I.card ≤ R)).filter (fun I => H ⊆ I),
     ((p_rat R : ℝ)^I.card * rejected a i I) * ∏ v ∈ I \ H, f v

def layer (V : Finset (Point q n)) (R s : ℕ) (a : Finset (Point q n) → ℝ)
    (f : Point q n → ℝ) (h : Fin s → V) (i : Point q n) : ℂ :=
  if Function.Injective h then (coeff V R a f i (tupleSet h) : ℂ) else 0

/-- Explicit algebraic representation still supplied by the written proof.
No energy inequality is assumed. Coefficients are fixed before ω is drawn. -/
def HasExpansion (V : Finset (Point q n)) (R : ℕ) (a : Finset (Point q n) → ℝ) : Prop :=
  ∀ s ≤ R, ∀ t : Fin (R+1), ∀ ζ : Fin R → Fin 4, ∃ J : ℕ,
    ∃ b : Fin J → ℂ, ∃ terms : Fin J → Term V R s,
      (∑ j, ‖b j‖ ≤ ((R:ℝ)+1)*U_const R*2^R) ∧
      ∀ ω h i, layer V R s a (fProfile R t ζ ω) h i =
        ∑ j, b j * evaluate a (terms j) ω h i

private lemma order_cost (V : Finset (Point q n)) (R s : ℕ)
    (a : Finset (Point q n) → ℝ) (f : Point q n → ℝ) (i : Point q n) :
    ∑ H ∈ V.powerset.filter (fun H => H.card = s), (coeff V R a f i H)^2 ≤
       ∑ h : Fin s → V, ‖layer V R s a f h i‖^2 := by
  have h := sum_injective_tuples_eq_factorial_mul V s (fun H => (coeff V R a f i H)^2)
  refine le_trans (le_mul_of_one_le_left
    (sum_nonneg fun _ _ => sq_nonneg _) (show (1:ℝ) ≤ s.factorial by
      exact_mod_cast Nat.factorial_pos s)) ?_
  rw [← h]
  apply le_of_eq
  refine sum_congr rfl fun x _ => ?_
  by_cases hi : Function.Injective x <;> simp [layer, hi, Complex.norm_real, Real.norm_eq_abs]

def formAt (V : Finset (Point q n)) (R : ℕ)
    (a : Finset (Point q n) → ℝ) (f : Point q n → ℝ) : ℝ :=
  let idx := V.powerset.filter (fun I => I.card ≤ R)
  ∑ I ∈ idx, ∑ J ∈ idx, a I * a J * ∏ v ∈ I ∪ J, (p_rat R : ℝ) * f v

private lemma prod_bound {α : Type} {S : Finset α} {f g : α → ℝ}
    (hf : ∀ x ∈ S, 0 ≤ f x) (hfg : ∀ x ∈ S, f x ≤ g x) :
    ∏ x ∈ S, f x ≤ ∏ x ∈ S, g x := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [prod_insert hx, prod_insert hx]
    simp only [mem_insert, forall_eq_or_imp] at hf hfg
    exact mul_le_mul hfg.1 (ih hf.2 hfg.2) (prod_nonneg hf.2) (hf.1.trans hfg.1)

private lemma profile_cost (V : Finset (Point q n)) (hr : 1 ≤ R)
    (a : Finset (Point q n) → ℝ) (t : Fin (R+1)) (ζ : Fin R → Fin 4)
    (ω : Fin R → Point q n) (i : Point q n) :
    let f := fProfile R t ζ ω
    formAt V R (rejected a i) f ≤
    ∑ s ∈ range (R+1), ((p_rat R : ℝ)^s)⁻¹ * 2^R *
      (∑ h : Fin s → V, ‖layer V R s a f h i‖^2) := by
  intro f
  have hp : 0 < (p_rat R : ℝ) := by exact_mod_cast p_rat_pos hr
  have hf : ∀ v ∈ V, f v ≠ 0 := fun v _ => by
    unfold f
    linarith [(fProfile_bounds hr t ζ ω v).1]
  unfold formAt
  dsimp only
  rw [gram_overlap_identity V R hp.ne' f hf (rejected a i)]
  let idx := V.powerset.filter (fun I => I.card ≤ R)
  let cost := fun H : Finset (Point q n) =>
    ((p_rat R : ℝ)^H.card)⁻¹ * (∏ v ∈ H, f v * (1 - (p_rat R : ℝ)*f v)) *
      (coeff V R a f i H)^2
  change ∑ H ∈ idx, cost H ≤ _
  have part : idx = (range (R+1)).biUnion (fun s => V.powerset.filter (fun H => H.card = s)) := by
    ext H
    simp only [idx, mem_filter, mem_biUnion, mem_range]
    constructor
    · intro ⟨h1,h2⟩
      exact ⟨H.card, by omega, h1, rfl⟩
    · rintro ⟨s,hs,h1,h2⟩
      exact ⟨h1, by omega⟩
  rw [part, sum_biUnion]
  · refine sum_le_sum fun s hs => ?_
    have hsr := mem_range.mp hs
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (order_cost V R s a f i) (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun H hH => ?_
    have hcard := (mem_filter.mp hH).2
    have weight : (∏ v ∈ H, f v * (1 - (p_rat R : ℝ)*f v)) ≤ (2:ℝ)^R := by
      calc
        _ ≤ ∏ _v ∈ H, (2:ℝ) := by
          apply prod_bound
          · intro v _
            unfold f
            linarith [(fProfile_mul_one_sub_bounds hr t ζ ω v).1]
          · exact fun v _ => (fProfile_mul_one_sub_bounds hr t ζ ω v).2
        _ ≤ _ := by rw [prod_const, hcard]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    unfold cost
    rw [hcard]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left weight (by positivity)) (sq_nonneg _)
  · intro s _ l _ hsl
    exact disjoint_left.mpr fun H hs hl => hsl ((mem_filter.mp hs).2.symm.trans (mem_filter.mp hl).2)

private lemma fixed_profiles (V : Finset (Point q n)) (hr : 1 ≤ R)
    (a : Finset (Point q n) → ℝ) (hex : HasExpansion V R a)
    (hn : 0 ≤ rawForm V R a) (t : Fin (R+1)) (ζ : Fin R → Fin 4) :
    ∑ ω : Fin R → Point q n, (domLaw R (Point q n) ω : ℝ) *
      (∑ i ∈ V, formAt V R (rejected a i) (fProfile R t ζ ω)) ≤
      (U_const R : ℝ) * C_const R * rawForm V R a := by
  have hp : 0 < (p_rat R : ℝ) := by exact_mod_cast p_rat_pos hr
  let W := fun ω : Fin R → Point q n => (domLaw R (Point q n) ω : ℝ)
  let B := fun s : ℕ => ((p_rat R : ℝ)^s)⁻¹ * 2^R
  let G := fun s (ω : Fin R → Point q n) => ∑ h : Fin s → V,
    ∑ i ∈ V, ‖layer V R s a (fProfile R t ζ ω) h i‖^2
  refine le_trans ?_ (sum_levels R (p_rat R : ℝ) (rawForm V R a) hp
    (fun s => B s * ∑ ω, W ω * G s ω) ?_)
  · simp only [mul_sum]
    rw [sum_comm (s := range (R+1)) (t := univ)]
    refine sum_le_sum fun ω _ => ?_
    rw [← mul_sum]
    change W ω * _ ≤ _
    have hw : 0 ≤ W ω := by unfold W; exact_mod_cast domLaw_nonneg R ω
    refine le_trans (mul_le_mul_of_nonneg_left
      (sum_le_sum fun i _ => profile_cost V hr a t ζ ω i) hw) ?_
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun s _ => ?_
    unfold G B
    rw [← mul_sum, sum_comm (s := V), mul_left_comm]
  · intro s hs
    obtain ⟨J,b,terms,hb,he⟩ := hex s (Nat.lt_succ_iff.mp (mem_range.mp hs)) t ζ
    refine mul_le_mul_of_nonneg_left ?_ (show 0 ≤ B s by unfold B; positivity)
    unfold G
    simp_rw [he]
    exact level_bound a hr b terms hb hn

theorem rejection_of_expansion (V : Finset (Point q n)) (hr : 1 ≤ R)
    (hq : q ≠ 2) (a : Finset (Point q n) → ℝ)
    (active : ∀ I, has3AP I → a I = 0) (hex : HasExpansion V R a) :
    ∑ i ∈ V, rawForm V R (rejected a i) ≤ (U_const R : ℝ) * C_const R * rawForm V R a := by
  have hn : 0 ≤ rawForm V R a := by
    have h := masked_error hq V hr a active
    linarith [abs_nonneg (rawForm V R a - maskedForm V R a)]
  let L := (U_const R : ℝ) * C_const R * rawForm V R a
  let fac := ((R+1:ℝ)⁻¹ * (4^R:ℝ)⁻¹)
  change (∑ i ∈ V, fac * ∑ t : Fin (R+1), ∑ ζ : Fin R → Fin 4, ∑ ω : Fin R → Point q n,
    (domLaw R (Point q n) ω : ℝ) * formAt V R (rejected a i) (fProfile R t ζ ω)) ≤ L
  have key : L = fac * (∑ _t : Fin (R+1), ∑ _ζ : Fin R → Fin 4, L) := by
    simp only [fac, sum_const, card_univ, Fintype.card_pi, Fintype.card_fin, prod_const, nsmul_eq_mul]
    push_cast
    field_simp
  rw [key, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold fac; positivity)
  rw [sum_comm]
  refine sum_le_sum fun t _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun ζ _ => ?_
  rw [sum_comm]
  simp_rw [← mul_sum]
  exact fixed_profiles V hr a hex hn t ζ

#print axioms rejection_of_expansion
end
end FourierDirect
