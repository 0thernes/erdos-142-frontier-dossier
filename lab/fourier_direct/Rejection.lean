import ExternalSlot

open Finset UnconditionalLasserre

namespace FourierDirect

set_option maxHeartbeats 1000000

variable {q n R s l : ℕ} [Fact q.Prime]

/-- An external-slot term of the Fourier expansion of a rejected row. -/
noncomputable def atom {V : Finset (Fin n → ZMod q)}
    (a : Finset (Fin n → ZMod q) → ℝ)
    (hl : l ≤ R) (spec : KernelSpec R) (c : Fin (2 * R) → ZMod q)
    (ψ : (Fin R → Fin n → ZMod q) → (Fin s → V) →
       (Fin (2 * R) → Fin n → ZMod q) → ℂ)
    (ω : Fin R → Fin n → ZMod q) (h : Fin s → V) (i : Fin n → ZMod q) : ℂ :=
  inverseSlot c (fun η => ψ ω h η * Tsum (m := l) a R hl h (evalKernel spec ω η)) i

/-- A single term costs 2 A D p^s Q with counting measure in the external slot.
The phase may depend arbitrarily on the internal data, but not on i. -/
theorem atom_bound {V : Finset (Fin n → ZMod q)}
    (a : Finset (Fin n → ZMod q) → ℝ)
    (hr : 1 ≤ R) (hsl : s + l ≤ R) (spec : KernelSpec R) (c : Fin (2 * R) → ZMod q)
    (e : Fin (2 * R)) (he : c e ≠ 0)
    (ψ : (Fin R → Fin n → ZMod q) → (Fin s → V) →
       (Fin (2 * R) → Fin n → ZMod q) → ℂ)
    (hψ : ∀ ω h η, ‖ψ ω h η‖ = 1) :
    let idx := V.powerset.filter (fun I => I.card ≤ R)
    let Q := expectAll R (fun t ζ ω =>
      ∑ I ∈ idx, ∑ J ∈ idx, a I * a J * ∏ v ∈ I ∪ J, uProfile R t ζ ω v)
    ∑ ω : Fin R → Fin n → ZMod q, (domLaw R (Fin n → ZMod q) ω : ℝ) *
      (∑ h : Fin s → V, ∑ i ∈ V, ‖atom a (l := l) (by omega) spec c ψ ω h i‖ ^ 2) ≤
      2 * (A_const R : ℝ) * (D_const R : ℝ) * (p_rat R : ℝ)^s * Q := by
  intro idx Q
  refine le_trans ?_ (lemma_extract_kernel (V := V) a hr hsl spec)
  refine sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left ?_ ?_)
  · rw [sum_comm (s := univ) (t := univ) (f := fun η h =>
        ‖Tsum (m := l) a R (by omega) h (evalKernel spec ω η)‖ ^ 2), mul_sum]
    refine sum_le_sum (fun h _ => ?_)
    simpa only [atom, norm_mul, hψ, one_mul] using external_bessel c e he V
      (fun η => ψ ω h η * Tsum (m := l) a R (by omega) h (evalKernel spec ω η))
  · exact_mod_cast domLaw_nonneg R ω

theorem mixture_pointwise {ι : Type*} [Fintype ι] (b z : ι → ℂ) :
    ‖∑ j, b j * z j‖ ^ 2 ≤ (∑ j, ‖b j‖) * ∑ j, ‖b j‖ * ‖z j‖ ^ 2 := by
  have ht : ‖∑ j, b j * z j‖ ≤ ∑ j, ‖b j‖ * ‖z j‖ := by
    simpa only [norm_mul] using norm_sum_le univ (fun j => b j * z j)
  have hc := weighted_cauchy_schwarz (fun j => ‖b j‖) (fun j => norm_nonneg _)
    (fun _ => (1:ℂ)) z
  simp only [norm_one, mul_one, one_pow] at hc
  refine (pow_le_pow_left₀ (norm_nonneg _) (ht.trans hc) 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (sum_nonneg fun _ _ => norm_nonneg _),
    Real.sq_sqrt (sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))]

/-- Squaring the total coefficient mass is the sole price of mixing atoms. -/
theorem mixture_bound {ι α : Type*} [Fintype ι] (S : Finset α)
    (w : α → ℝ) (hw : ∀ x ∈ S, 0 ≤ w x) (b : ι → ℂ) (z : ι → α → ℂ)
    {B E : ℝ} (hB : ∑ j, ‖b j‖ ≤ B) (hE : 0 ≤ E)
    (hz : ∀ j, ∑ x ∈ S, w x * ‖z j x‖ ^ 2 ≤ E) :
    ∑ x ∈ S, w x * ‖∑ j, b j * z j x‖ ^ 2 ≤ B ^ 2 * E := by
  let M := ∑ j, ‖b j‖
  have hm : 0 ≤ M := sum_nonneg fun _ _ => norm_nonneg _
  calc
    _ ≤ ∑ x ∈ S, w x * (M * ∑ j, ‖b j‖ * ‖z j x‖ ^ 2) :=
      sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
        (mixture_pointwise b (fun j => z j x)) (hw x hx)
    _ = M * ∑ j, ‖b j‖ * ∑ x ∈ S, w x * ‖z j x‖ ^ 2 := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun x _ => by ring
    _ ≤ M * ∑ j, ‖b j‖ * E := mul_le_mul_of_nonneg_left
      (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hz j) (norm_nonneg _)) hm
    _ = M ^ 2 * E := by rw [← sum_mul, ← mul_assoc, sq]
    _ ≤ B ^ 2 * E := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm hB 2) hE

#print axioms atom_bound
#print axioms mixture_bound

/-- Data of a Fourier term. Different terms may have different tuple lengths. -/
structure Term (V : Finset (Fin n → ZMod q)) (R s : ℕ) where
  len : ℕ
  size : s + len ≤ R
  spec : KernelSpec R
  c : Fin (2*R) → ZMod q
  e : Fin (2*R)
  he : c e ≠ 0
  phase : (Fin R → Fin n → ZMod q) → (Fin s → V) →
       (Fin (2*R) → Fin n → ZMod q) → ℂ
  unit : ∀ ω h η, ‖phase ω h η‖ = 1

noncomputable def evaluate {V : Finset (Fin n → ZMod q)}
    (a : Finset (Fin n → ZMod q) → ℝ) (t : Term V R s) :=
  atom a (l := t.len) (by have := t.size; omega) t.spec t.c t.phase

/-- Every expansion in legal terms with the indicated mass obeys the
rejection estimate for one overlap level. The bound on each term
is proved from the concrete Fourier extraction theorem. -/
theorem level_bound {V : Finset (Fin n → ZMod q)} {ι : Type} [Fintype ι]
    (a : Finset (Fin n → ZMod q) → ℝ) (hr : 1 ≤ R)
    (b : ι → ℂ) (t : ι → Term V R s)
    (hB : ∑ j, ‖b j‖ ≤ ((R:ℝ)+1)*U_const R*2^R) :
    let idx := V.powerset.filter (fun I => I.card ≤ R)
    let Q := expectAll R (fun g ζ ω =>
      ∑ I ∈ idx, ∑ J ∈ idx, a I * a J * ∏ v ∈ I ∪ J, uProfile R g ζ ω v)
    0 ≤ Q →
    ∑ ω : Fin R → Fin n → ZMod q, (domLaw R (Fin n → ZMod q) ω : ℝ) *
      (∑ h : Fin s → V, ∑ i ∈ V, ‖∑ j, b j * evaluate a (t j) ω h i‖ ^ 2) ≤
      (((R:ℝ)+1)*U_const R*2^R)^2 *
        (2 * (A_const R : ℝ) * (D_const R : ℝ) * (p_rat R : ℝ)^s * Q) := by
  intro idx Q hQ
  let S := (univ : Finset (Fin R → Fin n → ZMod q)) ×ˢ
    ((univ : Finset (Fin s → V)) ×ˢ V)
  have hp : 0 < (p_rat R : ℝ) := by exact_mod_cast p_rat_pos hr
  have hb := mixture_bound S (fun x => (domLaw R (Fin n → ZMod q) x.1 : ℝ))
    (fun x _ => by exact_mod_cast domLaw_nonneg R x.1) b
    (fun j x => evaluate a (t j) x.1 x.2.1 x.2.2) hB
    (show 0 ≤ 2 * (A_const R : ℝ) * (D_const R : ℝ) * (p_rat R : ℝ)^s * Q by positivity)
    (fun j => by
      simp only [S, sum_product, ← mul_sum]
      exact atom_bound a hr (t j).size (t j).spec (t j).c (t j).e (t j).he (t j).phase (t j).unit)
  simpa only [S, sum_product, ← mul_sum] using hb

/-- Sum the bounds for centered overlap levels, paying at most 2^R for
the product of conditional variances after removing p^s. -/
theorem sum_levels (R : ℕ) (p Q : ℝ) (hp : 0 < p)
    (cost : ℕ → ℝ)
    (bound : ∀ k ∈ range (R+1), cost k ≤
      (p^k)⁻¹ * (2:ℝ)^R * ((((R:ℝ)+1)*U_const R*2^R)^2 *
        (2 * (A_const R : ℝ) * (D_const R : ℝ) * p^k * Q))) :
    ∑ k ∈ range (R+1), cost k ≤ (U_const R : ℝ) * C_const R * Q := by
  let M := (2:ℝ)^R * ((((R:ℝ)+1)*U_const R*2^R)^2 *
        (2 * (A_const R : ℝ) * (D_const R : ℝ) * Q))
  have hm : ∀ k ∈ range (R+1), cost k ≤ M := by
    intro k hk
    refine (bound k hk).trans_eq ?_
    unfold M
    field_simp
  refine (sum_le_sum hm).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  unfold M C_const
  push_cast
  rw [mul_comm 3 R, pow_mul]
  ring
#print axioms level_bound
#print axioms sum_levels
end FourierDirect
