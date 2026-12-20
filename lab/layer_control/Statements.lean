import Control

/- Explicit incidence counts, a two-sided error budget and the diagonal
   and off-diagonal hypotheses of the finite second moment argument. -/
set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section
namespace LayerStatement

def incidenceCount (F : Finset (Finset ℕ)) (y : ℕ) : ℝ :=
  ∑ e ∈ F, if y ∈ e then (1 : ℝ) else 0

example (F : Finset (Finset ℕ)) (V X U : Finset ℕ) (L T : ℝ) (err : ℕ → ℝ)
    (exactlyOne : ∀ e ∈ F, (X ∩ e).card = 1)
    (atLeastOne : ∀ e ∈ F, 1 ≤ (U ∩ e).card)
    (sx : X ⊆ V) (su : U ⊆ V) (pos : ∀ y ∈ V, 0 ≤ err y)
    (lower : ∀ y ∈ X, L ≤ incidenceCount F y + err y)
    (upper : ∀ y ∈ U, incidenceCount F y ≤ T + err y) :
    X.card * L ≤ U.card * T + 2 * (∑ y ∈ V, err y) :=
  LayerControl.packing F V X U L T err exactlyOne atLeastOne sx su pos lower upper

example {I W : Type} (R : Finset I) (Ω : Finset W) (Z : I → W → ℝ) (q : ℝ)
    (diag : ∀ i ∈ R, (∑ w ∈ Ω, Z i w * Z i w) ≤ q)
    (cross : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → (∑ w ∈ Ω, Z i w * Z j w) ≤ 0) :
    (∑ w ∈ Ω, (∑ i ∈ R, Z i w)^2) ≤ R.card * q :=
  LayerControl.secondMoment R Ω Z q diag cross

end LayerStatement
end
