-- SPDX-License-Identifier: Apache-2.0
import CopySplit
import CopyPSD
import CopyEnergy
import CopyPush

/-! The product localizing inequality and the exact layer for a disjoint union. -/
noncomputable section
open Finset ExactLayer
set_option autoImplicit false
namespace CopyProduct
variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V]
variable {w : Finset V → ℝ} {D : ℕ} {S T : Finset I}
variable {g h : (I → Finset V) → ℝ}

variable {m r : ℕ} {p : ℝ}

theorem energy_estimate (F : Finset I → (I → Finset V) → ℝ)
    (hF : ∀ S, Part w (2*r-1) S (F S))
    (hs : ∀ S, 2*r-1 < S.card → ∀ x, F S x = 0)
    (hm : ∑ A, w A = 1)
    (pos : ∀ f, Deg (2*r) f → 0 ≤ ∑ A, w A * (f A)^2)
    (mean : (∑ A, w A * (A.card : ℝ)) = p * Fintype.card V)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hn : 1 ≤ Fintype.card V)
    (hr : 1 ≤ r) (budget : 128*(r:ℝ) ≤ 9*(Fintype.card I:ℝ)*p)
    (small : (m:ℝ) ≤ (Fintype.card I:ℝ)*p*Fintype.card V/4) :
    ((m:ℝ)+2*r)*energy w (blockSum F univ) ≤
      ev w (fun x => ((pack x).card : ℝ) * (blockSum F univ x)^2) := by
  let n := (Fintype.card V : ℝ)
  have hn' : 1 ≤ n := by unfold n; exact_mod_cast hn
  have pos' (f) (hf : Deg (2*r-1) f) : 0 ≤ ∑ A, w A * (f A)^2 :=
    pos _ (hf.up (by omega))
  have ps (u : (I → Finset V) → ℝ) (hu : Span (2*r-1+1) u) :
      0 ≤ ev w (fun x => (u x)^2) := by
    rw [show 2*r-1+1 = 2*r by omega] at hu
    exact span_psd pos hu
  have aux (i : I) := make_pair (p := p) (by exact lt_of_lt_of_le zero_lt_one hn') ps i
    (sp_sum F hF (away i)) (sp_sum F hF (near i)) (parts_orth F hF i)
    (parts_mean F hF i hm _ mean)
  choose t c htc using aux
  let a := fun i => energy w (blockSum F (away i))
  let b := fun i => energy w (blockSum F (near i))
  have ha (i : I) (_ : i ∈ univ) : 0 ≤ a i :=
    span_psd pos' (sp_sum F hF (away i))
  have hq : 0 ≤ energy w (blockSum F univ) := span_psd pos' (sp_sum F hF univ)
  have hb : ∑ i, b i ≤ (2*(r:ℝ)-1) * energy w (blockSum F univ) := by
    have ht := centered_bound F hF hs (fun S => span_psd pos' (part_span (hF S)))
    rw [Nat.cast_sub (by omega : 1 ≤ 2*r), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at ht
    exact ht
  refine (SharpCopies.quarter univ p _ r n m hp hp' hq (by exact_mod_cast hr) hn'
    (by simpa using budget) (by simpa [n] using small) a b t c ha
    (fun i _ => pieces_energy F hF i) (fun i _ => (htc i).1) hb).trans (le_of_eq ?_)
  rw [mul_sum]
  calc
    _ = ∑ i : I, ev w (fun x => count i x * (blockSum F univ x)^2) := by
      refine sum_congr rfl fun i _ => ?_
      have e := (htc i).2.symm
      change n * (p * a i + 2*t i + c i) =
        ev w (fun x => count i x * (blockSum F (away i) x + blockSum F (near i) x)^2) at e
      simp_rw [pieces_add] at e
      exact e
    _ = _ := by
      simp only [ev, card_count, sum_mul, mul_sum]
      rw [sum_comm]

theorem product_localized (I : Type) [Fintype I] [DecidableEq I]
    (hm : ∑ A, w A = 1)
    (pos : ∀ f, Deg (2*r) f → 0 ≤ ∑ A, w A * (f A)^2)
    (mean : (∑ A, w A * (A.card : ℝ)) = p * Fintype.card V)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hn : 1 ≤ Fintype.card V)
    (hr : 1 ≤ r) (budget : 128*(r:ℝ) ≤ 9*(Fintype.card I:ℝ)*p)
    (small : (m:ℝ) ≤ (Fintype.card I:ℝ)*p*Fintype.card V/4) :
    Localized (productWeight (I := I) w) m r := by
  refine ⟨unit_mass I hm, ?_, ?_⟩
  · intro f hf
    obtain ⟨F,hF,_,he⟩ := split_deg hm hf
    rw [push (w := w) (fun A => f A ^ 2)]
    simp_rw [he]
    exact span_psd pos (sp_sum F hF univ)
  · intro d f hd hf
    obtain ⟨F,hF,hs,he⟩ := split_deg hm (hf.up (show d ≤ 2*r-1 by omega))
    have e := sub_nonneg.mpr (energy_estimate F hF hs hm pos mean hp hp' hn hr budget small)
    refine e.trans (le_of_eq ?_)
    simp_rw [mul_assoc (productWeight w _)]
    rw [push (w := w) (fun A => ((A.card:ℝ)-m-2*(r:ℝ)) * f A ^ 2)]
    simp only [energy, ev, blockSum, he, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intros
    ring

/-- For any upward-forbidden family killed by the signed law, construct
an exact-size order-r witness on the disjoint union of the copies. -/
theorem product_layer (I : Type) [Fintype I] [DecidableEq I]
    (bad : Finset V → Prop) (hb : ∀ S, bad S → ∀ A, S ⊆ A → w A = 0)
    (hm : ∑ A, w A = 1)
    (pos : ∀ f, Deg (2*r) f → 0 ≤ ∑ A, w A * (f A)^2)
    (mean : (∑ A, w A * (A.card : ℝ)) = p * Fintype.card V)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hn : 1 ≤ Fintype.card V)
    (hr : 1 ≤ r) (budget : 128*(r:ℝ) ≤ 9*(Fintype.card I:ℝ)*p)
    (lower : 2*r ≤ m)
    (small : (m:ℝ) ≤ (Fintype.card I:ℝ)*p*Fintype.card V/4) :
    Layer (normalized (productWeight (I := I) w) m r) m r (unionBad bad) :=
  transfer hr lower (product_localized I hm pos mean hp hp' hn hr budget small) (forbidden hb)

#print axioms energy_estimate
#print axioms product_localized
#print axioms product_layer
end CopyProduct
