/- SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
-/
import Lean

set_option autoImplicit false
set_option warningAsError true

namespace TripleCrown

/-- Nonnegative integer transfer operator on a finite enumerated state space.
The list can enumerate parallel edges, or a noduplicated set of states.
Weights are multiplicities, not arbitrary probabilities. -/
def transfer {S : Type} (states : List S) (w : S → S → Nat) (v : S → Nat)
    (s : S) : Nat :=
  (states.map fun t => w s t * v t).sum

theorem transfer_mono {S : Type} (states : List S) (w : S → S → Nat)
    (v u : S → Nat) (h : ∀ t, v t ≤ u t) (s : S) :
    transfer states w v s ≤ transfer states w u s := by
  induction states with
  | nil => simp [transfer]
  | cons t ts ih =>
    simp only [transfer, List.map_cons, List.sum_cons] at *
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (h t)) ih

theorem transfer_scale {S : Type} (states : List S) (w : S → S → Nat)
    (v : S → Nat) (c : Nat) (s : S) :
    transfer states w (fun t => c * v t) s = c * transfer states w v s := by
  induction states with
  | nil => simp [transfer]
  | cons t ts ih =>
    simp only [transfer, List.map_cons, List.sum_cons] at *
    rw [ih, Nat.mul_add]
    congr 1
    ac_rfl

def iterTransfer {S : Type} (states : List S) (w : S → S → Nat)
    (v : S → Nat) : Nat → S → Nat
  | 0 => v
  | n+1 => transfer states w (iterTransfer states w v n)

/-- Rational Collatz–Wielandt-style growth certificate in denominator-free form.
This proves growth of the weighted path count, NOT forbidden-pattern soundness. -/
theorem iterate_lower {S : Type} (states : List S) (w : S → S → Nat)
    (v : S → Nat) (p q : Nat)
    (h : ∀ s, p * v s ≤ q * transfer states w v s) :
    ∀ n s, p^n * v s ≤ q^n * iterTransfer states w v n s := by
  intro n
  induction n with
  | zero => intro s; simp [iterTransfer]
  | succ n ih =>
    intro s
    have hmono := transfer_mono states w (fun t => p^n * v t)
      (fun t => q^n * iterTransfer states w v n t) ih s
    rw [transfer_scale, transfer_scale] at hmono
    have h1 := Nat.mul_le_mul_left (p^n) (h s)
    have h2 := Nat.mul_le_mul_left q hmono
    calc
      p^(n+1) * v s = p^n * (p * v s) := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ p^n * (q * transfer states w v s) := h1
      _ = q * (p^n * transfer states w v s) := by ac_rfl
      _ ≤ q * (q^n * transfer states w (iterTransfer states w v n) s) := h2
      _ = q^(n+1) * iterTransfer states w v (n+1) s := by
        simp only [Nat.pow_succ, iterTransfer]; ac_rfl

/-- Example: transition rows [1,2] and [3,0], certificate vector [1,1]. -/
def exampleW (s t : Bool) : Nat := match s,t with
  | false,false => 1
  | false,true => 2
  | true,false => 3
  | true,true => 0

theorem example_certificate : ∀ s : Bool,
    3 * (1 : Nat) ≤ transfer [false,true] exampleW (fun _ => 1) s := by decide

theorem example_bad_rate : ¬ (∀ s : Bool,
    4 * (1 : Nat) ≤ transfer [false,true] exampleW (fun _ => 1) s) := by decide

theorem example_all_depths (n : Nat) (s : Bool) :
    3^n ≤ iterTransfer [false,true] exampleW (fun _ => 1) n s := by
  have h := iterate_lower [false,true] exampleW (fun _ => 1) 3 1
    (by intro t; simpa using example_certificate t) n s
  simpa using h

#print axioms transfer_mono
#print axioms transfer_scale
#print axioms iterate_lower
#print axioms example_certificate
#print axioms example_bad_rate
#print axioms example_all_depths
end TripleCrown
