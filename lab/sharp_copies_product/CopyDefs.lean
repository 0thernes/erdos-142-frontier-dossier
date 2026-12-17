-- SPDX-License-Identifier: Apache-2.0
import Transfer
import SharpCopies
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section
open Finset ExactLayer
set_option autoImplicit false
namespace CopyProduct
variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V]

def pack (x : I → Finset V) : Finset (I × V) :=
  univ.filter fun t => t.2 ∈ x t.1

omit [DecidableEq I] in
@[simp] theorem mem_pack (x : I → Finset V) (i : I) (v : V) :
    (i,v) ∈ pack x ↔ v ∈ x i := by simp [pack]

def wt (w : Finset V → ℝ) (x : I → Finset V) : ℝ := ∏ i, w (x i)

def tensor (f : I → Finset V → ℝ) (x : I → Finset V) : ℝ := ∏ i, f i (x i)

def ev (w : Finset V → ℝ) (g : (I → Finset V) → ℝ) : ℝ :=
  ∑ x, wt w x * g x

inductive Span (D : ℕ) : ((I → Finset V) → ℝ) → Prop
| pure (f : I → Finset V → ℝ) (h : ∀ i, Deg D (f i)) : Span D (tensor f)
| add {g h} : Span D g → Span D h → Span D (fun x => g x + h x)
| scale {g} (c : ℝ) : Span D g → Span D (fun x => c * g x)

inductive Part (w : Finset V → ℝ) (D : ℕ) (S : Finset I) : ((I → Finset V) → ℝ) → Prop
| zero : Part w D S (fun _ => 0)
| pure (f : I → Finset V → ℝ) (h : ∀ i, Deg D (f i))
    (hc : ∀ i ∈ S, ∑ A, w A * f i A = 0)
    (ho : ∀ i ∉ S, ∀ A, f i A = 1) : Part w D S (tensor f)
| add {g h} : Part w D S g → Part w D S h → Part w D S (fun x => g x + h x)
| scale {g} (c : ℝ) : Part w D S g → Part w D S (fun x => c * g x)

end CopyProduct
