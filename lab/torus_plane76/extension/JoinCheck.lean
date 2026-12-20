-- SPDX-License-Identifier: Apache-2.0
import JoinData
namespace TorusReducible.Plane.Join
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

/-- Bit 78*i+j records the ordered pair (i,j). -/
def edge (matrix i j : Nat) : Bool := ((matrix >>> (78*i+j)) &&& 1) == 1

def a0 (r : Nat) := r &&& 127
def a1 (r : Nat) := (r >>> 7) &&& 127
def a3 (r : Nat) := (r >>> 14) &&& 127
def a4 (r : Nat) := (r >>> 21) &&& 127

def allSides (i j k l : Nat) : Bool :=
  edge horizontal i j && edge vertical i k && edge horizontal k l && edge vertical j l

def absent (r : Nat) : Bool := !(allSides (a0 r) (a1 r) (a3 r) (a4 r))

theorem rows_checked : blocks.all (fun b => b.all absent) = true := by decide +kernel

def Row (i j k l : Nat) : Prop :=
  ∃ b ∈ blocks, ∃ r ∈ b, a0 r = i ∧ a1 r = j ∧ a3 r = k ∧ a4 r = l

theorem no_join {i j k l : Nat} (hr : Row i j k l) : allSides i j k l = false := by
  obtain ⟨b,hb,r,hr,rfl,rfl,rfl,rfl⟩ := hr
  have h := List.all_eq_true.mp (List.all_eq_true.mp rows_checked b hb) r hr
  simpa only [absent, Bool.not_eq_true'] using h

#print axioms rows_checked
#print axioms no_join
end TorusReducible.Plane.Join
