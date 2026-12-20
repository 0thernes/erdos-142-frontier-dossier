import ShiftPair

/- The assumptions below quantify over all occupied triples, including
   repeated entries. The offsets are b and 2b. Rank and count come from
   the shared Triangle module. -/
set_option autoImplicit false
namespace ShiftStatement
open Triangle

def noOffset (d : Nat) (A : Nat → Bool) : Prop :=
  ∀ x y z : Nat, A x = true → A y = true → A z = true →
    x + z ≠ 2*y + d ∧ x + z + d ≠ 2*y

def freeTriple (A : Nat → Bool) : Prop :=
  ∀ x d : Nat, 0 < d → ¬ ∀ j : Nat, j < 3 → A (x + j*d) = true

example (A : Nat → Bool) (b n : Nat) (free : freeTriple A)
    (first : noOffset b A) (second : noOffset (2*b) A) :
    2 * count A n ≤ rank 3 (n+b) :=
  ShiftPair.shortUnion (A := A) (b := b) free first second n

example (A : Nat → Bool) (b n e : Nat) (free : freeTriple A)
    (first : noOffset b A) (second : noOffset (2*b) A)
    (size : rank 3 n ≤ count A n + e) :
    rank 3 n ≤ 2*e + rank 3 b :=
  ShiftPair.deletion (A := A) (b := b) free first second n e size

end ShiftStatement
