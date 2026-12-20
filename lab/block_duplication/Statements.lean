import Transfer

/- Check the arithmetic of the block condition without using Insertion.clean,
   pattern, near, remainder or candidates in the expected statements. The
   sequence count and extremal rank have the shared Triangle definitions. -/
set_option autoImplicit false
namespace BlockStatement
open Triangle

def admissible (k b : Nat) (A : Nat → Bool) : Prop :=
  ∀ v : Nat → Nat,
    ((v 0 ≠ v 1 ∨ v 1 ≠ v 2) ∧
      ∀ i j u w, i < k → j < k → u < k → w < k → i+j = u+w →
        (v i + v j = v u + v w ∨ v i + v j + b = v u + v w ∨
          v u + v w + b = v i + v j)) →
    ¬ ∀ i, i < k → A (v i) = true

example (k b n : Nat) (A : Nat → Bool) (hk : 3 ≤ k) (hb : 0 < b)
    (free : admissible k b A) :
    2 * count A n ≤ rank k (2*n) + rank k (min (n%b) (b - n%b)) :=
  Insertion.repeat_bound (A := A) (b := b) hk hb free n

-- The existence of a candidate for every sufficiently large n is a premise.
example (k : Nat) (hk : 3 ≤ k)
    (existsClean : ∀ p : Nat, ∃ B : Nat, ∀ n, B ≤ n →
      ∃ b e : Nat, ∃ A : Nat → Bool, 0 < b ∧ admissible k b A ∧
        rank k n ≤ count A n + e ∧
        p * (2*e + rank k (min (n%b) (b - n%b))) ≤ rank k n) :
    ∀ p : Nat, ∃ B : Nat, ∀ n, B ≤ n →
      p * (2 * rank k n) ≤ (p+1) * rank k (2*n) :=
  Insertion.sufficient hk existsClean

end BlockStatement
