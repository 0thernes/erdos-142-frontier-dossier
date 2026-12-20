import Projection
import Rigidity

namespace FirstSmall
open ThreeFibre
variable {H : Type} [Add H] {S : Label → H → Prop} {r : Label → H → Nat}

def Before (S : Label → H → Prop) (r : Label → H → Nat) (t : Nat) (b : H) :=
  S 1 b ∧ r 1 b < t

def After (S : Label → H → Prop) (r : Label → H → Nat) (t : Nat) (b : H) :=
  S 1 b ∧ t ≤ r 1 b

def PrefixPool (C D : H → Prop) (a : H) : Prop :=
  ∀ y z, D y → C z → a + z ≠ y + y

/-- After swapping the two small fibres, x is their first deletion in fibre 0. -/
theorem first (h : Valid S r) {x : H} (hx : S 0 x)
    (ha : ∀ a, S 0 a → r 0 x ≤ r 0 a)
    (hc : ∀ c, S 2 c → r 0 x ≤ r 2 c) :
    (∀ a, S 0 a → PrefixPool (S 2) (Before S r (r 0 x)) a ∧ Initial S a) ∧
    Gap (After S r (r 0 x)) (S 2) x ∧
    (∀ a b, S 0 a → S 0 b → a + b = x + x → a = b) := by
  refine ⟨?_,?_,?_⟩
  · intro a he
    refine ⟨?_, initial_preserves h a he⟩
    intro y z hb hz eq
    have bad := (h 1 0 2 y a z hb.1 he hz (Nat.le_trans hb.2.le (ha a he))
      (Nat.le_trans hb.2.le (hc z hz)) rfl eq).1
    exact (by decide : (0 : Label) ≠ 2) bad
  · intro y z hb hz eq
    exact (by decide : (1 : Label) ≠ 2)
      (h 0 1 2 x y z hx hb.1 hz hb.2 (hc z hz) rfl eq).1
  · intro a b ea eb eq
    exact (h 0 0 0 x a b hx ea eb (ha a ea) (ha b eb) rfl eq).2

/-- The single forbidden pattern suffices, by heredity, also for 19+19+18. -/
theorem bound (n : R7.Label → ℕ) (cap : ∀ i, n i ≤ 19)
    (excluded : ∀ x y z, R7.OnLine x y z → n x = 19 → 18 ≤ n y → 18 ≤ n z → False) :
    (∑ i, n i) ≤ 162 := by
  apply R7.fibre162 n cap
  · intro x y z line hx hy
    by_contra high
    exact excluded _ _ _ line hx (by omega) (by omega)
  · intro x y z line hx hy hz
    exact excluded _ _ _ line hx (by omega) (by omega)

end FirstSmall
#print axioms FirstSmall.first
#print axioms FirstSmall.bound
