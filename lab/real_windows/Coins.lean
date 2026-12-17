import Sharp

/-!
# Normalised reciprocal-prime grids for the actual interval maximum

A prime p buys a coin of size k / p. All coin values and grid distances
are real. All interval lengths and numbers of copies are natural.
-/
open Filter Topology
noncomputable section
namespace ScaleGrowth.Wide
set_option maxHeartbeats 1600000

inductive Coin (k q : ℕ) : ℝ → Prop where
  | zero : Coin k q 0
  | unit {p : ℕ} : IsPrime p → q ≤ p → p ≤ k → Coin k q ((k:ℝ)/p)
  | add {u v : ℝ} : Coin k q u → Coin k q v → Coin k q (u+v)

theorem Coin.copies {k q : ℕ} {a : ℝ} (ha : Coin k q a) (j : ℕ) :
    Coin k q (j*a) := by
  induction j with
  | zero => simpa using (Coin.zero : Coin k q 0)
  | succ j ih => simpa [add_mul] using Coin.add ih ha

/-- The approximation is from below. -/
def Grid (k q : ℕ) (A B : ℝ) : Prop :=
  ∀ T : ℝ, A ≤ T → ∃ L, Coin k q L ∧ L ≤ T ∧ T ≤ L+B

theorem start {k q : ℕ} {a : ℝ} (ha : Coin k q a) (hpos : 0 < a) :
    Grid k q 0 a := by
  intro T ht
  refine ⟨_, ha.copies ⌊T/a⌋₊, ?_, ?_⟩
  · exact (le_div_iff₀ hpos).mp (Nat.floor_le (div_nonneg ht hpos.le))
  · have h := (div_lt_iff₀ hpos).mp (Nat.lt_floor_add_one (T/a))
    linarith

theorem exchange {k q : ℕ} {A B a E : ℝ} {J : ℕ} (g : Grid k q A B)
    (ha : Coin k q a) (hb : Coin k q (a+E)) (he : 0 < E) (budget : B ≤ J*E) :
    Grid k q (A+J*a) E := by
  intro T ht
  obtain ⟨L,hL,lo,hi⟩ := g (T-J*a) (by linarith)
  let R := T-J*a-L
  let j := ⌊R/E⌋₊
  have hR : 0 ≤ R := by dsimp [R]; linarith
  have le : (j:ℝ)*E ≤ R := (le_div_iff₀ he).mp (Nat.floor_le (div_nonneg hR he.le))
  have lt : R < ((j:ℝ)+1)*E := (div_lt_iff₀ he).mp (Nat.lt_floor_add_one _)
  have hj : j ≤ J := by
    have : (j:ℝ) ≤ J := le_of_mul_le_mul_right (le.trans (by dsimp [R]; linarith)) he
    exact_mod_cast this
  refine ⟨_,Coin.add (Coin.add hL (ha.copies (J-j))) (hb.copies j),?_,?_⟩ <;>
    rw [Nat.cast_sub hj] <;> dsimp [R] at le lt <;> linarith

/-- The two charges include the possibility of a truncated final block. -/
theorem coin_budget {k q : ℕ} {L : ℝ} (hk : 0 < k) (hq : 2 ≤ q)
    (c : Coin k q L) (X : ℕ) :
    ∃ a : ℕ, ((q:ℝ)-1)*k*r k a ≤ q*L*r k X ∧
      ((q:ℝ)-1)*(k*r k a + L*X) ≤ q*L*r k X + ((q:ℝ)-1)*k*a := by
  have pos : (0:ℝ) ≤ ((q:ℝ)-1)*k := by
    have : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
    exact mul_nonneg (by linarith) (by positivity)
  induction c with
  | zero =>
    refine ⟨0, ?_⟩
    simp [full hk]
  | @unit p h h₁ h₂ =>
    obtain ⟨a,A,B⟩ := budget h hq h₁ h₂ X
    have hp : (0:ℝ) < p := Nat.cast_pos.mpr (by have := h.1; omega)
    have u : ((q:ℝ)-1)*p*r k a ≤ (q:ℝ)*r k X := by
      rw [← Nat.cast_one (R:=ℝ), ← Nat.cast_sub (show 1 ≤ q by omega)]
      exact_mod_cast A
    have v : ((q:ℝ)-1)*(p*r k a + (X:ℝ)) ≤ (q:ℝ)*r k X+((q:ℝ)-1)*p*a := by
      rw [← Nat.cast_one (R:=ℝ), ← Nat.cast_sub (show 1 ≤ q by omega)]
      exact_mod_cast B
    refine ⟨a, ?_, ?_⟩
    · field_simp
      linarith [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) k)]
    · field_simp
      linarith [mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α:=ℝ) k)]
  | @add x y _ _ hx hy =>
    obtain ⟨a,A,B⟩ := hx
    obtain ⟨b,C,D⟩ := hy
    have h : (r k (a+b):ℝ) ≤ (r k a:ℝ) + (r k b:ℝ) := by exact_mod_cast subadd hk a b
    have u := mul_le_mul_of_nonneg_left h pos
    refine ⟨a+b, ?_, ?_⟩
    · linarith
    · push_cast
      linarith

theorem coin_cost {k q X N : ℕ} {L : ℝ} (hk : 0 < k) (hq : 2 ≤ q)
    (c : Coin k q L) (cover : (k:ℝ)*N ≤ L*X) :
    ((q:ℝ)-1)*k*r k N ≤ q*L*r k X := by
  obtain ⟨a,A,B⟩ := coin_budget hk hq c X
  have hq' : (0:ℝ) ≤ (q:ℝ)-1 := by
    have : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
    linarith
  have pos : (0:ℝ) ≤ ((q:ℝ)-1)*k := mul_nonneg hq' (by positivity)
  by_cases h : N ≤ a
  · have h' : (r k N:ℝ) ≤ r k a := by exact_mod_cast mono hk h
    exact (mul_le_mul_of_nonneg_left h' pos).trans A
  · have h' : (r k N:ℝ)+a ≤ (r k a:ℝ)+N := by
      exact_mod_cast spare hk (show a ≤ N by omega)
    linarith [mul_le_mul_of_nonneg_left h' pos, mul_le_mul_of_nonneg_left cover hq']

#print axioms coin_cost
end ScaleGrowth.Wide
