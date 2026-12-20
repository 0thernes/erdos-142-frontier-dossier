/-!
From Alexander Stephen Donahue's Gemini-assisted module 92.
The Pascal reindexing and finite difference arguments were rebuilt in Lean 4.36.0.
The cyclic checks use the original masks, with the encoding proof repaired.
-/
namespace Erdos142.M03M04HigherKPolyBarrier
/-! Integer finite differences and Pascal summation. -/
def intFinSum (f : Nat → Int) : Nat → Int
  | 0 => 0 | k + 1 => intFinSum f k + f k
theorem intFinSum_congr {f g : Nat → Int} : ∀ k, (∀ i, i < k → f i = g i) → intFinSum f k = intFinSum g k
  | 0, _ => rfl | k + 1, h => by simp only [intFinSum]; rw [intFinSum_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]
theorem intFinSum_zero : ∀ k, intFinSum (fun _ => (0 : Int)) k = 0
  | 0 => rfl | k + 1 => by simp [intFinSum, intFinSum_zero k]
theorem intFinSum_add (f g : Nat → Int) : ∀ k, intFinSum (fun i => f i + g i) k = intFinSum f k + intFinSum g k
  | 0 => by simp [intFinSum] | k + 1 => by simp only [intFinSum]; rw [intFinSum_add f g k]; omega
theorem intFinSum_mul_left (c : Int) (f : Nat → Int) : ∀ k, intFinSum (fun i => c * f i) k = c * intFinSum f k
  | 0 => by simp [intFinSum] | k + 1 => by simp only [intFinSum]; rw [intFinSum_mul_left c f k]; grind
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)
def intPow (x : Int) : Nat → Int
  | 0 => 1 | m + 1 => intPow x m * x
def intFact : Nat → Int
  | 0 => 1 | k + 1 => ((k + 1 : Nat) : Int) * intFact k
def iterDiff : Nat → Int → (Int → Int) → Int → Int
  | 0, _, f, x => f x
  | k + 1, d, f, x => iterDiff k d (fun u => f (u + d) - f u) x
theorem iterDiff_zero_fun (d : Int) : ∀ k x, iterDiff k d (fun _ => (0 : Int)) x = 0
  | 0, _ => rfl
  | k + 1, x => by unfold iterDiff; simp only [Int.sub_self]; exact iterDiff_zero_fun d k x
theorem iterDiff_add (d : Int) : ∀ k (f g : Int → Int) x,
    iterDiff k d (fun u => f u + g u) x = iterDiff k d f x + iterDiff k d g x
  | 0, _, _, _ => rfl
  | k + 1, f, g, x => by
    unfold iterDiff
    have hfun : (fun u => (f (u + d) + g (u + d)) - (f u + g u)) = (fun u => (f (u + d) - f u) + (g (u + d) - g u)) := by funext u; omega
    rw [hfun]; exact iterDiff_add d k _ _ x
theorem iterDiff_sub (d : Int) : ∀ k (f g : Int → Int) x,
    iterDiff k d (fun u => f u - g u) x = iterDiff k d f x - iterDiff k d g x
  | 0, _, _, _ => rfl
  | k + 1, f, g, x => by
    unfold iterDiff
    have hfun : (fun u => (f (u + d) - g (u + d)) - (f u - g u)) = (fun u => (f (u + d) - f u) - (g (u + d) - g u)) := by funext u; omega
    rw [hfun]; exact iterDiff_sub d k _ _ x
theorem iterDiff_const_mul (d c : Int) : ∀ k (f : Int → Int) x,
    iterDiff k d (fun u => c * f u) x = c * iterDiff k d f x
  | 0, _, _ => rfl
  | k + 1, f, x => by
    unfold iterDiff
    have hfun : (fun u => c * f (u + d) - c * f u) = (fun u => c * (f (u + d) - f u)) := by funext u; grind
    rw [hfun]; exact iterDiff_const_mul d c k _ x
theorem iterDiff_finSum (d : Int) (k : Nat) (F : Nat → Int → Int) :
    ∀ n x, iterDiff k d (fun u => intFinSum (fun i => F i u) n) x = intFinSum (fun i => iterDiff k d (F i) x) n
  | 0, x => by simp [intFinSum, iterDiff_zero_fun]
  | n + 1, x => by simp only [intFinSum]; rw [iterDiff_add, iterDiff_finSum d k F n x]

private theorem above (n k : Nat) (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero => cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [binom, ih k (by omega), ih (k+1) (by omega)]

private theorem diagonal (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [binom, ih, above n (n+1) (by omega)]

private theorem nextDiagonal (n : Nat) : binom (n + 1) n = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [binom, ih, diagonal]

private theorem splitFirst (f : Nat → Int) (n : Nat) :
    intFinSum f (n+1) = f 0 + intFinSum (fun j => f (j+1)) n := by
  induction n with
  | zero => simp [intFinSum]
  | succ n ih => rw [intFinSum, ih, intFinSum]; omega

/-- Combine Pascal rows against an arbitrary sequence, including both endpoints. -/
private theorem pascalSum (n : Nat) (f : Nat → Int) :
    intFinSum (fun j => (binom (n+1) j : Int) * f j) (n+2) =
    intFinSum (fun j => (binom n j : Int) * (f j + f (j+1))) (n+1) := by
  have h : intFinSum (fun j => (binom n (j+1) : Int) * f (j+1)) (n+1) =
      intFinSum (fun j => (binom n (j+1) : Int) * f (j+1)) n := by
    rw [intFinSum, above n (n+1) (by omega)]
    simp
  rw [splitFirst _ (n+1)]
  simp only [binom, Int.natCast_add, Int.natCast_one, Int.one_mul, Int.add_mul,
    Int.mul_add, intFinSum_add]
  rw [h, splitFirst (fun j => (binom n j : Int) * f j) n]
  simp only [binom, Int.natCast_one, Int.one_mul]
  omega

theorem binomial_expand_int (x d : Int) :
    ∀ m, intPow (x + d) m = intFinSum (fun j => ((binom m j : Nat) : Int) * intPow d (m - j) * intPow x j) (m + 1)
  | 0 => by simp [intPow, intFinSum, binom]
  | m + 1 => by
    rw [intPow, binomial_expand_int x d m, Int.mul_comm _ (x+d), ← intFinSum_mul_left]
    simp only [Int.mul_assoc]
    rw [pascalSum m (fun j => intPow d (m+1-j) * intPow x j)]
    apply intFinSum_congr
    intro j hj
    rw [show m+1-(j+1) = m-j by omega, show m+1-j = m-j+1 by omega]
    simp only [intPow]
    grind

private theorem differencePower (d : Int) (m : Nat) :
    (fun u => intPow (u + d) m - intPow u m) =
    (fun u => intFinSum (fun j => ((binom m j : Nat) : Int) * intPow d (m - j) * intPow u j) m) := by
  funext u
  rw [binomial_expand_int, intFinSum, Nat.sub_self, diagonal]
  simp [intPow]

private theorem sumZero (f : Nat → Int) (n : Nat) (h : ∀ i, i < n → f i = 0) :
    intFinSum f n = 0 :=
  (intFinSum_congr (g := fun _ => 0) n h).trans (intFinSum_zero n)

theorem universal_iterated_diff_vanishes_on_low_deg (d : Int) :
    ∀ k m x, m < k → iterDiff k d (fun u => intPow u m) x = 0
  | 0, _, _, hm => absurd hm (Nat.not_lt_zero _)
  | k + 1, m, x, hm => by
    rw [iterDiff, differencePower]
    rw [iterDiff_finSum d k (fun j u => (binom m j : Int) * intPow d (m-j) * intPow u j)]
    apply sumZero
    intro j hj
    rw [iterDiff_const_mul d _ k (fun u => intPow u j),
      universal_iterated_diff_vanishes_on_low_deg d k j x (by omega), Int.mul_zero]

theorem iterDiff_monomial_top_degree (d : Int) :
    ∀ k x, iterDiff k d (fun u => intPow u k) x = intFact k * intPow d k
  | 0, _ => by simp [iterDiff, intPow, intFact]
  | k + 1, x => by
    rw [iterDiff, differencePower]
    rw [iterDiff_finSum d k (fun j u => (binom (k+1) j : Int) * intPow d (k+1-j) * intPow u j)]
    rw [intFinSum]
    have h : intFinSum (fun j => iterDiff k d (fun u => (binom (k+1) j : Int) * intPow d (k+1-j) * intPow u j) x) k = 0 := by
      apply sumZero
      intro j hj
      rw [iterDiff_const_mul d _ k (fun u => intPow u j),
        universal_iterated_diff_vanishes_on_low_deg d k j x hj, Int.mul_zero]
    rw [h, Int.zero_add, iterDiff_const_mul d _ k (fun u => intPow u k),
      iterDiff_monomial_top_degree d k x, nextDiagonal, show k+1-k = 1 by omega,
      intFact]
    simp only [intPow]
    grind

def altSign (n : Nat) : Int := if n % 2 = 0 then 1 else -1

private theorem flipSign (n : Nat) : altSign (n+1) = -altSign n := by
  unfold altSign
  split <;> split <;> omega

theorem iterDiff_eq_alternating_binomial_sum (d : Int) :
    ∀ k (f : Int → Int) x,
      iterDiff k d f x = intFinSum (fun j => altSign (k - j) * ((binom k j : Nat) : Int) * f (x + (j : Int) * d)) (k + 1)
  | 0, f, x => by simp [iterDiff, intFinSum, altSign, binom]
  | k + 1, f, x => by
    rw [iterDiff, iterDiff_eq_alternating_binomial_sum d k (fun u => f (u+d) - f u)]
    have comm (a b c : Int) : a*b*c = b*(a*c) := by grind
    conv => rhs; arg 1; ext j; rw [comm]
    rw [pascalSum k (fun j => altSign (k+1-j) * f (x + (j : Int) * d))]
    apply intFinSum_congr
    intro j hj
    rw [show k+1-(j+1) = k-j by omega, show k+1-j = k-j+1 by omega, flipSign]
    rw [show x + ((j+1 : Nat) : Int) * d = x + (j : Int) * d + d by grind]
    grind


/-! Exhaustion for small cyclic groups. -/
def natFinSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0 | k + 1 => natFinSum f k + f k
theorem natFinSum_congr {f g : Nat → Nat} : ∀ k, (∀ i, i < k → f i = g i) → natFinSum f k = natFinSum g k
  | 0, _ => rfl | k + 1, h => by simp only [natFinSum]; rw [natFinSum_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]
def IsCyclicKAPFree (p k : Nat) (A : Nat → Bool) : Prop :=
  ∀ x d, x < p → 0 < d → d < p → (∀ i, i < k → A ((x + i * d) % p) = true) → False
def cardInt (N : Nat) (A : Nat → Bool) : Nat := natFinSum (fun x => if A x then 1 else 0) N
def bitSet (mask x : Nat) : Bool := (mask / 2 ^ x) % 2 == 1
def encMask (N : Nat) (A : Nat → Bool) : Nat := natFinSum (fun x => if A x then 2 ^ x else 0) N
theorem encMask_lt (A : Nat → Bool) : ∀ N, encMask N A < 2 ^ N
  | 0 => by simp [encMask, natFinSum]
  | N + 1 => by unfold encMask; simp only [natFinSum, Nat.pow_succ]; have ih := encMask_lt A N; unfold encMask at ih; cases A N <;> simp <;> omega
theorem bitSet_encMask (A : Nat → Bool) : ∀ N x, x < N → bitSet (encMask N A) x = A x
  | 0, _, hx => absurd hx (Nat.not_lt_zero _)
  | N + 1, x, hx => by
    unfold encMask bitSet; simp only [natFinSum]
    by_cases heq : x = N
    · subst heq; have hlt := encMask_lt A x; unfold encMask at hlt; have hp : 0 < 2 ^ x := Nat.pow_pos (by omega)
      cases hAx : A x
      · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]; rw [Nat.div_eq_of_lt hlt]; simp
      · simp only [ite_true]
        have hd : (natFinSum (fun i => if A i then 2 ^ i else 0) x + 2 ^ x) / 2 ^ x = 1 := by
          have := Nat.add_mul_div_left (natFinSum (fun i => if A i then 2 ^ i else 0) x) 1 hp
          simp only [Nat.mul_one] at this; rw [this, Nat.div_eq_of_lt hlt]
        rw [hd]; simp
    · have hlt_N : x < N := by omega
      have hdiv : 2 ^ N = 2 ^ x * (2 * 2 ^ (N - x - 1)) := by
        have he : N = x + ((N - x - 1) + 1) := by omega
        conv => lhs; rw [he, Nat.pow_add, Nat.pow_succ, Nat.mul_comm (2 ^ (N - x - 1)) 2]
      cases hAN : A N
      · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]; exact bitSet_encMask A N x hlt_N
      · simp only [ite_true]; have hp : 0 < 2 ^ x := Nat.pow_pos (by omega)
        rw [hdiv, Nat.add_mul_div_left _ _ hp, Nat.add_mul_mod_self_left]; exact bitSet_encMask A N x hlt_N
def hasCyclicKAP (p k mask : Nat) : Bool :=
  (List.range p).any (fun x =>
    (List.range (p - 1)).any (fun r =>
      (List.range k).all (fun i => bitSet mask ((x + i * (r + 1)) % p))))
theorem hasCyclicKAP_false_of_free (p k mask : Nat) (hfree : IsCyclicKAPFree p k (bitSet mask)) :
    hasCyclicKAP p k mask = false := by
  cases h : hasCyclicKAP p k mask
  · rfl
  · exfalso; unfold hasCyclicKAP at h; rw [List.any_eq_true] at h
    match h with
    | ⟨x, hx, h2⟩ =>
      rw [List.any_eq_true] at h2
      match h2 with
      | ⟨r, hr, h3⟩ =>
        rw [List.all_eq_true] at h3
        exact hfree x (r + 1) (List.mem_range.mp hx) (by omega) (by have := List.mem_range.mp hr; omega)
          (fun i hi => h3 i (List.mem_range.mpr hi))
theorem cyclic_kap_ub_from_decide (p k R : Nat)
    (hdec : ∀ m : Fin (2 ^ p), hasCyclicKAP p k m.val = false → cardInt p (bitSet m.val) <= R) :
    ∀ A : Nat → Bool, IsCyclicKAPFree p k A → cardInt p A <= R := by
  intro A hA; let m := encMask p A
  have hfm : IsCyclicKAPFree p k (bitSet m) := by
    intro x d hx hd_pos hd_lt hall
    exact hA x d hx hd_pos hd_lt (fun i hi => by rw [← bitSet_encMask A p _ (Nat.mod_lt _ (by omega))]; exact hall i hi)
  have hc : cardInt p A = cardInt p (bitSet m) := natFinSum_congr p (fun x hx => by rw [bitSet_encMask A p x hx])
  rw [hc]; exact hdec ⟨m, encMask_lt A p⟩ (hasCyclicKAP_false_of_free p k m hfm)
/-- Three cyclic extremal cardinalities, including explicit witnesses. -/
theorem m03_m04_exact_cyclic_r4_r5_benchmarks :
    ((IsCyclicKAPFree 5 4 (bitSet 7) ∧ cardInt 5 (bitSet 7) = 3) ∧ (∀ A, IsCyclicKAPFree 5 4 A → cardInt 5 A <= 3)) ∧
    ((IsCyclicKAPFree 7 4 (bitSet 23) ∧ cardInt 7 (bitSet 23) = 4) ∧ (∀ A, IsCyclicKAPFree 7 4 A → cardInt 7 A <= 4)) ∧
    ((IsCyclicKAPFree 7 5 (bitSet 15) ∧ cardInt 7 (bitSet 15) = 4) ∧ (∀ A, IsCyclicKAPFree 7 5 A → cardInt 7 A <= 4)) := by
  have w54 : ∀ x d : Fin 5, 0 < d.val → ¬ (∀ i : Fin 4, bitSet 7 ((x.val + i.val * d.val) % 5) = true) := by decide
  have w74 : ∀ x d : Fin 7, 0 < d.val → ¬ (∀ i : Fin 4, bitSet 23 ((x.val + i.val * d.val) % 7) = true) := by decide
  have w75 : ∀ x d : Fin 7, 0 < d.val → ¬ (∀ i : Fin 5, bitSet 15 ((x.val + i.val * d.val) % 7) = true) := by decide
  have u54 : ∀ m : Fin 32, hasCyclicKAP 5 4 m.val = false → cardInt 5 (bitSet m.val) <= 3 := by decide
  have u74 : ∀ m : Fin 128, hasCyclicKAP 7 4 m.val = false → cardInt 7 (bitSet m.val) <= 4 := by decide
  have u75 : ∀ m : Fin 128, hasCyclicKAP 7 5 m.val = false → cardInt 7 (bitSet m.val) <= 4 := by decide
  refine ⟨⟨⟨fun x d hx hd hlt hall => w54 ⟨x, hx⟩ ⟨d, hlt⟩ hd (fun i => hall i.val i.isLt), by decide⟩, cyclic_kap_ub_from_decide 5 4 3 u54⟩,
          ⟨⟨fun x d hx hd hlt hall => w74 ⟨x, hx⟩ ⟨d, hlt⟩ hd (fun i => hall i.val i.isLt), by decide⟩, cyclic_kap_ub_from_decide 7 4 4 u74⟩,
          ⟨⟨fun x d hx hd hlt hall => w75 ⟨x, hx⟩ ⟨d, hlt⟩ hd (fun i => hall i.val i.isLt), by decide⟩, cyclic_kap_ub_from_decide 7 5 4 u75⟩⟩
end Erdos142.M03M04HigherKPolyBarrier

#print axioms Erdos142.M03M04HigherKPolyBarrier.universal_iterated_diff_vanishes_on_low_deg
#print axioms Erdos142.M03M04HigherKPolyBarrier.iterDiff_monomial_top_degree
#print axioms Erdos142.M03M04HigherKPolyBarrier.iterDiff_eq_alternating_binomial_sum
#print axioms Erdos142.M03M04HigherKPolyBarrier.m03_m04_exact_cyclic_r4_r5_benchmarks
