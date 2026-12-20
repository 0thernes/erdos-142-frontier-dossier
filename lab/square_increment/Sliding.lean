import Interval

open Defect142 Finset
namespace Sliding142

def hit (A : Finset ℕ) (x : ℕ) := if x ∈ A then 1 else 0

def count (A : Finset ℕ) (x a n : ℕ) :=
  ∑ i ∈ range n, hit A (x + i*a)

/-- Also applies to a progression ending outside the ambient interval. -/
theorem cap {A : Finset ℕ} (hf : APFree 3 A) (x a n : ℕ) (ha : 0 < a) :
    count A x a n ≤ rk 3 n := by
  let t := (range n).filter fun i => x + i*a ∈ A
  have eq : count A x a n = t.card := by
    simp [count, hit, t]
  rw [eq]
  apply card_le_rk (filter_subset _ _)
  intro b d hd h
  apply hf (x+b*a) (d*a) (Nat.mul_pos hd ha)
  intro i hi
  have H := (mem_filter.mp (h i hi)).2
  rw [show x+b*a+i*(d*a) = x+(b+i*d)*a by ring]
  exact H

private theorem split (A : Finset ℕ) (x b c : ℕ) :
    count A x 1 (b+c) = count A x 1 b + count A (x+b) 1 c := by
  simp [count, sum_range_add, add_assoc]

private theorem total {A : Finset ℕ} {N : ℕ} (hs : A ⊆ range N) :
    count A 0 1 N = A.card := by
  simp [count, hit, Finset.inter_eq_right.mpr hs]

private theorem slice {A : Finset ℕ} {N n : ℕ} (hs : A ⊆ range N)
    (hf : APFree 3 A) (hn : 0 < n) (x L : ℕ) (hx : x + L ≤ N) :
    n * A.card + L * rk 3 n ≤ n * count A x 1 L + (N + 2*n) * rk 3 n := by
  let y := N - (x + L)
  have he : x + L + y = N := by unfold y; omega
  have ht := total hs
  rw [← he, split, split] at ht
  simp only [zero_add] at ht
  have h1 := (Nat.mul_le_mul_left n (cap hf 0 1 x (by decide))).trans
    (block_bound 3 n x hn)
  have h2 := (Nat.mul_le_mul_left n (cap hf (x+L) 1 y (by decide))).trans
    (block_bound 3 n y hn)
  rw [← ht, mul_add, mul_add]
  calc
    _ ≤ (x+n) * rk 3 n + n * count A x 1 L + (y+n) * rk 3 n + L * rk 3 n := by omega
    _ = _ := by rw [← he]; ring

/-- The total shortfall on all full starts is small uniformly in the step.
No division and no density hypotheses. -/
theorem sliding_bound {A : Finset ℕ} {N n a L : ℕ} (hs : A ⊆ range N)
    (hf : APFree 3 A) (hn : 0 < n) (ha : 0 < a) (hl : L+(n-1)*a ≤ N) :
    (∑ x ∈ range L, (rk 3 n - count A x a n)) + n * A.card ≤ (N+2*n) * rk 3 n := by
  have h := sum_le_sum (s := range n) (fun i hi =>
    slice hs hf hn (i*a) L (by
      have hb : i ≤ n - 1 := by have := mem_range.mp hi; omega
      have := Nat.mul_le_mul_right a hb
      omega))
  rw [sum_const, card_range, smul_eq_mul, sum_add_distrib, sum_const,
    card_range, smul_eq_mul, ← mul_sum] at h
  have e : (∑ i ∈ range n, count A (i*a) 1 L) = ∑ x ∈ range L, count A x a n := by
    unfold count
    rw [sum_comm]
    simp [add_comm]
  rw [e, ← mul_add] at h
  have h' := Nat.le_of_mul_le_mul_left h hn
  have e' : (∑ x ∈ range L, (rk 3 n - count A x a n)) +
      (∑ x ∈ range L, count A x a n) = L * rk 3 n := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _x ∈ range L, rk 3 n := sum_congr rfl (fun x _ => Nat.sub_add_cancel (cap hf x a n ha))
      _ = _ := by simp
  omega

#print axioms cap
#print axioms sliding_bound
end Sliding142
