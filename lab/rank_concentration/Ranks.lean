import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite comparison for the largest atoms of a lattice law.
Use log weights on a finite subset of the integers. Ties are allowed.
Positions in a ray are numbered 0 (outside), 1 (base), 2, ..., k+1.
-/
namespace RankConcentration
open Finset

def Rank (U : Finset ℤ) (F : ℤ → ℝ) (k : ℕ) (b : ℝ) : Prop :=
  (∃ S ⊆ U, S.card = k ∧ ∀ x ∈ S, b ≤ F x) ∧
  ∀ S ⊆ U, S.card = k → ∃ x ∈ S, F x ≤ b

def Curve (f : ℕ → ℝ) (k : ℕ) (C : ℝ) : Prop :=
  ∀ i < k, 2 * f (i+1) ≤ f i + f (i+2) + C

lemma slope (f : ℕ → ℝ) {k : ℕ} {C : ℝ} (h : Curve f k C) (i : ℕ)
    (hi : i ≤ k) : f 1 - f 0 - i * C ≤ f (i+1) - f i := by
  induction i with
  | zero => simp
  | succ i ih =>
    push_cast
    linarith [ih (by omega), h i hi]

lemma growth (f : ℕ → ℝ) {k : ℕ} {C : ℝ} (h : Curve f k C) (d : ℕ)
    (hd : d ≤ k) :
    (d : ℝ) * (f 1 - f 0) - C * d * (d + 1 : ℝ) / 2 ≤ f (d+1) - f 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hs := slope f h (d+1) hd
    push_cast at hs ⊢
    linarith [ih (by omega)]

def ray (x s : ℤ) (i : ℕ) := x + s * ((i : ℤ) - 1)

def Interior (U : Finset ℤ) (F : ℤ → ℝ) (k : ℕ) (b C : ℝ) : Prop :=
  ∀ x ∈ U, b ≤ F x → ∀ s : ℤ, (s = 1 ∨ s = -1) →
    (∀ i ≤ k+1, ray x s i ∈ U) ∧ Curve (fun i => F (ray x s i)) k C

lemma neighbor {U : Finset ℤ} {F : ℤ → ℝ} {k : ℕ} {b C : ℝ}
    (hr : Rank U F k b) (h : Interior U F k b C) (hc : 0 ≤ C)
    {x : ℤ} (hx : x ∈ U) (hb : b ≤ F x) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    x - s ∈ U ∧ b - C * (k + 1 : ℝ) / 2 ≤ F (x-s) := by
  obtain ⟨mem, cur⟩ := h x hx hb s hs
  have r0 : ray x s 0 = x - s := by simp [ray, sub_eq_add_neg]
  have r1 : ray x s 1 = x := by simp [ray]
  refine ⟨r0 ▸ mem 0 (by omega), ?_⟩
  let g := fun i : ℕ => ray x s (i+2)
  have inj : Function.Injective g := by
    intro i j he
    rcases hs with rfl | rfl <;> simp [g, ray] at he <;> omega
  have sub : (range k).image g ⊆ U := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    exact mem (i+2) (by have := mem_range.mp hi; omega)
  obtain ⟨y, hy, le⟩ := hr.2 _ sub (by rw [card_image_of_injective _ inj, card_range])
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
  have hi' := mem_range.mp hi
  have gr := growth _ cur (i+1) hi'
  change F (ray x s (i+2)) ≤ b at le
  simp only [r0, r1, Nat.cast_add, Nat.cast_one] at gr
  have pos : 0 < (i : ℝ) + 1 := by exact_mod_cast Nat.succ_pos i
  have dk : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi'
  by_contra! bad
  have hp := mul_lt_mul_of_pos_left bad pos
  have hn := mul_nonneg (mul_nonneg hc pos.le) (sub_nonneg.mpr dk)
  have hxb := mul_le_mul_of_nonneg_left hb pos.le
  change ((i : ℝ) + 1) * (F x - F (x - s)) - C * (i + 1 : ℝ) *
    ((i : ℝ) + 1 + 1) / 2 ≤ F (ray x s (i+2)) - F x at gr
  linarith only [le, hb, hp, hn, hxb, gr]

theorem jump {U : Finset ℤ} {F : ℤ → ℝ} {k : ℕ} {b d C : ℝ}
    (hk : 0 < k) (hc : 0 ≤ C) (hr : Rank U F k b)
    (hd : Rank U F (k+2) d) (h : Interior U F k b C) :
    b - C * (k + 1 : ℝ) / 2 ≤ d := by
  obtain ⟨S, su, sc, sb⟩ := hr.1
  have ne : S.Nonempty := card_pos.mp (by omega)
  let l := S.min' ne
  let r := S.max' ne
  have hl : l ∈ S := min'_mem S ne
  have ht : r ∈ S := max'_mem S ne
  have lr : l ≤ r := min'_le S r ht
  obtain ⟨lm, lb⟩ := neighbor hr h hc (su hl) (sb l hl) (Or.inl rfl)
  obtain ⟨rm, rb⟩ := neighbor hr h hc (su ht) (sb r ht) (Or.inr rfl)
  have nl : l - 1 ∉ S := by
    intro he
    have : l ≤ l - 1 := min'_le S _ he
    omega
  have nr : r - (-1) ∉ insert (l - 1) S := by
    intro he
    rcases mem_insert.mp he with he | he
    · omega
    · have : r - (-1) ≤ r := le_max' S _ he
      omega
  obtain ⟨x, hx, hxd⟩ := hd.2 _ (insert_subset rm (insert_subset lm su))
    (by rw [card_insert_of_notMem nr, card_insert_of_notMem nl, sc])
  rcases mem_insert.mp hx with rfl | hx
  · exact rb.trans hxd
  rcases mem_insert.mp hx with rfl | hx
  · exact lb.trans hxd
  have kn : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  linarith [sb x hx, mul_nonneg hc kn]

#print axioms jump

noncomputable def mass (f : ℕ → ℝ) (j : ℕ) :=
  Real.exp (f (2*j+1)) + Real.exp (f (2*j+2))

noncomputable def gaussian (C : ℝ) (j : ℕ) := Real.exp (-C * (j + 1 : ℝ)^2 / 2)

lemma gaussian_pos (C : ℝ) (j : ℕ) : 0 < gaussian C j := Real.exp_pos _

lemma next_pair {f : ℕ → ℝ} {C : ℝ} (hc : 0 ≤ C) (j : ℕ)
    (odd : f (2*j+1) - C * (↑(2*j+1 : ℕ) + 1 : ℝ) / 2 ≤ f (2*j+1+2))
    (even : f (2*j+2) - C * (↑(2*j+2 : ℕ) + 1 : ℝ) / 2 ≤ f (2*j+2+2)) :
    mass f j * gaussian C (j+1) ≤ mass f (j+1) * gaussian C j := by
  unfold mass gaussian
  rw [add_mul, add_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  rw [show 2*(j+1)+1 = 2*j+1+2 by omega, show 2*(j+1)+2 = 2*j+2+2 by omega]
  push_cast at odd even ⊢
  apply add_le_add
  · apply Real.exp_le_exp.mpr
    linarith only [odd, hc]
  · apply Real.exp_le_exp.mpr
    linarith only [even]

lemma compare {w g : ℕ → ℝ} {N : ℕ} (pos : ∀ i, 0 < g i)
    (step : ∀ i, i+1 < N → w i * g (i+1) ≤ w (i+1) * g i)
    (i j : ℕ) (hij : i ≤ j) (hj : j < N) : w i * g j ≤ w j * g i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    apply le_of_mul_le_mul_right _ (pos j)
    have a := mul_le_mul_of_nonneg_right (ih (by omega)) (pos (j+1)).le
    have b := mul_le_mul_of_nonneg_right (step j hj) (pos i).le
    linarith only [a,b]

lemma prefix_aux {w g : ℕ → ℝ} {N : ℕ} (pos : ∀ i, 0 < g i)
    (step : ∀ i, i+1 < N → w i * g (i+1) ≤ w (i+1) * g i)
    (m n : ℕ) (hm : m ≤ n) (hn : n ≤ N) :
    (∑ i ∈ range m, w i) * (∑ i ∈ range n, g i) ≤
      (∑ i ∈ range n, w i) * (∑ i ∈ range m, g i) := by
  induction n, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    rw [sum_range_succ, sum_range_succ, mul_add, add_mul]
    apply add_le_add (ih (by omega))
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi =>
      compare pos step i j (by have := mem_range.mp hi; omega) hn

/-- Any even prefix of the decreasing weights versus a longer even prefix.
The function f gives the one-based order statistics of the logarithms.
Both sums use zero-based pair indices. -/
theorem prefixBound {U : Finset ℤ} {F : ℤ → ℝ} {f : ℕ → ℝ} {C : ℝ} {M : ℕ}
    (hc : 0 ≤ C)
    (ranks : ∀ k, 1 ≤ k → k ≤ 2*M → Rank U F k (f k))
    (localC : ∀ k, 1 ≤ k → k+2 ≤ 2*M → Interior U F k (f k) C)
    (m : ℕ) (hm : m ≤ M) :
    (∑ i ∈ range m, mass f i) * (∑ i ∈ range M, gaussian C i) ≤
      (∑ i ∈ range M, mass f i) * (∑ i ∈ range m, gaussian C i) := by
  refine prefix_aux (N := M) (gaussian_pos C) ?_ m M hm le_rfl
  intro i hi
  apply next_pair hc
  · exact jump (by omega) hc (ranks _ (by omega) (by omega))
      (ranks _ (by omega) (by omega)) (localC _ (by omega) (by omega))
  · exact jump (by omega) hc (ranks _ (by omega) (by omega))
      (ranks _ (by omega) (by omega)) (localC _ (by omega) (by omega))

#print axioms prefixBound
end RankConcentration
