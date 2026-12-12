import Doubling
import FiveThirds
import IntervalGrowth
import Interval

/-!
# Interval comparison lemmas for the finite-set extremum

The four imported files are unchanged. In the replay directory FiveThirds.lean
is a byte-for-byte copy of five_thirds/Envelope.lean. This leaves the name
Envelope available for the subsequent power-residual theory.
-/

set_option autoImplicit false
namespace IntervalModels

open Defect142
open scoped Classical

/-- A predicate contributes only its support in the prefix. -/
noncomputable def cutSet (P : ℕ → Prop) (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter P

theorem cut_mem {P : ℕ → Prop} {n i : ℕ} :
    i ∈ cutSet P n ↔ i ∈ Finset.range n ∧ P i :=
  Finset.mem_filter

theorem prefix_step (P : ℕ → Prop) (n : ℕ) :
    (cutSet P (n+1)).card = (cutSet P n).card + if P n then 1 else 0 := by
  have hn : n ∉ cutSet P n := by simp [cutSet]
  by_cases hp : P n
  · have e : cutSet P (n+1) = insert n (cutSet P n) := by
      simp [cutSet, Finset.range_add_one, Finset.filter_insert, hp]
    rw [e, Finset.card_insert_of_notMem hn, ite_eq_left hp]
  · have e : cutSet P (n+1) = cutSet P n := by
      simp [cutSet, Finset.range_add_one, Finset.filter_insert, hp]
    rw [e, ite_eq_right hp, Nat.add_zero]

theorem prefix_id {s : Finset ℕ} {n : ℕ} (hs : s ⊆ Finset.range n) :
    cutSet (fun x => x ∈ s) n = s := by
  ext x
  exact ⟨fun h => (cut_mem.mp h).2, fun h => cut_mem.mpr ⟨hs h, h⟩⟩

theorem boolean_card (A : ℕ → Bool) (n : ℕ) :
    UniformDoubling.count A n = (cutSet (fun i => A i = true) n).card := by
  induction n with
  | zero => simp [UniformDoubling.count, cutSet]
  | succ n ih =>
    rw [UniformDoubling.count, ih, prefix_step]
    by_cases h : A n = true
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]

theorem predicate_card (P : ℕ → Prop) (n : ℕ) :
    RationalGrowth.count P n = (cutSet P n).card ∧
    IntervalGrowth.count P n = (cutSet P n).card := by
  induction n with
  | zero => simp [RationalGrowth.count, IntervalGrowth.count, cutSet]
  | succ n ih =>
    rw [RationalGrowth.count, IntervalGrowth.count, ih.1, ih.2, prefix_step]
    exact ⟨rfl, rfl⟩

/-- Boolean membership outside the prefix is irrelevant. -/
theorem boolean_rk {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    UniformDoubling.r k n = rk k n := by
  apply Nat.le_antisymm
  · obtain ⟨A,hf,he⟩ := UniformDoubling.attains k n
    rw [← he, boolean_card]
    apply card_le_rk
    · exact fun _ h => (cut_mem.mp h).1
    intro a d hd ha
    exact hf hk a d hd (fun i hi => by
      obtain ⟨h₁,h₂⟩ := cut_mem.mp (ha i hi)
      exact ⟨Finset.mem_range.mp h₁, h₂⟩)
  · apply Finset.sup_le
    intro s hs
    obtain ⟨sub,hf⟩ := mem_admissible.mp hs
    let A := fun i => decide (i ∈ s)
    have free : UniformDoubling.FreeOn k n A := by
      intro _ a d hd ha
      exact hf a d hd (fun i hi => of_decide_eq_true (ha i hi).2)
    have h := UniformDoubling.upper free
    have e : (fun i => A i = true) = (fun i => i ∈ s) := by
      funext i
      simp [A]
    rw [boolean_card, e, prefix_id sub] at h
    exact h

/-- The support restriction on the predicate lets us remove the prefix filter. -/
theorem predicate_rk {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    RationalGrowth.r k n = rk k n ∧ IntervalGrowth.r k n = rk k n := by
  have upper (P : ℕ → Prop) (inside : RationalGrowth.Inside n P)
      (hf : RationalGrowth.Free k P) : (cutSet P n).card ≤ rk k n := by
    have all : ∀ x, x ∈ cutSet P n ↔ P x := fun x =>
      ⟨fun h => (Finset.mem_filter.mp h).2,
       fun h => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (inside x h), h⟩⟩
    apply card_le_rk
    · exact fun _ h => (Finset.mem_filter.mp h).1
    intro a d hd ha
    exact hf hk a d hd fun i hi => (all _).mp (ha i hi)
  have lower : rk k n ≤ min (RationalGrowth.r k n) (IntervalGrowth.r k n) := by
    apply Finset.sup_le
    intro s hs
    obtain ⟨sub,hf⟩ := mem_admissible.mp hs
    have free : RationalGrowth.Free k (fun x => x ∈ s) := fun _ => hf
    obtain ⟨e₁,e₂⟩ := predicate_card (fun x => x ∈ s) n
    rw [prefix_id sub] at e₁ e₂
    apply le_min
    · rw [← e₁]
      exact RationalGrowth.upper free
    · rw [← e₂]
      exact IntervalGrowth.upper free
  constructor
  · apply Nat.le_antisymm _ (le_trans lower (min_le_left _ _))
    obtain ⟨P,hi,hf,he⟩ := RationalGrowth.maximizer k n
    rw [← he, (predicate_card P n).1]
    exact upper P hi hf
  · apply Nat.le_antisymm _ (le_trans lower (min_le_right _ _))
    obtain ⟨P,hi,hf,he⟩ := IntervalGrowth.maximizer k n
    rw [← he, (predicate_card P n).2]
    exact upper P hi hf

theorem agree {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    UniformDoubling.r k n = rk k n ∧ RationalGrowth.r k n = rk k n ∧
    IntervalGrowth.r k n = rk k n :=
  ⟨boolean_rk (by omega) n, predicate_rk hk n⟩

/-- The four maxima agree precisely on this domain. At lengths zero and
one the predicate models allow all points. The finite-set model has
maximum zero in both cases, including its supremum over an empty family. -/
theorem agreement_iff (k n : ℕ) :
    (UniformDoubling.r k n = rk k n ∧ RationalGrowth.r k n = rk k n ∧
    IntervalGrowth.r k n = rk k n) ↔ n = 0 ∨ 2 ≤ k := by
  constructor
  · intro h
    by_cases hk : 2 ≤ k
    · exact Or.inr hk
    have hempty : rk k n ≤ 0 := by
      apply Finset.sup_le
      intro s hs
      have hf := (mem_admissible.mp hs).2
      have e : s = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro x hx
        apply hf x 1 (by omega)
        intro i hi
        have hi0 : i = 0 := by omega
        simpa [hi0] using hx
      simp [e]
    have full : RationalGrowth.count (fun _ => True) n = n := by
      rw [(predicate_card _ _).1]
      simp [cutSet]
    have hf : RationalGrowth.Free k (fun _ => True) := fun he => (hk he).elim
    have hle := RationalGrowth.upper (n := n) hf
    rw [full, h.2.1] at hle
    exact Or.inl (by omega)
  · rintro (rfl | hk)
    · obtain ⟨A,_,ha⟩ := UniformDoubling.attains k 0
      obtain ⟨P,_,_,hp⟩ := RationalGrowth.maximizer k 0
      obtain ⟨Q,_,_,hq⟩ := IntervalGrowth.maximizer k 0
      have hz : rk k 0 ≤ 0 := by
        apply Finset.sup_le
        intro s hs
        have h := Finset.card_le_card (mem_admissible.mp hs).1
        simpa using h
      rw [← ha, ← hp, ← hq, Nat.eq_zero_of_le_zero hz]
      exact ⟨rfl, rfl, rfl⟩
    · exact agree hk n

/-- All nine interval estimates now concern the exact finite-set supremum
used to define the logarithmic loss in both asymptotic studies. -/
theorem bounds {k : ℕ} (hk : 3 ≤ k) (n x : ℕ) :
    (5*n ≤ 3*x → 133*rk k n ≤ 132*rk k x) ∧
    (525*n ≤ 271*x → 42*rk k n ≤ 41*rk k x) ∧
    (777*n ≤ 391*x → 15*rk k n ≤ 14*rk k x) ∧
    160*rk k n ≤ 137*rk k (2*n) ∧
    (4 ≤ k → 15*n ≤ 8*x → 6*rk k n ≤ 5*rk k x) ∧
    (5 ≤ k → 15*n ≤ 8*x → 4*rk k n ≤ 3*rk k x) ∧
    (5 ≤ k → 45*n ≤ 23*x → 10*rk k n ≤ 7*rk k x) ∧
    (7 ≤ k → 35*n ≤ 19*x → 3*rk k n ≤ 2*rk k x) ∧
    (7 ≤ k → 91*n ≤ 46*x → 18*rk k n ≤ 11*rk k x) := by
  have h : 2 ≤ k := by omega
  have u := boolean_rk (k := k) (by omega)
  have r (j) := (predicate_rk h j).1
  have t (j) := (predicate_rk h j).2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← r n, ← r x]
    exact RationalGrowth.five_thirds hk
  · rw [← u n, ← u x]
    exact UniformDoubling.near hk
  · rw [← u n, ← u x]
    exact UniformDoubling.dilation hk
  · rw [← t n, ← t (2*n)]
    exact IntervalGrowth.doubling hk n
  · rw [← u n, ← u x]
    exact UniformDoubling.dilation4
  · rw [← u n, ← u x]
    exact UniformDoubling.dilation5
  · rw [← u n, ← u x]
    exact UniformDoubling.growth5
  · rw [← u n, ← u x]
    exact UniformDoubling.dilation7
  · rw [← u n, ← u x]
    exact UniformDoubling.growth7

#print axioms boolean_rk
#print axioms predicate_rk
#print axioms agree
#print axioms agreement_iff
#print axioms bounds

end IntervalModels
