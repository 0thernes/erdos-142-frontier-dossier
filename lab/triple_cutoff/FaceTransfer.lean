/- Copyright (c) 2026 Alexander Stephen Donahue and contributors.
SPDX-License-Identifier: Apache-2.0 -/
import Frontier

/-!
# Transfer obstruction from separate face extensions

A single degree-t test can detect all the faces, even when their outside
extensions are different. In each extension, complement the outside bits
and apply the degree reduction lemma. The resulting local polynomials agree
with one interpolant on the punctured edge cube.
-/

set_option autoImplicit false
namespace EdgeTransfer
noncomputable section
open Finset

/-- Keep the bits of A, complement those of Y and set all other bits to zero. -/
private theorem face_substitution {A Y : Site} {r : ℕ} {q : Fn} (h : Deg r q)
    (dis : Disjoint A Y) :
    Deg r (fun X => q ((X ∩ A) ∪ (Y \ X))) := by
  induction h with
  | const => exact .const _ _
  | add _ _ ih jh => exact ih.add jh
  | @coord r f i _ ih =>
    by_cases hi : i ∈ A
    · have miss := disjoint_left.mp dis hi
      simpa only [bit, mem_union, mem_inter, mem_sdiff, hi, miss, and_true,
        false_and, or_false] using ih.coord i
    by_cases hy : i ∈ Y
    · have eq (X : Site) : bit i ((X ∩ A) ∪ (Y \ X)) = 1 - bit i X := by
        by_cases hx : i ∈ X <;> simp [bit, hi, hy, hx]
      simp_rw [eq, sub_mul, one_mul]
      exact (ih.mono (Nat.le_succ r)).sub (ih.coord i)
    · simp only [bit, mem_union, mem_inter, mem_sdiff, hi, hy, and_false,
        false_and, or_false, ite_false, zero_mul]
      exact .const _ _

/-- A polynomial is determined on a cube by its values up to its degree. -/
private theorem face_unique {A : Site} {d : ℕ} {f : Fn} (hf : Deg d f)
    (zero : ∀ S : Site, S ⊆ A → S.card ≤ d → f S = 0) : f A = 0 := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases le_or_gt A.card d with small | large
    · exact zero A (by rfl) small
    exact hf.top large fun S hs => ih S hs fun R sub => zero R (sub.trans hs.1)

/-- The extension needed for one face is disjoint from the entire edge. -/
private theorem acquire_context {k n t : ℕ} {E : Site} (he : E.card = k)
    (faces : ∀ S : Site, S ⊂ E → S.card = k - 1 →
      ∃ U : Site, Allowed k n U ∧ S ⊆ U ∧ t + (k - 1) ≤ U.card ∧ ¬ E ⊆ U)
    (A : Site) (ha : A ⊂ E) :
    ∃ Y : Site, Y.card = t ∧ Disjoint E Y ∧ Allowed k n (A ∪ Y) := by
  obtain ⟨x,hx,miss⟩ := not_subset.mp ha.2
  have card : (E.erase x).card = k - 1 := by rw [card_erase_of_mem hx,he]
  obtain ⟨U,ok,sub,big,avoid⟩ := faces _ (erase_ssubset hx) card
  have lt : U ∩ E ⊂ E := ⟨inter_subset_right, fun h => avoid (h.trans inter_subset_left)⟩
  have bd := card_lt_card lt
  have enough : t ≤ (U \ E).card := by
    have := card_sdiff_add_card_inter U E
    omega
  obtain ⟨Y,inc,eq⟩ := exists_subset_card_eq enough
  have incA : A ⊆ U := (subset_erase.mpr ⟨ha.1,miss⟩).trans sub
  have incU : A ∪ Y ⊆ U := union_subset incA (inc.trans sdiff_subset)
  exact ⟨Y,eq,Disjoint.mono_right inc disjoint_sdiff,incU.trans ok.1,
    fun a d hd run => ok.2 a d hd (fun i hi => incU (run i hi))⟩

/-- A test of degree t realizes the empty-set indicator on every outside
cube of dimension at most t, independently of the edge coordinates. -/
private theorem face_test (n t : ℕ) (E : Site) :
    ∃ f : Fn, Deg t f ∧ ∀ X : Site, X ⊆ range n → (X \ E).card ≤ t →
      f X = if X \ E = ∅ then 1 else 0 := by
  obtain ⟨p,hp,val⟩ := extend (range n) (fun S => if S = ∅ then 1 else 0) t
  refine ⟨_,face_substitution hp (show Disjoint (range n \ E) (∅ : Site) by simp),?_⟩
  intro X hx hc
  have eq : X ∩ (range n \ E) ∪ (∅ \ X) = X \ E := by
    ext i
    by_cases hi : i ∈ X
    · simp [hi,hx hi]
    · simp [hi]
  rw [eq]
  exact val _ (sdiff_subset.trans hx) hc

/-- On a proper face A, a row vanishing at all nonempty outside sets
coincides with its degree-d interpolant at A itself. -/
private theorem face_row {E A Y : Site} {t d : ℕ} {q p : Fn}
    (ha : A ⊂ E) (hy : Y.card = t) (dis : Disjoint E Y)
    (hq : Deg (t+d) q) (hp : Deg d p)
    (agree : ∀ S : Site, S ⊆ E → S.card ≤ d → p S = q S)
    (vanish : ∀ S : Site, S ⊆ A → ∀ T : Site, T ⊆ Y → T ≠ ∅ → q (S ∪ T) = 0) :
    p A = q A := by
  have masked := face_substitution hq (Disjoint.mono_left ha.1 dis)
  have eq (S T : Site) (hs : S ⊆ E) (ht : T ⊆ Y) :
      ((S ∪ T) ∩ A) ∪ (Y \ (S ∪ T)) = (S ∩ A) ∪ (Y \ T) := by
    ext i
    by_cases hi : i ∈ E
    · have noY := disjoint_left.mp dis hi
      have noT : i ∉ T := fun a => noY (ht a)
      simp [noY,noT]
    · have noA : i ∉ A := fun a => hi (ha.1 a)
      have noS : i ∉ S := fun a => hi (hs a)
      simp [noA,noS]
  obtain ⟨g,dg,hg⟩ := peel masked dis (by omega) (by
    intro S hs T ht
    rw [eq S T hs.1 ht.1]
    exact vanish _ inter_subset_right _ sdiff_subset
      (fun h => ht.2 (sdiff_eq_empty_iff_subset.mp h)))
  rw [hy, Nat.add_sub_cancel_left] at dg
  have local_eq (S : Site) (hs : S ⊆ A) : g S = q S := by
    have sub : S ⊂ E := ⟨hs.trans ha.1, fun h => ha.2 (h.trans hs)⟩
    rw [hg S sub,eq S Y sub.1 (by rfl),inter_eq_left.mpr hs]
    simp
  have same := face_unique (A := A) (hp.sub dg) (by
    intro S hs small
    rw [local_eq S hs, agree S (hs.trans ha.1) small, sub_self])
  rw [sub_eq_zero,local_eq A (by rfl)] at same
  exact same

/-- Separate extensions for the codimension-one faces force the full degree
cost. No common set of t auxiliary sites for the faces is required. -/
theorem face_lower_general {k n t : ℕ} {E : Site} (hk : 3 ≤ k) (he : E.card = k)
    (faces : ∀ S : Site, S ⊂ E → S.card = k - 1 →
      ∃ U : Site, Allowed k n U ∧ S ⊆ U ∧ t + (k - 1) ≤ U.card ∧ ¬ E ⊆ U) :
    ¬ Transfer (Allowed k n) E t (t + (k+1)/2 - 1) := by
  let d := (k+1)/2 - 1
  rw [show t + (k+1)/2 - 1 = t + d by unfold d; omega]
  intro tr
  obtain ⟨f,df,ev⟩ := face_test n t E
  obtain ⟨m,q,dq,cert⟩ := tr f df
  choose p dp ep using fun j => extend E (q j) d
  have iso (S : Site) (hs : S ⊂ E) (T : Site) (ht : T ⊆ ∅) : S ∪ T ⊂ E := by
    simpa only [subset_empty.mp ht, union_empty] using hs
  apply obstruction (ok := fun S => S ⊂ E) (Y := ∅) (r := d) (by simp) iso
    (by rw [card_empty]; unfold d; omega) (by rw [card_empty]; unfold d; omega)
  refine ⟨m,p,fun j _ => dp j,?_⟩
  intro A ha
  obtain ⟨Y,hy,dis,ok⟩ := acquire_context he faces A ha
  have okA : Allowed k n A :=
    ⟨subset_union_left.trans ok.1,
      fun a r hr run => ok.2 a r hr (fun i hi => mem_union_left _ (run i hi))⟩
  have empty : A \ E = ∅ := sdiff_eq_empty_iff_subset.mpr ha.1
  have one : f A = 1 := by rw [ev A okA.1 (by simp [empty]),ite_eq_left empty]
  have row (j : ℕ) (hj : j ∈ range m) : p j A = q j A := by
    apply face_row ha hy dis (dq j hj) (dp j) (ep j)
    intro S hs T ht ne
    have sub := union_subset_union hs ht
    have alloc : Allowed k n (S ∪ T) :=
      ⟨sub.trans ok.1,fun a r hr run => ok.2 a r hr (fun i hi => sub (run i hi))⟩
    have out : (S ∪ T) \ E = T := by
      rw [union_sdiff_distrib,sdiff_eq_empty_iff_subset.mpr (hs.trans ha.1),
        empty_union,sdiff_eq_self_of_disjoint (Disjoint.mono_left ht dis.symm)]
    have zero : f (S ∪ T) = 0 := by
      rw [ev _ alloc.1 (by rw [out,← hy]; exact card_le_card ht),out,ite_eq_right ne]
    have z := cert _ alloc
    simp [zero] at z
    have le := single_le_sum (f := fun a => (q a (S ∪ T))^2)
      (fun a _ => sq_nonneg _) hj
    rw [z] at le
    exact sq_eq_zero_iff.mp (le_antisymm le (sq_nonneg _))
  calc
    _ = ∑ j ∈ range m, (q j A)^2 := sum_congr rfl (fun j hj => by rw [row j hj])
    _ = _ := by rw [cert A okA]; simp [one,gate]

/-- For triples, extensions of the three pairs may be chosen independently. -/
theorem face_lower {n t : ℕ} {E : Site} (he : E.card = 3)
    (faces : ∀ S : Site, S ⊂ E → S.card = 2 →
      ∃ U : Site, Allowed 3 n U ∧ S ⊆ U ∧ t + 2 ≤ U.card ∧ ¬ E ⊆ U) :
    ¬ Transfer (Allowed 3 n) E t (t + 1) := by
  have h := face_lower_general (k := 3) (t := t) (by decide) he faces
  rwa [show t + (3+1)/2 - 1 = t + 1 by omega] at h

end
end EdgeTransfer

#print axioms EdgeTransfer.face_lower_general
#print axioms EdgeTransfer.face_lower
