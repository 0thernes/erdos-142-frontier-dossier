import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Layer domination for hypergraphs with no empty or singleton edge. -/
set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section
namespace APPressure
abbrev Site := Finset ℕ
abbrev Edges := Finset Site
def proper (H : Edges) := ∀ E ∈ H, 2 ≤ E.card
def safe (H : Edges) (S : Site) := ∀ E ∈ H, ¬ E ⊆ S
def inside (H : Edges) (S : Site) := H.filter (· ⊆ S)
def good (H : Edges) (S : Site) := S.powerset.filter (safe H)

theorem layer {H : Edges} (hp : proper H) (S : Site) :
    ∃ A ∈ good H S, ∀ T ∈ good H S, T.card ≤ A.card := by
  have h : (∅ : Site) ∈ good H S := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ?_⟩
    intro E hE hs
    have := (hp E hE).trans (card_le_card hs)
    simp at this
  exact exists_max_image _ card ⟨_, h⟩

def top {H : Edges} (hp : proper H) (S : Site) := (layer hp S).choose

theorem top_spec {H : Edges} (hp : proper H) (S : Site) :
    top hp S ⊆ S ∧ safe H (top hp S) ∧
    ∀ T ∈ good H S, T.card ≤ (top hp S).card := by
  obtain ⟨a,b⟩ := (layer hp S).choose_spec
  exact ⟨mem_powerset.mp (mem_filter.mp a).1,(mem_filter.mp a).2,b⟩

theorem charge {H : Edges} (hp : proper H) (S : Site) :
    (S \ top hp S).card + (inside H (S \ top hp S)).card ≤ (inside H S).card := by
  let A := top hp S
  let R := S \ A
  obtain ⟨sub,free,mx⟩ := top_spec hp S
  have bad (x : ℕ) (hx : x ∈ R) : ∃ E ∈ H, E ⊆ insert x A := by
    by_contra hh
    have ok : safe H (insert x A) := fun E he hs => hh ⟨E,he,hs⟩
    have le := mx (insert x A) (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset (mem_sdiff.mp hx).1 sub),ok⟩)
    rw [card_insert_of_notMem (mem_sdiff.mp hx).2] at le
    exact Nat.not_succ_le_self _ le
  let f (x : ℕ) := if hx : x ∈ R then (bad x hx).choose else (∅ : Site)
  have spec (x : ℕ) (hx : x ∈ R) : f x ∈ H ∧ f x ⊆ insert x A := by
    unfold f
    rw [dite_eq_left hx]
    exact (bad x hx).choose_spec
  have hit (x : ℕ) (hx : x ∈ R) : x ∈ f x := by
    by_contra h
    apply free _ (spec x hx).1
    intro z hz
    exact (mem_insert.mp ((spec x hx).2 hz)).resolve_left (by
      intro eq
      apply h
      subst z
      exact hz)
  have le : R.card ≤ (inside H S \ inside H R).card := by
    apply card_le_card_of_injOn f
    · intro x hx
      obtain ⟨he,hs⟩ := spec x hx
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨he,hs.trans (insert_subset
        (mem_sdiff.mp hx).1 sub)⟩,?_⟩
      intro hr
      have small : f x ⊆ {x} := by
        intro y hy
        exact mem_singleton.mpr ((mem_insert.mp (hs hy)).resolve_right
          (mem_sdiff.mp ((mem_filter.mp hr).2 hy)).2)
      have := (hp _ he).trans (card_le_card small)
      simp at this
    · intro x hx y hy heq
      have ht := hit x hx
      rw [heq] at ht
      exact (mem_insert.mp ((spec y hy).2 ht)).resolve_right (mem_sdiff.mp hx).2
  have hs : inside H R ⊆ inside H S := by
    intro E hE
    exact mem_filter.mpr ⟨(mem_filter.mp hE).1,(mem_filter.mp hE).2.trans sdiff_subset⟩
  exact (Nat.add_le_add_right le (inside H R).card).trans_eq (card_sdiff_add_card_eq_card hs)

theorem shrink {H : Edges} (hp : proper H) (S : Site) (m : ℕ)
    (h : S.card ≤ m+1) : (S \ top hp S).card ≤ m := by
  obtain ⟨sub,_,mx⟩ := top_spec hp S
  have c := card_sdiff_add_card_eq_card sub
  by_cases he : S.Nonempty
  · obtain ⟨x,hx⟩ := he
    have ok : safe H {x} := by
      intro E hE hs
      have := (hp _ hE).trans (card_le_card hs)
      simp at this
    have le := mx {x} (mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx),ok⟩)
    rw [card_singleton] at le
    omega
  · rw [not_nonempty_iff_eq_empty.mp he]
    simp

def hard (H : Edges) (V : Site) (z : ℝ) := ∑ A ∈ good H V, z ^ A.card
def bounded (V : Site) (m : ℕ) := V.powerset.filter (fun S => S.card ≤ m)
def soft (H : Edges) (V : Site) (z q : ℝ) (m : ℕ) :=
  ∑ S ∈ bounded V m, z ^ S.card * q ^ (inside H S).card

theorem step {H : Edges} (hp : proper H) (V : Site) {z q : ℝ}
    (hz : 0 ≤ z) (hq : 0 ≤ q) (hq1 : q ≤ 1) (m : ℕ) :
    soft H V z q (m+1) ≤ hard H V z * soft H V (z*q) q m := by
  let enc (S : Site) : Site × Site := (top hp S,S \ top hp S)
  let w (p : Site × Site) := z ^ p.1.card * ((z*q) ^ p.2.card * q ^ (inside H p.2).card)
  have dec (S : Site) : (enc S).1 ∪ (enc S).2 = S :=
    union_sdiff_of_subset (top_spec hp S).1
  have sub : (bounded V (m+1)).image enc ⊆ good H V ×ˢ bounded V m := by
    intro p h
    obtain ⟨S,hS,rfl⟩ := mem_image.mp h
    obtain ⟨hV,hc⟩ := mem_filter.mp hS
    have s := mem_powerset.mp hV
    obtain ⟨st,fr,_⟩ := top_spec hp S
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (st.trans s),fr⟩,
      mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans s),shrink hp S m hc⟩⟩
  calc
    soft H V z q (m+1) ≤ ∑ S ∈ bounded V (m+1), w (enc S) := by
      apply sum_le_sum
      intro S _
      have le := pow_le_pow_of_le_one hq hq1 (charge hp S)
      apply (mul_le_mul_of_nonneg_left le (pow_nonneg hz S.card)).trans_eq
      have c := card_sdiff_add_card_eq_card (top_spec hp S).1
      unfold w enc
      dsimp only
      rw [← c, pow_add, pow_add, mul_pow]
      ring
    _ = ∑ p ∈ (bounded V (m+1)).image enc, w p := by
      symm
      apply sum_image
      intro x _ y _ eq
      exact (dec x).symm.trans ((congrArg (fun p : Site × Site => p.1 ∪ p.2) eq).trans (dec y))
    _ ≤ ∑ p ∈ good H V ×ˢ bounded V m, w p := by
      apply sum_le_sum_of_subset_of_nonneg sub
      intro p _ _
      exact mul_nonneg (pow_nonneg hz _) (mul_nonneg (pow_nonneg (mul_nonneg hz hq) _)
        (pow_nonneg hq _))
    _ = hard H V z * soft H V (z*q) q m := by
      unfold hard soft
      rw [sum_mul_sum, sum_product]

theorem layers {H : Edges} (hp : proper H) (V : Site) {z q : ℝ}
    (hz : 0 ≤ z) (hq : 0 ≤ q) (hq1 : q ≤ 1) (m : ℕ) :
    soft H V z q m ≤ ∏ j ∈ range m, hard H V (z*q^j) := by
  induction m generalizing z with
  | zero =>
    have eq : bounded V 0 = {∅} := by
      ext S
      simp [bounded,card_eq_zero]
      rintro rfl
      exact empty_subset _
    have he : inside H ∅ = ∅ := by
      apply eq_empty_of_forall_notMem
      intro E hE
      have := (hp E (mem_filter.mp hE).1).trans (card_le_card (mem_filter.mp hE).2)
      simp at this
    simp [soft,eq,he]
  | succ m ih =>
    apply (step hp V hz hq hq1 m).trans
    have nn : 0 ≤ hard H V z := sum_nonneg fun _ _ => pow_nonneg hz _
    rw [prod_range_succ',pow_zero,mul_one,mul_comm _ (hard H V z)]
    apply mul_le_mul_of_nonneg_left _ nn
    simpa only [pow_succ',mul_assoc] using ih (mul_nonneg hz hq)

theorem partition {H : Edges} (hp : proper H) (V : Site) {z q : ℝ}
    (hz : 0 ≤ z) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    (∑ S ∈ V.powerset, z ^ S.card * q ^ (inside H S).card) ≤
    ∏ j ∈ range V.card, hard H V (z*q^j) := by
  have eq : bounded V V.card = V.powerset := filter_true_of_mem
    (fun _ h => card_le_card (mem_powerset.mp h))
  simpa only [soft,eq] using layers hp V hz hq hq1 V.card


theorem lower (H : Edges) (V : Site) {z q : ℝ} (hz : 0 ≤ z) (hq : 0 ≤ q) :
    hard H V z ≤ ∑ S ∈ V.powerset, z ^ S.card * q ^ (inside H S).card := by
  calc
    hard H V z = ∑ S ∈ good H V, z ^ S.card * q ^ (inside H S).card := by
      apply sum_congr rfl
      intro S hS
      have he : inside H S = ∅ := by
        apply eq_empty_of_forall_notMem
        intro E hE
        exact (mem_filter.mp hS).2 E (mem_filter.mp hE).1 (mem_filter.mp hE).2
      simp [he]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => mul_nonneg (pow_nonneg hz _) (pow_nonneg hq _))

def aps (k n : ℕ) : Edges :=
  (range n).powerset.filter (fun E => ∃ a d : ℕ, 0 < d ∧
    E = (range k).image (fun j => a + j*d))

theorem ap_proper (k n : ℕ) (hk : 2 ≤ k) : proper (aps k n) := by
  intro E he
  obtain ⟨a,d,hd,rfl⟩ := (mem_filter.mp he).2
  have hin : Function.Injective (fun j : ℕ => a + j*d) := by
    intro i j h
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
  rw [card_image_of_injective _ hin, card_range]
  exact hk

theorem interval (k n : ℕ) (hk : 3 ≤ k) {z q : ℝ}
    (hz : 0 ≤ z) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    hard (aps k n) (range n) z ≤
      (∑ S ∈ (range n).powerset, z ^ S.card * q ^ (inside (aps k n) S).card) ∧
    (∑ S ∈ (range n).powerset, z ^ S.card * q ^ (inside (aps k n) S).card) ≤
      ∏ j ∈ range n, hard (aps k n) (range n) (z*q^j) := by
  refine ⟨lower _ _ hz hq,?_⟩
  simpa only [card_range] using partition (ap_proper k n (by omega)) (range n) hz hq hq1

end APPressure
#print axioms APPressure.charge
#print axioms APPressure.step
#print axioms APPressure.layers
#print axioms APPressure.partition
#print axioms APPressure.lower
#print axioms APPressure.ap_proper
#print axioms APPressure.interval
