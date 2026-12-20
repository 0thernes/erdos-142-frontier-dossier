import Rank17
import Interval

open Defect142
namespace Rank17

private theorem window (s : Finset ℕ) (hs : APFree 3 s) (a n : ℕ)
    (lo : ∀ x ∈ s, a ≤ x) :
    (s.filter (fun x => x < a+n)).card ≤ rk 3 n := by
  let l := s.filter (fun x => x < a+n)
  let t := l.image (fun x => x-a)
  have inj : Set.InjOn (fun x : ℕ => x-a) (↑l : Set ℕ) := by
    intro x hx y hy e
    have := lo x (Finset.mem_filter.mp hx).1
    have := lo y (Finset.mem_filter.mp hy).1
    change x-a=y-a at e
    omega
  have eq : t.card=l.card := Finset.card_image_iff.mpr inj
  change l.card ≤ _
  rw [← eq]
  apply card_le_rk
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    have h := Finset.mem_filter.mp hy
    apply Finset.mem_range.mpr
    have := lo y h.1
    omega
  · intro b d hd h
    apply hs (a+b) d hd
    intro i hi
    obtain ⟨y,hy,e⟩ := Finset.mem_image.mp (h i hi)
    have sy := (Finset.mem_filter.mp hy).1
    have := lo y sy
    change y-a = b+i*d at e
    rw [show a+b+i*d = y by omega]
    exact sy

private theorem greedy (n t : ℕ) (s : Finset ℕ) (hs : APFree 3 s)
    (h : t * rk 3 n < s.card) :
    ∃ z : ℕ → ℕ, (∀ i, i ≤ t → z i ∈ s) ∧
    ∀ i j, i ≤ j → j ≤ t → z i + j*n ≤ z j + i*n := by
  have ne : s.Nonempty := Finset.card_pos.mp (by omega)
  induction t generalizing s with
  | zero =>
    obtain ⟨a,ha⟩ := ne
    refine ⟨fun _ => a,fun _ _ => ha,?_⟩
    intro i j hij hj
    rw [show i=0 by omega,show j=0 by omega]
  | succ t ih =>
    let a := s.min' ne
    have ha : a ∈ s := Finset.min'_mem _ _
    have least : ∀ x ∈ s, a ≤ x := fun x hx => Finset.min'_le _ _ hx
    let r := s.filter (fun x => ¬ x < a+n)
    have le := window s hs a n least
    have ct : (s.filter (fun x => x < a+n)).card + r.card=s.card :=
      Finset.card_filter_add_card_filter_not (fun x => x < a+n)
    have hr : APFree 3 r := by
      intro b d hd hh
      exact hs b d hd (fun i hi => (Finset.mem_filter.mp (hh i hi)).1)
    rw [Nat.succ_mul] at h
    have large : t * rk 3 n < r.card := by omega
    obtain ⟨z,hz,sep⟩ := ih r hr large (Finset.card_pos.mp (by omega))
    let u : ℕ → ℕ := fun i => if i=0 then a else z (i-1)
    have eq (i : ℕ) : u (i+1) = z i := by simp [u]
    refine ⟨u,?_,?_⟩
    · intro i hi
      cases i with
      | zero => exact ha
      | succ i =>
        rw [eq]
        exact (Finset.mem_filter.mp (hz i (by omega))).1
    · intro i j hij hj
      cases j with
      | zero => rw [show i=0 by omega]
      | succ j =>
        rw [eq,Nat.succ_mul]
        cases i with
        | zero =>
          have lo := (Finset.mem_filter.mp (hz 0 (by omega))).2
          have v := sep 0 j (by omega) (by omega)
          change a + _ ≤ _
          rw [Nat.zero_mul] at v ⊢
          omega
        | succ i =>
          rw [eq,Nat.succ_mul]
          have := sep i j (by omega) (by omega)
          omega

private theorem midpoint {s : Finset ℕ} (hs : APFree 3 s) {a b c : ℕ}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (lt : a < b) :
    a+c ≠ 2*b := by
  intro e
  apply hs a (b-a) (by omega)
  intro i hi
  have : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases this with rfl|rfl|rfl
  · simpa using ha
  · rw [one_mul, Nat.add_sub_of_le lt.le]
    exact hb
  · rw [show a+2*(b-a)=c by omega]
    exact hc

theorem packing17 (n : ℕ) (hn : 0 < n) :
    rk 3 (17*n+17) ≤ 17 * rk 3 n := by
  apply Finset.sup_le
  intro s h
  obtain ⟨sub,hs⟩ := mem_admissible.mp h
  by_contra! large
  obtain ⟨z,hz,sep⟩ := greedy n 17 s hs large
  let x (i : ℕ) := z i - (z 0 + i*n)
  have dec (i : ℕ) (hi : i ≤ 17) : z i = z 0 + i*n + x i := by
    have u := sep 0 i (by omega) hi
    rw [Nat.zero_mul] at u
    unfold x
    omega
  have path : Path x := by
    constructor
    · intro i j hij hj
      have h := sep i j hij hj
      have := dec i (by omega)
      have := dec j hj
      omega
    · intro i d hd hi
      have step := sep i (i+d) (by omega) (by omega)
      rw [Nat.add_mul] at step
      have dp := Nat.mul_pos hd hn
      have mid := midpoint hs (hz i (by omega)) (hz (i+d) (by omega))
        (hz (i+2*d) hi) (by omega)
      have u := dec (i+d) (by omega)
      have v := dec (i+2*d) hi
      rw [Nat.add_mul] at u v
      rw [Nat.mul_assoc] at v
      have := dec i (by omega)
      omega
  have := span path (by simp [x])
  have t := Finset.mem_range.mp (sub (hz 17 le_rfl))
  have := dec 17 le_rfl
  omega

theorem packing2 (n : ℕ) (hn : 0 < n) : rk 3 (2*n+1) ≤ 2 * rk 3 n := by
  apply Finset.sup_le
  intro s h
  obtain ⟨sub,hs⟩ := mem_admissible.mp h
  by_contra! large
  obtain ⟨z,hz,sep⟩ := greedy n 2 s hs large
  have u := sep 0 1 (by decide) (by decide)
  have v := sep 1 2 (by decide) (by decide)
  have t := Finset.mem_range.mp (sub (hz 2 le_rfl))
  have mid := midpoint hs (hz 0 (by decide)) (hz 1 (by decide)) (hz 2 le_rfl) (by omega)
  omega

theorem packing34 (n : ℕ) (hn : 0 < n) :
    rk 3 (34*n+35) ≤ 34 * rk 3 n := by
  rw [show 34*n+35=2*(17*n+17)+1 by omega]
  exact (packing2 _ (by omega)).trans (by have := packing17 n hn; omega)

theorem square_strict (n : ℕ) (hn : 1157 ≤ n) :
    rk 3 (n^2) ≤ (n-1) * rk 3 n := by
  let q := (n-1)/34
  let r := (n-1)%34
  have h : q*34+r=n-1 := by unfold q r; omega
  have hr : r<34 := by unfold r; omega
  have hq : 34 ≤ q := by omega
  have length : n^2 ≤ q*(34*n+35)+r*n := by
    rw [Nat.mul_add,← Nat.mul_assoc, Nat.add_right_comm,← Nat.add_mul,h,
       Nat.sub_mul,Nat.one_mul,sq]
    omega
  calc
    _ ≤ rk 3 (q*(34*n+35)+r*n) := rk_mono 3 length
    _ ≤ _ := rk_subadd 3 _ _
    _ ≤ q*(34*rk 3 n)+r*rk 3 n := Nat.add_le_add
      ((rk_blocks 3 _ q).trans (Nat.mul_le_mul_left _ (packing34 n (by omega))))
      (rk_blocks 3 _ r)
    _ = _ := by rw [← Nat.mul_assoc, ← Nat.add_mul,h]

#print axioms packing17
#print axioms packing2
#print axioms packing34
#print axioms square_strict
end Rank17

