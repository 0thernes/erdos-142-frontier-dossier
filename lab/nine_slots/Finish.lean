-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Alexander Stephen Donahue, 2026. Lean 4.35.0, Std only.
import Seven
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

namespace SlotBound.Lift.Nine


theorem middleSeven (xs : List Nat) (nd : xs.Nodup) (A : List Nat) (hm : 0 < A.length)
    (cov : ∀ x ∈ xs, Middle A x) : xs.length^54 ≤ A.length^94 := by
  have t := Fixed.tensor (doubleLift (by decide) (by decide) (by decide)
    (by decide) (by decide) innerSeven) xs nd A hm (fun x hx => centerStrip (cov x hx))
  simpa using t

set_option exponentiation.threshold 1600 in
private theorem relax {x m : Nat} (hm : 0 < m) (old : x^14 ≤ m^24) : x^54 ≤ m^94 := by
  have h := Nat.pow_le_pow_left old 54
  rw [← Nat.pow_mul,← Nat.pow_mul] at h
  have k : m^(24*54) ≤ m^(94*14) := Nat.pow_le_pow_right hm (by decide)
  have j := Nat.le_trans h k
  rw [Nat.mul_comm 14, Nat.pow_mul, Nat.pow_mul] at j
  apply Nat.le_of_not_gt
  intro bad
  exact Nat.not_lt_of_le j (Nat.pow_lt_pow_left bad (by decide))

private theorem centralShift {K L : Nat} {j p h : Int}
    (pl : L < p) (ph : p+L ≤ K) (hp : 1 ≤ h) (hh : h ≤ (L:Int))
    (dist : p-j = h ∨ j-p = h) :
    ∀ (A : List Nat) (x : Nat), Row A K j x → Strip A L h x := by
  have ne : p ≠ j := by omega
  by_cases lt : p < j
  · rw [show h = j-p by omega]
    rintro A x ⟨a,b,e,entry⟩
    refine ⟨a+p*b,b,?_,entry p (by omega) (by omega) ne,?_⟩
    · rw [Int.sub_mul]; omega
    intro i lo hi
    constructor
    · have u := entry (p-i) (by omega) (by omega) (by omega)
      rw [Int.sub_mul] at u
      rwa [show a+p*b-i*b = a+(p*b-i*b) by omega]
    · intro other
      have u := entry (p+i) (by omega) (by omega) (by omega)
      rw [Int.add_mul,← Int.add_assoc] at u
      exact u
  · rw [show h = p-j by omega]
    rintro A x ⟨a,b,e,entry⟩
    refine ⟨a+p*b,-b,?_,entry p (by omega) (by omega) ne,?_⟩
    · rw [Int.mul_neg,Int.sub_mul]; omega
    intro i lo hi
    rw [Int.mul_neg]
    constructor
    · have u := entry (p+i) (by omega) (by omega) (by omega)
      rw [Int.add_mul] at u
      rwa [show a+p*b - -(i*b) = a+(p*b+i*b) by omega]
    · intro other
      have u := entry (p-i) (by omega) (by omega) (by omega)
      rw [Int.sub_mul] at u
      rwa [show a+p*b + -(i*b) = a+(p*b-i*b) by omega]


/-- Use positive distances one through four and reserve class five for the centre. -/
private def Witness (A : List Nat) (h : Int) (x : Nat) : Prop :=
  if h = 5 then Middle A x else Strip A 4 h x

private theorem classify {A : List Nat} {x : Nat} {j : Int}
    (lo : 1 ≤ j) (hi : j ≤ (9:Nat)) (r : Row A 9 j x) :
    ∃ h : Int, 1 ≤ h ∧ h ≤ (4:Nat)+1 ∧ Witness A h x := by
  by_cases e : j = 5
  · subst j
    exact ⟨5,by decide,by decide,by simpa [Witness] using middleRow r⟩
  obtain ⟨h,hl,hh,hd⟩ :
      ∃ h : Int, 1 ≤ h ∧ h ≤ (4:Nat) ∧ (5-j=h ∨ j-5=h) := by
    by_cases l : j < 5
    · exact ⟨5-j,by omega⟩
    exact ⟨j-5,by omega⟩
  refine ⟨h,hl,by omega,?_⟩
  rw [Witness, ite_eq_right (by omega)]
  exact centralShift (p := 5) (by decide) (by decide) hl hh hd A x r

private theorem constantWitness {A : List Nat} {x : Nat} (h : Int) (mem : x ∈ A) :
    Witness A h x := by
  have hx : (x:Int) ∈ sitesOf A 1 := by simpa using inSites 1 mem
  unfold Witness
  split
  · exact ⟨0,by simp [hx]⟩
  exact ⟨x,0,by simp,hx,by simp [hx]⟩

/-- The five-class argument retains the contribution of the occupied sites.
    This counting step follows byClasses in Twelve. -/
theorem nineSquared {N : Nat} {A : List Nat}
    (sat : Maximal 9 N A) : (N+4*A.length)^54 ≤ 5^54*A.length^94 := by
  by_cases hN : N = 0
  · have az : A.length = 0 := by
      apply Classical.byContradiction
      intro hz
      obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos (by omega : 0 < A.length)
      have := sat.2.1 x hx
      omega
    simp [hN,az]
  have cover (x : Nat) (hx : x < N) :
      ∃ h : Int, 1 ≤ h ∧ h ≤ (4:Nat)+1 ∧ Witness A h x := by
    obtain ⟨j,lo,hi,r⟩ := maximalRow (by decide) sat x hx
    exact classify lo hi r
  have hm : 0 < A.length := by
    obtain ⟨h,_,_,hw⟩ := cover 0 (by omega)
    unfold Witness at hw
    split at hw
    · obtain ⟨b,hb⟩ := hw
      simpa [sitesOf] using List.length_pos_of_mem (hb 1 (by decide) (by decide) (by decide))
    obtain ⟨_,_,_,ha,_⟩ := hw
    simpa [sitesOf] using List.length_pos_of_mem ha
  let F (x : Nat) := decide (x ∈ A)
  let ys := (List.range N).filter (fun x => !(F x))
  let P (h : Int) (x : Nat) := x ∉ A ∧ Witness A h x
  have cov (x : Nat) (hx : x ∈ ys) :
      ∃ h : Int, 1 ≤ h ∧ h ≤ ((4:Nat):Int)+1 ∧ P h x := by
    obtain ⟨r,b⟩ := List.mem_filter.mp hx
    obtain ⟨h,lo,hi,ok⟩ := cover x (List.mem_range.mp r)
    exact ⟨h,lo,hi,by simpa [F] using b,ok⟩
  have nd : ys.Nodup := List.nodup_range.sublist List.filter_sublist
  obtain ⟨h,lo,hi,xs,nx,s,ok⟩ := majorClass P 4 ys nd cov
  have both : (xs ++ A).Nodup := by
    refine List.nodup_append.mpr ⟨nx,sat.1,?_⟩
    rintro x hx y hy rfl
    exact (ok x hx).1 hy
  have all (x : Nat) (hx : x ∈ xs ++ A) : Witness A h x := by
    rcases List.mem_append.mp hx with g|g
    · exact (ok x g).2
    exact constantWitness h g
  have n : N ≤ A.length + ys.length := by
    have count := splitCount (List.range N) F
    rw [List.length_range] at count
    rw [count]
    apply Nat.add_le_add_right
    apply coding (List.nodup_range.sublist List.filter_sublist) _ id
    · intro x hx
      exact of_decide_eq_true (List.mem_filter.mp hx).2
    exact fun _ _ _ _ eq => eq
  have size : N+4*A.length ≤ 5*(xs++A).length := by
    rw [List.length_append]
    omega
  have bound : (xs++A).length^54 ≤ A.length^94 := by
    by_cases e : h = 5
    · exact middleSeven _ both _ hm (fun x hx => by simpa [Witness,e] using all x hx)
    have t := Signed.fourStrips h lo (by omega) _ both _ hm
      (fun x hx => by simpa [Witness,e] using all x hx)
    apply relax hm
    simpa using t
  apply Nat.le_trans (Nat.pow_le_pow_left size _)
  rw [Nat.mul_pow]
  exact Nat.mul_le_mul_left _ bound


theorem nine {N : Nat} {A : List Nat} (sat : Maximal 9 N A) :
    (N+4*A.length)^27 ≤ 5^27*A.length^47 := by
  apply Nat.le_of_not_gt
  intro bad
  have c := Nat.pow_lt_pow_left bad (by decide : (2:Nat) ≠ 0)
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul] at c
  exact Nat.not_lt_of_le (nineSquared sat) c

/-- The central estimate in the paper, including the empty data set.
The statement expands the eight membership conditions directly. -/
theorem middleExact (xs A : List Nat) (nd : xs.Nodup)
    (cov : ∀ x ∈ xs, ∃ b : Int, ∀ i : Int, -4 ≤ i → i ≤ 4 → i ≠ 0 →
      ∃ y ∈ A, (y : Int) = (x : Int) + i*b) :
    xs.length^27 ≤ A.length^47 := by
  by_cases hm : 0 < A.length
  · have h := middleSeven xs nd A hm (by
      intro x hx
      obtain ⟨b,hb⟩ := cov x hx
      refine ⟨b,?_⟩
      intro i lo hi ne
      obtain ⟨y,hy,eq⟩ := hb i lo hi ne
      exact List.mem_map.mpr ⟨y,hy,by simpa using eq⟩)
    apply Nat.le_of_not_gt
    intro bad
    have c := Nat.pow_lt_pow_left bad (by decide : (2 : Nat) ≠ 0)
    rw [← Nat.pow_mul, ← Nat.pow_mul] at c
    exact Nat.not_lt_of_le h c
  · have nil : A = [] := List.length_eq_zero_iff.mp (by omega)
    subst A
    cases xs with
    | nil => exact Nat.le_refl 0
    | cons x xs =>
      obtain ⟨b,hb⟩ := cov x (by simp)
      obtain ⟨y,hy,_⟩ := hb 1 (by decide) (by decide) (by decide)
      contradiction

/-- Check the exact interval hypothesis without relying on the name Maximal. -/
example {N : Nat} {A : List Nat} (nd : A.Nodup) (inside : ∀ x ∈ A, x < N)
    (free : ∀ a d : Nat, 0 < d → (∀ i : Nat, i < 9 → a+i*d ∈ A) → False)
    (blocked : ∀ x < N, x ∉ A → ∃ a d : Nat, 0 < d ∧
      ∀ i : Nat, i < 9 → a+i*d ∈ x :: A) :
    (N+4*A.length)^27 ≤ 5^27*A.length^47 :=
  nine ⟨nd, inside, free, blocked⟩

end SlotBound.Lift.Nine
#print axioms SlotBound.Lift.Nine.middleSeven
#print axioms SlotBound.Lift.Nine.nine
#print axioms SlotBound.Lift.Nine.middleExact
