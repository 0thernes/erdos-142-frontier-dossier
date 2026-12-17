-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Alexander Stephen Donahue, 2026. Lean 4.35.0, Std only.
import Signed
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

namespace SlotBound.Lift.Nine

/-- All eight noncentral sites are occupied. Witnesses may have either orientation. -/
def Middle (A : List Nat) (x : Nat) : Prop :=
  ∃ b : Int, ∀ i : Int, -4 ≤ i → i ≤ 4 → i ≠ 0 → (x:Int) + i*b ∈ sitesOf A 1

def MiddleBound : Prop :=
  ∀ (xs : List Nat), xs.Nodup → ∀ (A : List Nat), 0 < A.length →
    (∀ x ∈ xs, Middle A x) → xs.length^14 ≤ A.length^24

def WeakMiddle (C : Nat) : Prop :=
  ∀ (xs : List Nat), xs.Nodup → ∀ (A : List Nat), 0 < A.length →
    (∀ x ∈ xs, Middle A x) → xs.length^14 ≤ C * A.length^24

-- This tensor argument adapts the fixed-offset construction from Fixed.lean.
private theorem firstTerms (v n : Nat) :
    v^(n+1) + (n+1)*v^n ≤ (v+1)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = (v^(n+1) + (n+1)*v^n)*v + v^(n+1) := by
        rw [Nat.pow_succ v (n+1), Nat.succ_mul (n+1), Nat.add_mul (v^(n+1)),
          Nat.mul_assoc (n+1), ← Nat.pow_succ v n, Nat.add_assoc]
      _ ≤ (v+1)^(n+1)*v + (v+1)^(n+1) :=
        Nat.add_le_add (Nat.mul_le_mul_right v ih) (Nat.pow_le_pow_left (by omega) _)
      _ = _ := by rw [Nat.pow_succ (v+1) (n+1),Nat.mul_succ]

private theorem rootBound {u v C : Nat} (vp : 0 < v)
    (all : ∀ d : Nat, u^(d+1) ≤ C*v^(d+1)) : u ≤ v := by
  apply Classical.byContradiction
  intro bad
  let d := C*v
  have h := Nat.le_trans (firstTerms v d)
    (Nat.le_trans (Nat.pow_le_pow_left (show v+1 ≤ u by omega) _) (all d))
  have m : (d+1)*v^d ≤ C*v^(d+1) := by omega
  rw [Nat.pow_succ, Nat.mul_comm (v^d), ← Nat.mul_assoc] at m
  have := Nat.le_of_mul_le_mul_right m (Nat.pow_pos vp)
  change d+1 ≤ d at this
  omega

private def pack (M : Nat) (A B : List Nat) :=
  (box A B).map (fun p => p.1 + M*p.2)

private theorem lenPack (M : Nat) (A B : List Nat) :
    (pack M A B).length = A.length * B.length := by simp [pack]

private theorem ndPack {M : Nat} {xs ys : List Nat} (nx : xs.Nodup)
    (ny : ys.Nodup) (small : ∀ x ∈ xs, x < M) : (pack M xs ys).Nodup := by
  apply nodupImage (ndBox nx ny)
  rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
  have al : a < M := small a (memBox.mp hab).1
  have cl : c < M := small c (memBox.mp hcd).1
  change a+M*b=c+M*d at he
  have same : b=d := by
    by_cases h : b < d
    · have cmp := Nat.mul_le_mul_left M h
      rw [Nat.mul_succ] at cmp
      omega
    by_cases g : d < b
    · have cmp := Nat.mul_le_mul_left M g
      rw [Nat.mul_succ] at cmp
      omega
    omega
  subst d
  exact Prod.ext (by simp; omega) rfl

private theorem sitePack {A B : List Nat} {a c : Int} (M : Nat)
    (ha : a ∈ sitesOf A 1) (hc : c ∈ sitesOf B 1) :
    a+(M:Int)*c ∈ sitesOf (pack M A B) 1 := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hc
  have mem : x+M*y ∈ pack M A B := List.mem_map.mpr ⟨(x,y),memBox.mpr ⟨hx,hy⟩,rfl⟩
  simpa using inSites 1 mem

private theorem middlePack {x y : Nat} {A B : List Nat} (M : Nat)
    (cx : Middle A x) (cy : Middle B y) : Middle (pack M A B) (x+M*y) := by
  obtain ⟨b,hb⟩ := cx
  obtain ⟨d,hd⟩ := cy
  refine ⟨b+M*d,?_⟩
  intro i lo hi nz
  have aff : ((x+M*y:Nat):Int)+i*(b+M*d) = x+i*b+M*(y+i*d) := by
    rw [Int.natCast_add, Int.natCast_mul, Int.mul_add, Int.mul_add, Int.mul_left_comm i (M:Int)]
    omega
  rw [aff]
  exact sitePack M (hb i lo hi nz) (hd i lo hi nz)

private theorem radix (xs : List Nat) : ∃ M : Nat, ∀ x ∈ xs, x < M := by
  induction xs with
  | nil => exact ⟨1, by simp⟩
  | cons a xs ih =>
    obtain ⟨m,lo⟩ := ih
    refine ⟨a+m+1,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|h
    · omega
    · have := lo x h
      omega

/-- Tensor powers remove an absolute constant from the central estimate.
    Only the target digits need to be encoded injectively. -/
theorem sharpen {C : Nat} (u : WeakMiddle C) : MiddleBound := by
  intro xs nd A hm cov
  obtain ⟨M,small⟩ := radix xs
  have powers (d : Nat) : ∃ ys B : List Nat, ys.Nodup ∧
      ys.length = xs.length^(d+1) ∧ B.length = A.length^(d+1) ∧
      ∀ y ∈ ys, Middle B y := by
    induction d with
    | zero => exact ⟨xs,A,nd,by simp,by simp,cov⟩
    | succ d ih =>
      obtain ⟨ys,B,ny,ly,lb,rows⟩ := ih
      refine ⟨pack M xs ys, pack M A B, ndPack nd ny small, ?_, ?_, ?_⟩
      · rw [lenPack,ly,Nat.pow_succ xs.length (d+1), Nat.mul_comm]
      · rw [lenPack,lb,Nat.pow_succ A.length (d+1), Nat.mul_comm]
      intro z hz
      obtain ⟨⟨x,y⟩,hxy,rfl⟩ := List.mem_map.mp hz
      exact middlePack M (cov x (memBox.mp hxy).1) (rows y (memBox.mp hxy).2)
  apply rootBound (C := C) (Nat.pow_pos hm)
  intro d
  obtain ⟨ys,B,ny,ly,lb,rows⟩ := powers d
  have bound := u ys ny B (by rw [lb]; exact Nat.pow_pos hm) rows
  rw [ly,lb,← Nat.pow_mul,← Nat.pow_mul, Nat.mul_comm (d+1) 14, Nat.mul_comm (d+1) 24,
    Nat.pow_mul, Nat.pow_mul] at bound
  exact bound

-- The elementary shift is the private lemma in Signed, specialized below.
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

theorem middleRow {A : List Nat} {x : Nat} (r : Row A 9 5 x) : Middle A x := by
  obtain ⟨a,b,e,entry⟩ := r
  refine ⟨b,?_⟩
  intro i lo hi ne
  have v := entry (5+i) (by omega) (by omega) (by omega)
  rw [Int.add_mul,← Int.add_assoc,e] at v
  exact v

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
theorem nineRefinedOfMiddle (mid : MiddleBound) {N : Nat} {A : List Nat}
    (sat : Maximal 9 N A) : (N+4*A.length)^14 ≤ 5^14*A.length^24 := by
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
  have bound : (xs++A).length^14 ≤ A.length^24 := by
    by_cases e : h = 5
    · exact mid _ both _ hm (fun x hx => by simpa [Witness,e] using all x hx)
    have t := Signed.fourStrips h lo (by omega) _ both _ hm
      (fun x hx => by simpa [Witness,e] using all x hx)
    simpa using t
  apply Nat.le_trans (Nat.pow_le_pow_left size _)
  rw [Nat.mul_pow]
  exact Nat.mul_le_mul_left _ bound

theorem nineOfMiddle (mid : MiddleBound) {N : Nat} {A : List Nat}
    (sat : Maximal 9 N A) : N^7 ≤ 5^7*A.length^12 := by
  have b : N^14 ≤ 5^14*A.length^24 :=
    Nat.le_trans (Nat.pow_le_pow_left (Nat.le_add_right _ _) _) (nineRefinedOfMiddle mid sat)
  apply Nat.le_of_not_gt
  intro bad
  have c := Nat.pow_lt_pow_left bad (by decide : (2:Nat) ≠ 0)
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul] at c
  exact Nat.not_lt_of_le b c

end SlotBound.Lift.Nine

#print axioms SlotBound.Lift.Nine.sharpen
#print axioms SlotBound.Lift.Nine.middleRow
#print axioms SlotBound.Lift.Nine.nineRefinedOfMiddle
#print axioms SlotBound.Lift.Nine.nineOfMiddle
