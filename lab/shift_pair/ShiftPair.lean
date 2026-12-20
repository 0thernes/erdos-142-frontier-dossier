import Triangle
/- Binary translates and the obstruction at a pair of scales. -/
set_option autoImplicit false
namespace ShiftPair
open Triangle

def avoids (b : Nat) (A : Seq) : Prop :=
  ∀ x y z, A x = true → A y = true → A z = true →
    x+z ≠ 2*y+b ∧ x+z+b ≠ 2*y

def moved (b : Nat) (A : Seq) (x : Nat) : Bool :=
  if b ≤ x then A (x-b) else false

def both (b : Nat) (A : Seq) (x : Nat) : Bool := A x || moved b A x

theorem readBoth {b x : Nat} {A : Seq} (h : both b A x = true) :
    ∃ y, A y = true ∧ (x=y ∨ x=y+b) := by
  unfold both at h
  rw [Bool.or_eq_true] at h
  rcases h with h|h
  · exact ⟨x,h,Or.inl rfl⟩
  · unfold moved at h
    split at h
    · exact ⟨x-b,h,Or.inr (by omega)⟩
    · contradiction

theorem disjoint {A : Seq} {b : Nat} (h : avoids b A) (x : Nat)
    (hx : A x = true) (hy : moved b A x = true) : False := by
  unfold moved at hy
  split at hy
  · exact (h x (x-b) (x-b) hx hy hy).1 (by omega)
  · contradiction

theorem midpoint {A : Seq} (h : Good 3 A) {x y z : Nat}
    (hx : A x = true) (hy : A y = true) (hz : A z = true)
    (eq : x+z=2*y) : x=y ∧ y=z := by
  by_cases l : x < y
  · exfalso
    apply h x (y-x) (by omega)
    intro i hi
    match i with
    | 0 => simpa using hx
    | 1 => rwa [show x+1*(y-x)=y by omega]
    | 2 => rwa [show x+2*(y-x)=z by omega]
    | _+3 => omega
  by_cases r : z < y
  · exfalso
    apply h z (y-z) (by omega)
    intro i hi
    match i with
    | 0 => simpa using hz
    | 1 => rwa [show z+1*(y-z)=y by omega]
    | 2 => rwa [show z+2*(y-z)=x by omega]
    | _+3 => omega
  omega

theorem united {A : Seq} {b : Nat} (h : Good 3 A) (s : avoids b A)
    (t : avoids (2*b) A) : Good 3 (both b A) := by
  intro a d hd hh
  obtain ⟨x,hx,ex⟩ := readBoth (hh 0 (by decide))
  obtain ⟨y,hy,ey⟩ := readBoth (hh 1 (by decide))
  obtain ⟨z,hz,ez⟩ := readBoth (hh 2 (by decide))
  have h1 := s x y z hx hy hz
  have h2 := t x y z hx hy hz
  have eq : x+z=2*y := by omega
  have := midpoint h hx hy hz eq
  omega

theorem addCounts {A : Seq} {b : Nat} (h : avoids b A) (n : Nat) :
    count (both b A) n = count A n + count (moved b A) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count,count.eq_2 A,count.eq_2 (moved b A),ih]
    have e : bit (both b A n) = bit (A n) + bit (moved b A n) := by
      unfold both
      cases hx : A n <;> cases hy : moved b A n <;> try rfl
      exact False.elim (disjoint h n hx hy)
    omega

theorem movedCount (A : Seq) (b n : Nat) :
    count (moved b A) (b+n) = count A n := by
  have empty : ∀ i, i ≤ b → count (moved b A) i = 0 := by
    intro i
    induction i with
    | zero => intro; rfl
    | succ i ih =>
      intro hi
      rw [count,ih (by omega),moved,show (if b ≤ i then A (i-b) else false) = false by simp [show ¬ b ≤ i by omega]]
      rfl
  rw [countSplit,empty b (Nat.le_refl _),Nat.zero_add]
  have eq : shift (moved b A) b = A := by
    funext x
    simp [shift,moved]
  rw [eq]

theorem shortUnion {A : Seq} {b : Nat} (h : Good 3 A) (s : avoids b A)
    (t : avoids (2*b) A) (n : Nat) : 2*count A n ≤ rank 3 (n+b) := by
  have c := (rankSpec (k:=3) (by decide) (b+n)).2 _ (united h s t)
  rw [addCounts s,movedCount] at c
  have := countMono A (a:=n) (b:=b+n) (by omega)
  rw [Nat.add_comm n b]
  omega

theorem subadd (n b : Nat) : rank 3 (n+b) ≤ rank 3 n + rank 3 b := by
  obtain ⟨A,hA,h⟩ := (rankSpec (k:=3) (by decide) (n+b)).1
  change count A (n+b) = rank 3 (n+b) at h
  rw [← h,countSplit]
  exact Nat.add_le_add ((rankSpec (k:=3) (by decide) n).2 _ hA)
    ((rankSpec (k:=3) (by decide) b).2 _ (goodShift hA n))

theorem deletion {A : Seq} {b : Nat} (h : Good 3 A) (s : avoids b A)
    (t : avoids (2*b) A) (n e : Nat) (he : rank 3 n ≤ count A n + e) :
    rank 3 n ≤ 2*e + rank 3 b := by
  have lo := shortUnion h s t n
  have hi := subadd n b
  omega

end ShiftPair
#print axioms ShiftPair.disjoint
#print axioms ShiftPair.midpoint
#print axioms ShiftPair.united
#print axioms ShiftPair.addCounts
#print axioms ShiftPair.movedCount
#print axioms ShiftPair.shortUnion
#print axioms ShiftPair.subadd
#print axioms ShiftPair.deletion
