import Std

/-!
Independent soundness checks for the endpoint charge used in cuts.cpp.
The ledger is a permutation of the actual right seed list. Repeated charges
are therefore impossible when that list has no repetitions.
-/
namespace EndpointCharge

def Free (A : Nat → Bool) : Prop :=
  ∀ x y z : Nat, x < y → y < z → x + z = 2*y →
    A x = true → A y = true → A z = true → False

def drops (A : Nat → Bool) (R : List Nat) :=
  (R.filter (fun y => !A y)).length

def expand : List (Nat × Nat) → List Nat
  | [] => []
  | (y,z)::ps => y :: z :: expand ps

def Forced (A : Nat → Bool) (z : Nat) : Prop :=
  ∃ x y, x < y ∧ y < z ∧ x+z=2*y ∧ A x=true ∧ A y=true

def ChargedPair (A : Nat → Bool) (p : Nat × Nat) : Prop :=
  ∃ x, x < p.1 ∧ p.1 < p.2 ∧ x+p.2=2*p.1 ∧ A x=true

theorem right_domains {x y z : Nat} (hx : x ≤ 181) (hy : 243 ≤ y) (hz : z ≤ 364)
    (ap : x + z = 2*y) : y ≤ 272 ∧ 305 ≤ z := by omega

theorem right_matching {x a b c d : Nat} (hx : x ≤ 181)
    (ha : 243 ≤ a) (hb : b ≤ 364) (hc : 243 ≤ c) (hd : d ≤ 364)
    (ab : x+b=2*a) (cd : x+d=2*c)
    (hit : a=c ∨ a=d ∨ b=c ∨ b=d) : a=c ∧ b=d := by omega

theorem cross_injective {x l m r : Nat} (e : l+r=2*x) (f : m+r=2*x) : l=m := by omega

theorem cross_forces (A : Nat → Bool) {l x r : Nat}
    (hx : x ≤ 181) (hr : 243 ≤ r) (hl : A l=true) (hs : A x=true)
    (ap : l+r=2*x) : Forced A r := by
  exact ⟨l,x,by omega,by omega,ap,hl,hs⟩

/-- For a single x, the two endpoints of a charged pair cannot both
    be crossed by retained labels, provided the retained labels and x
    themselves avoid progressions. -/
theorem no_double (A : Nat → Bool) (free : Free A)
    {x y z l m : Nat} (ord' : y < z)
    (edge : x+z=2*y) (left : l+y=2*x) (right : m+z=2*x)
    (ax : A x=true) (al : A l=true) (am : A m=true) : False := by
  exact free m l x (by omega) (by omega) (by omega) am al ax

theorem singleton_drops (A : Nat → Bool) (free : Free A)
    (S : List Nat) (debt : ∀ z ∈ S, Forced A z) : drops A S = S.length := by
  induction S with
  | nil => rfl
  | cons z zs ih =>
    obtain ⟨x,y,hx,hy,ap,ax,ay⟩ := debt z (by simp)
    have f : A z=false := by
      cases e : A z with
      | true => exact (free x y z hx hy ap ax ay e).elim
      | false => rfl
    specialize ih (fun r hr => debt r (by simp [hr]))
    unfold drops at *
    simp [List.filter, f, ih]

theorem pair_drops (A : Nat → Bool) (free : Free A)
    (P : List (Nat × Nat)) (w : ∀ p ∈ P, ChargedPair A p) :
    P.length ≤ drops A (expand P) := by
  induction P with
  | nil => simp
  | cons p ps ih =>
    rcases p with ⟨y,z⟩
    obtain ⟨x,hx,hy,ap,ax⟩ := w (y,z) (by simp)
    have miss : A y=true → A z=true → False := free x y z hx hy ap ax
    specialize ih (fun r hr => w r (by simp [hr]))
    unfold drops at *
    cases ey : A y <;> cases ez : A z <;>
      simp [expand,List.filter,ey,ez] <;> first | omega | exact (miss ey ez).elim

/-- Every pair incurs one deletion in addition to the forced labels outside
    the matched endpoints. Positions in the suffix need no justification. -/
theorem endpoint_charge (A : Nat → Bool) (free : Free A)
    (R : List Nat) (P : List (Nat × Nat)) (S U : List Nat)
    (cover : R.Perm (expand P ++ S ++ U))
    (pairs : ∀ p ∈ P, ChargedPair A p)
    (singles : ∀ z ∈ S, Forced A z) : P.length + S.length ≤ drops A R := by
  have h := pair_drops A free P pairs
  have t := singleton_drops A free S singles
  have e := (cover.filter (fun z => !A z)).length_eq
  simp only [List.filter_append,List.length_append] at e
  unfold drops at *
  omega

theorem prune (A : Nat → Bool) (free : Free A)
    (R : List Nat) (P : List (Nat × Nat)) (S U : List Nat)
    (cover : R.Perm (expand P ++ S ++ U))
    (pairs : ∀ p ∈ P, ChargedPair A p)
    (singles : ∀ z ∈ S, Forced A z)
    (budget : Nat) (cap : drops A R ≤ budget) (tooMany : budget < P.length + S.length) : False := by
  have := endpoint_charge A free R P S U cover pairs singles
  omega

#print axioms right_matching
#print axioms cross_injective
#print axioms cross_forces
#print axioms no_double
#print axioms endpoint_charge
#print axioms prune
end EndpointCharge
