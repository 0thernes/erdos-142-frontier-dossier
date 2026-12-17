/-!
Classification of vertical shears carrying right progressions in H₅ to additive
progressions in (Fin 5)³. The only import is Lean's default Init.
-/
namespace H5Shear

abbrev K := Fin 5
abbrev P := K × K × K
abbrev Correction := K → K → K

def mul (p g : P) : P :=
  (p.1 + g.1, p.2.1 + g.2.1, p.2.2 + g.2.2 + p.1 * g.2.1)

def add (p d : P) : P :=
  (p.1 + d.1, p.2.1 + d.2.1, p.2.2 + d.2.2)

def step (p g : P) : Nat → P
  | 0 => p
  | i + 1 => mul (step p g i) g

def shear (f : Correction) (p : P) : P :=
  (p.1, p.2.1, p.2.2 + f p.1 p.2.1)

theorem inverse (f : Correction) (p : P) :
    shear (fun x y => - f x y) (shear f p) = p ∧
    shear f (shear (fun x y => - f x y) p) = p := by
  rcases p with ⟨x, y, z⟩
  simp [shear]
  <;> grind

def Straight (f : Correction) : Prop :=
  ∀ p g : P, ∃ d : P, ∀ n : Nat,
    shear f (step p g (n + 1)) = add (shear f (step p g n)) d

def StraightFour (f : Correction) : Prop :=
  ∀ p g : P, g ≠ (0, 0, 0) → ∃ d : P, ∀ n : Nat, n < 3 →
    shear f (step p g (n + 1)) = add (shear f (step p g n)) d

def form (a b c : K) : Correction := fun x y => 2*x*y + a*x + b*y + c

def direction (a b : K) (p g : P) : P :=
  let x := p.1
  let y := p.2.1
  let u := g.1
  let v := g.2.1
  (u, v, g.2.2 + 2*u*v + 3*x*v + 2*y*u + a*u + b*v)

theorem one_step (a b c : K) (p g : P) :
    shear (form a b c) (mul p g) = add (shear (form a b c) p) (direction a b p g) := by
  simp only [shear, form, direction, mul, add, Prod.mk.injEq, true_and]
  grind

theorem invariant (a b : K) (p g : P) (n : Nat) :
    direction a b (step p g n) g = direction a b p g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [step, ← ih]
    simp only [mul, direction, Prod.mk.injEq, true_and]
    grind

theorem straight_form (a b c : K) : Straight (form a b c) := by
  intro p g
  refine ⟨direction a b p g, fun n => ?_⟩
  rw [step, one_step, invariant]

theorem four_of_straight {f : Correction} (h : Straight f) : StraightFour f := by
  intro p g _
  obtain ⟨d, hd⟩ := h p g
  exact ⟨d, fun n _ => hd n⟩

def remainder (f : Correction) : Correction := fun x y => f x y - 2*x*y

def Jensen (r : Correction) : Prop :=
  ∀ x y u v, r x y + r (x+u+u) (y+v+v) = r (x+u) (y+v) + r (x+u) (y+v)

theorem cancel_terms (x y u v r s t d : K)
    (h₀ : x*v + s = r + d) (h₁ : x*v + (x+u)*v + t = x*v + s + d) :
    r - 2*x*y + (t - 2*(x+u+u)*(y+v+v)) =
    s - 2*(x+u)*(y+v) + (s - 2*(x+u)*(y+v)) := by
  grind

theorem jensen_of_four {f : Correction} (h : StraightFour f) : Jensen (remainder f) := by
  intro x y u v
  by_cases e : (u, v, (0 : K)) = ((0 : K), (0 : K), (0 : K))
  · simp only [Prod.mk.injEq] at e
    simp only [e.1, e.2.1, Fin.add_zero]
  obtain ⟨d, hd⟩ := h (x, y, 0) (u, v, 0) e
  have h0 := congrArg (fun p : P => p.2.2) (hd 0 (by decide))
  have h1 := congrArg (fun p : P => p.2.2) (hd 1 (by decide))
  simp only [step, mul, add, shear, Fin.add_zero, Fin.zero_add] at h0 h1
  exact cancel_terms x y u v _ _ _ d.2.2 h0 h1

theorem affine_add {r : Correction} (h : Jensen r) (x y u v : K) :
    r x y + r u v = r (x+u) (y+v) + r 0 0 := by
  let m := 3*(u-x)
  let n := 3*(v-y)
  have h₁ := h x y m n
  have h₂ := h 0 0 (x+m) (y+n)
  rw [show x+m+m = u by unfold m; grind, show y+n+n = v by unfold n; grind] at h₁
  rw [Fin.zero_add, Fin.zero_add, show x+m+(x+m) = x+u by unfold m; grind,
      show y+n+(y+n) = y+v by unfold n; grind] at h₂
  grind

theorem cyclic (s : K → K) (hs : ∀ i, s i + s 1 = s (i+1) + s 0) (x : K) :
    s x = (s 1 - s 0) * x + s 0 := by
  have e₁ : s 1 + s 1 = s 2 + s 0 := hs 1
  have e₂ : s 2 + s 1 = s 3 + s 0 := hs 2
  have e₃ : s 3 + s 1 = s 4 + s 0 := hs 3
  have hx : ∀ i : K, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  rcases hx x with rfl | rfl | rfl | rfl | rfl <;> grind

theorem affine (r : Correction) (h : Jensen r) (x y : K) :
    r x y = (r 1 0 - r 0 0)*x + (r 0 1 - r 0 0)*y + r 0 0 := by
  have xval := cyclic (fun i => r i 0) (fun i => affine_add h i 0 1 0) x
  have yval := cyclic (fun i => r 0 i) (fun i => affine_add h 0 i 0 1) y
  have both := affine_add h x 0 0 y
  rw [Fin.add_zero, Fin.zero_add] at both
  grind

theorem classify_four (f : Correction) :
    StraightFour f ↔ ∃ a b c : K, ∀ x y, f x y = form a b c x y := by
  constructor
  · intro h
    let r := remainder f
    refine ⟨r 1 0 - r 0 0, r 0 1 - r 0 0, r 0 0, fun x y => ?_⟩
    have e := affine r (jensen_of_four h) x y
    change f x y - 2*x*y = _ at e
    unfold form
    grind
  · rintro ⟨a, b, c, e⟩
    rw [show f = form a b c from funext (fun x => funext (e x))]
    exact four_of_straight (straight_form a b c)

theorem classify (f : Correction) :
    Straight f ↔ ∃ a b c : K, ∀ x y, f x y = form a b c x y := by
  constructor
  · exact fun h => (classify_four f).mp (four_of_straight h)
  · rintro ⟨a, b, c, e⟩
    rw [show f = form a b c from funext (fun x => funext (e x))]
    exact straight_form a b c

theorem unique_parameters {a b c d e t : K} (h : form a b c = form d e t) :
    a = d ∧ b = e ∧ c = t := by
  have h0 := congrFun (congrFun h 0) 0
  have hx := congrFun (congrFun h 1) 0
  have hy := congrFun (congrFun h 0) 1
  unfold form at h0 hx hy
  grind

def origin : P := (0, 0, 0)
def delta : P := (1, 1, 0)

theorem powers :
    step origin delta 1 = (1, 1, 0) ∧ step origin delta 2 = (2, 2, 1) ∧
    step origin delta 3 = (3, 3, 3) := by decide +kernel

theorem identity_fails : ¬ StraightFour (fun _ _ => 0) := by
  intro h
  obtain ⟨d, hd⟩ := h origin delta (by decide)
  have h₀ := congrArg (fun p : P => p.2.2) (hd 0 (by decide))
  have h₁ := congrArg (fun p : P => p.2.2) (hd 1 (by decide))
  change (0 : K) = 0 + d.2.2 at h₀
  change (1 : K) = 0 + d.2.2 at h₁
  grind

#print axioms inverse
#print axioms classify_four
#print axioms classify
#print axioms unique_parameters
#print axioms powers
#print axioms identity_fails

end H5Shear
