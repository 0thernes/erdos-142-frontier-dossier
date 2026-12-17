import Shear

namespace H5Shear

def scale (t : K) (d : P) : P := (t*d.1, t*d.2.1, t*d.2.2)

/-- The four images lie on a common line, without specifying an order. -/
def LineFour (f : Correction) : Prop :=
  ∀ p g : P, g ≠ (0, 0, 0) → ∃ d : P, ∀ n : Nat, n < 4 →
    ∃ t : K, shear f (step p g n) = add (shear f p) (scale t d)

theorem line_of_straight {f : Correction} (h : Straight f) : LineFour f := by
  intro p g _
  obtain ⟨d, hd⟩ := h p g
  refine ⟨d, ?_⟩
  intro n _
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    simp only [step, add, scale]
    grind
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih (by omega)
    refine ⟨t+1, ?_⟩
    rw [hd, ht]
    simp only [add, scale, Prod.mk.injEq]
    grind

private theorem parameter (x u t s d : K) (hu : u ≠ 0)
    (ht : x + u = x + t*d) (hs : x + u + u = x + s*d) : s = t+t := by
  have h : ∀ t s d : K, t*d ≠ 0 → t*d + t*d = s*d → s = t+t := by decide +kernel
  apply h t s d <;> grind

private theorem third_coordinate (z u t s d : K)
    (ht : z = u + t*d) (hs : s = t+t) : u + s*d = z + t*d := by grind

theorem jensen_of_line {f : Correction} (h : LineFour f) : Jensen (remainder f) := by
  intro x y u v
  by_cases e : (u, v, (0 : K)) = ((0 : K), (0 : K), (0 : K))
  · simp only [Prod.mk.injEq] at e
    simp only [e.1, e.2.1, Fin.add_zero]
  obtain ⟨d, hd⟩ := h (x, y, 0) (u, v, 0) e
  obtain ⟨t, ht⟩ := hd 1 (by decide)
  obtain ⟨s, hs⟩ := hd 2 (by decide)
  simp only [step, shear, mul, add, scale, Prod.mk.injEq, Fin.zero_add, Fin.add_zero] at ht hs
  have he : s = t+t := by
    by_cases hu : u = 0
    · have hv : v ≠ 0 := fun hv => e (by rw [hu, hv])
      exact parameter y v t s d.2.1 hv ht.2.1 hs.2.1
    · exact parameter x u t s d.1 hu ht.1 hs.1
  have hz := hs.2.2.trans (third_coordinate _ _ t s d.2.2 ht.2.2 he)
  exact cancel_terms x y u v _ _ _ (t*d.2.2) ht.2.2 hz

theorem classify_line (f : Correction) :
    LineFour f ↔ ∃ a b c : K, ∀ x y, f x y = form a b c x y := by
  constructor
  · intro h
    let r := remainder f
    refine ⟨r 1 0 - r 0 0, r 0 1 - r 0 0, r 0 0, fun x y => ?_⟩
    have e := affine r (jensen_of_line h) x y
    change f x y - 2*x*y = _ at e
    unfold form
    grind
  · exact fun e => line_of_straight ((classify f).mpr e)

theorem identity_noncollinear :
    ¬ ∃ d : P, ∀ n : Nat, n < 4 → ∃ t : K, step origin delta n = scale t d := by
  rintro ⟨d, hd⟩
  obtain ⟨t, ht⟩ := hd 1 (by decide)
  obtain ⟨s, hs⟩ := hd 2 (by decide)
  rw [powers.1] at ht
  rw [powers.2.1] at hs
  simp only [scale, Prod.mk.injEq] at ht hs
  have e : ∀ a b c : K, (1 : K) = a*b → (0 : K) = a*c → c = 0 := by decide +kernel
  have z := hs.2.2
  rw [e t d.1 d.2.2 ht.1 ht.2.2] at z
  grind

def indexed (i : Fin 125) : Correction :=
  form ⟨i.val / 25, by omega⟩ ⟨i.val / 5 % 5, by omega⟩ ⟨i.val % 5, by omega⟩

theorem exactly_125 :
    (∀ i : Fin 125, LineFour (indexed i)) ∧
    (∀ i j, indexed i = indexed j → i = j) ∧
    (∀ f, LineFour f → ∃ i, indexed i = f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    apply (classify_line _).mpr
    exact ⟨⟨i.val / 25, by omega⟩, ⟨i.val / 5 % 5, by omega⟩, ⟨i.val % 5, by omega⟩,
        fun _ _ => rfl⟩
  · intro i j hij
    unfold indexed at hij
    obtain ⟨e₁, e₂, e₃⟩ := unique_parameters hij
    have h₁ := congrArg Fin.val e₁
    have h₂ := congrArg Fin.val e₂
    have h₃ := congrArg Fin.val e₃
    apply Fin.ext
    dsimp only at h₁ h₂ h₃
    omega
  · intro f h
    obtain ⟨a, b, c, e⟩ := (classify_line _).mp h
    refine ⟨⟨25*a.val + 5*b.val + c.val, by omega⟩, ?_⟩
    rw [show f = form a b c from funext (fun x => funext (e x))]
    unfold indexed
    congr 1 <;> apply Fin.ext <;> dsimp only <;> omega

/-- Every additive direction is realized from each base point, exactly once. -/
theorem direction_bijection (a b : K) (p : P) :
    (∀ d : P, ∃ g : P, direction a b p g = d) ∧
    (∀ g h : P, direction a b p g = direction a b p h → g = h) := by
  constructor
  · rintro ⟨u, v, w⟩
    refine ⟨(u, v, w - (direction a b p (u, v, 0)).2.2), ?_⟩
    simp only [direction, Prod.mk.injEq, true_and]
    grind
  · rintro ⟨u, v, w⟩ ⟨x, y, z⟩ h
    simp only [direction, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, he⟩ := h
    have : w = z := by grind
    rw [this]

#print axioms exactly_125
#print axioms direction_bijection
#print axioms classify_line
#print axioms identity_noncollinear

end H5Shear
