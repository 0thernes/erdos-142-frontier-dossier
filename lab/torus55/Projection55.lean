/- SPDX-License-Identifier: Apache-2.0
   Projection of a three-layer free deletion order. No enumeration is assumed.
   Mid x y z means that x is the midpoint of y and z in the base group. -/
import Init

namespace ThreeLayers
variable {H : Type} (Mid : H → H → H → Prop)
abbrev Layer (H : Type) := H → Prop
def sub (a b : Layer H) := ∀ x, a x → b x
def erase (a : Layer H) (x : H) : Layer H := fun y => a y ∧ y ≠ x
def inside (a : Layer H) (x : H) :=
  a x ∧ ∀ y z, a y → a z → Mid x y z → y = z
def gap (a b : Layer H) (x : H) :=
  ∀ y z, a y → b z → Mid x y z → False

/-- The boolean records permission to delete from C. With true initially,
this is ordinary reducibility. Starting false means B is touched before C. -/
inductive Peel : Bool → Layer H → Layer H → Layer H → Prop where
  | done {t a b c} : (∀ x, ¬a x) → (∀ x, ¬b x) → (∀ x, ¬c x) → Peel t a b c
  | left {t a b c x} : inside Mid a x → gap Mid b c x →
      Peel t (erase a x) b c → Peel t a b c
  | right {t a b c x} : inside Mid b x → gap Mid a c x →
      Peel true a (erase b x) c → Peel t a b c
  | hidden {a b c x} : inside Mid c x → gap Mid a b x →
      Peel true a b (erase c x) → Peel true a b c

variable {Mid} {a b c : Layer H} {t : Bool}
theorem swapGap (sym : ∀ x y z, Mid x y z → Mid x z y) {x : H}
    (h : gap Mid a b x) : gap Mid b a x :=
  fun y z hy hz p => h z y hz hy (sym _ _ _ p)

theorem swapLast (sym : ∀ x y z, Mid x y z → Mid x z y)
    (h : Peel Mid t a b c) : Peel Mid true a c b := by
  induction h with
  | done ha hb hc => exact .done ha hc hb
  | left i g _ ih => exact .left i (swapGap sym g) ih
  | right i g _ ih => exact .hidden i g ih
  | hidden i g _ ih => exact .right i g ih

theorem nameFirst (sym : ∀ x y z, Mid x y z → Mid x z y)
    (h : Peel Mid t a b c) : Peel Mid false a b c ∨ Peel Mid false a c b := by
  induction h with
  | done ha hb hc => exact .inl (.done ha hb hc)
  | left i g _ ih =>
    cases ih with
    | inl h => exact .inl (.left i g h)
    | inr h => exact .inr (.left i (swapGap sym g) h)
  | right i g h _ => exact .inl (.right i g h)
  | hidden i g h _ => exact .inr (.right i g (swapLast sym h))

theorem vertical (diag : ∀ x, Mid x x x) (h : Peel Mid t a b c) :
    ∀ z, c z → ¬(a z ∧ b z) := by
  induction h with
  | done _ _ hc => exact fun z hz => False.elim (hc z hz)
  | @left _ _ _ _ x _ g _ ih =>
    intro z hz pair
    exact ih z hz ⟨⟨pair.1, fun e => g z z pair.2 hz (by rw [e]; exact diag x)⟩, pair.2⟩
  | @right _ _ _ _ x _ g _ ih =>
    intro z hz pair
    exact ih z hz ⟨pair.1, pair.2, fun e => g z z pair.1 hz (by rw [e]; exact diag x)⟩
  | @hidden _ _ _ x _ g _ ih =>
    intro z hz pair
    exact ih z ⟨hz, fun e => g z z pair.1 pair.2 (by rw [e]; exact diag x)⟩ pair

variable (Mid)
/-- The branch is allowed to overestimate the gap after two moves.
The code starts relaxing after three. -/
def allow (n : Nat) (t : Bool) (a b : Layer H) (z : H) :=
  (t = true ∨ 3 ≤ n) ∧ gap Mid a b z
def narrow (n : Nat) (t : Bool) (a b other p : Layer H) (x : H) : Layer H :=
  fun z => p z ∧ (allow Mid n t a b z ∨ ∀ y, other y → ¬ Mid x y z)

/-- Every node contains the *initial* hidden layer d, even after hidden moves.
Any early termination can therefore test all fixed-size subsets of its pool. -/
inductive Trace (d : Layer H) : Nat → Bool → Layer H → Layer H → Layer H → Prop where
  | done {n t a b p} : sub d p → (∀ x, ¬a x) → (∀ x, ¬b x) → Trace d n t a b p
  | left {n t a b p x} : sub d p → inside Mid a x →
      Trace d (n+1) t (erase a x) b (narrow Mid n t a b b p x) → Trace d n t a b p
  | right {n t a b p x} : sub d p → inside Mid b x →
      Trace d (n+1) true a (erase b x) (narrow Mid n t a b a p x) → Trace d n t a b p

variable {Mid}
theorem project (h : Peel Mid t a b c) (d : Layer H) (n : Nat) (p : Layer H)
    (covers : sub d p)
    (prior : ∀ z, d z → c z ∨ (t = true ∧ gap Mid a b z)) :
    Trace Mid d n t a b p := by
  induction h generalizing n p with
  | done ha hb _ => exact .done covers ha hb
  | left i g _ ih =>
    refine .left covers i (ih (n+1) _ ?_ ?_)
    · intro z hz
      refine ⟨covers z hz, ?_⟩
      cases prior z hz with
      | inl hc => exact .inr (fun y hy => g y z hy hc)
      | inr old => exact .inl ⟨.inl old.1, old.2⟩
    · intro z hz
      cases prior z hz with
      | inl hc => exact .inl hc
      | inr old => exact .inr ⟨old.1, fun y w hy hw => old.2 y w hy.1 hw⟩
  | right i g _ ih =>
    refine .right covers i (ih (n+1) _ ?_ ?_)
    · intro z hz
      refine ⟨covers z hz, ?_⟩
      cases prior z hz with
      | inl hc => exact .inr (fun y hy => g y z hy hc)
      | inr old => exact .inl ⟨.inl old.1, old.2⟩
    · intro z hz
      cases prior z hz with
      | inl hc => exact .inl hc
      | inr old => exact .inr ⟨rfl, fun y w hy hw => old.2 y w hy hw.1⟩
  | @hidden _ _ _ x i g _ ih =>
    refine ih n p covers ?_
    intro z hz
    cases prior z hz with
    | inl hc =>
      by_cases e : z = x
      · subst z
        exact .inr ⟨rfl, g⟩
      · exact .inl ⟨hc, e⟩
    | inr old => exact .inr old

def initial (a b : Layer H) : Layer H := fun z => ¬(a z ∧ b z)
theorem coverage (sym : ∀ x y z, Mid x y z → Mid x z y)
    (diag : ∀ x, Mid x x x) (h : Peel Mid true a b c) :
    Trace Mid c 0 false a b (initial a b) ∨ Trace Mid b 0 false a c (initial a c) := by
  cases nameFirst sym h with
  | inl h => exact .inl (project h c 0 _ (vertical diag h) (fun _ hz => .inl hz))
  | inr h => exact .inr (project h b 0 _ (vertical diag h) (fun _ hz => .inl hz))

/-- Heredity justifies the terminal greedy test. The selected next
free point need not be the head of a previously exhibited order. -/
theorem hereditary (h : Peel Mid t a b c) (r s u : Layer H)
    (ra : sub r a) (sb : sub s b) (uc : sub u c) : Peel Mid true r s u := by
  induction h generalizing r s u with
  | done ha hb hc =>
    exact .done (fun x hx => ha x (ra x hx)) (fun x hx => hb x (sb x hx))
      (fun x hx => hc x (uc x hx))
  | @left _ _ _ _ x i g _ ih =>
    by_cases e : r x
    · exact .left (x := x) ⟨e,fun y z hy hz => i.2 y z (ra y hy) (ra z hz)⟩
        (fun y z hy hz => g y z (sb y hy) (uc z hz))
        (ih _ _ _ (fun y hy => ⟨ra y hy.1,hy.2⟩) sb uc)
    · exact ih r s u (fun y hy => ⟨ra y hy,fun hxy => e (hxy ▸ hy)⟩) sb uc
  | @right _ _ _ _ x i g _ ih =>
    by_cases e : s x
    · exact .right (x := x) ⟨e,fun y z hy hz => i.2 y z (sb y hy) (sb z hz)⟩
        (fun y z hy hz => g y z (ra y hy) (uc z hz))
        (ih _ _ _ ra (fun y hy => ⟨sb y hy.1,hy.2⟩) uc)
    · exact ih r s u ra (fun y hy => ⟨sb y hy,fun hxy => e (hxy ▸ hy)⟩) uc
  | @hidden _ _ _ x i g _ ih =>
    by_cases e : u x
    · exact .hidden (x := x) ⟨e,fun y z hy hz => i.2 y z (uc y hy) (uc z hz)⟩
        (fun y z hy hz => g y z (ra y hy) (sb z hz))
        (ih _ _ _ ra sb (fun y hy => ⟨uc y hy.1,hy.2⟩))
    · exact ih r s u ra sb (fun y hy => ⟨uc y hy,fun hxy => e (hxy ▸ hy)⟩)

end ThreeLayers
#print axioms ThreeLayers.hereditary
#print axioms ThreeLayers.coverage
