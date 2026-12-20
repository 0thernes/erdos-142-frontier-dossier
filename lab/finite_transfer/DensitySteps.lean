/- Scope correction for the universal transition assumptions of drafts 86 and 87.
   Both drafts use this same four-field state. Successful finite paths suffice. -/
namespace Erdos142.DensitySteps

structure State where
  num : Nat
  den : Nat
  hpos : 0 < den
  hle : num ≤ den

def addStep (p q : Nat) (a b : State) : Prop :=
  q * a.num * b.den + p * a.den * b.den ≤ q * b.num * a.den

def mulStep (p q : Nat) (a b : State) : Prop :=
  (q + p) * a.num * b.den ≤ q * b.num * a.den

def oracle (step : State → State → Prop) (v k : Nat) : Prop :=
  ∀ a : State, v ≤ a.den → ∃ b : State, a.den ≤ b.den * k ∧ step a b

/-- The full state is permitted at every volume threshold. -/
theorem no_universal_oracle (p q v k : Nat) (hp : 0 < p) :
    ¬ oracle (addStep p q) v k ∧ ¬ oracle (mulStep p q) v k := by
  let a : State := ⟨v+1,v+1,by omega,Nat.le_refl _⟩
  have stop (b : State) : ¬addStep p q a b ∧ ¬mulStep p q a b := by
    have bound : q * b.num * (v + 1) ≤ q * (v + 1) * b.den := by
      have h := Nat.mul_le_mul_right (v+1) (Nat.mul_le_mul_left q b.hle)
      exact Nat.le_trans h (Nat.le_of_eq (by ac_rfl))
    have hpos : 0 < p * (v + 1) * b.den := Nat.mul_pos (Nat.mul_pos hp (Nat.succ_pos v)) b.hpos
    simp only [addStep, mulStep, a, Nat.add_mul]
    omega
  constructor
  · intro h
    obtain ⟨b, _, hb⟩ := h a (Nat.le_succ _)
    exact (stop b).1 hb
  · intro h
    obtain ⟨b, _, hb⟩ := h a (Nat.le_succ _)
    exact (stop b).2 hb

theorem bohr_add_progress (num den : Nat → Nat) (p q : Nat) :
    ∀ t, (∀ s, s <= t → 0 < den s) →
      (∀ s, s < t → q * num s * den (s + 1) + p * den s * den (s + 1) <= q * num (s + 1) * den s) →
      q * num 0 * den t + t * p * den 0 * den t <= q * num t * den 0
  | 0, _, _ => by simp
  | t + 1, hpos, hstep => by
    have ih := bohr_add_progress num den p q t (fun s hs => hpos s (by omega)) (fun s hs => hstep s (by omega))
    have hst := hstep t (Nat.lt_succ_self t); have hdt : 0 < den t := hpos t (by omega)
    have h1 := Nat.mul_le_mul_right (den (t + 1)) ih
    have h2 := Nat.mul_le_mul_right (den 0) hst
    have hcomb : (q * num 0 * den (t + 1) + (t + 1) * p * den 0 * den (t + 1)) * den t <= (q * num (t + 1) * den 0) * den t := by
      have e1 : (q * num 0 * den t + t * p * den 0 * den t) * den (t + 1) + p * den 0 * den (t + 1) * den t =
                (q * num 0 * den (t + 1) + (t + 1) * p * den 0 * den (t + 1)) * den t := by grind
      have e2 : (q * num t * den 0) * den (t + 1) + p * den 0 * den (t + 1) * den t =
                (q * num t * den (t + 1) + p * den t * den (t + 1)) * den 0 := by grind
      have e3 : q * num (t + 1) * den t * den 0 = (q * num (t + 1) * den 0) * den t := by grind
      omega
    exact Nat.le_of_mul_le_mul_right hcomb hdt

theorem factor_mult_progress (num den : Nat → Nat) (p q : Nat) :
    ∀ t, (∀ s, s <= t → 0 < den s) →
      (∀ s, s < t → (q + p) * num s * den (s + 1) <= q * num (s + 1) * den s) →
      (q + p) ^ t * num 0 * den t <= q ^ t * num t * den 0
  | 0, _, _ => by simp
  | t + 1, hpos, hstep => by
    have ih := factor_mult_progress num den p q t (fun s hs => hpos s (by omega)) (fun s hs => hstep s (by omega))
    have hst := hstep t (Nat.lt_succ_self t); have hdt : 0 < den t := hpos t (by omega)
    have h1 := Nat.mul_le_mul_left (q + p) (Nat.mul_le_mul_right (den (t + 1)) ih)
    have h2 := Nat.mul_le_mul_left (q ^ t) (Nat.mul_le_mul_right (den 0) hst)
    have hL : (q + p) * ((q + p) ^ t * num 0 * den t * den (t + 1)) = ((q + p) ^ (t + 1) * num 0 * den (t + 1)) * den t := by rw [Nat.pow_succ]; grind
    have hM : (q + p) * (q ^ t * num t * den 0 * den (t + 1)) = q ^ t * ((q + p) * num t * den (t + 1) * den 0) := by grind
    have hR : q ^ t * (q * num (t + 1) * den t * den 0) = (q ^ (t + 1) * num (t + 1) * den 0) * den t := by rw [Nat.pow_succ]; grind
    rw [hL, hM] at h1; rw [hR] at h2
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans h1 h2) hdt

theorem additive_path (p q T : Nat) (a : Nat → State)
    (hs : ∀ t, t < T → addStep p q (a t) (a (t+1))) :
    q * (a 0).num + T * p * (a 0).den ≤ q * (a 0).den := by
  have h := bohr_add_progress (fun t => (a t).num) (fun t => (a t).den)
    p q T (fun t _ => (a t).hpos) hs
  apply Nat.le_of_mul_le_mul_right _ (a T).hpos
  rw [Nat.add_mul]
  apply Nat.le_trans h
  have h' := Nat.mul_le_mul_right (a 0).den (Nat.mul_le_mul_left q (a T).hle)
  exact Nat.le_trans h' (Nat.le_of_eq (by ac_rfl))

theorem multiplicative_path (p q T : Nat) (a : Nat → State)
    (hs : ∀ t, t < T → mulStep p q (a t) (a (t+1))) :
    (q+p)^T * (a 0).num ≤ q^T * (a 0).den := by
  have h := factor_mult_progress (fun t => (a t).num) (fun t => (a t).den)
    p q T (fun t _ => (a t).hpos) hs
  apply Nat.le_of_mul_le_mul_right _ (a T).hpos
  apply Nat.le_trans h
  have h' := Nat.mul_le_mul_right (a 0).den (Nat.mul_le_mul_left (q^T) (a T).hle)
  exact Nat.le_trans h' (Nat.le_of_eq (by ac_rfl))

/-- A positive two-step example ends at density one. -/
theorem attainable_steps :
    ∃ a : Nat → State, (a 0).num = 1 ∧ (a 0).den = 4 ∧
    (∀ t, t < 2 → addStep 1 4 (a t) (a (t+1))) ∧
    (∀ t, t < 2 → mulStep 1 1 (a t) (a (t+1))) := by
  let a : Nat → State := fun t =>
    if t = 0 then ⟨1,4,by decide,by decide⟩ else
    if t = 1 then ⟨2,4,by decide,by decide⟩ else ⟨4,4,by decide,by decide⟩
  refine ⟨a, rfl, rfl, ?_, ?_⟩ <;> intro t ht <;>
    have h : t = 0 ∨ t = 1 := by omega
  all_goals rcases h with h|h <;> subst t <;> simp [a, addStep, mulStep]

end Erdos142.DensitySteps
#print axioms Erdos142.DensitySteps.no_universal_oracle
#print axioms Erdos142.DensitySteps.additive_path
#print axioms Erdos142.DensitySteps.multiplicative_path
#print axioms Erdos142.DensitySteps.attainable_steps
