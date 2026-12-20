/- Universal increment premises in the Gemini-assisted drafts for modules
65, 66, 67, 74 and 99. We restate their state fields and specialized
transition requirements, including the resource bounds. The generic
trajectory builders with an arbitrary transition relation are separate. -/

namespace Erdos142.OracleCases

/-- Both increment formulas agree on a state of density one.
The successor may have an arbitrarily large denominator. -/
private theorem full_state {p q d d' a' : Nat} (hd : 0 < d) (hd' : 0 < d')
    (ha' : a' ≤ d') (h : (q + p) * d * d' ≤ q * a' * d) : p = 0 := by
  have hb : q * a' * d ≤ q * d * d' :=
    Nat.le_trans (Nat.mul_le_mul_right d (Nat.mul_le_mul_left q ha'))
      (Nat.le_of_eq (by ac_rfl))
  rw [Nat.add_mul, Nat.add_mul] at h
  by_cases hp : p = 0
  · exact hp
  have hs := Nat.mul_pos (Nat.mul_pos (show 0 < p by omega) hd) hd'
  omega

private theorem stays {k : Nat} (hk : 1 ≤ k) (d : Nat) : d ≤ d * k := by
  simpa using Nat.mul_le_mul_left d hk

/-! ### Quadratic and cubic dimension budgets -/

structure QuadIterState where
  d1 : Nat
  d2 : Nat
  num : Nat
  den : Nat
  hpos : 0 < den
  hle : num ≤ den

def quadOracle (n L_step Q_step R R_min p q : Nat) : Prop :=
  ∀ st : QuadIterState,
    st.d1 + st.d2 + R_min ≤ n →
    ∃ st' : QuadIterState,
      st'.d2 ≤ st.d2 + Q_step ∧
      st'.d1 ≤ st.d1 + L_step + 2 * st.d2 * R ∧
      (q + p) * st.num * st'.den ≤ q * st'.num * st.den

/-- Module 65 uses this premise in both the builder and the final implication. -/
theorem quad_65 (n L_step Q_step R R_min p q : Nat) (h : R_min ≤ n) :
    quadOracle n L_step Q_step R R_min p q ↔ p = 0 := by
  constructor
  · intro oracle
    let a : QuadIterState := ⟨0,0,1,1,by decide,by decide⟩
    obtain ⟨b, _, _, hb⟩ := oracle a (by simpa [a] using h)
    exact full_state (p := p) (q := q) a.hpos b.hpos b.hle hb
  · intro hp a _
    exact ⟨a, by omega, by omega, by simp [hp]⟩

structure CubicIterState where
  d1 : Nat
  d2 : Nat
  d3 : Nat
  num : Nat
  den : Nat
  hpos : 0 < den
  hle : num ≤ den

def cubicOracle (n L1 Q2 Q3 C_reg K D R_q R_min : Nat)
    (gain : CubicIterState → CubicIterState → Prop) : Prop :=
  ∀ st : CubicIterState,
    st.d1 + st.d2 + st.d3 + R_min ≤ n →
    ∃ st' : CubicIterState,
      st'.d3 ≤ st.d3 + Q3 ∧
      st'.d2 ≤ st.d2 + Q2 + C_reg * (st.d3 + K) ^ D ∧
      st'.d1 ≤ st.d1 + L1 + 2 * st.d2 * R_q ∧
      gain st st'

theorem cubic_66 (n L1 Q2 Q3 C_reg K D R_q R_min p q : Nat) (h : R_min ≤ n) :
    (cubicOracle n L1 Q2 Q3 C_reg K D R_q R_min
      (fun st st' => (q + p) * st.num * st'.den ≤ q * st'.num * st.den) ↔ p = 0) ∧
    (cubicOracle n L1 Q2 Q3 C_reg K D R_q R_min
      (fun st st' => (q * st.num + p * st.den) * st'.den ≤ q * st'.num * st.den) ↔ p = 0) := by
  let a : CubicIterState := ⟨0,0,0,1,1,by decide,by decide⟩
  constructor
  · constructor
    · intro oracle
      obtain ⟨b, _, _, _, hb⟩ := oracle a (by simpa [a] using h)
      exact full_state (p := p) (q := q) a.hpos b.hpos b.hle hb
    · intro hp st _
      exact ⟨st, by omega, by omega, by omega, by simp [hp]⟩
  · constructor
    · intro oracle
      obtain ⟨b, _, _, _, hb⟩ := oracle a (by simpa [a] using h)
      apply full_state (p := p) (q := q) a.hpos b.hpos b.hle
      rw [Nat.add_mul]
      exact hb
    · intro hp st _
      exact ⟨st, by omega, by omega, by omega, by simp [hp]⟩

/-! ### Volume thresholds -/

structure NilBohrIterState where
  num : Nat
  den : Nat
  hpos : 0 < den
  hle : num ≤ den

theorem nil_bohr_67 (K V_min p q : Nat) (hK : 1 ≤ K) :
    ((∀ st : NilBohrIterState, V_min ≤ st.den →
       ∃ st' : NilBohrIterState, st.den ≤ st'.den * K ∧
         (q * st.num + p * st.den) * st'.den ≤ q * st'.num * st.den) ↔ p = 0) ∧
    ((∀ st : NilBohrIterState, V_min ≤ st.den →
       ∃ st' : NilBohrIterState, st.den ≤ st'.den * K ∧
         (q + p) * st.num * st'.den ≤ q * st'.num * st.den) ↔ p = 0) := by
  let a : NilBohrIterState := ⟨V_min+1,V_min+1,Nat.succ_pos _,Nat.le_refl _⟩
  constructor
  · constructor
    · intro oracle
      obtain ⟨b, _, hb⟩ := oracle a (Nat.le_succ _)
      apply full_state (p := p) (q := q) a.hpos b.hpos b.hle
      rw [Nat.add_mul]
      exact hb
    · intro hp st _
      exact ⟨st, stays hK _, by simp [hp]⟩
  · constructor
    · intro oracle
      obtain ⟨b, _, hb⟩ := oracle a (Nat.le_succ _)
      exact full_state (p := p) (q := q) a.hpos b.hpos b.hle hb
    · intro hp st _
      exact ⟨st, stays hK _, by simp [hp]⟩

structure KMState where
  num : Nat
  den : Nat
  hpos : 0 < den
  hle : num ≤ den

theorem compression_74 (M C V_min p q : Nat) (hM : 1 ≤ M) :
    (∀ st : KMState, V_min ≤ st.den →
      ∃ st' : KMState, st.den ≤ st'.den * M ^ C ∧
        (q + p) * st.num * st'.den ≤ q * st'.num * st.den) ↔ p = 0 := by
  constructor
  · intro oracle
    let a : KMState := ⟨V_min+1,V_min+1,Nat.succ_pos _,Nat.le_refl _⟩
    obtain ⟨b, _, hb⟩ := oracle a (Nat.le_succ _)
    exact full_state (p := p) (q := q) a.hpos b.hpos b.hle hb
  · intro hp st _
    exact ⟨st, stays (Nat.one_le_pow C M hM) _, by simp [hp]⟩

structure NilBohrFactor where
  num : Nat
  den : Nat
  err : Nat
  hpos : 0 < den
  hle : num ≤ den
  herr : err ≤ den

theorem factor_99 (K V_min p q : Nat) (hK : 1 ≤ K) :
    (∀ st : NilBohrFactor, V_min ≤ st.den →
      ∃ st' : NilBohrFactor, st.den ≤ st'.den * K ∧
        (q + p) * st.num * st'.den ≤ q * st'.num * st.den) ↔ p = 0 := by
  constructor
  · intro oracle
    let a : NilBohrFactor :=
      ⟨V_min+1,V_min+1,0,Nat.succ_pos _,Nat.le_refl _,Nat.zero_le _⟩
    obtain ⟨b, _, hb⟩ := oracle a (Nat.le_succ _)
    exact full_state (p := p) (q := q) a.hpos b.hpos b.hle hb
  · intro hp st _
    exact ⟨st, stays hK _, by simp [hp]⟩

end Erdos142.OracleCases

#print axioms Erdos142.OracleCases.quad_65
#print axioms Erdos142.OracleCases.cubic_66
#print axioms Erdos142.OracleCases.nil_bohr_67
#print axioms Erdos142.OracleCases.compression_74
#print axioms Erdos142.OracleCases.factor_99
