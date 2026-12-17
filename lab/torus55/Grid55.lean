/- SPDX-License-Identifier: Apache-2.0
   Affine-plane arithmetic only. The finite three-fibre exclusion is an input.
   Rows a b c / d e f / g h i are the labels in F₃². -/
import Init

namespace Grid55
def Legal (x y z : Nat) : Prop :=
  x ≤ 17 ∨ y ≤ 17 ∨ z ≤ 17 ∨ (x = 18 ∧ y = 18 ∧ z = 18)

theorem fromPeak (a b c d e f g h i : Nat) (peak : a = 19)
    (cb : b ≤ 19) (cc : c ≤ 19) (cd : d ≤ 19) (ce : e ≤ 19)
    (cf : f ≤ 19) (cg : g ≤ 19) (ch : h ≤ 19) (ci : i ≤ 19)
    (r1 : Legal a b c) (r2 : Legal d e f) (r3 : Legal g h i)
    (c1 : Legal a d g) (c2 : Legal b e h) (c3 : Legal c f i)
    (p1 : Legal a e i) (p2 : Legal b f g) (p3 : Legal c d h)
    (m1 : Legal a f h) (m2 : Legal b d i) (m3 : Legal c e g) :
    a+b+c+d+e+f+g+h+i ≤ 161 ∧
    (a+b+c+d+e+f+g+h+i = 161 →
      (b = 17 ∨ b = 19) ∧ (c = 17 ∨ c = 19) ∧ (d = 17 ∨ d = 19) ∧
      (e = 17 ∨ e = 19) ∧ (f = 17 ∨ f = 19) ∧ (g = 17 ∨ g = 19) ∧
      (h = 17 ∨ h = 19) ∧ (i = 17 ∨ i = 19)) := by
  have pair (x y : Nat) (ok : Legal a x y) : x ≤ 17 ∨ y ≤ 17 := by
    unfold Legal at ok
    omega
  have q1 := pair _ _ r1
  have q2 := pair _ _ c1
  have q3 := pair _ _ p1
  have q4 := pair _ _ m1
  clear r1 c1 p1 m1 pair
  by_cases small : a+b+c+d+e+f+g+h+i < 161
  · exact ⟨by omega, fun e => by omega⟩
  cases q1 <;> cases q2 <;> cases q3 <;> cases q4
  · unfold Legal at r3
    omega
  · unfold Legal at c3
    omega
  · unfold Legal at m3
    omega
  · unfold Legal at m3
    omega
  · unfold Legal at p3
    omega
  · unfold Legal at c3
    omega
  · unfold Legal at p3
    omega
  · unfold Legal at r2
    omega
  · unfold Legal at r3
    omega
  · unfold Legal at p2
    omega
  · unfold Legal at c2
    omega
  · unfold Legal at p2
    omega
  · unfold Legal at m2
    omega
  · unfold Legal at m2
    omega
  · unfold Legal at c2
    omega
  · unfold Legal at r2
    omega

theorem rot {x y z : Nat} (h : Legal x y z) : Legal y z x := by
  unfold Legal at *
  omega

/-- The only way to reach 162 is nine 18s. At 161 with a peak all
sizes are 17 or 19, hence four 19s and five 17s by the sum. -/
theorem rigidity (a b c d e f g h i : Nat) (ca : a ≤ 19)
    (cb : b ≤ 19) (cc : c ≤ 19) (cd : d ≤ 19) (ce : e ≤ 19)
    (cf : f ≤ 19) (cg : g ≤ 19) (ch : h ≤ 19) (ci : i ≤ 19)
    (r1 : Legal a b c) (r2 : Legal d e f) (r3 : Legal g h i)
    (c1 : Legal a d g) (c2 : Legal b e h) (c3 : Legal c f i)
    (p1 : Legal a e i) (p2 : Legal b f g) (p3 : Legal c d h)
    (m1 : Legal a f h) (m2 : Legal b d i) (m3 : Legal c e g) :
    a+b+c+d+e+f+g+h+i ≤ 162 ∧
    (162 ≤ a+b+c+d+e+f+g+h+i →
      a = 18 ∧ b = 18 ∧ c = 18 ∧ d = 18 ∧ e = 18 ∧ f = 18 ∧ g = 18 ∧ h = 18 ∧ i = 18) ∧
    (a+b+c+d+e+f+g+h+i = 161 → (a = 19 ∨ b = 19 ∨ c = 19 ∨ d = 19 ∨
      e = 19 ∨ f = 19 ∨ g = 19 ∨ h = 19 ∨ i = 19) →
      (a = 17 ∨ a = 19) ∧ (b = 17 ∨ b = 19) ∧ (c = 17 ∨ c = 19) ∧
      (d = 17 ∨ d = 19) ∧ (e = 17 ∨ e = 19) ∧ (f = 17 ∨ f = 19) ∧
      (g = 17 ∨ g = 19) ∧ (h = 17 ∨ h = 19) ∧ (i = 17 ∨ i = 19)) := by
  by_cases ha : a = 19
  · have bound := fromPeak a b c d e f g h i ha cb cc cd ce cf cg ch ci
      r1 r2 r3 c1 c2 c3
      p1 p2 p3 m1 m2 m3
    refine ⟨by omega, fun htot => by omega, ?_⟩
    intro eq _
    have sizes := bound.2 (by omega)
    exact ⟨.inr ha, sizes⟩
  by_cases hb : b = 19
  · have bound := fromPeak b c a e f d h i g hb cc ca ce cf cd ch ci cg
      (rot r1) (rot r2) (rot r3) c2 c3 c1
      p2 p3 p1 m2 m3 m1
    refine ⟨by omega, fun htot => by omega, ?_⟩
    intro eq _
    have sizes := bound.2 (by omega)
    obtain ⟨w1,w2,w3,w4,w5,w6,w7,w8⟩ := sizes
    exact ⟨w2, .inr hb, w1, w5, w3, w4, w8, w6, w7⟩
  by_cases hc : c = 19
  · have bound := fromPeak c a b f d e i g h hc ca cb cf cd ce ci cg ch
      (rot (rot r1)) (rot (rot r2)) (rot (rot r3)) c3 c1 c2
      p3 p1 p2 m3 m1 m2
    refine ⟨by omega, fun htot => by omega, ?_⟩
    intro eq _
    have sizes := bound.2 (by omega)
    obtain ⟨w1,w2,w3,w4,w5,w6,w7,w8⟩ := sizes
    exact ⟨w1, w2, .inr hc, w4, w5, w3, w7, w8, w6⟩
  by_cases hd : d = 19
  · have bound := fromPeak d e f g h i a b c hd ce cf cg ch ci ca cb cc
      r2 r3 r1 (rot c1) (rot c2) (rot c3)
      (rot p3) (rot p1) (rot p2) (rot m2) (rot m3) (rot m1)
    refine ⟨by omega, fun htot => by omega, ?_⟩
    intro eq _
    have sizes := bound.2 (by omega)
    obtain ⟨w1,w2,w3,w4,w5,w6,w7,w8⟩ := sizes
    exact ⟨w6, w7, w8, .inr hd, w1, w2, w3, w4, w5⟩
  by_cases he : e = 19
  · have bound := fromPeak e f d h i g b c a he cf cd ch ci cg cb cc ca
      (rot r2) (rot r3) (rot r1) (rot c2) (rot c3) (rot c1)
      (rot p1) (rot p2) (rot p3) (rot m3) (rot m1) (rot m2)
    refine ⟨by omega, fun htot => by omega, ?_⟩
    intro eq _
    have sizes := bound.2 (by omega)
    obtain ⟨w1,w2,w3,w4,w5,w6,w7,w8⟩ := sizes
    exact ⟨w8, w6, w7, w2, .inr he, w1, w5, w3, w4⟩
  by_cases hf : f = 19
  · have bound := fromPeak f d e i g h c a b hf cd ce ci cg ch cc ca cb
      (rot (rot r2)) (rot (rot r3)) (rot (rot r1)) (rot c3) (rot c1) (rot c2)
      (rot p2) (rot p3) (rot p1) (rot m1) (rot m2) (rot m3)
    refine ⟨by omega, fun htot => by omega, ?_⟩
    intro eq _
    have sizes := bound.2 (by omega)
    obtain ⟨w1,w2,w3,w4,w5,w6,w7,w8⟩ := sizes
    exact ⟨w7, w8, w6, w1, w2, .inr hf, w4, w5, w3⟩
  by_cases hg : g = 19
  · have bound := fromPeak g h i a b c d e f hg ch ci ca cb cc cd ce cf
      r3 r1 r2 (rot (rot c1)) (rot (rot c2)) (rot (rot c3))
      (rot (rot p2)) (rot (rot p3)) (rot (rot p1)) (rot (rot m3)) (rot (rot m1)) (rot (rot m2))
    refine ⟨by omega, fun htot => by omega, ?_⟩
    intro eq _
    have sizes := bound.2 (by omega)
    obtain ⟨w1,w2,w3,w4,w5,w6,w7,w8⟩ := sizes
    exact ⟨w3, w4, w5, w6, w7, w8, .inr hg, w1, w2⟩
  by_cases hh : h = 19
  · have bound := fromPeak h i g b c a e f d hh ci cg cb cc ca ce cf cd
      (rot r3) (rot r1) (rot r2) (rot (rot c2)) (rot (rot c3)) (rot (rot c1))
      (rot (rot p3)) (rot (rot p1)) (rot (rot p2)) (rot (rot m1)) (rot (rot m2)) (rot (rot m3))
    refine ⟨by omega, fun htot => by omega, ?_⟩
    intro eq _
    have sizes := bound.2 (by omega)
    obtain ⟨w1,w2,w3,w4,w5,w6,w7,w8⟩ := sizes
    exact ⟨w5, w3, w4, w8, w6, w7, w2, .inr hh, w1⟩
  by_cases hi : i = 19
  · have bound := fromPeak i g h c a b f d e hi cg ch cc ca cb cf cd ce
      (rot (rot r3)) (rot (rot r1)) (rot (rot r2)) (rot (rot c3)) (rot (rot c1)) (rot (rot c2))
      (rot (rot p1)) (rot (rot p2)) (rot (rot p3)) (rot (rot m2)) (rot (rot m3)) (rot (rot m1))
    refine ⟨by omega, fun htot => by omega, ?_⟩
    intro eq _
    have sizes := bound.2 (by omega)
    obtain ⟨w1,w2,w3,w4,w5,w6,w7,w8⟩ := sizes
    exact ⟨w4, w5, w3, w7, w8, w6, w1, w2, .inr hi⟩
  exact ⟨by omega, fun ht => by omega, fun _ peak => by omega⟩

end Grid55
#print axioms Grid55.rigidity
