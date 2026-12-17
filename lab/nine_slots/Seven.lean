-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Alexander Stephen Donahue, 2026. Lean 4.35.0, Std only.
import Count
import Double
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000

namespace SlotBound.Lift.Nine
variable {α : Type}

private def mark (a b c : α → Int) (u v : Int) (x : α) :=
  (a x + u*b x, a x + v*c x)

private def save (a b c : α → Int) (z : α × α × α × α × α × α × α) :=
  (a z.1 - 4*b z.1, a z.1 - 4*c z.1, a z.2.1, a z.2.2.1 - 4*b z.2.2.1,
   a z.2.2.2.1, a z.2.2.2.2.1 + c z.2.2.2.2.1, a z.2.2.2.2.2.1,
   a z.2.2.2.2.2.2 - 4*b z.2.2.2.2.2.2)

private theorem initDelta {a b c A B C : Int}
    (p : a-4*b=A-4*B) (q : a-4*c=A-4*C) :
    500*(a-A) = (500)*(a-A) ∧ 500*(b-B) = (125)*(a-A) ∧ 500*(c-C) = (125)*(a-A) := by
  exact ⟨rfl,by omega,by omega⟩

private theorem step0 {a b c A B C x y z X Y Z d : Int}
    (h : 500*(a-A) = (500)*d ∧ 500*(b-B) = (125)*d ∧ 500*(c-C) = (125)*d)
    (p : a+(-5)*b=x+(-5)*y) (q : a+(-5)*c=x+(-5)*z)
    (r : A+(-5)*B=X+(-5)*Y) (s : A+(-5)*C=X+(-5)*Z)
    (word : x=X) :
    500*(x-X) = (0)*d ∧ 500*(y-Y) = (25)*d ∧ 500*(z-Z) = (25)*d := by
  obtain ⟨ha,hb,hc⟩ := h
  exact ⟨by omega,by omega,by omega⟩

private theorem step1 {a b c A B C x y z X Y Z d : Int}
    (h : 500*(a-A) = (0)*d ∧ 500*(b-B) = (25)*d ∧ 500*(c-C) = (25)*d)
    (p : a+(1)*b=x+(1)*y) (q : a+(-4)*c=x+(-4)*z)
    (r : A+(1)*B=X+(1)*Y) (s : A+(-4)*C=X+(-4)*Z)
    (word : x-4*y=X-4*Y) :
    500*(x-X) = (20)*d ∧ 500*(y-Y) = (5)*d ∧ 500*(z-Z) = (30)*d := by
  obtain ⟨ha,hb,hc⟩ := h
  exact ⟨by omega,by omega,by omega⟩

private theorem step2 {a b c A B C x y z X Y Z d : Int}
    (h : 500*(a-A) = (20)*d ∧ 500*(b-B) = (5)*d ∧ 500*(c-C) = (30)*d)
    (p : a+(-5)*b=x+(-5)*y) (q : a+(1)*c=x+(1)*z)
    (r : A+(-5)*B=X+(-5)*Y) (s : A+(1)*C=X+(1)*Z)
    (word : x=X) :
    500*(x-X) = (0)*d ∧ 500*(y-Y) = (1)*d ∧ 500*(z-Z) = (50)*d := by
  obtain ⟨ha,hb,hc⟩ := h
  exact ⟨by omega,by omega,by omega⟩

private theorem step3 {a b c A B C x y z X Y Z d : Int}
    (h : 500*(a-A) = (0)*d ∧ 500*(b-B) = (1)*d ∧ 500*(c-C) = (50)*d)
    (p : a+(-5)*b=x+(-5)*y) (q : a+(-4)*c=x+(-4)*z)
    (r : A+(-5)*B=X+(-5)*Y) (s : A+(-4)*C=X+(-4)*Z)
    (word : x+z=X+Z) :
    500*(x-X) = (-40)*d ∧ 500*(y-Y) = (-7)*d ∧ 500*(z-Z) = (40)*d := by
  obtain ⟨ha,hb,hc⟩ := h
  exact ⟨by omega,by omega,by omega⟩

private theorem step4 {a b c A B C x y z X Y Z d : Int}
    (h : 500*(a-A) = (-40)*d ∧ 500*(b-B) = (-7)*d ∧ 500*(c-C) = (40)*d)
    (p : a+(-4)*b=x+(-4)*y) (q : a+(-5)*c=x+(-5)*z)
    (r : A+(-4)*B=X+(-4)*Y) (s : A+(-5)*C=X+(-5)*Z)
    (word : x=X) :
    500*(x-X) = (0)*d ∧ 500*(y-Y) = (3)*d ∧ 500*(z-Z) = (48)*d := by
  obtain ⟨ha,hb,hc⟩ := h
  exact ⟨by omega,by omega,by omega⟩

private theorem step5 {a b c A B C x y z X Y Z d : Int}
    (h : 500*(a-A) = (0)*d ∧ 500*(b-B) = (3)*d ∧ 500*(c-C) = (48)*d)
    (p : a+(-5)*b=x+(-5)*y) (q : a+(-5)*c=x+(-5)*z)
    (r : A+(-5)*B=X+(-5)*Y) (s : A+(-5)*C=X+(-5)*Z)
    (word : x-4*y=X-4*Y) :
    500*(x-X) = (60)*d ∧ 500*(y-Y) = (15)*d ∧ 500*(z-Z) = (60)*d := by
  obtain ⟨ha,hb,hc⟩ := h
  exact ⟨by omega,by omega,by omega⟩


private theorem zeroDelta {a b c A B C d i j k : Int}
    (h : 500*(a-A)=i*d ∧ 500*(b-B)=j*d ∧ 500*(c-C)=k*d)
    (e : d=0) : a=A ∧ b=B ∧ c=C := by
  rw [e] at h
  simp only [Int.mul_zero] at h
  omega

private theorem readLast {a c A C d : Int}
    (p : 500*(a-A)=60*d) (q : 500*(c-C)=60*d) :
    a-c=A-C ∧ (a=A → d=0) := by omega

private theorem sevenPairs (v : List α) (nv : v.Nodup)
    (a b c : α → Int) (R : List Int) (hr : 0 < R.length)
    (mem : ∀ x ∈ v, a x ∈ R ∧ a x-5*b x ∈ R ∧ a x-5*c x ∈ R ∧
      a x-4*b x ∈ R ∧ a x-4*c x ∈ R ∧ a x+b x ∈ R ∧ a x+c x ∈ R)
    (pin : ∀ x ∈ v, ∀ y ∈ v, a x-c x = a y-c y → a x = a y)
    (uniq : ∀ x ∈ v, ∀ y ∈ v, a x = a y → b x = b y → c x = c y → x = y) :
    v.length^7 ≤ Cpath * R.length^20 := by
  let f := mark a b c
  let D := box R (box R (box R (box R (box R (box R (box R R))))))
  have card : Cpath * (box R R).length^6 * D.length = Cpath * R.length^20 := by
    simp only [D, lenBox, Nat.mul_pow]
    rw [show 20=6+6+1+1+1+1+1+1+1+1 from rfl]
    simp only [Nat.pow_add,Nat.pow_one,Nat.mul_assoc]
  rw [← card]
  apply path7 v nv (box R R) (by rw [lenBox]; exact Nat.mul_pos hr hr)
    (f (-5) (-5)) (f 1 (-4)) (f (-5) 1) (f (-5) (-4)) (f (-4) (-5)) (f (-5) (-5))
    _ _ _ _ _ _ D (save a b c)
  · rintro ⟨z0,z1,z2,z3,z4,z5,z6⟩ ⟨h0,h1,h2,h3,h4,h5,h6,_⟩
    simp only [save,D,memBox]
    exact ⟨(mem _ h0).2.2.2.1,(mem _ h0).2.2.2.2.1,(mem _ h1).1,
      (mem _ h2).2.2.2.1,(mem _ h3).1,(mem _ h4).2.2.2.2.2.2,(mem _ h5).1,(mem _ h6).2.2.2.1⟩
  · rintro ⟨z0,z1,z2,z3,z4,z5,z6⟩ hz ⟨t0,t1,t2,t3,t4,t5,t6⟩ ht eq
    simp only [Walk,f,mark,Prod.mk.injEq] at hz ht
    simp only [save,Prod.mk.injEq] at eq
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,⟨p0,q0⟩,⟨p1,q1⟩,⟨p2,q2⟩,⟨p3,q3⟩,⟨p4,q4⟩,p5,q5⟩ := hz
    obtain ⟨k0,k1,k2,k3,k4,k5,k6,⟨r0,s0⟩,⟨r1,s1⟩,⟨r2,s2⟩,⟨r3,s3⟩,⟨r4,s4⟩,r5,s5⟩ := ht
    obtain ⟨u0,u1,u2,u3,u4,u5,u6,u7⟩ := eq
    have d0 := initDelta u0 u1
    have d1 := step0 d0 p0 q0 r0 s0 u2
    have d2 := step1 d1 p1 q1 r1 s1 u3
    have d3 := step2 d2 p2 q2 r2 s2 u4
    have d4 := step3 d3 p3 q3 r3 s3 u5
    have d5 := step4 d4 p4 q4 r4 s4 u6
    have d6 := step5 d5 p5 q5 r5 s5 u7
    have pin6 := readLast d6.1 d6.2.2
    have zd := pin6.2 (pin _ h6 _ k6 pin6.1)
    obtain ⟨xa0,xb0,xc0⟩ := zeroDelta d0 zd
    obtain ⟨xa1,xb1,xc1⟩ := zeroDelta d1 zd
    obtain ⟨xa2,xb2,xc2⟩ := zeroDelta d2 zd
    obtain ⟨xa3,xb3,xc3⟩ := zeroDelta d3 zd
    obtain ⟨xa4,xb4,xc4⟩ := zeroDelta d4 zd
    obtain ⟨xa5,xb5,xc5⟩ := zeroDelta d5 zd
    obtain ⟨xa6,xb6,xc6⟩ := zeroDelta d6 zd
    simp only [Prod.mk.injEq]
    exact ⟨uniq _ h0 _ k0 xa0 xb0 xc0,
      uniq _ h1 _ k1 xa1 xb1 xc1,
      uniq _ h2 _ k2 xa2 xb2 xc2,
      uniq _ h3 _ k3 xa3 xb3 xc3,
      uniq _ h4 _ k4 xa4 xb4 xc4,
      uniq _ h5 _ k5 xa5 xb5 xc5,
      uniq _ h6 _ k6 xa6 xb6 xc6⟩
  all_goals
    intro x hx
    obtain ⟨_,g1,g2,g3,g4,g5,g6⟩ := mem _ hx
    simp only [f, mark, memBox, Int.neg_mul, Int.one_mul, ← Int.sub_eq_add_neg]
    first | exact ⟨g1,g2⟩ | exact ⟨g5,g4⟩ | exact ⟨g1,g6⟩ | exact ⟨g1,g4⟩ | exact ⟨g3,g2⟩

def loss := 8^7 * Cpath

/-- Only the positive output is used for this estimate. -/
theorem innerSeven : TwoOutputs 3 14 27 loss 1 := by
  intro w nd x b plus _ A hm rows
  let R := sitesOf A 1
  let p (i) := x i + 2*b i
  have len : R.length = A.length := by simp [R, sitesOf]
  have occ (i) (hi : i ∈ w) :
      p i ∈ R ∧ p i - 5*b i ∈ R ∧ p i - 4*b i ∈ R ∧ p i + b i ∈ R := by
    obtain ⟨t,u⟩ := rows i hi 2 (by decide) (by decide) (by decide)
    obtain ⟨r,s⟩ := rows i hi 3 (by decide) (by decide) (by decide)
    exact ⟨t,by rwa [show p i - 5*b i = x i - 3*b i by unfold p; omega],
      by rwa [show p i - 4*b i = x i - 2*b i by unfold p; omega],
      by rwa [show p i + b i = x i + 3*b i by unfold p; omega]⟩
  obtain ⟨z,sz,lz,dz⟩ := heavy p p R R A.length hm len len w
    (fun i hi => (occ _ hi).1) (fun i hi => (occ _ hi).1)
  let v := glue z z p p
  have nv : v.Nodup := ndGlue (nd.sublist sz) (nd.sublist sz) _ _
  have lower : w.length^2 ≤ 8 * A.length * v.length := by
    have h : w.length * z.length ≤ 4*A.length * v.length :=
      grow z z p p _ _ (fun i hi => (dz i hi).1)
    rw [Nat.pow_two]
    apply Nat.le_trans (Nat.mul_le_mul_left _ lz)
    rw [Nat.mul_left_comm w.length 2]
    exact Nat.le_trans (Nat.mul_le_mul_left 2 h) (by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc]; exact Nat.le_refl _)
  have info (j) (hj : j ∈ v) : j.1 ∈ w ∧ j.2 ∈ w ∧ p j.1 = p j.2 :=
    ⟨sz.subset (memGlue.mp hj).1.1, sz.subset (memGlue.mp hj).1.2, (memGlue.mp hj).2⟩
  have recover (i) (hi : i ∈ w) (j) (hj : j ∈ w)
      (eq : p i - b i = p j - b j) : i = j := by
    apply plus _ hi _ hj
    unfold p at eq
    omega
  have bound : v.length^7 ≤ Cpath * R.length^20 := by
    apply sevenPairs v nv (fun j => p j.1) (fun j => b j.1) (fun j => b j.2) R (by rwa [len])
    · intro j hj
      obtain ⟨hi,hk,e⟩ := info _ hj
      obtain ⟨o,t,u,r⟩ := occ _ hi
      obtain ⟨_,tt,uu,rr⟩ := occ _ hk
      rw [← e] at tt uu rr
      exact ⟨o,t,tt,u,uu,r,rr⟩
    · intro j hj k hk eq
      obtain ⟨_,h,e⟩ := info _ hj
      obtain ⟨_,g,f⟩ := info _ hk
      rw [e,f] at eq
      rw [e,f,recover _ h _ g eq]
    · intro j hj k hk ea eb ec
      obtain ⟨hi,hj',e⟩ := info _ hj
      obtain ⟨gi,gk,f⟩ := info _ hk
      exact Prod.ext (recover _ hi _ gi (by rw [ea,eb]))
        (recover _ hj' _ gk (by rw [← e,← f,ea,ec]))
  rw [len] at bound
  calc
    _ = (w.length^2)^7 := Nat.pow_mul _ 2 7
    _ ≤ (8 * A.length * v.length)^7 := Nat.pow_le_pow_left lower _
    _ = (8 * A.length)^7 * v.length^7 := Nat.mul_pow _ _ _
    _ ≤ (8 * A.length)^7 * (Cpath * A.length^20) := Nat.mul_le_mul_left _ bound
    _ = _ := by
      rw [Nat.mul_pow,show 27=7+20 from rfl,Nat.pow_add]
      unfold loss
      ac_rfl

end SlotBound.Lift.Nine
#print axioms SlotBound.Lift.Nine.innerSeven
