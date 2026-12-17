-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Alexander Stephen Donahue, 2026. Lean 4.35.0, Std only.
import Signed
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

namespace SlotBound.Lift.Nine
variable {α β γ : Type}

def Cpath : Nat := 2^33

/-- Seven vertices with six prescribed consecutive label equalities.
    Vertices may repeat. -/
def Walk (v : List α) (f0 f1 f2 f3 f4 f5 : α → β)
    (z : α × α × α × α × α × α × α) : Prop :=
  z.1 ∈ v ∧ z.2.1 ∈ v ∧ z.2.2.1 ∈ v ∧ z.2.2.2.1 ∈ v ∧
  z.2.2.2.2.1 ∈ v ∧ z.2.2.2.2.2.1 ∈ v ∧ z.2.2.2.2.2.2 ∈ v ∧
  f0 z.1 = f0 z.2.1 ∧ f1 z.2.1 = f1 z.2.2.1 ∧
  f2 z.2.2.1 = f2 z.2.2.2.1 ∧ f3 z.2.2.2.1 = f3 z.2.2.2.2.1 ∧
  f4 z.2.2.2.2.1 = f4 z.2.2.2.2.2.1 ∧ f5 z.2.2.2.2.2.1 = f5 z.2.2.2.2.2.2

/-- On the i-th pass, at least half the vertices survive. Each survivor
    has many neighbors of the prescribed color among the survivors. -/
private theorem peel [DecidableEq β] {v t : List α} {i : Nat}
    (s : t.Sublist v) (l : v.length ≤ 2^i * t.length)
    {R : List β} (hm : 0 < R.length) {f : α → β} (mem : ∀ x ∈ v, f x ∈ R) :
    ∃ z : List α, z.Sublist t ∧ v.length ≤ 2^(i+1) * z.length ∧
      ∀ x ∈ z, v.length ≤ (2^(i+2)*R.length) * (part z f (f x)).length := by
  have valid (x) (hx : x ∈ t) : f x ∈ R := mem x (s.subset hx)
  obtain ⟨z,sz,lz,dz⟩ := heavy f f R R R.length hm rfl rfl t valid valid
  refine ⟨z,sz,?_,?_⟩
  · rw [Nat.pow_succ, Nat.mul_assoc]
    exact Nat.le_trans l (Nat.mul_le_mul_left _ lz)
  · intro x hx
    rw [Nat.pow_add, Nat.mul_assoc (2^i) (2^2), Nat.mul_assoc (2^i)]
    exact Nat.le_trans l (Nat.mul_le_mul_left _ (dz x hx).1)

/-- Prepend one more vertex to a suffix of the walk. -/
private theorem prepend [DecidableEq β] {n c m i k : Nat}
    {z : List α} (nz : z.Nodup) {f : α → β}
    (deg : ∀ x ∈ z, n ≤ (2^k*m) * (part z f (f x)).length)
    {xs : List γ} (nx : xs.Nodup) (low : n^(i+1) ≤ 2^c * m^i * xs.length)
    (first : γ → α) (inside : ∀ x ∈ xs, first x ∈ z) :
    ∃ ys : List (α × γ), ys.Nodup ∧
      n^(i+1+1) ≤ 2^(c+k) * m^(i+1) * ys.length ∧
      ∀ y ∈ ys, y.1 ∈ z ∧ y.2 ∈ xs ∧ f y.1 = f (first y.2) := by
  let g (x : γ) := f (first x)
  let ps := glue xs z g f
  let flip (p : γ × α) := (p.2,p.1)
  have nd : ps.Nodup := ndGlue nx nz _ _
  have grow' : n * xs.length ≤ 2^k*m * ps.length :=
    grow xs z g f n _ (fun x hx => deg _ (inside x hx))
  refine ⟨ps.map flip, nodupImage nd _ ?_, ?_, ?_⟩
  · rintro ⟨x,y⟩ _ ⟨x',y'⟩ _ e
    obtain ⟨ey,ex⟩ := Prod.mk.inj e
    exact Prod.ext ex ey
  · rw [List.length_map, Nat.pow_succ n (i+1)]
    calc
      _ ≤ (2^c * m^i * xs.length) * n := Nat.mul_le_mul_right _ low
      _ = 2^c * m^i * (n * xs.length) := by ac_rfl
      _ ≤ 2^c * m^i * (2^k*m * ps.length) := Nat.mul_le_mul_left _ grow'
      _ = _ := by rw [Nat.pow_add, Nat.pow_succ m]; ac_rfl
  · intro y hy
    obtain ⟨⟨u,t⟩,hp,rfl⟩ := List.mem_map.mp hy
    obtain ⟨⟨hu,ht⟩,eq⟩ := memGlue.mp hp
    exact ⟨ht,hu,eq.symm⟩

/-- A code for walks with six consecutive collisions bounds the vertex count.
    The 33 binary factors consist of 6 from the initial list of last vertices
    and 7+6+5+4+3+2 from prepending the other vertices. -/
theorem path7 [DecidableEq β] (v : List α) (nd : v.Nodup)
    (R : List β) (hm : 0 < R.length) (f0 f1 f2 f3 f4 f5 : α → β)
    (h0 : ∀ x ∈ v, f0 x ∈ R) (h1 : ∀ x ∈ v, f1 x ∈ R)
    (h2 : ∀ x ∈ v, f2 x ∈ R) (h3 : ∀ x ∈ v, f3 x ∈ R)
    (h4 : ∀ x ∈ v, f4 x ∈ R) (h5 : ∀ x ∈ v, f5 x ∈ R)
    (D : List γ) (code : (α × α × α × α × α × α × α) → γ)
    (mem : ∀ z, Walk v f0 f1 f2 f3 f4 f5 z → code z ∈ D)
    (one : ∀ z, Walk v f0 f1 f2 f3 f4 f5 z →
      ∀ z', Walk v f0 f1 f2 f3 f4 f5 z' → code z = code z' → z = z') :
    v.length^7 ≤ Cpath * R.length^6 * D.length := by
  have l0 : v.length ≤ 2^0*v.length := by simp
  obtain ⟨z1,t1,l1,d1⟩ := peel (List.Sublist.refl v) l0 hm h0
  obtain ⟨z2,t2,l2,d2⟩ := peel t1 l1 hm h1
  have s2 := t2.trans t1
  obtain ⟨z3,t3,l3,d3⟩ := peel s2 l2 hm h2
  have s3 := t3.trans s2
  obtain ⟨z4,t4,l4,d4⟩ := peel s3 l3 hm h3
  have s4 := t4.trans s3
  obtain ⟨z5,t5,l5,d5⟩ := peel s4 l4 hm h4
  have s5 := t5.trans s4
  obtain ⟨z6,t6,l6,d6⟩ := peel s5 l5 hm h5
  have s6 := t6.trans s5
  have start : v.length^(0+1) ≤ 2^6*R.length^0*z6.length := by simpa using l6
  obtain ⟨w5,n5,b5,m5⟩ := prepend (nd.sublist s6) d6 (nd.sublist s6) start id
    (fun x hx => hx)
  obtain ⟨w4,n4,b4,m4⟩ := prepend (nd.sublist s5) d5 n5 b5 Prod.fst
    (fun x hx => t6.subset (m5 x hx).1)
  obtain ⟨w3,n3,b3,m3⟩ := prepend (nd.sublist s4) d4 n4 b4 Prod.fst
    (fun x hx => t5.subset (m4 x hx).1)
  obtain ⟨w2,n2,b2,m2⟩ := prepend (nd.sublist s3) d3 n3 b3 Prod.fst
    (fun x hx => t4.subset (m3 x hx).1)
  obtain ⟨w1,n1,b1,m1⟩ := prepend (nd.sublist s2) d2 n2 b2 Prod.fst
    (fun x hx => t3.subset (m2 x hx).1)
  obtain ⟨w0,n0,b0,m0⟩ := prepend (nd.sublist t1) d1 n1 b1 Prod.fst
    (fun x hx => t2.subset (m1 x hx).1)
  have walk (x) (hx : x ∈ w0) : Walk v f0 f1 f2 f3 f4 f5 x := by
    obtain ⟨u0,y1,e0⟩ := m0 x hx
    obtain ⟨u1,y2,e1⟩ := m1 _ y1
    obtain ⟨u2,y3,e2⟩ := m2 _ y2
    obtain ⟨u3,y4,e3⟩ := m3 _ y3
    obtain ⟨u4,y5,e4⟩ := m4 _ y4
    obtain ⟨u5,u6,e5⟩ := m5 _ y5
    exact ⟨t1.subset u0,s2.subset u1,s3.subset u2,s4.subset u3,s5.subset u4,
      s6.subset u5,s6.subset u6,e0,e1,e2,e3,e4,e5⟩
  have upper := coding n0 D code (fun x hx => mem _ (walk x hx))
    (fun x hx y hy => one _ (walk x hx) _ (walk y hy))
  exact Nat.le_trans b0 (Nat.mul_le_mul_left _ upper)

end SlotBound.Lift.Nine

#print axioms SlotBound.Lift.Nine.path7

