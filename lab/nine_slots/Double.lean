-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Alexander Stephen Donahue, 2026. Lean 4.35.0, Std only.
import NineCover
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000


-- The degree trimming, token counts and arithmetic adapt Signed.signedLift.
namespace SlotBound.Lift.Nine

/-- Two different projections of the same family are required to be injective. -/
def Separates (w : List (Nat × Nat)) (a b : Nat × Nat → Int) (h : Int) : Prop :=
  ∀ j ∈ w, ∀ k ∈ w, a j + h*b j = a k + h*b k → j = k

/-- The four small sites in the nine-term application are -3,-2,2,3.
    No injectivity of these small sites is required. -/
def TwoOutputs (L e f C : Nat) (h : Int) : Prop :=
  ∀ w : List (Nat × Nat), w.Nodup → ∀ (a b : Nat × Nat → Int),
    Separates w a b h → Separates w a b (-h) →
    ∀ A : List Nat, 0 < A.length →
    (∀ j ∈ w, ∀ i : Int, 1 ≤ i → i ≤ (L:Int) → i ≠ h →
      a j+i*b j ∈ sitesOf A 1 ∧ a j-i*b j ∈ sitesOf A 1) →
    w.length^e ≤ C*A.length^f

private theorem uniqueSites (xs : List Nat) :
    ∃ ks : List Nat, ks.Nodup ∧ ks.length ≤ xs.length ∧ ∀ x ∈ xs, x ∈ ks := by
  induction xs with
  | nil => exact ⟨[], by simp⟩
  | cons x xs ih =>
    obtain ⟨ks,nd,le,cover⟩ := ih
    by_cases e : x ∈ ks
    · refine ⟨ks,nd,by simp; omega,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|h
      · exact e
      exact cover _ h
    · refine ⟨x :: ks, List.nodup_cons.mpr ⟨e,nd⟩,by simpa,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|h
      · simp
      exact List.mem_cons_of_mem _ (cover _ h)

private theorem liftArithmetic {n m v w t e f L C : Nat}
    (ef : e ≤ f) (h : n^2 ≤ 8*m*v) (s : v*t ≤ L*(m*m)*w)
    (wp : 0 < w) (wm : w ≤ m) (prev : w^e ≤ C*t^f) :
    n^(2*f) ≤ 8^f*L^f*C*m^(4*f-e) := by
  have vbound : v^f ≤ C * L^f * m^(3*f-e) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos wp : 0 < w^e)
    calc
      v^f * w^e ≤ v^f * (C*t^f) := Nat.mul_le_mul_left _ prev
      _ = C * (v*t)^f := by rw [Nat.mul_pow]; ac_rfl
      _ ≤ C * (L*(m*m)*w)^f := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left s _)
      _ = C*L^f * (m^f*m^f) * (w^(f-e)*w^e) := by
        rw [← Nat.pow_add w, Nat.sub_add_cancel ef]
        simp only [Nat.mul_pow]
        ac_rfl
      _ ≤ C*L^f * (m^f*m^f) * (m^(f-e)*w^e) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left wm _))
      _ = C*L^f*m^(3*f-e)*w^e := by
        rw [show 3*f-e=f+f+(f-e) by omega, Nat.pow_add m (f+f), Nat.pow_add m f]
        ac_rfl
  calc
    n^(2*f) = (n^2)^f := Nat.pow_mul _ _ _
    _ ≤ (8*m*v)^f := Nat.pow_le_pow_left h _
    _ = (8*m)^f*v^f := Nat.mul_pow _ _ _
    _ ≤ (8*m)^f * (C * L^f * m^(3*f-e)) := Nat.mul_le_mul_left _ vbound
    _ = 8^f*L^f*C*m^(4*f-e) := by
      rw [Nat.mul_pow, show 4*f-e=f+(3*f-e) by omega, Nat.pow_add m f]
      ac_rfl

private def key (tok : Nat × Nat × Nat) :=
  ((tok.2.1 : Int) - tok.2.2) / tok.1

private theorem token {a b c i : Int} {A U : List Nat} {L : Nat}
    (us : ∀ x ∈ A, x ∈ U) (lo : 1 ≤ i) (hi : i ≤ (L:Int))
    (pos : a+i*b ∈ sitesOf A 1) (neg : a-i*c ∈ sitesOf A 1) :
    a+i*b ∈ sitesOf ((part (box (List.range' 1 L) (box U U)) key (b+c)).map
      (fun t => t.2.1)) 1 ∧
    a-i*c ∈ sitesOf ((part (box (List.range' 1 L) (box U U)) key (b+c)).map
      (fun t => t.2.2)) 1 := by
  obtain ⟨u,hu,eu⟩ := List.mem_map.mp pos
  obtain ⟨v,hv,ev⟩ := List.mem_map.mp neg
  simp only [Int.one_mul] at eu ev
  have m : (i.toNat,u,v) ∈ part (box (List.range' 1 L) (box U U)) key (b+c) := by
    refine memPart.mpr ⟨memBox.mpr ⟨List.mem_range'_1.mpr (by omega),
      memBox.mpr ⟨us u hu, us v hv⟩⟩,?_⟩
    change ((u:Int)-v) / (i.toNat:Int) = b+c
    rw [Int.toNat_of_nonneg (by omega),
      show (u:Int)-v=i*(b+c) by rw [Int.mul_add]; omega]
    exact Int.mul_ediv_cancel_left _ (by omega)
  constructor
  · exact List.mem_map.mpr ⟨u,List.mem_map.mpr ⟨_,m,rfl⟩,by simpa using eu⟩
  · exact List.mem_map.mpr ⟨v,List.mem_map.mpr ⟨_,m,rfl⟩,by simpa using ev⟩

theorem doubleLift {L e f C : Nat} (lp : 2 ≤ L) (ef : e ≤ f) (fp : 0 < f) {h : Int}
    (hlo : 1 ≤ h) (hhi : h ≤ (L:Int)) (prev : TwoOutputs L e f C h) :
    Fixed.OneStrip L (2*f) (4*f-e) (8^f*L^f*(C*2^f)) h := by
  classical
  intro xs nd A hm cov
  by_cases hn : xs.length = 0
  · rw [hn, Nat.zero_pow (by omega : 0 < 2*f)]
    exact Nat.zero_le _
  let m := A.length
  let R := sitesOf A 1
  have len : R.length = m := by simp [R, sitesOf, m]
  have sel (x : Nat) : ∃ a b : Int, x ∈ xs →
      a + h*b = (x:Int) ∧ a ∈ R ∧
      ∀ i : Int, 1 ≤ i → i ≤ (L:Int) → a - i*b ∈ R ∧ (i ≠ h → a+i*b ∈ R) := by
    by_cases hx : x ∈ xs
    · obtain ⟨a,b,ha⟩ := cov x hx
      exact ⟨a,b,fun _ => ha⟩
    · exact ⟨0,0,fun e => False.elim (hx e)⟩
  let a x := Classical.choose (sel x)
  let b x := Classical.choose (Classical.choose_spec (sel x))
  have H (x) (hx : x ∈ xs) :
      a x + h*b x = (x:Int) ∧ a x ∈ R ∧
      ∀ i : Int, 1 ≤ i → i ≤ (L:Int) → a x - i*b x ∈ R ∧ (i ≠ h → a x+i*b x ∈ R) :=
    Classical.choose_spec (Classical.choose_spec (sel x)) hx
  obtain ⟨z,sz,lz,dz⟩ := heavy a a R R m hm len len xs
    (fun x hx => (H x hx).2.1) (fun x hx => (H x hx).2.1)
  let v := glue z z a a
  have nv : v.Nodup := ndGlue (nd.sublist sz) (nd.sublist sz) _ _
  have l : xs.length^2 ≤ 8 * m * v.length := by
    have h₀ : xs.length * z.length ≤ 4*m * v.length :=
      grow z z a a _ _ (fun x hx => (dz x hx).1)
    rw [Nat.pow_two]
    apply Nat.le_trans (Nat.mul_le_mul_left _ lz)
    rw [Nat.mul_left_comm xs.length 2]
    exact Nat.le_trans (Nat.mul_le_mul_left 2 h₀) (by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc]; exact Nat.le_refl _)
  have vp : 0 < v.length := by
    apply Classical.byContradiction
    intro bad
    rw [show v.length=0 by omega, Nat.mul_zero] at l
    have := Nat.pow_pos (by omega : 0 < xs.length) (n := 2)
    omega
  obtain ⟨U,nu,lu,us⟩ := uniqueSites A
  let T := box (List.range' 1 L) (box U U)
  have nt : T.Nodup := ndBox (List.nodup_range' 1) (ndBox nu nu)
  have lt : T.length ≤ L*(m*m) := by
    unfold T
    rw [lenBox, lenBox, List.length_range']
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul lu lu)
  let F (j : Nat × Nat) := b j.1 + b j.2
  obtain ⟨d,wp,cost⟩ := goodSlice nv nt F key vp
  let w := part v F d
  let B := (part T key d).map (fun t => t.2.1)
  let D := (part T key d).map (fun t => t.2.2)
  have nw : w.Nodup := nv.sublist List.filter_sublist
  have data (j) (hj : j ∈ w) :
      j.1 ∈ xs ∧ j.2 ∈ xs ∧ a j.1 = a j.2 ∧ b j.1 + b j.2 = d := by
    obtain ⟨hv,eq⟩ := memPart.mp hj
    obtain ⟨⟨i,k⟩,same⟩ := memGlue.mp hv
    exact ⟨sz.subset i,sz.subset k,same,eq⟩
  have one (j) (hj : j ∈ w) (k) (hk : k ∈ w) (eq : j.1 = k.1) : j = k := by
    obtain ⟨_,jy,aj,bj⟩ := data j hj
    obtain ⟨_,ky,ak,bk⟩ := data k hk
    rw [eq] at bj aj
    have t := (H _ jy).1
    rw [← aj, ak, show b j.2 = b k.2 by omega] at t
    have s := (H _ ky).1
    exact Prod.ext eq (by omega)
  have wm : w.length ≤ m := by
    rw [← len]
    apply coding nw _ (fun j => (j.1:Int)-h*d)
    · intro j hj
      obtain ⟨jx,jy,aj,bj⟩ := data j hj
      rw [← (H _ jx).1, ← bj, Int.mul_add, aj,
        show a j.2 + h*b j.1 - (h*b j.1+h*b j.2) = a j.2 - h*b j.2 by omega]
      exact ((H _ jy).2.2 h hlo hhi).1
    · intro j hj k hk eq
      apply one _ hj _ hk
      change (j.1:Int)-h*d=(k.1:Int)-h*d at eq
      omega
  have bp : 0 < B.length := by
    obtain ⟨j,hj⟩ := List.exists_mem_of_length_pos wp
    obtain ⟨jx,jy,aj,bj⟩ := data j hj
    have other : ∃ i : Int, 1 ≤ i ∧ i ≤ (L:Int) ∧ i ≠ h := by
      by_cases e : h = 1
      · exact ⟨2, by omega⟩
      exact ⟨1, by omega⟩
    obtain ⟨i,lo,hi,ne⟩ := other
    have neg := ((H _ jy).2.2 i lo hi).1
    rw [← aj] at neg
    have mem := token us lo hi (((H _ jx).2.2 i lo hi).2 ne) neg
    rw [bj] at mem
    have pos := List.length_pos_of_mem mem.1
    rw [sitesOf, List.length_map] at pos
    unfold B
    exact pos
  have lower : w.length^e ≤ (C*2^f)*B.length^f := by
    rw [Nat.mul_assoc, ← Nat.mul_pow, show 2*B.length=(B++D).length by
      simp [B,D,Nat.two_mul]]
    let aa (j : Nat × Nat) := a j.1
    let bb (j : Nat × Nat) := b j.1
    have plus : Separates w aa bb h := by
      intro j hj k hk eq
      apply one _ hj _ hk
      change a j.1+h*b j.1=a k.1+h*b k.1 at eq
      rw [(H _ (data j hj).1).1,(H _ (data k hk).1).1] at eq
      omega
    have minus : Separates w aa bb (-h) := by
      have other (j) (hj : j ∈ w) : aa j + -h*bb j + h*d = (j.2 : Int) := by
        obtain ⟨_,jy,aj,bj⟩ := data j hj
        unfold aa bb
        rw [← bj,Int.mul_add,Int.neg_mul,aj,← (H _ jy).1]
        omega
      intro j hj k hk eq
      have same : j.2 = k.2 := by
        have t := other j hj
        rw [eq, other k hk] at t
        omega
      apply one _ hj _ hk
      obtain ⟨jx,_,aj,bj⟩ := data j hj
      obtain ⟨kx,_,ak,bk⟩ := data k hk
      rw [same] at aj bj
      have t := (H _ jx).1
      rw [aj,← ak, show b j.1=b k.1 by omega,(H _ kx).1] at t
      omega
    apply prev w nw aa bb plus minus (B++D) (by rw [List.length_append]; omega)
    intro j hj
    obtain ⟨jx,jy,aj,bj⟩ := data j hj
    unfold aa bb
    intro i lo hi ne
    have neg := ((H _ jy).2.2 i lo hi).1
    rw [← aj] at neg
    have pos := ((H _ jy).2.2 i lo hi).2 ne
    rw [← aj] at pos
    have t := (token us lo hi (((H _ jx).2.2 i lo hi).2 ne) neg).1
    have s := (token us lo hi pos ((H _ jx).2.2 i lo hi).1).2
    rw [bj] at t
    rw [Int.add_comm (b j.2), bj] at s
    simp only [sitesOf, List.map_append, List.mem_append]
    exact ⟨Or.inl t,Or.inr s⟩
  apply liftArithmetic ef l _ wp wm lower
  unfold B
  rw [List.length_map]
  exact Nat.le_trans cost (Nat.mul_le_mul_right _ lt)





theorem centerStrip {A : List Nat} {x : Nat} (m : Middle A x) : Strip A 3 1 x := by
  obtain ⟨b,h⟩ := m
  refine ⟨(x:Int)-b,b,by omega,?_,?_⟩
  · simpa [Int.sub_eq_add_neg] using h (-1) (by decide) (by decide) (by decide)
  intro i lo hi
  constructor
  · have g := h (-1-i) (by omega) (by omega) (by omega)
    rw [Int.sub_mul] at g
    rwa [show (x:Int)-b-i*b=x+((-1)*b-i*b) by omega]
  · intro ne
    have g := h (i-1) (by omega) (by omega) (by omega)
    rw [Int.sub_mul] at g
    rwa [show (x:Int)-b+i*b=x+(i*b-1*b) by omega]

theorem middleOfTwoOutputs {C : Nat} (u : TwoOutputs 3 4 7 C 1) : MiddleBound := by
  intro xs nd A hm cov
  have t := Fixed.tensor (doubleLift (by decide) (by decide) (by decide)
    (by decide) (by decide) u) xs nd A hm (fun x hx => centerStrip (cov x hx))
  simpa using t

theorem nineOfTwoOutputs {C N : Nat} {A : List Nat}
    (u : TwoOutputs 3 4 7 C 1) (sat : Maximal 9 N A) :
    N^7 ≤ 5^7*A.length^12 :=
  nineOfMiddle (middleOfTwoOutputs u) sat

end SlotBound.Lift.Nine

#print axioms SlotBound.Lift.Nine.doubleLift
#print axioms SlotBound.Lift.Nine.centerStrip
#print axioms SlotBound.Lift.Nine.middleOfTwoOutputs
#print axioms SlotBound.Lift.Nine.nineOfTwoOutputs
