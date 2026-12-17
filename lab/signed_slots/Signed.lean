-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Alexander Stephen Donahue, 2026. Lean 4.35.0, Std only.
import One
import Six
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

-- The collision argument and slice estimates adapt Six and Fixed in scale_windows.
namespace SlotBound.Lift.Signed

/-- Offsets from the common pivot. The missing site is at offset h. -/
inductive Config : Int → Int → Int → Int → Int → Prop where
  | h1 : Config 5 1 2 7 6
  | h2 : Config 5 2 (-1) 4 2
  | h3 : Config 5 3 1 6 3
  | h4 : Config 6 1 (-1) 5 4

/-- The three stored coordinates determine the target on the second row.
    If the target fixes its witness, the remaining entries are forced. -/
theorem Config.decode {h t s u w : Int} (cfg : Config h t s u w)
    {a b c d e f A B C D E F : Int}
    (p : a + t*b = A + t*B) (q : a + s*c = A + s*C) (r : d + w*f = D + w*F)
    (l₁ : a + u*b = d + u*e) (l₂ : a + u*c = d + u*f)
    (r₁ : A + u*B = D + u*E) (r₂ : A + u*C = D + u*F) :
    d + h*e = D + h*E ∧ (d = D → e = E → a = A ∧ b = B ∧ c = C ∧ f = F) := by
  cases cfg <;> omega

/-- A collision at the pivot followed by a collision of two projections.
    Both counting steps retain at least half the rows by degree trimming. -/
theorem windowBound (xs : List Nat) (nd : xs.Nodup) (A : List Nat) (hm : 0 < A.length)
    {h t s u w : Int} (cfg : Config h t s u w)
    (cov : ∀ x ∈ xs, Window A h t s u w x) :
    xs.length^4 ≤ 8^2 * 2 * 4 * A.length^7 := by
  classical
  let m := A.length
  let R := sitesOf A 1
  have len : R.length = m := by simp [R, sitesOf, m]
  have sel (x : Nat) : ∃ a b : Int, x ∈ xs →
      a + h*b = (x:Int) ∧ a ∈ R ∧ a + t*b ∈ R ∧ a + s*b ∈ R ∧
      a + u*b ∈ R ∧ a + w*b ∈ R := by
    by_cases hx : x ∈ xs
    · obtain ⟨a,b,ha⟩ := cov x hx
      exact ⟨a,b,fun _ => ha⟩
    · exact ⟨0,0,fun e => False.elim (hx e)⟩
  let a x := Classical.choose (sel x)
  let b x := Classical.choose (Classical.choose_spec (sel x))
  have H (x) (hx : x ∈ xs) :
      a x + h*b x = (x:Int) ∧ a x ∈ R ∧ a x + t*b x ∈ R ∧ a x + s*b x ∈ R ∧
      a x + u*b x ∈ R ∧ a x + w*b x ∈ R :=
    Classical.choose_spec (Classical.choose_spec (sel x)) hx
  have inj (x) (hx : x ∈ xs) (y) (hy : y ∈ xs) (e : a x + h*b x = a y + h*b y) :
      x=y := by
    rw [(H x hx).1, (H y hy).1] at e
    omega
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
  have sites (j : Nat × Nat) (hj : j ∈ v) : j.1 ∈ xs ∧ j.2 ∈ xs ∧ a j.1 = a j.2 :=
    ⟨sz.subset (memGlue.mp hj).1.1, sz.subset (memGlue.mp hj).1.2, (memGlue.mp hj).2⟩
  let key (j : Nat × Nat) := (a j.1 + u*b j.1, a j.1 + u*b j.2)
  have cols (j) (hj : j ∈ v) : key j ∈ box R R := by
    obtain ⟨jx,jy,eq⟩ := sites j hj
    exact memBox.mpr ⟨(H _ jx).2.2.2.2.1, by rw [eq]; exact (H _ jy).2.2.2.2.1⟩
  obtain ⟨W,sW,lW,dW⟩ := heavy key key (box R R) (box R R) (m*m) (Nat.mul_pos hm hm)
    (by rw [lenBox,len]) (by rw [lenBox,len]) v cols cols
  have good (j) (hj : j ∈ W) := sites j (sW.subset hj)
  let paths := glue W W key key
  have np : paths.Nodup := ndGlue (nv.sublist sW) (nv.sublist sW) _ _
  have lower : v.length * W.length ≤ 4*(m*m) * paths.length :=
    grow W W key key _ _ (fun j hj => (dW j hj).1)
  let code (p : (Nat × Nat) × (Nat × Nat)) :=
    ((a p.1.1 + t*b p.1.1, a p.1.1 + s*b p.1.2), a p.2.1 + w*b p.2.2)
  have upper : paths.length ≤ m*m*m := by
    have card : (box (box R R) R).length = m*m*m := by simp only [lenBox,len]
    rw [← card]
    apply coding np _ code
    · rintro ⟨i,j⟩ hp
      obtain ⟨⟨hi,hj⟩,_⟩ := memGlue.mp hp
      obtain ⟨ix,iy,ei⟩ := good i hi
      obtain ⟨_,jy,ej⟩ := good j hj
      change ((a i.1 + t*b i.1, a i.1 + s*b i.2), a j.1 + w*b j.2) ∈ _
      exact memBox.mpr ⟨memBox.mpr ⟨(H _ ix).2.2.1, by rw [ei]; exact (H _ iy).2.2.2.1⟩,
        by rw [ej]; exact (H _ jy).2.2.2.2.2⟩
    · rintro ⟨i,j⟩ hp ⟨k,n⟩ hq eq
      obtain ⟨⟨hi,hj⟩,el⟩ := memGlue.mp hp
      obtain ⟨⟨hk,hn⟩,er⟩ := memGlue.mp hq
      obtain ⟨ix,iy,ei⟩ := good i hi
      obtain ⟨jx,jy,ej⟩ := good j hj
      obtain ⟨kx,ky,ek⟩ := good k hk
      obtain ⟨nx,ny,en⟩ := good n hn
      obtain ⟨ec,ew⟩ := Prod.mk.inj eq
      obtain ⟨et,es⟩ := Prod.mk.inj ec
      obtain ⟨l₁,l₂⟩ := Prod.mk.inj el
      obtain ⟨r₁,r₂⟩ := Prod.mk.inj er
      have de := cfg.decode et es ew l₁ l₂ r₁ r₂
      have jn : j.1 = n.1 := inj _ jx _ nx de.1
      obtain ⟨ea,eb,ec',ef⟩ := de.2 (congrArg a jn) (congrArg b jn)
      refine Prod.ext (Prod.ext (inj _ ix _ kx ?_) (inj _ iy _ ky ?_))
        (Prod.ext jn (inj _ jy _ ny ?_))
      · rw [ea,eb]
      · rw [← ei,← ek,ea,ec']
      · rw [← ej,← en,jn,ef]
  have l₂ : v.length^2 ≤ 2 * (4*(m*m) * (m*m*m)) := by
    rw [Nat.pow_two]
    apply Nat.le_trans (Nat.mul_le_mul_left _ lW)
    rw [Nat.mul_left_comm v.length 2]
    exact Nat.mul_le_mul_left _ (Nat.le_trans lower (Nat.mul_le_mul_left _ upper))
  calc
    xs.length^4 = (xs.length^2)^2 := Nat.pow_mul _ 2 2
    _ ≤ (8*m*v.length)^2 := Nat.pow_le_pow_left l _
    _ = (8*m)^2 * v.length^2 := Nat.mul_pow _ _ _
    _ ≤ (8*m)^2 * (2 * (4*(m*m) * (m*m*m))) := Nat.mul_le_mul_left _ l₂
    _ = 8^2 * 2 * 4 * A.length^7 := by
      simp only [m, Nat.mul_pow]
      grind


/-- Both endpoints of every surviving pair are available. -/
def SignedRow (A : List Nat) (L : Nat) (h : Int) (x : Nat) : Prop :=
  ∃ a b : Int, a+h*b = (x:Int) ∧
    ∀ i : Int, 1 ≤ i → i ≤ (L:Int) → i ≠ h →
      a+i*b ∈ sitesOf A 1 ∧ a-i*b ∈ sitesOf A 1

theorem fourRows (h : Int) (lo : 1 ≤ h) (hi : h ≤ 4) (xs : List Nat)
    (nd : xs.Nodup) (A : List Nat) (hm : 0 < A.length)
    (cov : ∀ x ∈ xs, SignedRow A 4 h x) :
    xs.length^4 ≤ 2^9*A.length^7 := by
  have site {a b h : Int} (data : ∀ i : Int, 1 ≤ i → i ≤ (4:Nat) → i ≠ h →
      a+i*b ∈ sitesOf A 1 ∧ a-i*b ∈ sitesOf A 1)
      (i v : Int) (il : -4 ≤ i) (iu : i ≤ 4) (nz : i ≠ 0)
      (p : i ≠ h) (q : -i ≠ h) (eq : v = a+i*b) : v ∈ sitesOf A 1 := by
    rw [eq]
    by_cases ht : 1 ≤ i
    · exact (data i ht iu p).1
    have g := (data (-i) (by omega) (by omega) q).2
    rw [Int.neg_mul] at g
    rwa [show a+i*b=a - -(i*b) by omega]
  have casesH : h=1 ∨ h=2 ∨ h=3 ∨ h=4 := by omega
  rcases casesH with rfl|rfl|rfl|rfl
  · apply windowBound xs nd A hm .h1
    intro x hx
    obtain ⟨a,b,e,data⟩ := cov x hx
    refine ⟨a+(-4)*b,b,by omega,?_,?_,?_,?_,?_⟩
    · exact site data (-4) _ (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    · exact site data (-3) _ (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    · exact site data (-2) _ (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    · exact site data (3) _ (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    · exact site data (2) _ (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · apply windowBound xs nd A hm .h2
    intro x hx
    obtain ⟨a,b,e,data⟩ := cov x hx
    refine ⟨a+(-3)*b,b,by omega,?_,?_,?_,?_,?_⟩
    · exact site data (-3) _ (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    · exact site data (-1) _ (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    · exact site data (-4) _ (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    · exact site data (1) _ (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    · exact site data (-1) _ (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · apply windowBound xs nd A hm .h3
    intro x hx
    obtain ⟨a,b,e,data⟩ := cov x hx
    refine ⟨a+(-2)*b,b,by omega,?_,?_,?_,?_,?_⟩
    · exact site data (-2) _ (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    · exact site data (1) _ (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    · exact site data (-1) _ (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    · exact site data (4) _ (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    · exact site data (1) _ (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · apply windowBound xs nd A hm .h4
    intro x hx
    obtain ⟨a,b,e,data⟩ := cov x hx
    refine ⟨a+(-2)*b,b,by omega,?_,?_,?_,?_,?_⟩
    · exact site data (-2) _ (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    · exact site data (-1) _ (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    · exact site data (-3) _ (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    · exact site data (3) _ (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    · exact site data (2) _ (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)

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

/-- Quantitative projection step with a fixed missing offset.
    The projection data retain their multiplicities in the recursive call. -/
theorem signedLift {L e f C : Nat} (lp : 2 ≤ L) (ef : e ≤ f) (fp : 0 < f) {h : Int}
    (hlo : 1 ≤ h) (hhi : h ≤ (L:Int)) (prev : ∀ xs : List Nat, xs.Nodup → ∀ A : List Nat, 0 < A.length →
      (∀ x ∈ xs, SignedRow A L h x) → xs.length^e ≤ C*A.length^f) :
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
    have g := prev (w.map Prod.fst) (nodupImage nw _ one) (B++D) (by rw [List.length_append]; omega)
    rw [List.length_map] at g
    apply g
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    obtain ⟨jx,jy,aj,bj⟩ := data j hj
    refine ⟨a j.1,b j.1,(H _ jx).1,?_⟩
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




theorem fourStrips (h : Int) (lo : 1 ≤ h) (hi : h ≤ 4) :
    Fixed.OneStrip 4 14 24 1 h :=
  Fixed.tensor (signedLift (L := 4) (e := 4) (f := 7) (C := 2^9)
    (by decide) (by decide) (by decide) lo hi (fourRows h lo hi))

private theorem centralShift {K L : Nat} {j p h : Int}
    (pl : L < p) (ph : p+L ≤ K) (hp : 1 ≤ h) (hh : h ≤ (L:Int))
    (dist : p-j = h ∨ j-p = h) :
    ∀ (A : List Nat) (x : Nat), Row A K j x → Strip A L h x := by
  have ne : p ≠ j := by omega
  by_cases lt : p < j
  · rw [show h = j-p by omega]
    rintro A x ⟨a,b,e,entry⟩
    refine ⟨a+p*b,b,?_,entry p (by omega) (by omega) ne,?_⟩
    · rw [Int.sub_mul]; omega
    intro i lo hi
    constructor
    · have u := entry (p-i) (by omega) (by omega) (by omega)
      rw [Int.sub_mul] at u
      rwa [show a+p*b-i*b = a+(p*b-i*b) by omega]
    · intro other
      have u := entry (p+i) (by omega) (by omega) (by omega)
      rw [Int.add_mul,← Int.add_assoc] at u
      exact u
  · rw [show h = p-j by omega]
    rintro A x ⟨a,b,e,entry⟩
    refine ⟨a+p*b,-b,?_,entry p (by omega) (by omega) ne,?_⟩
    · rw [Int.mul_neg,Int.sub_mul]; omega
    intro i lo hi
    rw [Int.mul_neg]
    constructor
    · have u := entry (p+i) (by omega) (by omega) (by omega)
      rw [Int.add_mul] at u
      rwa [show a+p*b - -(i*b) = a+(p*b+i*b) by omega]
    · intro other
      have u := entry (p-i) (by omega) (by omega) (by omega)
      rw [Int.sub_mul] at u
      rwa [show a+p*b + -(i*b) = a+(p*b-i*b) by omega]

/-- Offsets congruent to 1, 3 or 4 modulo five cover every required slot. -/
def radius (n : Nat) := 5*2^n-1

theorem strips (n : Nat) (h : Int) (hl : 1 ≤ h) (hh : h ≤ (radius n:Int))
    (mod5 : h % 5 ≠ 0) :
    Fixed.OneStrip (radius n) (stage (n+1)).e (stage (n+1)).f 1 h := by
  induction n generalizing h with
  | zero => exact fourStrips h hl hh
  | succ n ih =>
    have rp : 0 < (2:Nat)^n := Nat.pow_pos (by decide)
    have step : radius (n+1) = 2*radius n+1 := by
      unfold radius
      rw [Nat.pow_succ]
      omega
    rw [step] at hh
    have lp : 2 ≤ radius (n+1) := by rw [step]; unfold radius; omega
    obtain ⟨_,ep,ef,_⟩ := bounds (n+1)
    have row : Fixed.OneRow (radius (n+1)) (stage (n+1)).e (stage (n+1)).f 1 h := by
      rw [step]
      let p := (radius n:Int)+1
      have nz : p ≠ h := by unfold p radius; omega
      have pm : p % 5 = 0 := by unfold p radius; omega
      by_cases early : h < p
      · have lo : 1 ≤ p-h := by omega
        have hi : p-h ≤ (radius n:Int) := by unfold p; omega
        have u := ih (p-h) lo hi (by omega)
        exact fun xs nd A hm cov => u xs nd A hm (fun x hx =>
          centralShift (p := p) (by unfold p; omega) (by unfold p; omega) lo hi
            (Or.inl rfl) A x (cov x hx))
      have lo : 1 ≤ h-p := by omega
      have hi : h-p ≤ (radius n:Int) := by unfold p; omega
      have u := ih (h-p) lo hi (by omega)
      exact fun xs nd A hm cov => u xs nd A hm (fun x hx =>
        centralShift (p := p) (by unfold p; omega) (by unfold p; omega) lo hi
          (Or.inr rfl) A x (cov x hx))
    exact Fixed.tensor (Fixed.stripLift lp ef (by omega) hl (by rw [step]; exact hh) row)

def off (i : Int) := i+2*((i-1)/3)+(if i%3=1 then 0 else 1)

theorem cover {r k : Nat} (rp : 0 < r) (hk : 10*r ≤ k)
    (j : Int) (jl : 1 ≤ j) (jh : j ≤ k) :
    ∃ i : Int, 1 ≤ i ∧ i ≤ ((3*r:Nat):Int) ∧
      ∀ (A : List Nat) (x : Nat), Row A k j x → Strip A (5*r-1) (off i) x := by
  have make (p h : Int) (pl : (5*r-1:Nat) < p) (ph : p+(5*r-1:Nat) ≤ k)
      (hl : 1 ≤ h) (hh : h ≤ (5*r-1:Nat)) (dist : p-j=h ∨ j-p=h)
      (ok : h%5 ≠ 0 ∧ h%5 ≠ 2) :
      ∃ i : Int, 1 ≤ i ∧ i ≤ ((3*r:Nat):Int) ∧
        ∀ (A : List Nat) (x : Nat), Row A k j x → Strip A (5*r-1) (off i) x := by
    let i := h-2*(h/5)-(if h%5=1 then 0 else 1)
    have facts : 1 ≤ i ∧ i ≤ ((3*r:Nat):Int) ∧ off i = h := by
      unfold off i
      split <;> split <;> omega
    refine ⟨i,facts.1,facts.2.1,?_⟩
    rw [facts.2.2]
    exact centralShift pl ph hl hh dist
  let p := 5*(r:Int)
  by_cases extra : 10*(r:Int) < j
  · exact make (j-(p-1)) (p-1) (by unfold p; omega) (by unfold p; omega)
      (by unfold p; omega) (by unfold p; omega) (by omega) (by unfold p; omega)
  by_cases early : j ≤ p
  · by_cases ok : (p-j)%5 ≠ 0 ∧ (p-j)%5 ≠ 2
    · exact make p (p-j) (by unfold p; omega) (by unfold p; omega)
        (by omega) (by unfold p; omega) (by omega) ok
    exact make (p+1) (p+1-j) (by unfold p; omega) (by unfold p; omega)
      (by omega) (by unfold p at *; omega) (by omega) (by omega)
  by_cases ok : (j-p)%5 ≠ 0 ∧ (j-p)%5 ≠ 2
  · exact make p (j-p) (by unfold p; omega) (by unfold p; omega)
      (by omega) (by unfold p at *; omega) (by omega) ok
  exact make (p+1) (j-(p+1)) (by unfold p; omega) (by unfold p; omega)
    (by omega) (by unfold p at *; omega) (by omega) (by omega)

theorem signedTower (n : Nat) {k N : Nat} {A : List Nat}
    (hk : 10*2^n ≤ k) (sat : Maximal k N A) :
    (N+(3*2^n-1)*A.length)^(stage (n+1)).e ≤
      (3*2^n)^(stage (n+1)).e*A.length^(stage (n+1)).f := by
  have rp : 0 < (2:Nat)^n := Nat.pow_pos (by decide)
  apply byClasses (L := 3*2^n) (R := radius n) (by omega)
    (bounds (n+1)).2.1 (by omega) off (cover rp hk) _ sat
  intro i lo hi
  have small : 1 ≤ off i ∧ off i ≤ (radius n:Int) ∧ off i % 5 ≠ 0 := by
    unfold off radius
    split <;> omega
  exact strips n _ small.1 small.2.1 small.2.2

theorem singleTower (n : Nat) {k N : Nat} {A : List Nat}
    (hk : 4*radius n ≤ k) (sat : Maximal k N A) :
    N^(stage (n+1)).e ≤ A.length^(stage (n+1)).f := by
  have rp : 0 < (2:Nat)^n := Nat.pow_pos (by decide)
  have tp : 1 ≤ radius n := by unfold radius; omega
  have out : (N+(1-1)*A.length)^(stage (n+1)).e ≤
      1^(stage (n+1)).e*A.length^(stage (n+1)).f := by
    apply byClasses (L := 1) (R := radius n) (by decide) (bounds (n+1)).2.1
      (by omega) (fun _ => radius n) _ _ sat
    · exact fun j jl jh => ⟨1,by decide,by decide,singleCover tp hk j jl jh⟩
    · exact fun _ _ _ => strips n _ (by omega) (by omega) (by unfold radius; omega)
  simpa using out

theorem ten {k N : Nat} {A : List Nat} (hk : 10 ≤ k) (sat : Maximal k N A) :
    (N+2*A.length)^14 ≤ 3^14*A.length^24 := signedTower 0 hk sat

theorem sixteen {k N : Nat} {A : List Nat} (hk : 16 ≤ k) (sat : Maximal k N A) :
    N^14 ≤ A.length^24 := singleTower 0 hk sat

end SlotBound.Lift.Signed

#print axioms SlotBound.Lift.Signed.fourRows
#print axioms SlotBound.Lift.Signed.signedLift
#print axioms SlotBound.Lift.Signed.fourStrips
#print axioms SlotBound.Lift.Signed.strips
#print axioms SlotBound.Lift.Signed.cover
#print axioms SlotBound.Lift.Signed.signedTower
#print axioms SlotBound.Lift.Signed.singleTower
#print axioms SlotBound.Lift.Signed.ten
#print axioms SlotBound.Lift.Signed.sixteen
