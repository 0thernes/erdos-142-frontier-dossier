import Std

/-! Two labels, one multiplication table up to a permutation.
The input blocks are copied literally. Run check.py against the two checkouts to
compare their definitions and bindings. The proof uses no prebuilt project file. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

namespace Order16Correction

-- BEGIN input 0
private def m_SG16_3 (u v : Fin 16) : Fin 16 :=
  let a1 := u.val / 4; let b1 := (u.val / 2) % 2; let t1 := u.val % 2
  let a2 := v.val / 4; let b2 := (v.val / 2) % 2; let t2 := v.val % 2
  let na2 := if t1 == 0 then a2 else (a2 + 2 * b2) % 4
  ⟨((a1 + na2) % 4) * 4 + ((b1 + b2) % 2) * 2 + ((t1 + t2) % 2), by omega⟩
private def m_D8cpZ4 (u v : Fin 16) : Fin 16 :=
  let x1 := u.val / 4; let y1 := (u.val / 2) % 2; let z1 := u.val % 2
  let x2 := v.val / 4; let y2 := (v.val / 2) % 2; let z2 := v.val % 2
  let sx2 := if y1 == 0 then x2 else (4 - x2) % 4
  let nx := (x1 + sx2 + 2 * (z1 &&& z2)) % 4
  ⟨nx * 4 + ((y1 ^^^ y2) % 2) * 2 + ((z1 ^^^ z2) % 2), by omega⟩
-- END input 0

-- BEGIN input 1
abbrev E16 := Fin 16
def f0  : E16 := ⟨0,  by decide⟩
def f1  : E16 := ⟨1,  by decide⟩
def f2  : E16 := ⟨2,  by decide⟩
def f3  : E16 := ⟨3,  by decide⟩
def f4  : E16 := ⟨4,  by decide⟩
def f5  : E16 := ⟨5,  by decide⟩
def f6  : E16 := ⟨6,  by decide⟩
def f7  : E16 := ⟨7,  by decide⟩
def f8  : E16 := ⟨8,  by decide⟩
def f9  : E16 := ⟨9,  by decide⟩
def f10 : E16 := ⟨10, by decide⟩
def f11 : E16 := ⟨11, by decide⟩
def f12 : E16 := ⟨12, by decide⟩
def f13 : E16 := ⟨13, by decide⟩
def f14 : E16 := ⟨14, by decide⟩
def f15 : E16 := ⟨15, by decide⟩
-- END input 1

-- BEGIN input 2
def G_PauliMul (a b : E16) : E16 :=
  match a.val with
  | 0 => match b.val with | 0 => f0 | 1 => f1 | 2 => f2 | 3 => f3 | 4 => f4 | 5 => f5 | 6 => f6 | 7 => f7 | 8 => f8 | 9 => f9 | 10 => f10 | 11 => f11 | 12 => f12 | 13 => f13 | 14 => f14 | _ => f15
  | 1 => match b.val with | 0 => f1 | 1 => f2 | 2 => f3 | 3 => f0 | 4 => f5 | 5 => f6 | 6 => f7 | 7 => f4 | 8 => f9 | 9 => f10 | 10 => f11 | 11 => f8 | 12 => f13 | 13 => f14 | 14 => f15 | _ => f12
  | 2 => match b.val with | 0 => f2 | 1 => f3 | 2 => f0 | 3 => f1 | 4 => f6 | 5 => f7 | 6 => f4 | 7 => f5 | 8 => f10 | 9 => f11 | 10 => f8 | 11 => f9 | 12 => f14 | 13 => f15 | 14 => f12 | _ => f13
  | 3 => match b.val with | 0 => f3 | 1 => f0 | 2 => f1 | 3 => f2 | 4 => f7 | 5 => f4 | 6 => f5 | 7 => f6 | 8 => f11 | 9 => f8 | 10 => f9 | 11 => f10 | 12 => f15 | 13 => f12 | 14 => f13 | _ => f14
  | 4 => match b.val with | 0 => f4 | 1 => f5 | 2 => f6 | 3 => f7 | 4 => f0 | 5 => f1 | 6 => f2 | 7 => f3 | 8 => f14 | 9 => f15 | 10 => f12 | 11 => f13 | 12 => f10 | 13 => f11 | 14 => f8 | _ => f9
  | 5 => match b.val with | 0 => f5 | 1 => f6 | 2 => f7 | 3 => f4 | 4 => f1 | 5 => f2 | 6 => f3 | 7 => f0 | 8 => f15 | 9 => f12 | 10 => f13 | 11 => f14 | 12 => f11 | 13 => f8 | 14 => f9 | _ => f10
  | 6 => match b.val with | 0 => f6 | 1 => f7 | 2 => f4 | 3 => f5 | 4 => f2 | 5 => f3 | 6 => f0 | 7 => f1 | 8 => f12 | 9 => f13 | 10 => f14 | 11 => f15 | 12 => f8 | 13 => f9 | 14 => f10 | _ => f11
  | 7 => match b.val with | 0 => f7 | 1 => f4 | 2 => f5 | 3 => f6 | 4 => f3 | 5 => f0 | 6 => f1 | 7 => f2 | 8 => f13 | 9 => f14 | 10 => f15 | 11 => f12 | 12 => f9 | 13 => f10 | 14 => f11 | _ => f8
  | 8 => match b.val with | 0 => f8 | 1 => f9 | 2 => f10 | 3 => f11 | 4 => f12 | 5 => f13 | 6 => f14 | 7 => f15 | 8 => f0 | 9 => f1 | 10 => f2 | 11 => f3 | 12 => f4 | 13 => f5 | 14 => f6 | _ => f7
  | 9 => match b.val with | 0 => f9 | 1 => f10 | 2 => f11 | 3 => f8 | 4 => f13 | 5 => f14 | 6 => f15 | 7 => f12 | 8 => f1 | 9 => f2 | 10 => f3 | 11 => f0 | 12 => f5 | 13 => f6 | 14 => f7 | _ => f4
  | 10 => match b.val with | 0 => f10 | 1 => f11 | 2 => f8 | 3 => f9 | 4 => f14 | 5 => f15 | 6 => f12 | 7 => f13 | 8 => f2 | 9 => f3 | 10 => f0 | 11 => f1 | 12 => f6 | 13 => f7 | 14 => f4 | _ => f5
  | 11 => match b.val with | 0 => f11 | 1 => f8 | 2 => f9 | 3 => f10 | 4 => f15 | 5 => f12 | 6 => f13 | 7 => f14 | 8 => f3 | 9 => f0 | 10 => f1 | 11 => f2 | 12 => f7 | 13 => f4 | 14 => f5 | _ => f6
  | 12 => match b.val with | 0 => f12 | 1 => f13 | 2 => f14 | 3 => f15 | 4 => f8 | 5 => f9 | 6 => f10 | 7 => f11 | 8 => f6 | 9 => f7 | 10 => f4 | 11 => f5 | 12 => f2 | 13 => f3 | 14 => f0 | _ => f1
  | 13 => match b.val with | 0 => f13 | 1 => f14 | 2 => f15 | 3 => f12 | 4 => f9 | 5 => f10 | 6 => f11 | 7 => f8 | 8 => f7 | 9 => f4 | 10 => f5 | 11 => f6 | 12 => f3 | 13 => f0 | 14 => f1 | _ => f2
  | 14 => match b.val with | 0 => f14 | 1 => f15 | 2 => f12 | 3 => f13 | 4 => f10 | 5 => f11 | 6 => f8 | 7 => f9 | 8 => f4 | 9 => f5 | 10 => f6 | 11 => f7 | 12 => f0 | 13 => f1 | 14 => f2 | _ => f3
  | _ => match b.val with | 0 => f15 | 1 => f12 | 2 => f13 | 3 => f14 | 4 => f11 | 5 => f8 | 6 => f9 | 7 => f10 | 8 => f5 | 9 => f6 | 10 => f7 | 11 => f4 | 12 => f1 | 13 => f2 | 14 => f3 | _ => f0
-- END input 2

-- BEGIN input 3
def G_C4xC2semiC2Mul (a b : E16) : E16 :=
  match a.val with
  | 0 => match b.val with | 0 => f0 | 1 => f1 | 2 => f2 | 3 => f3 | 4 => f4 | 5 => f5 | 6 => f6 | 7 => f7 | 8 => f8 | 9 => f9 | 10 => f10 | 11 => f11 | 12 => f12 | 13 => f13 | 14 => f14 | _ => f15
  | 1 => match b.val with | 0 => f1 | 1 => f2 | 2 => f3 | 3 => f0 | 4 => f5 | 5 => f6 | 6 => f7 | 7 => f4 | 8 => f9 | 9 => f10 | 10 => f11 | 11 => f8 | 12 => f13 | 13 => f14 | 14 => f15 | _ => f12
  | 2 => match b.val with | 0 => f2 | 1 => f3 | 2 => f0 | 3 => f1 | 4 => f6 | 5 => f7 | 6 => f4 | 7 => f5 | 8 => f10 | 9 => f11 | 10 => f8 | 11 => f9 | 12 => f14 | 13 => f15 | 14 => f12 | _ => f13
  | 3 => match b.val with | 0 => f3 | 1 => f0 | 2 => f1 | 3 => f2 | 4 => f7 | 5 => f4 | 6 => f5 | 7 => f6 | 8 => f11 | 9 => f8 | 10 => f9 | 11 => f10 | 12 => f15 | 13 => f12 | 14 => f13 | _ => f14
  | 4 => match b.val with | 0 => f4 | 1 => f5 | 2 => f6 | 3 => f7 | 4 => f0 | 5 => f1 | 6 => f2 | 7 => f3 | 8 => f12 | 9 => f13 | 10 => f14 | 11 => f15 | 12 => f8 | 13 => f9 | 14 => f10 | _ => f11
  | 5 => match b.val with | 0 => f5 | 1 => f6 | 2 => f7 | 3 => f4 | 4 => f1 | 5 => f2 | 6 => f3 | 7 => f0 | 8 => f13 | 9 => f14 | 10 => f15 | 11 => f12 | 12 => f9 | 13 => f10 | 14 => f11 | _ => f8
  | 6 => match b.val with | 0 => f6 | 1 => f7 | 2 => f4 | 3 => f5 | 4 => f2 | 5 => f3 | 6 => f0 | 7 => f1 | 8 => f14 | 9 => f15 | 10 => f12 | 11 => f13 | 12 => f10 | 13 => f11 | 14 => f8 | _ => f9
  | 7 => match b.val with | 0 => f7 | 1 => f4 | 2 => f5 | 3 => f6 | 4 => f3 | 5 => f0 | 6 => f1 | 7 => f2 | 8 => f15 | 9 => f12 | 10 => f13 | 11 => f14 | 12 => f11 | 13 => f8 | 14 => f9 | _ => f10
  | 8 => match b.val with | 0 => f8 | 1 => f13 | 2 => f10 | 3 => f15 | 4 => f12 | 5 => f9 | 6 => f14 | 7 => f11 | 8 => f0 | 9 => f5 | 10 => f2 | 11 => f7 | 12 => f4 | 13 => f1 | 14 => f6 | _ => f3
  | 9 => match b.val with | 0 => f9 | 1 => f14 | 2 => f11 | 3 => f12 | 4 => f13 | 5 => f10 | 6 => f15 | 7 => f8 | 8 => f1 | 9 => f6 | 10 => f3 | 11 => f4 | 12 => f5 | 13 => f2 | 14 => f7 | _ => f0
  | 10 => match b.val with | 0 => f10 | 1 => f15 | 2 => f8 | 3 => f13 | 4 => f14 | 5 => f11 | 6 => f12 | 7 => f9 | 8 => f2 | 9 => f7 | 10 => f0 | 11 => f5 | 12 => f6 | 13 => f3 | 14 => f4 | _ => f1
  | 11 => match b.val with | 0 => f11 | 1 => f12 | 2 => f9 | 3 => f14 | 4 => f15 | 5 => f8 | 6 => f13 | 7 => f10 | 8 => f3 | 9 => f4 | 10 => f1 | 11 => f6 | 12 => f7 | 13 => f0 | 14 => f5 | _ => f2
  | 12 => match b.val with | 0 => f12 | 1 => f9 | 2 => f14 | 3 => f11 | 4 => f8 | 5 => f13 | 6 => f10 | 7 => f15 | 8 => f4 | 9 => f1 | 10 => f6 | 11 => f3 | 12 => f0 | 13 => f5 | 14 => f2 | _ => f7
  | 13 => match b.val with | 0 => f13 | 1 => f10 | 2 => f15 | 3 => f8 | 4 => f9 | 5 => f14 | 6 => f11 | 7 => f12 | 8 => f5 | 9 => f2 | 10 => f7 | 11 => f0 | 12 => f1 | 13 => f6 | 14 => f3 | _ => f4
  | 14 => match b.val with | 0 => f14 | 1 => f11 | 2 => f12 | 3 => f9 | 4 => f10 | 5 => f15 | 6 => f8 | 7 => f13 | 8 => f6 | 9 => f3 | 10 => f4 | 11 => f1 | 12 => f2 | 13 => f7 | 14 => f0 | _ => f5
  | _ => match b.val with | 0 => f15 | 1 => f8 | 2 => f13 | 3 => f10 | 4 => f11 | 5 => f12 | 6 => f9 | 7 => f14 | 8 => f7 | 9 => f0 | 10 => f5 | 11 => f2 | 12 => f3 | 13 => f4 | 14 => f1 | _ => f6
-- END input 3

abbrev Law := E16 → E16 → E16
def labelled : Law := m_SG16_3
def centralProduct : Law := m_D8cpZ4

/-- Encode a^b b₀^t c^i by 4i+2b+t. Conjugation by c sends a to a b₀
and fixes b₀. This is the semidirect product (C₂ × C₂) ⋊ C₄. -/
def third (u v : E16) : E16 :=
  let i := u.val / 4
  let b := (u.val / 2) % 2
  let t := u.val % 2
  let j := v.val / 4
  let e := (v.val / 2) % 2
  let s := v.val % 2
  ⟨((i+j)%4)*4 + ((b+e)%2)*2 + (t+s+(i%2)*e)%2, by omega⟩

def Iso (A B : Law) (f g : E16 → E16) : Prop :=
  (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y) ∧
  (∀ x y, f (A x y) = B (f x) (f y))

def toD8 (x : E16) : E16 :=
  match x.val with
  | 0 => 0 | 1 => 5 | 2 => 2 | 3 => 15 | 4 => 1 | 5 => 12 | 6 => 3 | 7 => 6 | 8 => 8 | 9 => 13 | 10 => 10 | 11 => 7 | 12 => 9 | 13 => 4 | 14 => 11 | _ => 14
def toD8Inv (x : E16) : E16 :=
  match x.val with
  | 0 => 0 | 1 => 4 | 2 => 2 | 3 => 6 | 4 => 13 | 5 => 1 | 6 => 7 | 7 => 11 | 8 => 8 | 9 => 12 | 10 => 10 | 11 => 14 | 12 => 5 | 13 => 9 | 14 => 15 | _ => 3

def toPauli (x : E16) : E16 :=
  match x.val with
  | 0 => 0 | 1 => 8 | 2 => 4 | 3 => 14 | 4 => 1 | 5 => 9 | 6 => 5 | 7 => 15 | 8 => 2 | 9 => 10 | 10 => 6 | 11 => 12 | 12 => 3 | 13 => 11 | 14 => 7 | _ => 13
def toPauliInv (x : E16) : E16 :=
  match x.val with
  | 0 => 0 | 1 => 4 | 2 => 8 | 3 => 12 | 4 => 2 | 5 => 6 | 6 => 10 | 7 => 14 | 8 => 1 | 9 => 5 | 10 => 9 | 11 => 13 | 12 => 11 | 13 => 15 | 14 => 3 | _ => 7

def toThird (x : E16) : E16 :=
  match x.val with
  | 0 => 0 | 1 => 4 | 2 => 8 | 3 => 12 | 4 => 1 | 5 => 5 | 6 => 13 | 7 => 9 | 8 => 2 | 9 => 6 | 10 => 10 | 11 => 14 | 12 => 3 | 13 => 7 | 14 => 15 | _ => 11
def toThirdInv (x : E16) : E16 :=
  match x.val with
  | 0 => 0 | 1 => 4 | 2 => 8 | 3 => 12 | 4 => 1 | 5 => 5 | 6 => 9 | 7 => 13 | 8 => 2 | 9 => 7 | 10 => 10 | 11 => 15 | 12 => 3 | 13 => 6 | 14 => 11 | _ => 14

theorem duplicate :
    Iso labelled centralProduct toD8 toD8Inv := by
  unfold Iso
  decide

theorem atlasPauli :
    Iso labelled G_PauliMul toPauli toPauliInv := by
  unfold Iso
  decide

theorem atlasThird :
    Iso third G_C4xC2semiC2Mul toThird toThirdInv := by
  unfold Iso
  decide

/-- The old row has a central element whose square differs from the identity.
Every central element in the corrected row has square equal to the identity. -/
theorem separated (f g : E16 → E16) : ¬ Iso labelled third f g := by
  rintro ⟨left, right, mul⟩
  have z : ∀ x, labelled 4 x = labelled x 4 := by decide
  have central : ∀ y, third (f 4) y = third y (f 4) := by
    intro y
    rw [← right y, ← mul, ← mul, z]
  have squares : ∀ x : E16, (∀ y, third x y = third y x) → third x x = 0 := by decide
  have identity : ∀ y : E16, third y 0 = y := by decide
  have hzero : f 0 = 0 := by
    have h := mul 0 (g 0)
    rw [show labelled 0 (g 0) = g 0 from (by decide : ∀ x, labelled 0 x = x) _, right, identity] at h
    exact h.symm
  have h : f (labelled 4 4) = f 0 := by rw [mul, squares _ central, hzero]
  have bad := congrArg g h
  rw [left, left] at bad
  exact (by decide : labelled 4 4 ≠ 0) bad

#print axioms duplicate
#print axioms atlasPauli
#print axioms atlasThird
#print axioms separated

/-- Right progressions with four distinct entries, as in Order64Abelian. -/
def Hits (A : Law) (S : E16 → Bool) (x g : E16) : Prop :=
  let y := A x g
  let z := A y g
  let w := A z g
  S x = true ∧ S y = true ∧ S z = true ∧ S w = true ∧
    x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w

def Free (A : Law) (S : E16 → Bool) : Prop := ∀ x g, ¬ Hits A S x g

def size (S : E16 → Bool) : Nat := ((List.finRange 16).filter S).length

def Exact (A : Law) (n : Nat) : Prop :=
  (∃ S, Free A S ∧ size S = n) ∧ ∀ S, Free A S → size S ≤ n

private theorem count_sum (S : E16 → Bool) (l : List E16) :
    (l.filter S).length = (l.map (fun x => (S x).toNat)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases h : S x <;> simp [h, ih, Nat.add_comm]

private theorem weight (S : E16 → Bool) :
    size S =
      (S 0).toNat + (S 1).toNat + (S 2).toNat + (S 3).toNat +
      (S 4).toNat + (S 5).toNat + (S 6).toNat + (S 7).toNat +
      (S 8).toNat + (S 9).toNat + (S 10).toNat + (S 11).toNat +
      (S 12).toNat + (S 13).toNat + (S 14).toNat + (S 15).toNat := by
  unfold size
  rw [count_sum, show List.finRange 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] from by decide]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

private theorem block {A : Law} {S : E16 → Bool} (h : Free A S)
    (x y z w g : E16)
    (e : A x g = y ∧ A y g = z ∧ A z g = w ∧
         x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w) :
    (S x).toNat + (S y).toNat + (S z).toNat + (S w).toNat ≤ 3 := by
  have f := h x g
  unfold Hits at f
  dsimp only at f
  rw [e.1, e.2.1, e.2.2.1] at f
  have miss : ¬(S x = true ∧ S y = true ∧ S z = true ∧ S w = true) :=
    fun ⟨a,b,c,d⟩ => f ⟨a,b,c,d,e.2.2.2⟩
  clear f
  revert miss
  cases S x <;> cases S y <;> cases S z <;> cases S w <;> decide

private theorem clique (a b c d : Nat) (ab : a + b ≤ 3) (ac : a + c ≤ 3)
    (ad : a + d ≤ 3) (bc : b + c ≤ 3) (bd : b + d ≤ 3) (cd : c + d ≤ 3) :
    a + b + c + d ≤ 5 := by omega

/-- The AP edges cover two disjoint cliques of four opposite pairs each. -/
theorem labelled_max : Exact labelled 10 := by
  constructor
  · refine ⟨fun i => decide (i.val < 10), ?_, by decide⟩
    unfold Free Hits
    decide
  intro S h
  have e03 := block h 0 3 8 11 3 (by decide)
  have e05 := block h 0 5 8 13 5 (by decide)
  have e06 := block h 0 6 8 14 6 (by decide)
  have e35 := block h 3 5 11 13 14 (by decide)
  have e36 := block h 3 6 11 14 5 (by decide)
  have e56 := block h 5 6 13 14 11 (by decide)
  have e12 := block h 1 2 9 10 11 (by decide)
  have e14 := block h 1 4 9 12 5 (by decide)
  have e17 := block h 1 7 9 15 14 (by decide)
  have e24 := block h 2 4 10 12 6 (by decide)
  have e27 := block h 2 7 10 15 5 (by decide)
  have e47 := block h 4 7 12 15 3 (by decide)
  have left := clique ((S 0).toNat + (S 8).toNat) ((S 3).toNat + (S 11).toNat) ((S 5).toNat + (S 13).toNat) ((S 6).toNat + (S 14).toNat)
  have right := clique ((S 1).toNat + (S 9).toNat) ((S 2).toNat + (S 10).toNat) ((S 4).toNat + (S 12).toNat) ((S 7).toNat + (S 15).toNat)
  rw [weight]
  omega

/-- Four disjoint orbits of the order-four generator meet every complement. -/
theorem third_max : Exact third 12 := by
  constructor
  · refine ⟨fun i => decide (i.val < 12), ?_, by decide⟩
    unfold Free Hits
    decide
  intro S h
  have e0 := block h 0 4 8 12 4 (by decide)
  have e1 := block h 1 5 9 13 4 (by decide)
  have e2 := block h 2 6 10 14 4 (by decide)
  have e3 := block h 3 7 11 15 4 (by decide)
  rw [weight]
  omega

#print axioms labelled_max
#print axioms third_max
end Order16Correction
