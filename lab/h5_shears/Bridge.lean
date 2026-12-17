import Shear
import Neon4Erdos142.HeisenbergH5

namespace H5Shear
open HeisenbergH5

def decode (p : Pt) : P := (ptX p, ptY p, ptZ p)
def encode (p : P) : Pt := mkPt p.1 p.2.1 p.2.2

theorem decode_encode (p : P) : decode (encode p) = p := by
  rcases p with ⟨x, y, z⟩
  simp only [decode, encode, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> apply Fin.ext <;> simp [ptX, ptY, ptZ, mkPt] <;> omega

theorem encode_decode : ∀ p : Pt, encode (decode p) = p := by decide +kernel

private theorem decode_mkPt (x y z : K) : decode (mkPt x y z) = (x, y, z) :=
  decode_encode (x, y, z)

theorem decode_mul (p g : Pt) : decode (hMul p g) = mul (decode p) (decode g) := by
  simp only [hMul, decode_mkPt]
  simp only [mul, decode, Prod.mk.injEq]
  refine ⟨rfl, rfl, ?_⟩
  apply Fin.ext
  simp only [Fin.val_add, Fin.val_mul, ← Nat.add_mod]

theorem decode_step (p g : Pt) (n : Nat) : decode (hStep p g n) = step (decode p) (decode g) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [hStep, step, decode_mul, ih]

theorem decode_toAG (p : Pt) : decode (toAG p) = shear (form 0 0 0) (decode p) := by
  simp only [toAG, decode_mkPt]
  simp only [shear, decode, form, Prod.mk.injEq]
  refine ⟨trivial, trivial, ?_⟩
  have e : ∀ x y z : K,
      (⟨(z.val + 2 * x.val * y.val) % 5, by omega⟩ : K) =
        z + (2*x*y + 0*x + 0*y + 0) := by decide +kernel
  exact e _ _ _

theorem dossier_straight (p g : Pt) (n : Nat) :
    decode (toAG (hStep p g (n + 1))) =
    add (decode (toAG (hStep p g n))) (direction 0 0 (decode p) (decode g)) := by
  rw [decode_toAG, decode_toAG, decode_step, decode_step, step, one_step, invariant]

#print axioms decode_encode
#print axioms encode_decode
#print axioms decode_mul
#print axioms decode_step
#print axioms decode_toAG
#print axioms dossier_straight
end H5Shear
