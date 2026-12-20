-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Alexander Stephen Donahue, 2026. Lean 4.35.0. Std only.
import Std
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 100000

namespace NineBarrier

def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fac n

def denA := fac 246 * fac 732 * fac 1047 * fac 732 * fac 246
def denB := fac 3 * fac 18 * fac 192 * fac 720 * fac 1137 *
    fac 720 * fac 192 * fac 18 * fac 3
def denK :=
  (fac 3 * fac 9 * fac 54 * fac 105 * fac 75)^2 *
  (fac 9 * fac 84 * fac 255 * fac 279 * fac 105)^2 *
  (fac 54 * fac 255 * fac 429 * fac 255 * fac 54)

theorem sizes :
    fac 3003 < 2^6327 * denA ∧ fac 3003 < 2^6377 * denB ∧
    2^5630 * denK < denA := by
  decide +kernel

/-- Carry-free words of base 25, with digits from zero to four. -/
inductive Word : Nat → Int → Prop
  | zero : Word 0 0
  | next {k : Nat} {t : Int} (digit : Int) (lo : 0 ≤ digit) (hi : digit < 5)
      (tail : Word k t) : Word (k+1) (digit+25*t)

theorem output {n : Nat} {x y u v : Int}
    (hx : Word n x) (hy : Word n y) (hu : Word n u) (hv : Word n v)
    (eq : 15*y-x=15*v-u ∨ 5*y-3*x=5*v-3*u) : x=u ∧ y=v := by
  induction n generalizing x y u v with
  | zero => cases hx; cases hy; cases hu; cases hv; exact ⟨rfl,rfl⟩
  | succ n ih =>
    cases hx with | @next _ X i li ui tx =>
     cases hy with | @next _ Y j lj uj ty =>
      cases hu with | @next _ U p lp up tu =>
       cases hv with | @next _ V q lq uq tv =>
        have di : i=p := by
          have h : ∃ z : Int, i-p=5*z := by
            rcases eq with h|h
            · exact ⟨3*(j-q)+75*(Y-V)-5*(X-U),by omega⟩
            · exact ⟨2*(j-q)+50*(Y-V)-30*(X-U)-(i-p),by omega⟩
          obtain ⟨z,hz⟩ := h
          omega
        have dj : j=q := by
          have h : ∃ z : Int, j-q=5*z := by
            rcases eq with h|h
            · exact ⟨2*(X-U)-30*(Y-V)-(j-q),by omega⟩
            · exact ⟨3*(X-U)-5*(Y-V),by omega⟩
          obtain ⟨z,hz⟩ := h
          omega
        have t := ih tx ty tu tv (by omega)
        omega

theorem identities (x y s : Int) :
    let a := s + 10*y-2*x
    let b := x+5*y
    a-3*b=s-5*(x+y) ∧ a-2*b=s-4*x ∧ a+2*b=s+20*y ∧
    a+3*b=s+(x+25*y) ∧ a+b=s+(15*y-x) ∧ a-b=s+(5*y-3*x) := by
  dsimp
  omega

theorem gap {L w t : Nat} (lp : 1 ≤ L)
    (hw : 2^(5630*(2*L-1)) ≤ w)
    (ht : t ≤ 2^(6377*(L+1)+2)) :
    2^(401*L)*t^7 ≤ 2^67173*w^4 := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 7))
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw 4))
  rw [← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add,← Nat.pow_add]
  exact Nat.le_of_eq (congrArg (fun e : Nat => 2^e) (by omega))

/-- The pivot determines both base-25 words. This is used in the blocking family. -/
theorem pivotInj {n : Nat} {x y u v : Int}
    (hx : Word n x) (hy : Word n y) (hu : Word n u) (hv : Word n v)
    (eq : 10*y-2*x=10*v-2*u) : x=u ∧ y=v := by
  induction n generalizing x y u v with
  | zero => cases hx; cases hy; cases hu; cases hv; exact ⟨rfl,rfl⟩
  | succ n ih =>
    cases hx with | @next _ X i li ui tx =>
     cases hy with | @next _ Y j lj uj ty =>
      cases hu with | @next _ U p lp up tu =>
       cases hv with | @next _ V q lq uq tv =>
        have di : i=p := by
          have h : i-p=5*(j-q+25*(Y-V)-5*(X-U)) := by omega
          omega
        have dj : j=q := by
          have h : j-q=5*(X-U-5*(Y-V)) := by omega
          omega
        have t := ih tx ty tu tv (by omega)
        omega

/-- Strict lower bound from the strict word-count hypothesis in the paper. -/
theorem gapStrict {L w t : Nat} (lp : 1 ≤ L)
    (hw : 2^(5630*(2*L-1)) < w)
    (ht : t ≤ 2^(6377*(L+1)+2)) :
    2^(401*L)*t^7 < 2^67173*w^4 := by
  have lower := gap (w := 2^(5630*(2*L-1))) lp (Nat.le_refl _) ht
  exact Nat.lt_of_le_of_lt lower (Nat.mul_lt_mul_of_pos_left
    (Nat.pow_lt_pow_left hw (by decide : (4 : Nat) ≠ 0)) (Nat.pow_pos (by decide)))

end NineBarrier
#print axioms NineBarrier.sizes
#print axioms NineBarrier.output
#print axioms NineBarrier.identities
#print axioms NineBarrier.gap
#print axioms NineBarrier.pivotInj
#print axioms NineBarrier.gapStrict
