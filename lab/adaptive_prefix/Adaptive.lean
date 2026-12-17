import Bands
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! Exact natural-number checks for the adaptive SP-46 argument.
The moving-window study has a different recursive scale. -/
namespace Adaptive
open Uniform TwoBands

def Split (m s : Nat) := ∀ t, t ≤ m → 51*r t + 100*r (m-t) ≤ 200*s

theorem split_margin {s m u x : Nat} (a : Split m s) (hu : 2*s = r m+u)
    (hx : x ≤ m) :
    100*(2*r m + r x + 4*r (m-x)) + 3*u ≤ 400*(s+r m) := by
  have H := a x hx
  have v := mono (show m-x ≤ m by omega)
  omega

theorem pure_margin {m s u n c : Nat} (a : Split m s) (hu : 2*s = r m+u)
    (hn : n ≤ 3*m) (hs : s ≤ c)
    (bound : s+r m ≤ c + r (3*m-n)) :
    100*r n + 3*u ≤ 400*c := by
  by_cases h : n ≤ 2*m
  · have h1 := mono h
    have h2 := twice m
    omega
  let x := n-2*m
  have hx : x ≤ m := by unfold x; omega
  have g := split_margin a hu hx
  have r1 := sn (show n ≤ 2*m+x by unfold x; omega)
  rw [show 3*m-n=m-x by unfold x; omega] at bound
  omega

theorem pure_split {m s u : Nat} (a : Split m s) (hu : 2*s = r m+u)
    (half : ∀ t, 2*t ≤ 3*m → 2*r t ≤ 3*r m+2*u) :
    Split (3*m) (s+r m) := by
  intro t ht
  by_cases h : t ≤ m
  · have b := sn (show 3*m-t ≤ 2*m+(m-t) by omega)
    have c := a t h
    omega
  by_cases h1 : 2*t ≤ 3*m
  · have b := half t h1
    have c := mono (show 3*m-t ≤ 2*m by omega)
    have d := twice m
    omega
  by_cases h2 : t ≤ 2*m
  · have b := half (3*m-t) (by omega)
    have c := mono h2
    have d := twice m
    omega
  have b := mono ht
  have c := many 3 m
  have d := mono (show 3*m-t ≤ m by omega)
  omega

/-- Two coordinated pieces always splice, in either orientation after translation. -/
theorem coordinated {m : Nat} {S T : List Nat} (s : Good S m) (t : Good T (8*m)) :
    Good (bands m S T) (10*m) := by
  have t9 : Good T (9*m) := ⟨t.1,fun x hx => by have := t.2.1 x hx; omega,t.2.2⟩
  have g := band_good s t9
  refine ⟨g.1,?_,g.2.2⟩
  intro x hx
  rcases List.mem_append.mp hx with a|b
  · have := s.2.1 _ a
    omega
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp b
  have := t.2.1 y (List.mem_filter.mp hy).1
  omega

/-- Loss of an 18-cell optimum is small along a slow three-step run. -/
theorem triple_loss {m u v : Nat}
    (tel : v + r (3*m) + r (9*m) + r (27*m) =
      u + 3*r m + 3*r (3*m) + 3*r (9*m))
    (slow : 10000*v ≤ 10001*u) :
    10000*(18*r m) ≤ 10000*r (18*m) + 9*u := by
  have h := many 3 m
  have p := many 3 (3*m)
  rw [show 3*(3*m)=9*m by omega] at p
  have k := many 3 (9*m)
  rw [show 3*(9*m)=27*m by omega] at k
  have l := subadd (18*m) (9*m)
  rw [show 18*m+9*m=27*m by omega] at l
  omega

theorem record {m u v f g d D : Nat}
    (first : 6*r m = r (6*m)+f)
    (second : 6*r (3*m) = r (6*(3*m))+g)
    (debt : 3*r m = r (3*m)+d) (next : v = u+d)
    (drop : 5*g+18*v ≤ 3*(5*f+18*u))
    (defect : 18*r m = r (18*m)+D) :
    5*D ≤ 36*u+21*f := by
  have h := twice (3*m)
  rw [show 2*(3*m)=6*m by omega] at h
  rw [show 6*(3*m)=18*m by omega] at second
  omega

theorem seventeen {u f w D : Nat} (hu : 0 < u)
    (hd : 5*D ≤ 36*u+21*f) (cells : 17000*w ≤ 1000*D+1001*u) :
    1000*w < 499*u+249*f ∧ 4*u ≤ 1000*(2*u+f)-4000*w := by omega

theorem reset_margin {base c g u a b : Nat}
    (start : 1000*base+4*u ≤ 4000*c)
    (part : 1000*g ≤ 4000*a+2*u) (whole : b ≤ base+g) :
    1000*b + u ≤ 4000*(c+a) := by omega

theorem propagate_record {u v w R R' f d e K : Nat}
    (grow : R' ≤ 9*R) (steps : v = u+d) (steps' : w = v+e)
    (cost : f ≤ 3*d+e) (base : 5*R ≤ K*(5*f+18*u)) :
    R' ≤ 60*K*w := by
  have h : 5*f+18*u ≤ 33*w := by omega
  have t := Nat.mul_le_mul_left K h
  rw [Nat.mul_left_comm K 33] at t
  rw [Nat.mul_assoc 60]
  omega

theorem uniform_gain {R c n u K : Nat}
    (rate : R ≤ 60*K*u) (cap : r n ≤ 10*R)
    (margin : 1000*r n+u ≤ 4000*c) :
    600000*K*r n+r n ≤ 2400000*K*c := by
  have h := Nat.mul_le_mul_left (600*K) margin
  rw [Nat.mul_add,Nat.mul_assoc 600,Nat.mul_assoc 600,
      Nat.mul_left_comm K 1000,Nat.mul_assoc 600,Nat.mul_left_comm K 4000] at h
  rw [Nat.mul_assoc 60] at rate
  rw [Nat.mul_assoc 600000,Nat.mul_assoc 2400000]
  omega

#print axioms split_margin
#print axioms pure_margin
#print axioms pure_split
#print axioms coordinated
#print axioms triple_loss
#print axioms record
#print axioms seventeen
#print axioms reset_margin
#print axioms propagate_record
#print axioms uniform_gain
end Adaptive
