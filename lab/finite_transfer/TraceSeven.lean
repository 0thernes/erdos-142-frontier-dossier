/- The seven coefficient representation in module 130.
   Multiplication is cyclic convolution. The trace kills the constant vector. -/
namespace Erdos142.M04_F7n_SkewSymmetryAnnihilation

structure Cyc7 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int
  c6 : Int
def c7Conj (a : Cyc7) : Cyc7 := ⟨a.c0, a.c6, a.c5, a.c4, a.c3, a.c2, a.c1⟩
def c7Mul (a b : Cyc7) : Cyc7 :=
  ⟨a.c0*b.c0 + a.c1*b.c6 + a.c2*b.c5 + a.c3*b.c4 + a.c4*b.c3 + a.c5*b.c2 + a.c6*b.c1,
   a.c0*b.c1 + a.c1*b.c0 + a.c2*b.c6 + a.c3*b.c5 + a.c4*b.c4 + a.c5*b.c3 + a.c6*b.c2,
   a.c0*b.c2 + a.c1*b.c1 + a.c2*b.c0 + a.c3*b.c6 + a.c4*b.c5 + a.c5*b.c4 + a.c6*b.c3,
   a.c0*b.c3 + a.c1*b.c2 + a.c2*b.c1 + a.c3*b.c0 + a.c4*b.c6 + a.c5*b.c5 + a.c6*b.c4,
   a.c0*b.c4 + a.c1*b.c3 + a.c2*b.c2 + a.c3*b.c1 + a.c4*b.c0 + a.c5*b.c6 + a.c6*b.c5,
   a.c0*b.c5 + a.c1*b.c4 + a.c2*b.c3 + a.c3*b.c2 + a.c4*b.c1 + a.c5*b.c0 + a.c6*b.c6,
   a.c0*b.c6 + a.c1*b.c5 + a.c2*b.c4 + a.c3*b.c3 + a.c4*b.c2 + a.c5*b.c1 + a.c6*b.c0⟩
def c7Trace (a : Cyc7) : Int := 6 * a.c0 - a.c1 - a.c2 - a.c3 - a.c4 - a.c5 - a.c6
def gnorm7 (a : Cyc7) : Int := c7Trace (c7Mul a (c7Conj a))

/-- The exact gap is seven times the dispersion of the six nonzero slots. -/
theorem trace_gap (u : Cyc7) :
    6 * gnorm7 u - c7Trace u * c7Trace u =
    7 * ((u.c2 - u.c1) * (u.c2 - u.c1) +
         (u.c3 - u.c1) * (u.c3 - u.c1) +
         (u.c3 - u.c2) * (u.c3 - u.c2) +
         (u.c4 - u.c1) * (u.c4 - u.c1) +
         (u.c4 - u.c2) * (u.c4 - u.c2) +
         (u.c4 - u.c3) * (u.c4 - u.c3) +
         (u.c5 - u.c1) * (u.c5 - u.c1) +
         (u.c5 - u.c2) * (u.c5 - u.c2) +
         (u.c5 - u.c3) * (u.c5 - u.c3) +
         (u.c5 - u.c4) * (u.c5 - u.c4) +
         (u.c6 - u.c1) * (u.c6 - u.c1) +
         (u.c6 - u.c2) * (u.c6 - u.c2) +
         (u.c6 - u.c3) * (u.c6 - u.c3) +
         (u.c6 - u.c4) * (u.c6 - u.c4) +
         (u.c6 - u.c5) * (u.c6 - u.c5)) := by
  unfold gnorm7 c7Trace c7Mul c7Conj
  dsimp
  grind +ring

theorem cyc7_trace_sq_le_6_gnorm7 (u : Cyc7) : c7Trace u * c7Trace u <= 6 * gnorm7 u := by
  have gap := trace_gap u
  have hs : ∀ x : Int, 0 ≤ x * x := by
    intro x
    rcases Int.le_total 0 x with h | h
    · exact Int.mul_nonneg h h
    · have hh : 0 ≤ -x := by omega
      simpa [Int.neg_mul, Int.mul_neg] using Int.mul_nonneg hh hh
  have h0 := hs (u.c2 - u.c1)
  have h1 := hs (u.c3 - u.c1)
  have h2 := hs (u.c3 - u.c2)
  have h3 := hs (u.c4 - u.c1)
  have h4 := hs (u.c4 - u.c2)
  have h5 := hs (u.c4 - u.c3)
  have h6 := hs (u.c5 - u.c1)
  have h7 := hs (u.c5 - u.c2)
  have h8 := hs (u.c5 - u.c3)
  have h9 := hs (u.c5 - u.c4)
  have h10 := hs (u.c6 - u.c1)
  have h11 := hs (u.c6 - u.c2)
  have h12 := hs (u.c6 - u.c3)
  have h13 := hs (u.c6 - u.c4)
  have h14 := hs (u.c6 - u.c5)
  omega

end Erdos142.M04_F7n_SkewSymmetryAnnihilation
#print axioms Erdos142.M04_F7n_SkewSymmetryAnnihilation.trace_gap
#print axioms Erdos142.M04_F7n_SkewSymmetryAnnihilation.cyc7_trace_sq_le_6_gnorm7
