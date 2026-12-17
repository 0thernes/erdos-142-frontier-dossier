import Base
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Interior
open Triangle
variable {k m n h R t s q r d M C : Nat}

/-- Truncating the weight at a block boundary gives a lower bound on
    the odd moment even when some of the points are beyond that cut. -/
theorem cut (hk : 3 ≤ k) (ht : t*q ≤ n) :
    2*(t*q)*h ≤ moment k n h + t*(t+1)*q*rank k q := by
  have e := complement k n h
  rcases scoreSpec k n h with z|⟨A,ha,he,hw⟩
  · have u := Nat.mul_le_mul_right h (Nat.mul_le_mul_left 2 ht)
    omega
  have w := wtTail A (t*q) (n-t*q)
  have s := wtTiles hk ha t q
  rw [Nat.add_sub_of_le ht,he,hw] at w
  have id : 2*n*h = 2*(t*q)*h + 2*(n-t*q)*h := by
    have u := congrArg (fun x => 2*x*h) (Nat.add_sub_of_le ht)
    grind
  omega

theorem squareError (hm : 0 < m) (ht : t ≤ m) (hs : s ≤ R) :
    m*s*s + (t*t + t*(m+1))*R*R ≤ 4*m*m*R*R := by
  have h1 := Nat.mul_le_mul_left m (Nat.mul_self_le_mul_self hs)
  have h2 := Nat.mul_self_le_mul_self ht
  have h3 := Nat.mul_le_mul_right (m+1) ht
  have hm1 : m ≤ m*m := by simpa using Nat.mul_le_mul_left m hm
  have fac : m + t*t + t*(m+1) ≤ 4*m*m := by
    rw [Nat.mul_succ] at h3
    rw [Nat.mul_succ t m]
    grind
  have h4 := Nat.mul_le_mul_right (R*R) fac
  grind

theorem polynomial (hm : 0 < m) (ht : t ≤ m) (hs : s ≤ R)
    (he : m*h = t*R+s) (hb : m*(m*r) ≤ (m+1)*R)
    (hw : 2*(t*q)*h ≤ M + t*(t+1)*q*r) :
    m*m*m*q*h*h ≤ m*m*R*M + 4*m*m*q*R*R := by
  have e1 := Nat.mul_le_mul_left (m*m*R) hw
  have e2 := Nat.mul_le_mul_left (t*(t+1)*q*R) hb
  have e3 := Nat.mul_le_mul_left q (squareError hm ht hs)
  have ident :
      m*m*m*q*h*h + t*(t+1)*q*R*((m+1)*R) =
      m*m*R*(2*(t*q)*h) + q*(m*s*s + (t*t+t*(m+1))*R*R) := by
    rw [show m*m*m*q*h*h = m*q*(m*h)*(m*h) by ac_rfl,
      show m*m*R*(2*(t*q)*h) = 2*m*q*(m*h)*t*R by grind, he]
    grind
  have step : m*m*R*(2*(t*q)*h) ≤ m*m*R*M + t*(t+1)*q*R*((m+1)*R) := by
    rw [Nat.mul_add] at e1
    apply Nat.le_trans e1
    exact Nat.add_le_add_left (by
      rw [show m*m*R*(t*(t+1)*q*r) = t*(t+1)*q*R*(m*(m*r)) by ac_rfl]
      exact e2) _
  rw [show q*(4*m*m*R*R) = 4*m*m*q*R*R by ac_rfl] at e3
  omega
theorem finiteForward (hk : 3 ≤ k) (hm : 0 < m) (hn : m*m ≤ n)
    (hh : 0 < h) (hr : h ≤ rank k n)
    (hb : m*(m*rank k (n/m)) ≤ (m+1)*rank k n) :
    m*(n*h*h) ≤ m*(rank k n * moment k n h) + 5*n*rank k n*rank k n := by
  let q := n/m
  let R := rank k n
  let t := m*h/R
  have hp : 0 < R := Nat.lt_of_lt_of_le hh hr
  have ht : t ≤ m := by
    have l : t*R ≤ m*h := Nat.div_mul_le_self _ _
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans l (Nat.mul_le_mul_left m hr)) hp
  have bd : t*q ≤ n := Nat.le_trans (Nat.mul_le_mul_right q ht) (Nat.mul_div_le _ _)
  have e : m*h = t*R+(m*h)%R := by
    rw [Nat.mul_comm t R]
    exact (Nat.div_add_mod _ _).symm
  have main := polynomial hm ht (Nat.le_of_lt (Nat.mod_lt (m*h) hp)) e hb (cut hk bd)
  have eq : m*q + n%m = n := Nat.div_add_mod _ _
  have md := Nat.le_trans (Nat.mul_le_mul_left m (Nat.le_of_lt (Nat.mod_lt n hm))) hn
  have e1 := Nat.mul_le_mul md (Nat.mul_self_le_mul_self hr)
  have e2 := Nat.mul_le_mul_left (4*(R*R)) (show m*q ≤ n by omega)
  apply Nat.le_of_mul_le_mul_left _ hm
  change m*(m*(n*h*h)) ≤ m*(m*(R * moment k n h) + 5*n*R*R)
  calc
    _ = m*m*m*q*h*h + m*((m*(n%m))*(h*h)) := by
      have v := congrArg (fun x => m*m*x*h*h) eq
      grind
    _ ≤ (m*m*R*moment k n h + 4*m*m*q*R*R) + m*(n*(R*R)) :=
      Nat.add_le_add main (Nat.mul_le_mul_left m e1)
    _ = m*m*R*moment k n h + m*(4*(R*R)*(m*q)) + m*(n*(R*R)) := by grind
    _ ≤ m*m*R*moment k n h + m*(4*(R*R)*n) + m*(n*(R*R)) :=
      Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left m e2) _) _
    _ = _ := by grind

theorem absorb {p A B b : Nat} (hm : 0 < m) (hb : (p+1)*b ≤ m)
    (h : m*A ≤ m*B + b*A) : p*A ≤ (p+1)*B := by
  apply Nat.le_of_mul_le_mul_left _ hm
  have e := Nat.mul_le_mul_left (p+1) h
  have g := Nat.mul_le_mul_right A hb
  grind

theorem uniform (hk : 3 ≤ k) (hd : Double k) (C p : Nat) :
    ∃ N, ∀ n, N ≤ n → ∀ h, 0 < h → h ≤ rank k n → rank k n ≤ C*h →
      p*(n*h*h) ≤ (p+1)*(rank k n * moment k n h) := by
  obtain ⟨m,hm,blk⟩ := blocks hd ((p+1)*(5*C*C))
  have hp : 0 < m := by omega
  obtain ⟨B,hB⟩ := blk m
  refine ⟨m*m + m*B,?_⟩
  intro n hn h hh hr hc
  have hq : B ≤ n/m := (Nat.le_div_iff_mul_le hp).2 (by rw [Nat.mul_comm]; omega)
  have hb := Nat.le_trans (hB _ hq)
      (Nat.mul_le_mul_left _ (rankMono hk (Nat.mul_div_le n m)))
  apply absorb hp (Nat.le_of_lt hm)
  apply Nat.le_trans (finiteForward hk hp (by omega) hh hr hb)
  apply Nat.add_le_add_left
  rw [show 5*C*C*(n*h*h) = 5*n*(C*h)*(C*h) by grind]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hc) hc
end Interior
