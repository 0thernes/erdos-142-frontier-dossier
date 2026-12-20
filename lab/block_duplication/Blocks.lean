import Triangle
/- Duplicating consecutive blocks gives a two-valued error on all pair sums. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Insertion
open Triangle

def row (b x : Nat) := (x+b)/(2*b)
def fold (b x : Nat) := x - b*row b x
def copy (b : Nat) (A : Seq) : Seq := fun x => A (fold b x)

theorem inside_band {x b r y : Nat}
    (e : r+2*y=x+b) (er : r < 2*b) (l : b ≤ y) :
    y + (x-y) = x ∧ 2*(x-y) < x+b ∧ x ≤ 2*(x-y)+b := by omega

theorem band {b : Nat} (hb : 0 < b) (x : Nat) :
    b*row b x + fold b x = x ∧ 2*fold b x < x+b ∧ x ≤ 2*fold b x+b := by
  have h := Nat.mod_add_div (x+b) (2*b)
  have h' := Nat.mod_lt (x+b) (show 0 < 2*b by omega)
  rw [Nat.mul_assoc] at h
  unfold fold row
  by_cases h0 : (x+b)/(2*b)=0
  · rw [h0, Nat.mul_zero] at h ⊢
    omega
  · have le := Nat.mul_le_mul_left b (Nat.pos_of_ne_zero h0)
    rw [Nat.mul_one] at le
    exact inside_band h h' le

def near (b u v : Nat) : Prop := u = v ∨ u+b = v ∨ v+b = u

theorem pairs {b : Nat} (hb : 0 < b) {x y u w : Nat} (eq : x+y = u+w) :
    near b (fold b x + fold b y) (fold b u + fold b w) := by
  obtain ⟨hx,_,_⟩ := band hb x
  obtain ⟨hy,_,_⟩ := band hb y
  obtain ⟨hu,_,_⟩ := band hb u
  obtain ⟨hw,_,_⟩ := band hb w
  have ax := band hb x
  have ay := band hb y
  have au := band hb u
  have aw := band hb w
  have h1 : b*(row b x + row b y) = b*row b x + b*row b y := Nat.mul_add ..
  have h2 : b*(row b u + row b w) = b*row b u + b*row b w := Nat.mul_add ..
  have small (v z : Nat) (hv : b*v < b*z+2*b) : v ≤ z+1 := by
    apply Nat.le_of_not_gt
    intro hh
    have le := Nat.mul_le_mul_left b (show z+2 ≤ v by omega)
    rw [Nat.mul_add, Nat.mul_two] at le
    omega
  have e := small (row b x + row b y) (row b u + row b w) (by omega)
  have f := small (row b u + row b w) (row b x + row b y) (by omega)
  rcases show row b x + row b y = row b u + row b w ∨
      row b x + row b y = row b u + row b w + 1 ∨
      row b u + row b w = row b x + row b y + 1 by omega with h|h|h
  · rw [h] at h1
    exact Or.inl (by omega)
  · rw [h, Nat.mul_succ] at h1
    exact Or.inr (Or.inl (by omega))
  · rw [h, Nat.mul_succ] at h2
    exact Or.inr (Or.inr (by omega))

theorem separate {b x y : Nat} (hb : 0 < b) (h : x < y)
    (he : fold b x = fold b y) : x+b ≤ y := by
  have hx := band hb x
  have hy := band hb y
  have lt : row b x < row b y := by
    apply Nat.lt_of_not_ge
    intro hh
    have := Nat.mul_le_mul_left b (show row b y ≤ row b x by omega)
    omega
  have le := Nat.mul_le_mul_left b (show row b x + 1 ≤ row b y from lt)
  rw [Nat.mul_succ] at le
  omega

/-- The first three labels are not constant. Labels may repeat. -/
def pattern (k b : Nat) (v : Nat → Nat) : Prop :=
  (v 0 ≠ v 1 ∨ v 1 ≠ v 2) ∧
  ∀ i j u w, i < k → j < k → u < k → w < k → i+j = u+w →
    near b (v i + v j) (v u + v w)

def clean (k b : Nat) (A : Seq) : Prop :=
  ∀ v, pattern k b v → ¬ ∀ i, i < k → A (v i) = true

theorem projected {b : Nat} (hb : 0 < b) (k x d : Nat) (hd : 0 < d) :
    pattern k b (fun i => fold b (x+i*d)) := by
  constructor
  · simp only [Nat.zero_mul,Nat.add_zero,Nat.one_mul,Nat.two_mul]
    by_cases e : fold b x = fold b (x+d)
    · right
      intro f
      have le := separate hb (show x < x+d by omega) e
      have le' := separate hb (show x+d < x+(d+d) by omega) f
      have hx := band hb x
      have hy := band hb (x+(d+d))
      omega
    · exact Or.inl e
  · intro i j u w _ _ _ _ eq
    apply pairs hb
    have h := congrArg (fun t => t*d) eq
    rw [Nat.add_mul,Nat.add_mul] at h
    omega

theorem lifted {k b : Nat} {A : Seq} (hb : 0 < b) (h : clean k b A) :
    Good k (copy b A) := by
  intro x d hd
  exact h _ (projected hb k x d hd)

theorem shift_block {b : Nat} (hb : 0 < b) (y : Nat) :
    fold b (y+2*b) = fold b y + b := by
  have e : row b (y+2*b) = row b y + 1 := by
    unfold row
    rw [show y+2*b+b = y+b+2*b by omega, Nat.add_div_right _ (by omega)]
  have a := (band hb (y+2*b)).1
  have c := (band hb y).1
  rw [e,Nat.mul_succ] at a
  omega

theorem block {b : Nat} (hb : 0 < b) (m y : Nat) :
    fold b (2*(m*b)+y) = m*b + fold b y := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul m b,Nat.mul_add 2, show 2*(m*b)+2*b+y=2*(m*b)+y+2*b by omega,
      shift_block hb,ih]
    omega

theorem starts {b y : Nat} (hy : y < b) :
    fold b y = y ∧ fold b (b+y) = y := by
  have a : row b y = 0 := Nat.div_eq_of_lt (by omega)
  have c : row b (b+y) = 1 := by
    unfold row
    rw [show b+y+b=y+2*b by omega,Nat.add_div_right _ (by omega),
        Nat.div_eq_of_lt (show y < 2*b by omega)]
  unfold fold
  rw [a,c,Nat.mul_one,Nat.mul_zero]
  omega

theorem pixels {b : Nat} (hb : 0 < b) (A : Seq) (m s : Nat) (hs : s ≤ b) :
    count (shift (copy b A) (2*(m*b))) s = count (shift A (m*b)) s ∧
    count (shift (copy b A) (2*(m*b)+b)) s = count (shift A (m*b)) s := by
  induction s with
  | zero => simp [count]
  | succ s ih =>
    obtain ⟨h,j⟩ := ih (by omega)
    obtain ⟨u,v⟩ := starts (show s < b by omega)
    rw [count,count,count,h,j]
    simp only [copy,shift,Nat.add_assoc (2*(m*b)) b s,block hb,u,v,and_self]

theorem chunks {b : Nat} (hb : 0 < b) (A : Seq) (m : Nat) :
    count (copy b A) (2*(m*b)) = 2*count A (m*b) := by
  induction m with
  | zero => simp [count]
  | succ m ih =>
    obtain ⟨h,j⟩ := pixels hb A m b (Nat.le_refl _)
    rw [Nat.succ_mul m b,show 2*(m*b+b)=2*(m*b)+b+b by omega,
        countSplit (copy b A) (2*(m*b)+b) b,
        countSplit (copy b A) (2*(m*b)) b,countSplit A (m*b) b,ih,h,j]
    omega

theorem original {k b : Nat} {A : Seq} (h : clean k b A) : Good k A := by
  intro x d hd
  apply h (fun i => x+i*d)
  constructor
  · left
    simp only [Nat.zero_mul,Nat.one_mul]
    omega
  · intro i j u w _ _ _ _ eq
    left
    have he := congrArg (fun t => t*d) eq
    rw [Nat.add_mul,Nat.add_mul] at he
    change (x+i*d)+(x+j*d)=(x+u*d)+(x+w*d)
    rw [Nat.add_add_add_comm x (i*d) x (j*d), Nat.add_add_add_comm x (u*d) x (w*d),he]

theorem two_copies {k b : Nat} {A : Seq} (hk : 3 ≤ k) (hb : 0 < b)
    (h : clean k b A) (m s : Nat) (hs : s ≤ b) :
    2 * count A (m*b+s) ≤ rank k (2*(m*b+s)) + rank k (min s (b-s)) := by
  have hc := lifted hb h
  have h1 := (rankSpec hk (2*(m*b+s))).2 _ hc
  have h2 := (rankSpec hk (b-s)).2 _ (goodShift hc (2*(m*b+s)))
  have h3 := (rankSpec hk s).2 _ (goodShift (original h) (m*b))
  obtain ⟨p,q⟩ := pixels hb A m s hs
  have cs := chunks hb A m
  have lo := countMono (copy b A) (show 2*(m*b)+s ≤ 2*(m*b+s) by omega)
  have full := countSplit (copy b A) (2*(m*b+s)) (b-s)
  rw [show 2*(m*b+s)+(b-s)=2*(m*b)+b+s by omega,
    countSplit (copy b A) (2*(m*b)+b) s,q] at full
  have cm := countMono (copy b A) (show 2*(m*b)+s ≤ 2*(m*b)+b by omega)
  have l := countSplit (copy b A) (2*(m*b)) s
  rw [cs,p] at l
  rw [countSplit A (m*b) s]
  by_cases e : s ≤ b-s
  · rw [Nat.min_eq_left e]
    omega
  · rw [Nat.min_eq_right (by omega)]
    omega

theorem repeat_bound {k b : Nat} {A : Seq} (hk : 3 ≤ k) (hb : 0 < b)
    (h : clean k b A) (n : Nat) :
    2 * count A n ≤ rank k (2*n) + rank k (min (n%b) (b-n%b)) := by
  have eq : n/b*b + n%b = n := by
    rw [Nat.mul_comm (n/b) b, Nat.add_comm]
    exact Nat.mod_add_div n b
  have t := two_copies hk hb h (n/b) (n%b) (Nat.le_of_lt (Nat.mod_lt n hb))
  rw [eq] at t
  exact t

end Insertion
#print axioms Insertion.pairs
#print axioms Insertion.projected
#print axioms Insertion.lifted
#print axioms Insertion.chunks
#print axioms Insertion.two_copies
#print axioms Insertion.repeat_bound
