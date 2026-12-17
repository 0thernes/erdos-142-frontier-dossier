import Triangle

/- Exact cardinality in the triangular test. All intervals start at zero.
   The only import is the original standard-library study, pinned by verify.py. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Half
open Triangle

def front (A : Seq) (j x : Nat) := if count A x < j then A x else false
def back (A : Seq) (j x : Nat) := if count A x < j then false else A x

variable {k : Nat} {A : Seq}

theorem frontGood (ha : Good k A) (j : Nat) : Good k (front A j) := by
  intro x d hd hall
  apply ha x d hd
  intro i hi
  have h := hall i hi
  unfold front at h
  split at h <;> simp_all

theorem backGood (ha : Good k A) (j : Nat) : Good k (back A j) := by
  intro x d hd hall
  apply ha x d hd
  intro i hi
  have h := hall i hi
  unfold back at h
  split at h <;> simp_all

theorem counts (B : Seq) (j n : Nat) :
    count (front B j) n = min (count B n) j ∧
    count (back B j) n = count B n - j := by
  induction n with
  | zero => simp [count]
  | succ i ih =>
    simp only [count,front,back,ih.1,ih.2]
    by_cases hl : count B i < j <;> cases B i <;> simp [hl,bit] <;> omega

theorem nextWt (B : Seq) (i : Nat) :
    wt B (i+1) = wt B i + count B i + count B (i+1) := by
  rw [wt, count.eq_2 B i]
  omega

theorem splitWt (B : Seq) (j n : Nat) :
    wt (front B j) n + wt (back B j) n = wt B n := by
  induction n with
  | zero => simp [wt]
  | succ i ih =>
    simp only [nextWt,(counts B j i).1,(counts B j i).2,
      (counts B j (i+1)).1,(counts B j (i+1)).2]
    omega

theorem shiftedWt (B : Seq) (b m : Nat) (hz : count B b = 0) :
    wt B (b+m) = wt (shift B b) m := by
  induction m with
  | zero =>
    have hw := wtTail B 0 b
    simp [wt,hz] at hw
    simp [hw,wt]
  | succ m ih =>
    rw [Nat.add_succ,nextWt,ih,nextWt, Nat.add_assoc b m 1,
      countSplit B b m,countSplit B b (m+1),hz]
    omega

theorem compareWt (B C : Seq) (n : Nat) (h : ∀ i ≤ n, count B i ≤ count C i) :
    wt B n ≤ wt C n := by
  induction n with
  | zero => simp [wt]
  | succ i ih =>
    have ht := ih (fun j hj => h j (by omega))
    have h1 := h i (by omega)
    have h2 := h (i+1) (by omega)
    rw [nextWt,nextWt]
    omega

/-- If b sites can hold at most h points, removing the first h points
    forces the remaining d to lag the first d by at least b sites. -/
theorem lag (hk : 3 ≤ k) (ha : Good k A) {b m h d : Nat}
    (hs : count A (b+m) = h+d) (hb : rank k b ≤ h) :
    wt (back A h) (b+m) + 2*b*d ≤ wt (front A d) (b+m) := by
  have win (i : Nat) : count A (i+b) ≤ count A i + h := by
    rw [countSplit]
    exact Nat.add_le_add_left (Nat.le_trans ((rankSpec hk b).2 _ (goodShift ha i)) hb) _
  have zero : count (back A h) b = 0 := by
    have h0 := Nat.le_trans ((rankSpec hk b).2 _ ha) hb
    rw [(counts A h b).2]
    omega
  have step (i : Nat) (hi : i ≤ m) :
      count (shift (back A h) b) i ≤ count (front A d) i := by
    have h1 := win i
    rw [Nat.add_comm i b] at h1
    have h2 := countMono A (show b+i ≤ b+m by omega)
    have h3 := countSplit (back A h) b i
    rw [zero,(counts A h (b+i)).2] at h3
    rw [(counts A d i).1]
    omega
  have hm : count (front A d) m = d := by
    have ht := win m
    rw [Nat.add_comm m b] at ht
    rw [(counts A d m).1]
    omega
  have lo := wtLower (front A d) m b
  rw [hm,Nat.add_comm m b] at lo
  rw [shiftedWt _ _ _ zero]
  exact Nat.le_trans (Nat.add_le_add_right (compareWt _ _ m step) _) lo

def Cap (k n h C : Nat) : Prop :=
  ∀ B, Good k B → count B (n) = h → wt B (n) ≤ C

theorem extend {n t h C : Nat} (ht : t ≤ n)
    (cap : Cap k n h C) (ha : Good k A) (hc : count A t = h) :
    wt A t + 2*(n-t)*h ≤ C := by
  have bound : count (front A h) (n) = h := by
    have := countMono A ht
    rw [(counts A h (n)).1]
    omega
  have eq : wt (front A h) t = wt A t := by
    apply Nat.le_antisymm
    · apply compareWt
      intro i _
      rw [(counts A h i).1]
      omega
    · apply compareWt
      intro i hi
      have := countMono A hi
      rw [(counts A h i).1]
      omega
  have hl := wtLower (front A h) t (n-t)
  rw [eq, (counts A h t).1, hc, Nat.min_self, show t+(n-t)=n by omega] at hl
  exact Nat.le_trans hl (cap _ (frontGood ha h) bound)

theorem attainedSize (hk : 3 ≤ k) {n h : Nat} (hle : h ≤ rank k n) :
    ∃ b ≤ n, rank k b = h := by
  induction n with
  | zero =>
    obtain ⟨B,_,hb⟩ := (rankSpec hk 0).1
    change count B 0 = rank k 0 at hb
    simp [count] at hb
    exact ⟨0,by omega,by omega⟩
  | succ i ih =>
    by_cases hl : h ≤ rank k i
    · obtain ⟨b,hb,he⟩ := ih hl
      exact ⟨b,by omega,he⟩
    obtain ⟨B,ha,hb⟩ := (rankSpec hk (i+1)).1
    change count B (i+1) = rank k (i+1) at hb
    have hi := (rankSpec hk i).2 _ ha
    rw [count] at hb
    have bit1 : bit (B i) ≤ 1 := by unfold bit; split <;> omega
    exact ⟨i+1,by omega,by omega⟩

theorem inverse (hk : 3 ≤ k) {n q h d C : Nat}
    (hs : rank k n = h+d) (cap : Cap k (n+q) h C) :
    (h+d)*((n+2*q)*h) + n*h*d ≤ (h+d)*C := by
  obtain ⟨b,hb,he⟩ := attainedSize hk (show h ≤ rank k n by omega)
  obtain ⟨B,hg,hc⟩ := (rankSpec hk b).1
  change count B b = rank k b at hc
  rw [he] at hc
  have rf := reflection B b
  have l1 := extend (show b ≤ n+q by omega) cap hg hc
  have l2 := extend (show b ≤ n+q by omega) cap (goodRev hg b) (rf.1.trans hc)
  have sum := rf.2
  rw [hc] at sum
  have ar : 2*(n+q-b)*h + 2*b*h = (2*n+2*q)*h := by
    rw [← Nat.add_mul, show 2*(n+q-b)+2*b=2*n+2*q by omega]
  have lower : (2*n+2*q)*h ≤ C + b*h := by
    rw [Nat.add_mul (2*n) (2*q) h, Nat.mul_assoc 2 n h, Nat.mul_assoc 2 q h] at ar ⊢
    rw [Nat.mul_assoc 2 b h] at ar sum
    omega
  obtain ⟨X,hx,hcnt⟩ := (rankSpec hk n).1
  change count X n = rank k n at hcnt
  rw [hs] at hcnt
  have g : wt (back X h) n + 2*b*d ≤ wt (front X d) n := by
    have hu : b+(n-b)=n := by omega
    have ht := lag hk hx (b:=b) (m:=n-b) (d:=d) (h:=h) (by rw [hu,hcnt]) (by omega)
    rwa [hu] at ht
  have cf : count (front X h) n = h := by rw [(counts X h n).1]; omega
  have cb : count (back X d) n = h := by rw [(counts X d n).2]; omega
  have rr := reflection (back X d) n
  have u := extend (show n ≤ n+q by omega) cap (frontGood hx h) cf
  have v := extend (show n ≤ n+q by omega) cap (goodRev (backGood hx d) n) (rr.1.trans cb)
  have v1 := rr.2
  rw [cb] at v1
  rw [show n+q-n=q by omega] at u v
  have sp := splitWt X h n
  have sq := splitWt X d n
  have other : (n+2*q)*h+b*d ≤ C := by
    rw [Nat.mul_assoc 2 q h] at u v
    rw [Nat.mul_assoc 2 n h] at v1
    rw [Nat.mul_assoc 2 b d] at g
    rw [Nat.add_mul, Nat.mul_assoc 2 q h]
    omega
  have z1 := Nat.mul_le_mul_left d lower
  have z2 := Nat.mul_le_mul_left h other
  grind


/-- A maximum over exactly h points. The zero alternative makes the
    definition total when there is no feasible set. -/
noncomputable def best (k n h : Nat) := high
  (fun w => w = 0 ∨ ∃ A, Good k A ∧ count A (2*n) = h ∧ wt A (2*n) = w)
  (2*(2*n)*(2*n))

theorem bestCap (k n h : Nat) : Cap k (2*n) h (best k n h) := by
  intro B hb he
  unfold best
  exact (highSpec _ (Or.inl rfl) _).2 _ (wtBound B (2*n)) (Or.inr ⟨B,hb,he,rfl⟩)

theorem bestUpper (hk : 3 ≤ k) (n h : Nat) :
    best k n h ≤ peak k n + 2*n*h := by
  let P := fun w => w = 0 ∨ ∃ B, Good k B ∧ count B (2*n) = h ∧ wt B (2*n) = w
  have hp : P (best k n h) := (highSpec P (Or.inl rfl) _).1
  rcases hp with e | ⟨B,hb,he,hw⟩
  · omega
  have u := wtTail B n n
  rw [← Nat.two_mul,he,hw] at u
  exact Nat.le_trans u (Nat.add_le_add_right ((peakSpec hk n).2 B hb) _)

noncomputable def half (k n : Nat) := (rank k (2*n)+1)/2

theorem halves (hk : 3 ≤ k) (n : Nat) :
    half k n ≤ rank k n ∧ rank k n ≤ rank k (2*n) ∧
    rank k (2*n) ≤ 2*half k n ∧ 2*half k n ≤ rank k (2*n)+1 ∧
    half k n ≤ rank k (2*n) := by
  obtain ⟨B,hb,he⟩ := (rankSpec hk (2*n)).1
  change count B (2*n) = rank k (2*n) at he
  have u := countTiles hk hb 2 n
  have m := rankMono hk (show n ≤ 2*n by omega)
  unfold half
  omega

/-- The gain is at least n times half the number of deleted points. -/
theorem finite (hk : 3 ≤ k) (n : Nat) :
    2*(3*n*half k n) + n*(rank k n-half k n) ≤ 2*best k n (half k n) := by
  obtain ⟨u,v,w,_,_⟩ := halves hk n
  generalize half k n = h at *
  generalize ed : rank k n - h = d
  have hs : rank k n = h + d := by omega
  have c := bestCap k n h
  rw [Nat.two_mul] at c
  have z := inverse hk hs c
  rw [show n+2*n=3*n by omega] at z
  by_cases he : h+d = 0
  · have hh : h=0 := by omega
    have hd : d=0 := by omega
    simp [hh,hd]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero he)
  have q := Nat.mul_le_mul_left (n*d) (show h+d ≤ 2*h by omega)
  grind

/-- A free point beyond twice the old interval. -/
def plus (B : Seq) (n x : Nat) : Bool :=
  if x < n then B x else decide (x = 2*n)

theorem plusGood (hk : 3 ≤ k) (ha : Good k A) (n : Nat) :
    Good k (plus A n) := by
  intro x d hd hall
  have supp (j : Nat) (hj : j < k) :
      (x+j*d<n ∧ A (x+j*d) = true) ∨ x+j*d=2*n := by
    have w := hall j hj
    unfold plus at w
    split at w
    · exact Or.inl ⟨by assumption,w⟩
    · exact Or.inr (by simpa using w)
  apply ha x d hd
  intro j hj
  rcases supp j hj with h | h
  · exact h.2
  have u := supp 0 (by omega)
  have v := supp 1 (by omega)
  have w := supp 2 (by omega)
  simp only [Nat.zero_mul, Nat.one_mul, Nat.two_mul] at u v w
  by_cases lt : j < 2
  · rcases (show j=0 ∨ j=1 by omega) with e|e <;> rw [e] at h <;> simp at h <;> omega
  have hj0 := supp (j-2) (by omega)
  have hj1 := supp (j-1) (by omega)
  have mul := Nat.mul_le_mul_right d (show 2 ≤ j by omega)
  rw [Nat.sub_mul] at hj0 hj1
  simp only [Nat.one_mul,Nat.two_mul] at hj0 hj1 mul
  omega

theorem grows (hk : 3 ≤ k) (n : Nat) : rank k n + 1 ≤ rank k (2*n+1) := by
  obtain ⟨B,hb,he⟩ := (rankSpec hk n).1
  change count B n = rank k n at he
  have eq (i : Nat) (hi : i ≤ n) : count (plus B n) i = count B i := by
    induction i with
    | zero => rfl
    | succ j ih =>
      rw [count, count.eq_2 B j, ih (by omega)]
      simp [plus,show j<n by omega]
  have u := countMono (plus B n) (show n ≤ 2*n by omega)
  rw [eq n (by omega),he] at u
  have v := (rankSpec hk (2*n+1)).2 _ (plusGood hk hb n)
  rw [count] at v
  simp [bit,plus,show ¬ 2*n<n by omega] at v
  omega

theorem unbounded (hk : 3 ≤ k) (m : Nat) : ∃ t, m ≤ rank k t := by
  induction m with
  | zero => exact ⟨0,Nat.zero_le _⟩
  | succ m ih =>
    obtain ⟨t,ht⟩ := ih
    exact ⟨2*t+1,Nat.le_trans (Nat.succ_le_succ ht) (grows hk t)⟩

def HalfTest (k : Nat) : Prop :=
  ∀ p : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n →
    p*best k n (half k n) ≤ (p+1)*(3*n*half k n)

theorem toHalf (hk : 3 ≤ k) (hd : Double k) : HalfTest k := by
  intro p
  obtain ⟨x,hx⟩ := hd p
  obtain ⟨y,hy⟩ := forward hk hd p
  refine ⟨x+y,fun n hn => ?_⟩
  have h := hx n (by omega)
  have w := hy n (by omega)
  have b := bestUpper hk n (half k n)
  have l := halves hk n
  have t := Nat.mul_le_mul_left (p+1) l.2.2.1
  have r : p*rank k n ≤ (p+1)*half k n := by grind
  have s := Nat.mul_le_mul_left n r
  have j := Nat.mul_le_mul_left p b
  have g := Nat.mul_le_mul_left n (show rank k n ≤ 2*half k n by omega)
  grind

theorem fromHalf (hk : 3 ≤ k) (ht : HalfTest k) : Double k := by
  intro p
  obtain ⟨x,hx⟩ := ht (24*p)
  obtain ⟨y,hy⟩ := unbounded hk (2*p)
  refine ⟨x+y+1,fun n hn => ?_⟩
  have h := hx n (by omega)
  have v := finite hk n
  have r := Nat.le_trans hy (rankMono hk (show y ≤ 2*n by omega))
  obtain ⟨u,_,_,q,z⟩ := halves hk n
  generalize ed : rank k n - half k n = d at v
  have rel : rank k n = half k n + d := by omega
  have b := Nat.mul_le_mul_left (24*p) v
  have f : 4*p*d ≤ half k n := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 6*n by omega)
    rw [Nat.add_mul  (24*p) 1, Nat.one_mul] at h
    rw [Nat.mul_add] at b
    have he : 24*p*(2*(3*n*half k n)) = 2*(24*p*(3*n*half k n)) := by ac_rfl
    rw [show 24*p*(2*best k n (half k n)) = 2*(24*p*best k n (half k n)) by ac_rfl] at b
    rw [he, show 24*p*(n*d) = 6*n*(4*p*d) by grind] at b
    rw [show 6*n*half k n = 2*(3*n*half k n) by grind]
    omega
  have j := Nat.mul_le_mul_left p q
  rw [rel,Nat.mul_add,Nat.mul_add,Nat.add_mul p 1,Nat.one_mul]
  rw [Nat.mul_add,Nat.mul_one] at j
  rw [show 4*p*d = 2*(p*(2*d)) by grind] at f
  omega

theorem criterion (hk : 3 ≤ k) : Double k ↔ HalfTest k :=
  ⟨toHalf hk,fromHalf hk⟩

#print axioms lag
#print axioms inverse
#print axioms bestUpper
#print axioms finite
#print axioms grows
#print axioms criterion
end Half
