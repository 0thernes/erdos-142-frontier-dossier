/-
Alexander Stephen Donahue • Independent Researcher, Spokane, Washington
Positive Boolean moments from a single color class.
-/
import DigitColor

set_option autoImplicit false
namespace IntervalColors

def total : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => total n f + f n

private theorem total_zero (n : Nat) : total n (fun _ => 0) = 0 := by
  induction n <;> simp [total, *]

private theorem add_total (n : Nat) (f g : Nat → Nat) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total, ih, total, total]; omega

private theorem total_bound (n : Nat) (f : Nat → Nat) (m : Nat)
    (h : ∀ i, i < n → f i ≤ m) : total n f ≤ n*m := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, Nat.succ_mul]
    exact Nat.add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))

private theorem sharp (k : Nat) (f : Nat → Nat) (hk : 0 < k) :
    ∃ j, j < k ∧ ∀ i, i < k → f i ≤ f j := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k
      exact ⟨0, by decide, fun i hi => by rw [show i = 0 by omega]; exact Nat.le_refl _⟩
    obtain ⟨j,hj,hm⟩ := ih (by omega)
    rcases Nat.le_total (f k) (f j) with le | le
    · refine ⟨j, by omega, fun i hi => ?_⟩
      by_cases e : i = k
      · exact e.symm ▸ le
      exact hm i (by omega)
    · refine ⟨k, by omega, fun i hi => ?_⟩
      by_cases e : i = k
      · rw [e]; exact Nat.le_refl _
      exact Nat.le_trans (hm i (by omega)) le

def hit (x j : Nat) := if x = j then 1 else 0

private theorem one_hit (k x : Nat) (hx : x < k) : total k (hit x) = 1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [total]
    by_cases hxk : x = k
    · subst x
      have hle : total k (hit k) ≤ k*0 :=
        total_bound k (hit k) 0 (fun i hi => by simp [hit, Nat.ne_of_gt hi])
      simp [hit] at hle ⊢
      exact hle
    · rw [ih (by omega)]
      simp [hit, hxk]

theorem pigeonhole (n k : Nat) (f : Nat → Nat) (hk : 0 < k)
    (hf : ∀ i, f i < k) :
    ∃ j, j < k ∧ n ≤ k * total n (fun i => hit (f i) j) := by
  let size := fun j => total n (fun i => hit (f i) j)
  obtain ⟨j,hj,hmax⟩ := sharp k size hk
  have s : total k size = n := by
    clear hmax
    unfold size
    induction n with
    | zero => exact total_zero k
    | succ n ih =>
      simp only [total]
      rw [add_total k (fun j => total n (fun i => hit (f i) j)) (hit (f n)), ih,
        one_hit k (f n) (hf n)]
  have ht := total_bound k size (size j) hmax
  rw [s] at ht
  exact ⟨j,hj,ht⟩

abbrev Poly := List (Int × List Nat)

def linear (A : List Nat → Nat) : Poly → Int
  | [] => 0
  | (a,I) :: p => a * (A I : Int) + linear A p

def row (A : List Nat → Nat) (I : List Nat) : Poly → Int
  | [] => 0
  | (a,J) :: p => a * (A (I ++ J) : Int) + row A I p

def bilinear (A : List Nat → Nat) (p : Poly) : Poly → Int
  | [] => 0
  | (a,I) :: q => a * row A I p + bilinear A p q

/-- Concatenation is Boolean multiplication. The support rule removes order
and repetitions. The integer scale D represents the unit moment. -/
structure Positive (r n D : Nat) (A : List Nat → Nat) : Prop where
  pos : 0 < D
  norm : A [] = D
  supp : ∀ I J, (∀ x, x ∈ I ↔ x ∈ J) → A I = A J
  bound : ∀ I, A I ≤ D
  forbidden : ∀ I x y z, x ∈ I → y ∈ I → z ∈ I → x < y → y < z → z < n →
    x+z = 2*y → A I = 0
  square : ∀ p : Poly, (∀ m ∈ p, m.2.length ≤ r ∧ ∀ i ∈ m.2, i < n) →
    0 ≤ bilinear A p p

def objective (n : Nat) (A : List Nat → Nat) := total n (fun i => A [i])

def atom (f : Nat → Nat) (j : Nat) (I : List Nat) :=
  if I.all (fun x => f x == j) then 1 else 0

theorem atom_one (f : Nat → Nat) (j : Nat) (I : List Nat) :
    atom f j I = 1 ↔ ∀ x ∈ I, f x = j := by
  simp [atom, List.all_eq_true]

theorem atom_le (f : Nat → Nat) (j : Nat) (I : List Nat) : atom f j I ≤ 1 := by
  unfold atom
  split <;> decide

private theorem atom_mul (f : Nat → Nat) (j : Nat) (I J : List Nat) :
    atom f j (I ++ J) = atom f j I * atom f j J := by
  unfold atom
  rw [List.all_append]
  cases I.all (fun x => f x == j) <;> cases J.all (fun x => f x == j) <;> rfl

private theorem atom_row (f : Nat → Nat) (j : Nat) (I : List Nat) (p : Poly) :
    row (atom f j) I p = (atom f j I : Int) * linear (atom f j) p := by
  induction p with
  | nil => simp [row,linear]
  | cons m p ih =>
    obtain ⟨a,J⟩ := m
    rw [row, atom_mul, Int.natCast_mul, ih, linear]
    grind

theorem rank_one (f : Nat → Nat) (j : Nat) (p q : Poly) :
    bilinear (atom f j) p q = linear (atom f j) p * linear (atom f j) q := by
  induction q with
  | nil => simp [bilinear,linear]
  | cons m q ih =>
    obtain ⟨a,I⟩ := m
    rw [bilinear, atom_row, ih, linear]
    grind

theorem feasible {b d n : Nat} (hb : 0 < b) (hn : n ≤ (2*b)^d) (j r : Nat) :
    Positive r n 1 (atom (color b d) j) := by
  refine ⟨by decide,rfl,?_,atom_le _ _,?_,?_⟩
  · intro I J h
    have hEq : (∀ x ∈ I, color b d x = j) ↔ (∀ x ∈ J, color b d x = j) :=
      ⟨fun hi x hx => hi x ((h x).mpr hx), fun hj x hx => hj x ((h x).mp hx)⟩
    rw [← atom_one, ← atom_one] at hEq
    have := atom_le (color b d) j I
    have := atom_le (color b d) j J
    omega
  · intro I x y z hx hy hz xy yz zn he
    have ub := atom_le (color b d) j I
    by_cases e : atom (color b d) j I = 1
    · have ht := (atom_one _ _ _).mp e
      have bad := mono_constant hb hn (by omega : x < n) (by omega : y < n) zn he
        ((ht x hx).trans (ht y hy).symm) ((ht y hy).trans (ht z hz).symm)
      omega
    omega
  · intro p _
    rw [rank_one]
    have sq (x : Int) : 0 ≤ x*x := by
      rcases Int.le_total 0 x with pos | neg
      · exact Int.mul_nonneg pos pos
      rw [← Int.neg_mul_neg]
      exact Int.mul_nonneg (by omega) (by omega)
    exact sq _

/-- One actual set works simultaneously at all levels, with no divisibility
condition on the length. -/
theorem uniform_witness {b d n : Nat} (hb : 0 < b) (hn : n ≤ (2*b)^d) :
    ∃ j, j < count b d ∧
      (∀ r, Positive r n 1 (atom (color b d) j)) ∧
      n ≤ count b d * objective n (atom (color b d) j) := by
  obtain ⟨j,hj,size⟩ := pigeonhole n (count b d) (color b d)
    (Nat.lt_of_le_of_lt (Nat.zero_le _) (color_lt hb d 0)) (color_lt hb d)
  refine ⟨j,hj,fun r => feasible hb hn j r,?_⟩
  simpa [objective, atom, hit] using size

/-- The cleared-denominator form of the target at exponent p/q.
A real upper bound implies this statement on the rational tests. -/
def Target (r n p q : Nat) : Prop :=
  ∀ D A, Positive r n D A → r^p * (objective n A)^q ≤ (n*D)^q

theorem length_needed {b d r n p q : Nat} (hb : 0 < b) (hn : 0 < n)
    (hk : count b d ^ q < r ^ p) (ht : Target r n p q) :
    (2*b)^d < n := by
  by_cases ok : n ≤ (2*b)^d
  · obtain ⟨j,_,pos,large⟩ := uniform_witness hb ok
    let a := objective n (atom (color b d) j)
    have ha : 0 < a := by
      by_cases e : a = 0
      · change n ≤ count b d * a at large
        rw [e, Nat.mul_zero] at large
        omega
      omega
    have up : r^p * a^q ≤ n^q := by simpa using ht 1 _ (pos r)
    have low : n^q ≤ count b d ^ q * a^q := by
      rw [← Nat.mul_pow]
      exact Nat.pow_le_pow_left large q
    have strict := Nat.mul_lt_mul_of_pos_right hk (Nat.pow_pos (n := q) ha)
    omega
  omega

/-- A convenient family. Centered digits give the sharper finite count
above. Here we deliberately round it up for a simple asymptotic formula. -/
theorem dyadic_count (t : Nat) :
    count (2^t) (2*t) ≤ (2*t+1) * 2^(4*t) := by
  have hu : span (2^t) ≤ 2^(2*t) := by
    unfold span
    have hs : (2^t-1)^2 ≤ (2^t)^2 := Nat.pow_le_pow_left (Nat.sub_le (2^t) 1) 2
    rw [← Nat.pow_mul, Nat.mul_comm t 2] at hs
    omega
  have hpow : 0 < 2^(2*t) := Nat.pow_pos (by decide)
  have s : 2*t*span (2^t) + 1 ≤ (2*t+1) * 2^(2*t) := by
    rw [Nat.succ_mul (2*t) (2^(2*t))]
    have := Nat.mul_le_mul_left (2*t) hu
    omega
  unfold count
  refine Nat.le_trans (Nat.mul_le_mul_left (2^(2*t)) s) ?_
  rw [show 4*t = 2*t + 2*t by omega, Nat.pow_add, Nat.mul_left_comm]
  exact Nat.le_refl _

theorem dyadic_length {t r n p q : Nat} (hn : 0 < n)
    (hk : ((2*t+1) * 2^(4*t)) ^ q < r ^ p) (ht : Target r n p q) :
    2^((t+1)*(2*t)) < n := by
  have h := length_needed (b := 2^t) (d := 2*t) (Nat.pow_pos (by decide)) hn
    (Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (dyadic_count t) q) hk) ht
  rw [Nat.pow_mul, Nat.pow_succ, Nat.mul_comm (2^t) 2]
  exact h

end IntervalColors
